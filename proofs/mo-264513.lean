import OMAStatements.S_mo_264513

/-!
# Proof for MathOverflow 264513

Let `K` be a field of characteristic `2` and `z : K` a primitive `23`-rd root of unity.
In `(ZMod 2)[X]`, `X ^ 23 - 1 = (X - 1) * f₁ * f₂` where `f₁, f₂` are degree-11 reciprocal
polynomials. We prove:
1. `{1, z, ..., z^10}` is `F₂`-linearly independent in `K` (otherwise `z` would satisfy a
   nonzero polynomial over `F₂` of degree `d ∈ [1, 10]`, forcing `23 ∣ 2^d - 1`).
2. Hence any linearized map `L x = ∑ i, a i * x ^ (2 ^ i)` preserving `{x | x^23 = 1}`
   satisfies `a i ^ 2048 = a i` for all `i`, since `∑ (a i ^ 2048 - a i) x ^ (2 ^ i)`
   has degree `≤ 1024` yet vanishes on all `2048` `F₂`-combinations of `{1, z, ..., z^10}`.
3. Using a weight-7 Golay-code dependence covering every cyclic difference mod `23` and
   the fact that no sum of `1`, `3`, or `5` elements of `{z^j}` vanishes, `L` must be
   injective on `{z^j}`, hence permutes `{z^j : j : Fin 23}`.
-/

namespace OMA.S_mo_264513_Proof

private def stepNat (m : ℕ) : ℕ :=
  if m >>> 10 == 1 then ((m &&& 1023) <<< 1) ^^^ 739 else (m &&& 1023) <<< 1

private def vNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => stepNat (vNat n)

private lemma vNat_lt (n : ℕ) : vNat n < 2048 := by
  induction n with
  | zero => decide
  | succ n _ =>
    have h1023 : vNat n &&& 1023 ≤ 1023 := Nat.and_le_right
    have hsh : (vNat n &&& 1023) <<< 1 < 2 ^ 11 := by rw [Nat.shiftLeft_eq]; omega
    unfold vNat stepNat
    split_ifs
    · exact Nat.xor_lt_two_pow hsh (by decide)
    · exact hsh

private def rowMask (c : Fin 23) : ℕ :=
  (List.finRange 23).foldl (fun acc d => acc ||| (1 <<< (vNat c.val ^^^ vNat d.val))) 0

private def buildMask : ℕ :=
  (List.finRange 23).foldl (fun acc c => acc ||| rowMask c) 0

private lemma testBit_foldl_preserve {α : Type*} (l : List α) (g : α → ℕ) (acc₀ : ℕ)
    (k : ℕ) (hacc : Nat.testBit acc₀ k = true) :
    Nat.testBit (l.foldl (fun acc y => acc ||| g y) acc₀) k = true := by
  induction l generalizing acc₀ with
  | nil => simpa using hacc
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    rw [Nat.testBit_or, hacc, Bool.true_or]

private lemma testBit_foldl_or {α : Type*} (l : List α) (g : α → ℕ) (acc₀ : ℕ)
    (a : α) (ha : a ∈ l) (k : ℕ) (hk : Nat.testBit (g a) k = true) :
    Nat.testBit (l.foldl (fun acc y => acc ||| g y) acc₀) k = true := by
  induction l generalizing acc₀ with
  | nil => simp at ha
  | cons b bs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hbs
    · have hstep : Nat.testBit (acc₀ ||| g a) k = true := by
        rw [Nat.testBit_or, hk, Bool.or_true]
      exact testBit_foldl_preserve bs g (acc₀ ||| g a) k hstep
    · exact ih _ hbs

private lemma buildMask_mem (c d : Fin 23) :
    Nat.testBit buildMask (vNat c.val ^^^ vNat d.val) = true := by
  unfold buildMask
  apply testBit_foldl_or (List.finRange 23) rowMask 0 c (List.mem_finRange c)
  unfold rowMask
  apply testBit_foldl_or (List.finRange 23) (fun x => 1 <<< (vNat c.val ^^^ vNat x.val)) 0 d
    (List.mem_finRange d)
  rw [Nat.testBit_shiftLeft]
  simp

private lemma buildMask_disj (a b : Fin 23) :
    Nat.testBit buildMask (vNat 0 ^^^ vNat a.val ^^^ vNat b.val) = false := by
  have hdec : (List.finRange 23).all (fun x : Fin 23 =>
      (List.finRange 23).all (fun y : Fin 23 =>
        !(Nat.testBit buildMask (vNat 0 ^^^ vNat x.val ^^^ vNat y.val)))) = true := by
    decide
  rw [List.all_eq_true] at hdec
  have ha := hdec a (List.mem_finRange a)
  rw [List.all_eq_true] at ha
  have hb := ha b (List.mem_finRange b)
  simpa using hb

private lemma vNat_golay_ne (a b c d : Fin 23) :
    vNat 0 ^^^ vNat a.val ^^^ vNat b.val ≠ vNat c.val ^^^ vNat d.val := by
  intro h
  have h1 := buildMask_disj a b
  have h2 := buildMask_mem c d
  rw [h, h2] at h1
  cases h1

private def r1Finset : Finset (Fin 23) := {0, 1, 2, 3, 9, 12, 21}

private lemma r1Finset_card : r1Finset.card = 7 := by decide

private lemma r1_covers (j k : Fin 23) (hjk : j ≠ k) :
    ∃ s : Fin 23, j - s ∈ r1Finset ∧ k - s ∈ r1Finset := by
  have hdec : ∀ j k : Fin 23, j ≠ k → ∃ s : Fin 23, j - s ∈ r1Finset ∧ k - s ∈ r1Finset := by
    decide
  exact hdec j k hjk

private def polyEval11 {K : Type*} [Semiring K] (m : ℕ) (z : K) : K :=
  ∑ i : Fin 11, if (m >>> i.val) &&& 1 == 1 then z ^ i.val else 0

private lemma polyEval11_zero {K : Type*} [Semiring K] (z : K) : polyEval11 0 z = 0 := by
  simp [polyEval11]

private lemma polyEval11_xor {K : Type*} [Ring K] [CharP K 2] (z : K)
    (m₁ m₂ : ℕ) : polyEval11 m₁ z + polyEval11 m₂ z = polyEval11 (m₁ ^^^ m₂) z := by
  unfold polyEval11
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : ∀ x : ℕ, (x >>> i.val) &&& 1 = 0 ∨ (x >>> i.val) &&& 1 = 1 := fun x => by
    have : (x >>> i.val) &&& 1 ≤ 1 := Nat.and_le_right
    omega
  have hx : ((m₁ ^^^ m₂) >>> i.val) &&& 1 =
      (((m₁ >>> i.val) &&& 1) ^^^ ((m₂ >>> i.val) &&& 1)) := by
    rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
  rcases hb m₁ with h1 | h1 <;> rcases hb m₂ with h2 | h2
  · simp [hx, h1, h2]
  · simp [hx, h1, h2]
  · simp [hx, h1, h2]
  · simp only [hx, h1, h2, Nat.xor_self, beq_iff_eq, ↓reduceIte, BEq.rfl]
    have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
    rw [← two_mul (z ^ i.val)]
    norm_cast
    rw [htwo, zero_mul]
    simp

private lemma polyEval11_step {K : Type*} [CommRing K] [CharP K 2] (z : K)
    (hf1 : 1 + z + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 9 + z ^ 11 = 0)
    (m : ℕ) (hm : m < 2048) :
    z * polyEval11 m z = polyEval11 (stepNat m) z := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hz11 : z ^ 11 = polyEval11 739 z := by
    have h739 : polyEval11 739 z = 1 + z + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 9 := by
      unfold polyEval11
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      norm_num [Nat.shiftRight_eq_div_pow, pow_zero, pow_one]
      ring
    rw [h739]
    calc z ^ 11 = (1 + z + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 9 + z ^ 11) +
          (1 + z + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 9) -
          2 * (1 + z + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 9) := by ring
      _ = 1 + z + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 9 := by rw [hf1, htwo]; ring
  have hlow : z * polyEval11 (m &&& 1023) z = polyEval11 ((m &&& 1023) <<< 1) z := by
    unfold polyEval11
    rw [Finset.mul_sum]
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, mul_ite, mul_zero]
    have hlast : (if ((m &&& 1023) >>> 10) &&& 1 == 1 then z * z ^ 10 else 0) = 0 := by
      have hle : m &&& 1023 ≤ 1023 := Nat.and_le_right
      have hdiv : (m &&& 1023) >>> 10 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
      simp [hdiv]
    have hfirst : (if (((m &&& 1023) <<< 1) >>> 0) &&& 1 == 1 then z ^ 0 else 0) = 0 := by
      have hzero : (((m &&& 1023) <<< 1) >>> 0) &&& 1 = 0 := by
        rw [Nat.shiftRight_zero, Nat.shiftLeft_eq, Nat.and_one_is_mod]; omega
      rw [hzero]; simp
    rw [hlast, add_zero, hfirst, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbit : ((((m &&& 1023) <<< 1) >>> (i.val + 1)) &&& 1) =
        (((m &&& 1023) >>> i.val) &&& 1) := by
      rw [Nat.shiftLeft_eq]
      have hdiv : ((m &&& 1023) * 2) >>> (i.val + 1) = (m &&& 1023) >>> i.val := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_succ,
          Nat.mul_div_mul_right _ _ (by decide)]
      rw [hdiv]
    rw [hbit]
    split_ifs <;> simp [pow_succ']
  have hm_split : polyEval11 m z =
      polyEval11 (m &&& 1023) z + (if m >>> 10 == 1 then z ^ 10 else 0) := by
    unfold polyEval11
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    have hlast0 : (if ((m &&& 1023) >>> 10) &&& 1 == 1 then z ^ 10 else 0) = 0 := by
      have hle : m &&& 1023 ≤ 1023 := Nat.and_le_right
      have hdiv : (m &&& 1023) >>> 10 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
      simp [hdiv]
    rw [hlast0, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hand : m &&& 1023 = m % 1024 := Nat.and_two_pow_sub_one_eq_mod m 10
      have hbit : (m >>> i.val) &&& 1 = ((m &&& 1023) >>> i.val) &&& 1 := by
        rw [hand, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hi : i.val ≤ 9 := Nat.le_of_lt_succ i.isLt
        have h1024 : 1024 = 2 ^ (10 - i.val) * 2 ^ i.val := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]; norm_num
        have hpow_ge : 2 ^ (10 - i.val) = 2 * 2 ^ (9 - i.val) := by
          rw [← pow_succ']; congr 1; omega
        rw [h1024, Nat.mod_mul_left_div_self, Nat.and_one_is_mod, Nat.and_one_is_mod]
        have hdvd : 2 ∣ 2 ^ (10 - i.val) := by rw [hpow_ge]; exact dvd_mul_right 2 _
        rw [Nat.mod_mod_of_dvd _ hdvd]
      rw [hbit]
    · have hdiv : m >>> 10 = m / 1024 := Nat.shiftRight_eq_div_pow m 10
      have htop_le : m >>> 10 ≤ 1 := by rw [hdiv]; omega
      have htop_bit : ((m >>> 10) &&& 1 == 1) = (m >>> 10 == 1) := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp htop_le with h0 | h1
        · rw [h0]; decide
        · rw [h1]; decide
      rw [htop_bit]
  unfold stepNat
  rw [hm_split, mul_add]
  split_ifs
  · have h11 : z * z ^ 10 = z ^ 11 := by ring
    rw [h11, hz11, ← polyEval11_xor, hlow]
  · simp only [mul_zero, add_zero, hlow]

private lemma pow_eq_polyEval11 {K : Type*} [CommRing K] [CharP K 2] (z : K)
    (hf1 : 1 + z + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 9 + z ^ 11 = 0) (j : ℕ) :
    z ^ j = polyEval11 (vNat j) z := by
  induction j with
  | zero =>
    unfold vNat
    rw [pow_zero]
    unfold polyEval11
    rw [Finset.sum_eq_single ⟨0, by decide⟩]
    · simp
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have hge2 : 2 ≤ 2 ^ i.val := Nat.le_self_pow hi0 2
      have hdiv0 : 1 / 2 ^ i.val = 0 := Nat.div_eq_of_lt (by omega)
      have hbit0 : (1 >>> i.val) &&& 1 = 0 := by rw [Nat.shiftRight_eq_div_pow, hdiv0]; simp
      simp [hbit0]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ j ih =>
    rw [pow_succ', ih, polyEval11_step z hf1 (vNat j) (vNat_lt j), vNat]

private lemma f1_or_f2 {K : Type*} [Field K] [CharP K 2] {z : K}
    (hz : IsPrimitiveRoot z 23) :
    (1 + z + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 9 + z ^ 11 = 0) ∨
      (1 + z ^ 2 + z ^ 4 + z ^ 5 + z ^ 6 + z ^ 10 + z ^ 11 = 0) := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hprod : (z - 1) * (1 + z + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 9 + z ^ 11) *
      (1 + z ^ 2 + z ^ 4 + z ^ 5 + z ^ 6 + z ^ 10 + z ^ 11) = 0 := by
    have hz23 : z ^ 23 - 1 = 0 := sub_eq_zero.mpr hz.pow_eq_one
    linear_combination hz23 +
      (-z ^ 5 + z ^ 8 - z ^ 9 - 2 * z ^ 11 + 2 * z ^ 12 + z ^ 14 - z ^ 15 + z ^ 18) * htwo
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hz.ne_one (by decide))
  rcases mul_eq_zero.mp hprod with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact absurd h1 hz1
    · exact Or.inl h2
  · exact Or.inr h3

private lemma polyEval11_eq_zero_iff {K : Type*} [Field K] [CharP K 2] {z : K}
    (hz : IsPrimitiveRoot z 23) {m : ℕ} (hm : m < 2048) (h0 : polyEval11 m z = 0) :
    m = 0 := by
  by_contra hm0
  let f : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  let P : Polynomial (ZMod 2) :=
    ∑ i : Fin 11, if (m >>> i.val) &&& 1 == 1 then Polynomial.X ^ i.val else 0
  have hP_eval : Polynomial.eval₂ f z P = 0 := by
    have hsum : Polynomial.eval₂ f z P =
        ∑ i : Fin 11, Polynomial.eval₂RingHom f z
          (if (m >>> i.val) &&& 1 == 1 then Polynomial.X ^ i.val else 0) :=
      map_sum (Polynomial.eval₂RingHom f z) _ Finset.univ
    rw [hsum]
    have heq : (∑ i : Fin 11, Polynomial.eval₂RingHom f z
          (if (m >>> i.val) &&& 1 == 1 then Polynomial.X ^ i.val else 0)) =
        polyEval11 m z := by
      unfold polyEval11
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [heq, h0]
  have hP_ne0 : P ≠ 0 := by
    have hbits : ∀ k : ℕ, ∀ x < 2 ^ k, (∀ i < k, (x >>> i) &&& 1 ≠ 1) → x = 0 := by
      intro k
      induction k with
      | zero => intro x hx _; omega
      | succ k ih =>
        intro x hx hno
        have hx0 : x % 2 = 0 := by
          have h0 := hno 0 (Nat.zero_lt_succ k)
          rw [Nat.shiftRight_zero, Nat.and_one_is_mod] at h0
          omega
        have hxdiv : x / 2 < 2 ^ k := by rw [pow_succ'] at hx; omega
        have hno' : ∀ i < k, ((x / 2) >>> i) &&& 1 ≠ 1 := by
          intro i hi
          have := hno (i + 1) (Nat.succ_lt_succ hi)
          rw [Nat.shiftRight_eq_div_pow] at this ⊢
          rw [Nat.div_div_eq_div_mul, mul_comm 2 (2 ^ i), ← pow_succ]
          exact this
        have hd0 := ih (x / 2) hxdiv hno'
        omega
    have hex : ∃ i : Fin 11, (m >>> i.val) &&& 1 = 1 := by
      by_contra hnone
      push Not at hnone
      exact hm0 (hbits 11 m hm fun i hi => hnone ⟨i, hi⟩)
    rcases hex with ⟨i, hi⟩
    intro hPz
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff i.val) hPz
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    have hc' : (1 : ZMod 2) = 0 := by
      have hsingle : ∀ j : Fin 11, j ≠ i →
          (if (m >>> j.val) &&& 1 == 1 then Polynomial.X ^ j.val else (0 : Polynomial (ZMod 2))).coeff
            i.val = 0 := by
        intro j hj
        split_ifs
        · simp [Polynomial.coeff_X_pow, Fin.ext_iff.not.mp hj.symm]
        · simp
      rw [Finset.sum_eq_single i (fun j _ hj => hsingle j hj)
        (fun h => absurd (Finset.mem_univ i) h), hi] at hc
      simp at hc
    exact absurd hc' (by decide)
  have hP_deg : P.natDegree ≤ 10 := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun i _ => ?_
    dsimp only [Function.comp_def]
    split_ifs
    · simpa [Polynomial.natDegree_X_pow] using Nat.le_of_lt_succ i.isLt
    · simp
  let I : Ideal (Polynomial (ZMod 2)) := RingHom.ker (Polynomial.eval₂RingHom f z)
  have hI_prime : I.IsPrime := RingHom.ker_isPrime _
  let q : Polynomial (ZMod 2) := Submodule.IsPrincipal.generator I
  have hI_span : Ideal.span {q} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hq_mem : q ∈ I := Submodule.IsPrincipal.generator_mem I
  have hPI : P ∈ I := hP_eval
  have hq_dvd_P : q ∣ P := Ideal.mem_span_singleton.mp (hI_span.symm ▸ hPI)
  have hq0 : q ≠ 0 := ne_zero_of_dvd_ne_zero hP_ne0 hq_dvd_P
  have hq_unit : ¬ IsUnit q := by
    intro hu
    have h1I : (1 : Polynomial (ZMod 2)) ∈ I := by
      rw [← hI_span]
      exact Ideal.span_singleton_eq_top.mpr hu ▸ Submodule.mem_top
    change Polynomial.eval₂ f z 1 = 0 at h1I
    simp at h1I
  have hq_prime : Prime q := (Ideal.span_singleton_prime hq0).mp (by rwa [hI_span])
  have hq_irr : Irreducible q := hq_prime.irreducible
  have hq_deg_le : q.natDegree ≤ 10 :=
    (Polynomial.natDegree_le_of_dvd hq_dvd_P hP_ne0).trans hP_deg
  have hq_deg_pos : 1 ≤ q.natDegree := by
    by_contra h0d
    have hdz : q.natDegree = 0 := Nat.le_zero.mp (not_lt.mp h0d)
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdz
    have hc0 : q.coeff 0 ≠ 0 := by
      intro hc
      rw [hc, map_zero] at hqC
      exact hq0 hqC
    have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hZ2 (q.coeff 0) with hc | hc
    · exact hc0 hc
    · rw [hc, map_one] at hqC
      exact hq_unit (hqC ▸ isUnit_one)
  have hX23_I : Polynomial.X ^ 23 - 1 ∈ I := by
    change Polynomial.eval₂ f z (Polynomial.X ^ 23 - 1) = 0
    simp [hz.pow_eq_one]
  have hq_dvd_23 : q ∣ Polynomial.X ^ 23 - 1 := Ideal.mem_span_singleton.mp (hI_span.symm ▸ hX23_I)
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  let pb := AdjoinRoot.powerBasis hq0
  have : Fintype (AdjoinRoot q) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot q) = 2 ^ q.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simp [pb, AdjoinRoot.powerBasis_dim]
  have hroot0 : AdjoinRoot.root q ≠ 0 := by
    intro hr0
    have h23 : AdjoinRoot.mk q (Polynomial.X ^ 23 - 1) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr hq_dvd_23
    rw [map_sub, map_pow, map_one, AdjoinRoot.mk_X, hr0] at h23
    norm_num at h23
  have hpow1 := FiniteField.pow_card_sub_one_eq_one (AdjoinRoot.root q) hroot0
  rw [hcard] at hpow1
  have hdvd_pow : q ∣ Polynomial.X ^ (2 ^ q.natDegree - 1) - 1 := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one, AdjoinRoot.mk_X, hpow1, sub_self]
  have hpow_I : Polynomial.X ^ (2 ^ q.natDegree - 1) - 1 ∈ I := by
    rw [← hI_span, Ideal.mem_span_singleton]
    exact hdvd_pow
  have hz_pow : z ^ (2 ^ q.natDegree - 1) = 1 := by
    change Polynomial.eval₂ f z (Polynomial.X ^ (2 ^ q.natDegree - 1) - 1) = 0 at hpow_I
    simpa [sub_eq_zero] using hpow_I
  have h23dvd : 23 ∣ 2 ^ q.natDegree - 1 := hz.dvd_of_pow_eq_one (2 ^ q.natDegree - 1) hz_pow
  have hno : ∀ d : Fin 11, 1 ≤ d.val → ¬ (23 ∣ 2 ^ d.val - 1) := by decide
  exact hno ⟨q.natDegree, Nat.lt_succ_of_le hq_deg_le⟩ hq_deg_pos h23dvd

private lemma pow_2048_add {K : Type*} [CommRing K] [CharP K 2] (u v : K) :
    (u + v) ^ 2048 = u ^ 2048 + v ^ 2048 := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hsq : ∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    linear_combination x * y * htwo
  have hpow2 : ∀ k : ℕ, ∀ x y : K, (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => intro x y; simp
    | succ k ih =>
      intro x y
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih x y, hsq]
  simpa using hpow2 11 u v

private lemma pow_2048_sum {K : Type*} [CommRing K] [CharP K 2] {ι : Type*}
    (s : Finset ι) (g : ι → K) : (∑ i ∈ s, g i) ^ 2048 = ∑ i ∈ s, (g i) ^ 2048 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pow_2048_add, ih]

private lemma pow_pow2_add {K : Type*} [CommRing K] [CharP K 2] (k : ℕ) (u v : K) :
    (u + v) ^ (2 ^ k) = u ^ (2 ^ k) + v ^ (2 ^ k) := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hsq : ∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    linear_combination x * y * htwo
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, hsq]

private lemma linearized_add {K : Type*} [Field K] [CharP K 2] (a : Fin 11 → K) (u v : K) :
    OMA.S_mo_264513.linearized a (u + v) =
      OMA.S_mo_264513.linearized a u + OMA.S_mo_264513.linearized a v := by
  unfold OMA.S_mo_264513.linearized
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_pow2_add, mul_add]

private lemma linearized_zero {K : Type*} [Field K] [CharP K 2] (a : Fin 11 → K) :
    OMA.S_mo_264513.linearized a 0 = 0 := by
  unfold OMA.S_mo_264513.linearized
  simp

private lemma linearized_sum {K : Type*} [Field K] [CharP K 2] (a : Fin 11 → K)
    {ι : Type*} (s : Finset ι) (g : ι → K) :
    OMA.S_mo_264513.linearized a (∑ i ∈ s, g i) =
      ∑ i ∈ s, OMA.S_mo_264513.linearized a (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linearized_zero]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, linearized_add, ih]

private lemma pow_2048_of_pow_23_eq_one {K : Type*} [CommRing K] {y : K} (hy : y ^ 23 = 1) :
    y ^ 2048 = y := by
  calc y ^ 2048 = (y ^ 23) ^ 89 * y := by ring
    _ = 1 ^ 89 * y := by rw [hy]
    _ = y := by simp

private lemma main_for_f1 {K : Type*} [Field K] [CharP K 2] {z : K}
    (hz : IsPrimitiveRoot z 23)
    (hf1 : 1 + z + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 9 + z ^ 11 = 0)
    (a : Fin 11 → K)
    (h23 : ∀ j : Fin 23, (OMA.S_mo_264513.linearized a (z ^ j.val)) ^ 23 = 1) :
    (∀ i : Fin 11, (a i) ^ 2048 = a i) ∧
      ∃ σ : Equiv.Perm (Fin 23), ∀ j : Fin 23,
        OMA.S_mo_264513.linearized a (z ^ j.val) = z ^ (σ j).val := by
  classical
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have ha_2048 : ∀ i : Fin 11, (a i) ^ 2048 = a i := by
    let d : Fin 11 → K := fun i => (a i) ^ 2048 - a i
    have hd_basis : ∀ j : Fin 11, OMA.S_mo_264513.linearized d (z ^ j.val) = 0 := by
      intro j
      have hzd : OMA.S_mo_264513.linearized d (z ^ j.val) =
          (OMA.S_mo_264513.linearized a (z ^ j.val)) ^ 2048 -
            OMA.S_mo_264513.linearized a (z ^ j.val) := by
        unfold OMA.S_mo_264513.linearized
        rw [pow_2048_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hzij : ((z ^ j.val) ^ (2 ^ i.val)) ^ 2048 = (z ^ j.val) ^ (2 ^ i.val) := by
          apply pow_2048_of_pow_23_eq_one
          calc (((z ^ j.val) ^ (2 ^ i.val)) ^ 23)
              = (z ^ 23) ^ (j.val * 2 ^ i.val) := by ring
            _ = 1 := by rw [hz.pow_eq_one, one_pow]
        dsimp only [d]
        rw [mul_pow, hzij, sub_mul]
      rw [hzd, pow_2048_of_pow_23_eq_one (h23 ⟨j.val, by omega⟩), sub_self]
    have hd_all : ∀ m : Fin 2048, OMA.S_mo_264513.linearized d (polyEval11 m.val z) = 0 := by
      intro m
      unfold polyEval11
      rw [linearized_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs
      · exact hd_basis i
      · exact linearized_zero d
    let D : Polynomial K := ∑ i : Fin 11, Polynomial.C (d i) * Polynomial.X ^ (2 ^ i.val)
    have hD_eval : ∀ m : Fin 2048, D.eval (polyEval11 m.val z) = 0 := by
      intro m
      simpa [D, OMA.S_mo_264513.linearized, Polynomial.eval_finsetSum] using hd_all m
    have hinj : Function.Injective (fun m : Fin 2048 => polyEval11 m.val z) := by
      intro m₁ m₂ heq
      have heq' : polyEval11 m₁.val z = polyEval11 m₂.val z := heq
      have hdiff : polyEval11 (m₁.val ^^^ m₂.val) z = 0 := by
        rw [← polyEval11_xor, heq']
        linear_combination polyEval11 m₂.val z * htwo
      have hlt : m₁.val ^^^ m₂.val < 2048 :=
        Nat.xor_lt_two_pow (show m₁.val < 2 ^ 11 from m₁.isLt) (show m₂.val < 2 ^ 11 from m₂.isLt)
      have hxor0 := polyEval11_eq_zero_iff hz hlt hdiff
      have heq_val : m₁.val = m₂.val := by
        apply Nat.eq_of_testBit_eq
        intro k
        have hk := congrArg (fun x => Nat.testBit x k) hxor0
        simpa [Nat.testBit_xor] using hk
      exact Fin.ext heq_val
    have hD_zero : D = 0 := by
      by_contra hDne0
      let rootsImg : Finset K := Finset.univ.image (fun m : Fin 2048 => polyEval11 m.val z)
      have hsub : rootsImg ⊆ D.roots.toFinset := by
        intro y hy
        dsimp only [rootsImg] at hy
        rw [Finset.mem_image] at hy
        rcases hy with ⟨m, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hDne0, Polynomial.IsRoot.def]
        exact hD_eval m
      have hcard_le : rootsImg.card ≤ D.natDegree := by
        calc rootsImg.card ≤ D.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ D.roots.card := Multiset.toFinset_card_le _
          _ ≤ D.natDegree := Polynomial.card_roots' D
      have hcard_eq : rootsImg.card = 2048 := by
        dsimp only [rootsImg]
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hdeg_le : D.natDegree ≤ 1024 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        refine Finset.sup_le fun i _ => ?_
        refine (Polynomial.natDegree_C_mul_X_pow_le (d i) (2 ^ i.val)).trans ?_
        have hi : i.val ≤ 10 := Nat.le_of_lt_succ i.isLt
        exact Nat.pow_le_pow_right (by decide) hi
      omega
    intro i
    have hc := congrArg (fun p : Polynomial K => p.coeff (2 ^ i.val)) hD_zero
    simp only [D, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    have hsingle : ∀ j : Fin 11, j ≠ i → (if 2 ^ i.val = 2 ^ j.val then d j else 0) = 0 := by
      intro j hj
      have hne : 2 ^ i.val ≠ 2 ^ j.val := by
        intro hpow
        exact hj (Fin.ext (Nat.pow_right_injective (by decide : 1 < 2) hpow).symm)
      simp [hne]
    rw [Finset.sum_eq_single i (fun j _ hj => hsingle j hj)
      (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at hc
    exact sub_eq_zero.mp hc
  refine ⟨ha_2048, ?_⟩
  have hz_pow_inj : Function.Injective (fun j : Fin 23 => z ^ j.val) := by
    intro j k hjk
    exact Fin.ext (hz.pow_inj j.isLt k.isLt hjk)
  have hroot_mem : ∀ y : K, y ^ 23 = 1 → ∃ j : Fin 23, y = z ^ j.val := by
    intro y hy
    let P23 : Polynomial K := Polynomial.X ^ 23 - 1
    have hP23_ne0 : P23 ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      have : P23.natDegree = 23 := Polynomial.natDegree_X_pow_sub_C
      rw [this, Polynomial.natDegree_zero] at hdeg
      omega
    let S : Finset K := Finset.univ.image (fun j : Fin 23 => z ^ j.val)
    have hScard : S.card = 23 := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ hz_pow_inj, Finset.card_fin]
    have hsub : S ⊆ P23.roots.toFinset := by
      intro w hw
      dsimp only [S] at hw
      rw [Finset.mem_image] at hw
      rcases hw with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP23_ne0, Polynomial.IsRoot.def]
      simp only [P23, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      rw [← pow_mul, mul_comm j.val 23, pow_mul, hz.pow_eq_one, one_pow, sub_self]
    have hnodup : P23.roots.toFinset.card ≤ 23 := by
      calc P23.roots.toFinset.card ≤ P23.roots.card := Multiset.toFinset_card_le _
        _ ≤ P23.natDegree := Polynomial.card_roots' P23
        _ = 23 := Polynomial.natDegree_X_pow_sub_C
    have heqS : S = P23.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hy_mem : y ∈ S := by
      rw [heqS, Multiset.mem_toFinset, Polynomial.mem_roots hP23_ne0, Polynomial.IsRoot.def]
      simp [P23, hy]
    dsimp only [S] at hy_mem
    rw [Finset.mem_image] at hy_mem
    rcases hy_mem with ⟨j, _, hj⟩
    exact ⟨j, hj.symm⟩
  let φ : Fin 23 → Fin 23 := fun j => Classical.choose (hroot_mem _ (h23 j))
  have hφ : ∀ j : Fin 23, OMA.S_mo_264513.linearized a (z ^ j.val) = z ^ (φ j).val :=
    fun j => Classical.choose_spec (hroot_mem _ (h23 j))
  have hz_pow_add : ∀ u v : Fin 23, z ^ (u + v).val = z ^ u.val * z ^ v.val := by
    intro u v
    have hmod : (u + v).val = (u.val + v.val) % 23 := rfl
    have hdiv : 23 * ((u.val + v.val) / 23) + (u.val + v.val) % 23 = u.val + v.val :=
      Nat.div_add_mod (u.val + v.val) 23
    calc z ^ (u + v).val
        = (z ^ 23) ^ ((u.val + v.val) / 23) * z ^ ((u.val + v.val) % 23) := by
          rw [hz.pow_eq_one, one_pow, one_mul, hmod]
      _ = z ^ (23 * ((u.val + v.val) / 23) + (u.val + v.val) % 23) := by
          rw [pow_add, pow_mul]
      _ = z ^ (u.val + v.val) := by rw [hdiv]
      _ = z ^ u.val * z ^ v.val := pow_add z u.val v.val
  have hr1_sum : ∑ m ∈ r1Finset, z ^ m.val = 0 := by
    have hr1_eq : ∑ m ∈ r1Finset, z ^ m.val =
        1 + z + z ^ 2 + z ^ 3 + z ^ 9 + z ^ 12 + z ^ 21 := by
      unfold r1Finset
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [pow_zero, pow_one]
      ring
    rw [hr1_eq]
    linear_combination (1 + z ^ 2 + z ^ 5 + z ^ 8 + z ^ 10) * hf1 +
      -(z ^ 5 + z ^ 6 + z ^ 7 + z ^ 8 + z ^ 9 + z ^ 10 + 2 * z ^ 11 + z ^ 13 +
        z ^ 14 + z ^ 15 + z ^ 16 + z ^ 17 + z ^ 19) * htwo
  have hφ_inj : Function.Injective φ := by
    intro j k heqφ
    by_contra hjk
    obtain ⟨s, hjs, hks⟩ := r1_covers j k hjk
    let addS : Fin 23 ↪ Fin 23 := ⟨(· + s), add_left_injective s⟩
    let D : Finset (Fin 23) := r1Finset.map addS
    have hjD : j ∈ D := Finset.mem_map.mpr ⟨j - s, hjs, sub_add_cancel j s⟩
    have hkD : k ∈ D := Finset.mem_map.mpr ⟨k - s, hks, sub_add_cancel k s⟩
    have hD_sum : ∑ m ∈ D, z ^ m.val = 0 := by
      rw [Finset.sum_map]
      simp_rw [addS, Function.Embedding.coeFn_mk, hz_pow_add, ← Finset.sum_mul, hr1_sum, zero_mul]
    have hLD_sum : ∑ m ∈ D, z ^ (φ m).val = 0 := by
      simp_rw [← hφ]
      rw [← linearized_sum, hD_sum, linearized_zero]
    let D' : Finset (Fin 23) := (D.erase j).erase k
    have hkDe : k ∈ D.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, hkD⟩
    have hD'_sum : ∑ m ∈ D', z ^ (φ m).val = 0 := by
      have h1 : ∑ m ∈ D, z ^ (φ m).val = z ^ (φ j).val + ∑ m ∈ D.erase j, z ^ (φ m).val :=
        (Finset.add_sum_erase D (fun m => z ^ (φ m).val) hjD).symm
      have h2 : ∑ m ∈ D.erase j, z ^ (φ m).val =
          z ^ (φ k).val + ∑ m ∈ D', z ^ (φ m).val :=
        (Finset.add_sum_erase (D.erase j) (fun m => z ^ (φ m).val) hkDe).symm
      rw [h1, h2, ← heqφ] at hLD_sum
      linear_combination hLD_sum - z ^ (φ j).val * htwo
    have hD'_card : D'.card = 5 := by
      rw [Finset.card_erase_of_mem hkDe, Finset.card_erase_of_mem hjD, Finset.card_map,
        r1Finset_card]
    let e := (Finset.equivFinOfCardEq hD'_card).symm
    have he_sum : ∑ t : Fin 5, z ^ (φ (e t).1).val = 0 := by
      calc ∑ t : Fin 5, z ^ (φ (e t).1).val
          = ∑ m : D', z ^ (φ m.1).val := by
            rw [← Equiv.sum_comp e]
        _ = ∑ m ∈ D', z ^ (φ m).val := Finset.sum_coe_sort D' (fun m => z ^ (φ m).val)
        _ = 0 := hD'_sum
    let r0 : Fin 23 := -φ (e 0).1
    have hshift : z ^ r0.val * ∑ t : Fin 5, z ^ (φ (e t).1).val = 0 := by
      rw [he_sum, mul_zero]
    rw [Finset.mul_sum, Fin.sum_univ_five] at hshift
    simp_rw [← hz_pow_add] at hshift
    have hr0_0 : r0 + φ (e 0).1 = 0 := neg_add_cancel _
    rw [hr0_0] at hshift
    simp only [Fin.val_zero, pow_zero] at hshift
    rw [← pow_zero z] at hshift
    simp_rw [pow_eq_polyEval11 z hf1] at hshift
    set a' := r0 + φ (e 1).1
    set b' := r0 + φ (e 2).1
    set c' := r0 + φ (e 3).1
    set d' := r0 + φ (e 4).1
    have hxor_eval : polyEval11 ((vNat 0 ^^^ vNat a'.val ^^^ vNat b'.val) ^^^
        (vNat c'.val ^^^ vNat d'.val)) z = 0 := by
      rw [← polyEval11_xor, ← polyEval11_xor, ← polyEval11_xor, ← polyEval11_xor]
      linear_combination hshift
    have hlt_lhs : vNat 0 ^^^ vNat a'.val ^^^ vNat b'.val < 2048 :=
      Nat.xor_lt_two_pow
        (Nat.xor_lt_two_pow (show vNat 0 < 2 ^ 11 from vNat_lt 0) (show vNat a'.val < 2 ^ 11 from vNat_lt a'.val))
        (show vNat b'.val < 2 ^ 11 from vNat_lt b'.val)
    have hlt_rhs : vNat c'.val ^^^ vNat d'.val < 2048 :=
      Nat.xor_lt_two_pow (show vNat c'.val < 2 ^ 11 from vNat_lt c'.val) (show vNat d'.val < 2 ^ 11 from vNat_lt d'.val)
    have hxor0 := polyEval11_eq_zero_iff hz (Nat.xor_lt_two_pow (show _ < 2 ^ 11 from hlt_lhs) (show _ < 2 ^ 11 from hlt_rhs)) hxor_eval
    have heq_gold : vNat 0 ^^^ vNat a'.val ^^^ vNat b'.val = vNat c'.val ^^^ vNat d'.val := by
      apply Nat.eq_of_testBit_eq
      intro k
      have hk := congrArg (fun x => Nat.testBit x k) hxor0
      simp only [Nat.testBit_xor, Nat.zero_testBit] at hk
      simp only [Nat.testBit_xor]
      have hbool : ∀ p q r s t : Bool,
          (((p ^^ q ^^ r) ^^ (s ^^ t)) = false) → (p ^^ q ^^ r) = (s ^^ t) := by
        decide
      exact hbool _ _ _ _ _ hk
    exact vNat_golay_ne a' b' c' d' heq_gold
  have hbij : Function.Bijective φ := Finite.injective_iff_bijective.mp hφ_inj
  exact ⟨Equiv.ofBijective φ hbij, fun j => hφ j⟩

end OMA.S_mo_264513_Proof

theorem OMA.solution : type_of% @OMA.S_mo_264513.main := by
  intro K _ _ z hz a
  constructor
  · intro h23
    rcases OMA.S_mo_264513_Proof.f1_or_f2 hz with hf1 | hf2
    · exact OMA.S_mo_264513_Proof.main_for_f1 hz hf1 a h23
    · have hz0 : z ≠ 0 := hz.ne_zero (by decide)
      let w : K := z⁻¹
      have hw : IsPrimitiveRoot w 23 := hz.inv
      have hzw : z * w = 1 := mul_inv_cancel₀ hz0
      have hwf1 : 1 + w + w ^ 5 + w ^ 6 + w ^ 7 + w ^ 9 + w ^ 11 = 0 := by
        have hzwk : ∀ k : ℕ, k ≤ 11 → z ^ 11 * w ^ k = z ^ (11 - k) := by
          intro k hk
          calc z ^ 11 * w ^ k = z ^ (11 - k) * (z * w) ^ k := by
                rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
            _ = z ^ (11 - k) := by rw [hzw, one_pow, mul_one]
        have hzw1 : z ^ 11 * w = z ^ 10 := by simpa using hzwk 1 (by decide)
        have hmul : z ^ 11 * (1 + w + w ^ 5 + w ^ 6 + w ^ 7 + w ^ 9 + w ^ 11) =
            1 + z ^ 2 + z ^ 4 + z ^ 5 + z ^ 6 + z ^ 10 + z ^ 11 := by
          simp only [mul_add, mul_one, hzw1, hzwk 5 (by decide),
            hzwk 6 (by decide), hzwk 7 (by decide), hzwk 9 (by decide), hzwk 11 (by decide)]
          ring
        exact (mul_eq_zero.mp (hmul.trans hf2)).resolve_left (pow_ne_zero 11 hz0)
      have hw_pow : ∀ j : Fin 23, w ^ j.val = z ^ (-j).val := by
        intro j
        have hz23 : z ^ 23 = 1 := hz.pow_eq_one
        by_cases hj : j = 0
        · subst hj; simp
        · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
          have hval : (-j).val = 23 - j.val := by
            rw [Fin.val_neg]; simp [hj]
          have hprod : z ^ j.val * z ^ (-j).val = 1 := by
            rw [hval, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt j.isLt), hz23]
          have hwj : w ^ j.val * z ^ j.val = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hz0, one_pow]
          calc w ^ j.val = w ^ j.val * (z ^ j.val * z ^ (-j).val) := by rw [hprod, mul_one]
            _ = (w ^ j.val * z ^ j.val) * z ^ (-j).val := by ring
            _ = z ^ (-j).val := by rw [hwj, one_mul]
      have h23w : ∀ j : Fin 23, (OMA.S_mo_264513.linearized a (w ^ j.val)) ^ 23 = 1 := by
        intro j
        rw [hw_pow j]
        exact h23 (-j)
      obtain ⟨ha, τ, hτ⟩ := OMA.S_mo_264513_Proof.main_for_f1 hw hwf1 a h23w
      refine ⟨ha, ?_⟩
      let negE : Equiv.Perm (Fin 23) := Equiv.neg (Fin 23)
      refine ⟨(negE.trans τ).trans negE, fun j => ?_⟩
      have hj_eq : z ^ j.val = w ^ (-j).val := by
        rw [hw_pow (-j), neg_neg]
      rw [hj_eq, hτ (-j), hw_pow (τ (-j))]
      rfl
  · rintro ⟨_, σ, hσ⟩ j
    rw [hσ j, ← pow_mul, mul_comm (σ j).val 23, pow_mul, hz.pow_eq_one, one_pow]
