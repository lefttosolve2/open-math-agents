import OMAStatements.S_mo_389208
import Mathlib

-- Problem: mo-389208
-- Upstream: https://mathoverflow.net/questions/389208
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_389208

open Polynomial OMA.S_mo_389208

theorem splitting (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (b : k) :
    (X ^ p - X - C (b ^ p - b) : Polynomial k) =
        ∏ j : ZMod p, (X - C (b + zmodCast k j)) ∧
      (∀ j₁ j₂ : ZMod p, j₁ ≠ j₂ →
        (b + zmodCast k j₁) - (b + zmodCast k j₂) ≠ 0) := by
  classical
  have hp : p.Prime := Fact.out
  let c : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  have hc (j : ZMod p) : zmodCast k j = c j := ZMod.natCast_val j
  have hsep (i j : ZMod p) (hij : i ≠ j) :
      (b + zmodCast k i) - (b + zmodCast k j) ≠ 0 := by
    rw [hc, hc, sub_ne_zero]
    exact fun h => hij (c.injective (add_left_cancel h))
  refine ⟨?_, hsep⟩
  have hdeg : (X ^ p - X : Polynomial k).natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq k hp.one_lt
  have hmonic : (X ^ p - X : Polynomial k).Monic := by
    apply monic_X_pow_sub
    simpa using (show (1 : WithBot ℕ) < p by exact_mod_cast hp.one_lt)
  refine eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (b + zmodCast k j)) ?_ ?_ ?_
  · apply hmonic.sub_of_left
    rw [degree_eq_natDegree hmonic.ne_zero, hdeg]
    exact degree_C_le.trans_lt (by exact_mod_cast hp.pos)
  · apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact isCoprime_X_sub_C_of_isUnit_sub (hsep i j hij).isUnit
    · intro j
      rw [dvd_iff_isRoot, IsRoot.def]
      have hpow : c j ^ p = c j := by rw [← map_pow, ZMod.pow_card]
      simp only [eval_sub, eval_pow, eval_X, eval_C, hc]
      rw [add_pow_char, hpow]
      ring
  · rw [natDegree_sub_C, hdeg, natDegree_prod_of_monic]
    · simp only [natDegree_X_sub_C]
      simp [ZMod.card]
    · exact fun j _ => monic_X_sub_C (b + zmodCast k j)

theorem product_value {ι R : Type} [CommRing R] (v : R → ℕ)
    (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
    (hone : v 1 = 0) (y : ι → R) (s : Finset ι)
    (hs : (∏ i ∈ s, y i) ≠ 0) :
    v (∏ i ∈ s, y i) = ∑ i ∈ s, v (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hone
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hs ⊢
    rw [Finset.sum_insert hi, hmul, ih]
    · exact right_ne_zero_of_mul hs
    · exact left_ne_zero_of_mul hs
    · exact right_ne_zero_of_mul hs

theorem value_one {R : Type} [CommRing R] (v : R → ℕ)
    (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
    (r : R) (hr : r ≠ 0) : v 1 = 0 := by
  have h1 : (1 : R) ≠ 0 := by
    intro h
    apply hr
    calc
      r = r * 1 := (mul_one r).symm
      _ = 0 := by rw [h, mul_zero]
  have h := hmul 1 1 h1 h1
  rw [one_mul] at h
  omega

theorem localization (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (v : R → ℕ)
    (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
    (hultra : ∀ u w : R, min (v u) (v w) ≤ v (u + w))
    (y : ZMod p → R) (r : R)
    (hprod : (∏ j : ZMod p, y j) = r)
    (hnz : ∀ j : ZMod p, y j ≠ 0) (hrnz : r ≠ 0)
    (hr : 1 ≤ v r)
    (hsep : ∀ i j : ZMod p, i ≠ j → v (y i - y j) = 0) :
    ∃ j₀ : ZMod p, 1 ≤ v (y j₀) ∧
      (∀ j : ZMod p, j ≠ j₀ → v (y j) = 0) ∧ v (y j₀) = v r := by
  classical
  have hone := value_one v hmul r hrnz
  have hnegone : (-1 : R) ≠ 0 := by
    intro h
    apply hrnz
    simpa using congrArg (fun x : R => -(r * x)) h
  have hnegval : v (-1) = 0 := by
    have h := hmul (-1) (-1) hnegone hnegone
    rw [neg_mul_neg, one_mul, hone] at h
    omega
  have hneg (j : ZMod p) : v (-y j) = v (y j) := by
    simpa [hnegval] using hmul (-1) (y j) hnegone (hnz j)
  have hsum : v r = ∑ j : ZMod p, v (y j) := by
    simpa only [hprod] using
      product_value v hmul hone y Finset.univ (by rw [hprod]; exact hrnz)
  have hex : ∃ j, 1 ≤ v (y j) := by
    by_contra h
    push Not at h
    have hall (j : ZMod p) : v (y j) = 0 := by have := h j; omega
    simp [hall] at hsum
    omega
  obtain ⟨j₀, hj₀⟩ := hex
  have hother (j : ZMod p) (hj : j ≠ j₀) : v (y j) = 0 := by
    have h := hultra (y j) (-y j₀)
    rw [← sub_eq_add_neg, hsep j j₀ hj, hneg] at h
    omega
  refine ⟨j₀, hj₀, hother, ?_⟩
  rw [hsum, Finset.sum_eq_single j₀]
  · intro j _ hj
    exact hother j hj
  · simp

theorem numerator (k : Type) [Field k] (r : ℕ) (poles : Fin r → k) (mults : Fin r → ℕ)
    (f : Polynomial k) (a : k)
    (_ : ∀ i : Fin r, 1 ≤ mults i)
    (hpoles : ∀ i : Fin r, a ≠ poles i)
    (hf_nz : f ≠ 0)
    (hf_deg : f.natDegree < ∑ i : Fin r, mults i) :
    let q := asDenom poles mults
    let P := asDiffNum f q a
    P ≠ 0 ∧
      1 ≤ Polynomial.rootMultiplicity a P ∧
      Polynomial.rootMultiplicity a P ≤ ∑ i : Fin r, mults i ∧
      (Polynomial.rootMultiplicity a P = 1 ↔
        f.derivative.eval a * q.eval a - f.eval a * q.derivative.eval a ≠ 0) := by
  classical
  intro q P
  have hqdeg : q.natDegree = ∑ i : Fin r, mults i := by
    unfold q asDenom
    rw [natDegree_prod_of_monic]
    · simp [natDegree_pow]
    · exact fun i _ => (monic_X_sub_C (poles i)).pow _
  have hqeval : q.eval a ≠ 0 := by
    unfold q asDenom
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      simpa only [eval_pow, eval_sub, eval_X, eval_C] using
        pow_ne_zero (mults i) (sub_ne_zero.mpr (hpoles i))
  have hP : P ≠ 0 := by
    change f * C (q.eval a) - C (f.eval a) * q ≠ 0
    by_cases hfa : f.eval a = 0
    · simpa [hfa] using mul_ne_zero hf_nz (C_ne_zero.mpr hqeval)
    · intro h
      have hh := congrArg natDegree (sub_eq_zero.mp h)
      rw [natDegree_mul_C hqeval, natDegree_C_mul hfa, hqdeg] at hh
      omega
  have hroot : P.IsRoot a := by
    simp [P, asDiffNum, IsRoot.def]
  have hpos : 1 ≤ P.rootMultiplicity a := (rootMultiplicity_pos hP).2 hroot
  have hbound : P.natDegree ≤ ∑ i : Fin r, mults i := by
    change (f * C (q.eval a) - C (f.eval a) * q).natDegree ≤ _
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_mul_C_le _ _).trans hf_deg.le)
      ((natDegree_C_mul_le _ _).trans_eq hqdeg))
  have hmult : P.rootMultiplicity a ≤ P.natDegree := by
    have h := natDegree_le_of_dvd (P.pow_rootMultiplicity_dvd a) hP
    simpa [natDegree_pow] using h
  have hderiv : P.derivative.eval a =
      f.derivative.eval a * q.eval a - f.eval a * q.derivative.eval a := by
    simp [P, asDiffNum, derivative_mul]
  have hsimple : 1 < P.rootMultiplicity a ↔ P.derivative.eval a = 0 := by
    simpa only [hroot, true_and, IsRoot.def] using
      (one_lt_rootMultiplicity_iff_isRoot (t := a) hP)
  refine ⟨hP, hpos, hmult.trans hbound, ?_⟩
  rw [← hderiv]
  constructor
  · intro hm hd
    have := hsimple.mpr hd
    omega
  · intro hd
    by_contra hm
    exact hd (hsimple.mp (by omega))

theorem example_values :
    ∃ (p : ℕ) (_ : Fact p.Prime) (f : Polynomial (ZMod p)) (poles : Fin 1 → ZMod p)
      (mults : Fin 1 → ℕ) (a : ZMod p),
      (∀ i : Fin 1, 1 ≤ mults i) ∧
      (∀ i : Fin 1, a ≠ poles i) ∧
      f ≠ 0 ∧
      f.natDegree < ∑ i : Fin 1, mults i ∧
      let q := asDenom poles mults
      let P := asDiffNum f q a
      2 ≤ Polynomial.rootMultiplicity a P ∧
      ∀ (R : Type) [CommRing R] (v : R → ℕ)
        (_hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
        (_hultra : ∀ u w : R, min (v u) (v w) ≤ v (u + w))
        (y : ZMod p → R) (r : R),
        (∏ j : ZMod p, y j) = r →
        (∀ j : ZMod p, y j ≠ 0) → r ≠ 0 →
        v r = Polynomial.rootMultiplicity a P →
        (∀ i j : ZMod p, i ≠ j → v (y i - y j) = 0) →
        ∀ j : ZMod p, v (y j) ≠ 1 := by
  let this : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : Polynomial (ZMod 2) := (X - C 1) ^ 2
  refine ⟨2, inferInstance, f, fun _ => 0, fun _ => 3, 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    norm_num
  · intro i
    exact one_ne_zero
  · exact ((monic_X_sub_C (1 : ZMod 2)).pow 2).ne_zero
  · have hdeg : f.natDegree = 2 := by
      simp only [f, natDegree_pow, natDegree_X_sub_C, mul_one]
    simp [hdeg]
  intro q P
  have hq : q = X ^ 3 := by simp [q, asDenom]
  have hP : P = f := by simp [P, asDiffNum, hq, f]
  have hmult : P.rootMultiplicity 1 = 2 := by
    rw [hP]
    exact rootMultiplicity_X_sub_C_pow (1 : ZMod 2) 2
  refine ⟨hmult.ge, ?_⟩
  intro R _ v hmul hultra y r hprod hnz hrnz hr hsep j
  rw [hmult] at hr
  obtain ⟨j₀, _, hother, hvalue⟩ :=
    localization 2 R v hmul hultra y r hprod hnz hrnz (by omega) hsep
  by_cases hj : j = j₀
  · rw [hj, hvalue, hr]
    decide
  · rw [hother j hj]
    decide

theorem parity_and_powers (p : ℕ) [Fact p.Prime] (r : ℕ) (_ : 1 ≤ r)
    (mults : Fin r → ℕ) (_ : ∀ i : Fin r, 1 ≤ mults i)
    (hdiv : ∀ i : Fin r, ¬ p ∣ mults i) :
    2 ∣ garciaTwiceGenus p mults ∧
      (∀ (R : Type) [CommRing R] [IsDomain R] (v : R → ℕ)
        (_hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
        (t : R) (_ht_nz : t ≠ 0) (_ht_unif : v t = 1) (n : ℕ),
        n < garciaTwiceGenus p mults / 2 →
        t ^ n ≠ 0 ∧ v (t ^ n) = n) := by
  constructor
  · unfold garciaTwiceGenus
    have hp : p.Prime := Fact.out
    rcases hp.eq_two_or_odd with rfl | hodd
    · have hsum : 2 ∣ ∑ i : Fin r, (mults i + 1) := by
        apply Finset.dvd_sum
        intro i _
        have := hdiv i
        omega
      simp only [Nat.reduceSub, one_mul]
      omega
    · apply dvd_mul_of_dvd_left
      omega
  · intro R _ _ v hmul t ht_nz ht_unif n _
    refine ⟨pow_ne_zero n ht_nz, ?_⟩
    clear ‹n < garciaTwiceGenus p mults / 2›
    induction n with
    | zero => simpa using value_one v hmul t ht_nz
    | succ n ih =>
      rw [pow_succ, hmul _ _ (pow_ne_zero n ht_nz) ht_nz, ih, ht_unif]

end OMA.Aux_mo_389208

theorem OMA.solution : type_of% @OMA.S_mo_389208.main := by
  exact ⟨OMA.Aux_mo_389208.splitting, OMA.Aux_mo_389208.localization,
    OMA.Aux_mo_389208.numerator, OMA.Aux_mo_389208.example_values,
    OMA.Aux_mo_389208.parity_and_powers⟩
