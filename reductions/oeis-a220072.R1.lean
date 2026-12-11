import OMAStatements.S_oeis_a220072

/-!
The squarefree coefficient and modular witness data come from
https://oeis.org/A005117 and https://oeis.org/A220072. The kernel checks
both the coefficients and the finite-field irreducibility certificates.
-/

namespace OMA.R_oeis_a220072_R1

open Polynomial OMA.S_oeis_a220072

private def coeffTable : List ℕ := [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26]

private theorem nth_of_count {i a : ℕ} (ha : Squarefree a) (h : Nat.count Squarefree a = i) :
    Nat.nth Squarefree i = a := by
  rw [← h]
  exact Nat.nth_count ha

private theorem table_eq (i : ℕ) (hi : i ≤ 16) :
    Nat.nth Squarefree i = coeffTable[i]?.getD 0 := by
  apply nth_of_count
  · interval_cases i <;> decide +kernel
  · interval_cases i <;> decide +kernel

private theorem sf_coeff_top (n : ℕ) : (sfPoly n).coeff n = 1 := by
  unfold sfPoly
  rw [finsetSum_coeff, Finset.sum_eq_single 0]
  · simp [table_eq 0 (by decide), coeffTable]
  · intro i hi hzero
    have hib := Finset.mem_range.mp hi
    have hne : n - i ≠ n := by omega
    simp [Ne.symm hne]
  · simp

private theorem sf_degree (n : ℕ) : (sfPoly n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [sf_coeff_top]; decide)
  unfold sfPoly
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

private theorem sf_monic (n : ℕ) : (sfPoly n).Monic := by
  unfold Monic leadingCoeff
  rw [sf_degree, sf_coeff_top]

private noncomputable def finitePoly (p n : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ Finset.range (n + 1), C (coeffTable[k]?.getD 0 : ZMod p) * X ^ (n - k)

private theorem finitePoly_eq (p n : ℕ) (hn : n ≤ 16) :
    (sfPoly n).map (Int.castRingHom (ZMod p)) = finitePoly p n := by
  simp only [sfPoly, finitePoly, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  apply Finset.sum_congr rfl
  intro k hk
  rw [table_eq k (by have := Finset.mem_range.mp hk; omega)]
  simp

-- These coefficients are in ascending degree order. The list operations are
-- computed in ℕ and interpreted in (ZMod p)[X] by the soundness lemmas.
private abbrev Coeffs := List ℕ

private noncomputable def poly (p : ℕ) : Coeffs → (ZMod p)[X]
  | [] => 0
  | a :: as => C (a : ZMod p) + X * poly p as

private def add (p : ℕ) : Coeffs → Coeffs → Coeffs
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) % p :: add p as bs

private def scale (p a : ℕ) (bs : Coeffs) : Coeffs := bs.map fun b => a * b % p

private def mul (p : ℕ) : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a :: as, bs => add p (scale p a bs) (0 :: mul p as bs)

private theorem poly_add (p : ℕ) (as bs : Coeffs) :
    poly p (add p as bs) = poly p as + poly p bs := by
  induction as generalizing bs with
  | nil => simp [add, poly]
  | cons a as ih =>
    cases bs with
    | nil => simp [add, poly]
    | cons b bs => simp only [add, poly, ZMod.natCast_mod, Nat.cast_add, map_add, ih]; ring

private theorem poly_scale (p a : ℕ) (bs : Coeffs) :
    poly p (scale p a bs) = C (a : ZMod p) * poly p bs := by
  induction bs with
  | nil => simp [scale, poly]
  | cons b bs ih =>
    simp only [scale, List.map_cons, poly, ZMod.natCast_mod, Nat.cast_mul, map_mul]
    rw [show poly p (List.map (fun b => a * b % p) bs) = _ from ih]
    ring

private theorem poly_mul (p : ℕ) (as bs : Coeffs) :
    poly p (mul p as bs) = poly p as * poly p bs := by
  induction as with
  | nil => simp [mul, poly]
  | cons a as ih => simp only [mul, poly_add, poly_scale, poly, Nat.cast_zero, map_zero, ih]; ring

private theorem poly_shift (p k : ℕ) (as : Coeffs) :
    poly p (List.replicate k 0 ++ as) = X ^ k * poly p as := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, poly, ih, pow_succ', mul_assoc]

private def trim : Coeffs → Coeffs
  | [] => []
  | a :: as =>
    let bs := trim as
    if a = 0 ∧ bs = [] then [] else a :: bs

private theorem poly_trim (p : ℕ) (as : Coeffs) : poly p (trim as) = poly p as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [trim]
    split_ifs with h
    · obtain ⟨rfl, hs⟩ := h
      rw [hs] at ih
      simp [poly, ← ih]
    · rw [poly, poly, ih]

-- Pseudo-division preserves common divisors. With a monic divisor it also
-- preserves the dividend's class modulo that polynomial.
private def reduceStep (p : ℕ) (f r : Coeffs) : Coeffs :=
  add p (scale p (f.getLastD 0) r)
    (List.replicate (r.length - f.length) 0 ++ scale p (p - r.getLastD 0) f)

private def reduce (p : ℕ) (f : Coeffs) : ℕ → Coeffs → Coeffs
  | 0, r => trim r
  | j + 1, r =>
    let s := trim r
    if s.length < f.length ∨ f.isEmpty = true then s
    else reduce p f j (reduceStep p f s)

private theorem reduce_dvd {p : ℕ} {d : (ZMod p)[X]} (f r : Coeffs) (j : ℕ)
    (hf : d ∣ poly p f) (hr : d ∣ poly p r) : d ∣ poly p (reduce p f j r) := by
  induction j generalizing r with
  | zero => simpa only [reduce, poly_trim] using hr
  | succ j ih =>
    rw [reduce]
    split_ifs
    · simpa only [poly_trim] using hr
    · apply ih
      rw [reduceStep, poly_add, poly_scale, poly_shift, poly_scale, poly_trim]
      exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hf _) _)

private theorem mk_reduce {p : ℕ} (f r : Coeffs) (j : ℕ) (hf : f.getLastD 0 = 1) :
    AdjoinRoot.mk (poly p f) (poly p (reduce p f j r)) = AdjoinRoot.mk (poly p f) (poly p r) := by
  induction j generalizing r with
  | zero => simp only [reduce, poly_trim]
  | succ j ih =>
    rw [reduce]
    split_ifs
    · rw [poly_trim]
    · rw [ih, reduceStep, poly_add, poly_scale, poly_shift, poly_scale, poly_trim, hf]
      simp

private def powRem (p : ℕ) (f a : Coeffs) : ℕ → ℕ → Coeffs
  | 0, _ => [1]
  | j + 1, e =>
    if e = 0 then [1] else
      let r := powRem p f a j (e / 2)
      let s := if e % 2 = 0 then mul p r r else mul p (mul p r r) a
      reduce p f s.length s

private theorem poly_one (p : ℕ) : poly p [1] = 1 := by simp [poly]
private theorem poly_X (p : ℕ) : poly p [0, 1] = X := by simp [poly]

private theorem mk_powRem (p : ℕ) (f a : Coeffs) (hf : f.getLastD 0 = 1)
    (j e : ℕ) (he : e < 2 ^ j) :
    AdjoinRoot.mk (poly p f) (poly p (powRem p f a j e)) = AdjoinRoot.mk (poly p f) (poly p a) ^ e := by
  induction j generalizing e with
  | zero =>
    have hz : e = 0 := by simpa using he
    simp [powRem, hz, poly_one]
  | succ j ih =>
    rw [pow_succ] at he
    have hhalf : e / 2 < 2 ^ j := by omega
    by_cases hz : e = 0
    · simp [powRem, hz, poly_one]
    rw [powRem, if_neg hz]
    split_ifs with h
    · rw [mk_reduce _ _ _ hf, poly_mul, map_mul, ih _ hhalf, ← pow_add]
      congr 1
      omega
    · rw [mk_reduce _ _ _ hf, poly_mul, poly_mul, map_mul, map_mul, ih _ hhalf, ← pow_add, ← pow_succ]
      congr 1
      omega

private def frob (p : ℕ) (f : Coeffs) : ℕ → Coeffs
  | 0 => [0, 1]
  | k + 1 => powRem p f (frob p f k) 10 p

private theorem mk_frob (p : ℕ) (f : Coeffs) (hf : f.getLastD 0 = 1) (hp : p < 1024) (k : ℕ) :
    AdjoinRoot.mk (poly p f) (poly p (frob p f k)) = AdjoinRoot.mk (poly p f) (X ^ (p ^ k)) := by
  induction k with
  | zero => simp [frob, poly_X]
  | succ k ih => rw [frob, mk_powRem p f _ hf 10 p hp, ih, map_pow, map_pow, ← pow_mul, pow_succ]

private def eliminate (p : ℕ) : ℕ → Coeffs → Coeffs → Coeffs
  | 0, a, _ => a
  | j + 1, a, b =>
    let s := trim b
    if s.isEmpty then a else eliminate p j s (reduce p s a.length a)

private theorem eliminate_dvd {p : ℕ} {d : (ZMod p)[X]} (j : ℕ) (a b : Coeffs)
    (ha : d ∣ poly p a) (hb : d ∣ poly p b) : d ∣ poly p (eliminate p j a b) := by
  induction j generalizing a b with
  | zero => exact ha
  | succ j ih =>
    rw [eliminate]
    split_ifs
    · exact ha
    · have hs : d ∣ poly p (trim b) := by rwa [poly_trim]
      exact ih _ _ hs (reduce_dvd _ _ _ hs ha)

private def constantUnit (p : ℕ) : Coeffs → Bool
  | [a] => a % p != 0
  | _ => false

private theorem constantUnit_sound {p : ℕ} [Fact p.Prime] (a : Coeffs)
    (ha : constantUnit p a = true) : IsUnit (poly p a) := by
  rcases a with _ | ⟨a, _ | ⟨b, bs⟩⟩
  · contradiction
  · have h : a % p ≠ 0 := by simpa [constantUnit] using ha
    have hne : (a : ZMod p) ≠ 0 := by
      intro he
      have hv := congrArg ZMod.val he
      exact h (by simpa only [ZMod.val_natCast, ZMod.val_zero] using hv)
    simpa [poly] using (isUnit_C.mpr (Ne.isUnit hne) : IsUnit (C (a : ZMod p)))
  · contradiction

-- An irreducible divisor of degree k divides X^(p^k) - X. A constant unit
-- at the end of the elimination rules out such a common divisor.
private def check (p : ℕ) (f : Coeffs) (k : ℕ) : Bool :=
  constantUnit p (eliminate p (f.length + 1) f (add p (frob p f k) [0, p - 1]))

private theorem irred_of_checks {p : ℕ} [Fact p.Prime] (f : Coeffs)
    (hm : f.getLastD 0 = 1) (hp : p < 1024) (hd : 0 < (poly p f).natDegree)
    (hc : ∀ k : Fin ((poly p f).natDegree / 2), check p f (k.val + 1) = true) :
    Irreducible (poly p f) := by
  have hf : poly p f ≠ 0 := by intro h; simp [h] at hd
  have hunit : ¬ IsUnit (poly p f) := fun h => (Nat.ne_of_gt hd) (natDegree_eq_zero_of_isUnit h)
  apply (irreducible_iff_lt_natDegree_lt hf hunit).mpr
  intro q hq hdeg hqf
  obtain ⟨hqlo, hqhi⟩ := Finset.mem_Ioc.mp hdeg
  have hqunit : ¬ IsUnit q := fun h => (Nat.ne_of_gt hqlo) (natDegree_eq_zero_of_isUnit h)
  obtain ⟨d, hir, hdq⟩ := WfDvdMonoid.exists_irreducible_factor hqunit hq.ne_zero
  have hdf := hdq.trans hqf
  have hdlo := hir.natDegree_pos
  have hdhi := (natDegree_le_of_dvd hdq hq.ne_zero).trans hqhi
  have hdiv : d ∣ (X ^ (p ^ d.natDegree) - X) := by
    simpa only [Nat.card_zmod] using
      (hir.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d.natDegree)).mp (dvd_refl _)
  have hr : poly p f ∣ poly p (frob p f d.natDegree) - X ^ (p ^ d.natDegree) :=
    AdjoinRoot.mk_eq_mk.mp (mk_frob p f hm hp _)
  have hminus : poly p [0, p - 1] = -X := by
    rw [poly, poly, poly, Nat.cast_sub (Fact.out : p.Prime).one_lt.le]
    simp [ZMod.natCast_self]
  have hdr : d ∣ poly p (add p (frob p f d.natDegree) [0, p - 1]) := by
    rw [poly_add, hminus, ← sub_eq_add_neg, ← sub_add_sub_cancel _ (X ^ (p ^ d.natDegree)) X]
    exact dvd_add (hdf.trans hr) hdiv
  have hchecked : check p f d.natDegree = true := by
    have he : d.natDegree - 1 + 1 = d.natDegree := by omega
    simpa only [he] using hc ⟨d.natDegree - 1, by omega⟩
  exact hir.not_isUnit (isUnit_of_dvd_unit (eliminate_dvd _ _ _ hdf hdr) (constantUnit_sound _ hchecked))

private def witness (n : ℕ) : ℕ :=
  ([0, 2, 5, 2, 7, 11, 31, 13, 19, 89, 17, 37, 37, 43, 19, 137, 29] : List ℕ)[n]?.getD 0

private def coefficients (n : ℕ) : Coeffs := (coeffTable.take (n + 1)).reverse

private theorem coefficients_eval (p n : ℕ) (hn : n ≤ 16) :
    poly p (coefficients n) = finitePoly p n := by
  interval_cases n <;>
    simp [coefficients, coeffTable, poly, finitePoly, Finset.sum_range_succ, C_ofNat] <;> ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
private theorem prefix_checks : ∀ i : Fin 16, ∀ k : Fin ((i.val + 1) / 2),
    check (witness (i.val + 1)) (coefficients (i.val + 1)) (k.val + 1) = true := by
  decide +kernel

private theorem finite_mod (n : ℕ) (hn : 0 < n) (hu : n ≤ 16) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n * (n + 1) ∧ IrredMod (sfPoly n) p := by
  have hp : (witness n).Prime := by interval_cases n <;> decide
  let _ : Fact (witness n).Prime := ⟨hp⟩
  have hb : witness n ≤ n * (n + 1) := by interval_cases n <;> decide
  have h1024 : witness n < 1024 := by interval_cases n <;> decide
  have hm : (coefficients n).getLastD 0 = 1 := by interval_cases n <;> decide
  have he : (sfPoly n).map (Int.castRingHom (ZMod (witness n))) = poly (witness n) (coefficients n) :=
    (finitePoly_eq _ _ hu).trans (coefficients_eval _ _ hu).symm
  have hd : (poly (witness n) (coefficients n)).natDegree = n := by
    rw [← he, (sf_monic n).natDegree_map, sf_degree]
  refine ⟨witness n, hp, hb, ?_⟩
  rw [IrredMod, he]
  apply irred_of_checks _ hm h1024 (hd.symm ▸ hn)
  rw [hd]
  let i : Fin 16 := ⟨n - 1, by omega⟩
  have hi : i.val + 1 = n := by dsimp [i]; omega
  intro k
  let j : Fin ((i.val + 1) / 2) := ⟨k.val, by simpa only [hi] using k.isLt⟩
  simpa only [hi, j] using prefix_checks i j

private theorem rational_irred {n : ℕ} {p : ℕ} (hp : p.Prime) (hr : IrredMod (sfPoly n) p) :
    Irreducible ((sfPoly n).map (Int.castRingHom ℚ)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (sf_monic n).isPrimitive).mp
  exact (sf_monic n).irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _ hr

private theorem gal_large {f : ℚ[X]} (hf : Irreducible f) {n : ℕ} (hd : f.natDegree = n)
    (hcard : n.factorial ≤ Nat.card f.Gal) : Nonempty (f.Gal ≃* Equiv.Perm (Fin n)) := by
  classical
  let _ : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  let σ := Gal.galActionHom f f.SplittingField
  have hσ : Function.Injective σ := Gal.galActionHom_injective f f.SplittingField
  let _ : Fintype f.Gal := Fintype.ofFinite _
  have hroots : Fintype.card (f.rootSet f.SplittingField) = n :=
    (card_rootSet_eq_natDegree hf.separable (SplittingField.splits f)).trans hd
  have hperms : Fintype.card (Equiv.Perm (f.rootSet f.SplittingField)) = n.factorial := by
    rw [Fintype.card_perm, hroots]
  have heq : Fintype.card f.Gal = Fintype.card (Equiv.Perm (f.rootSet f.SplittingField)) := by
    apply le_antisymm (Fintype.card_le_of_injective σ hσ)
    simpa only [hperms, Nat.card_eq_fintype_card] using hcard
  have hbij := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ, heq⟩
  let e := Fintype.equivFinOfCardEq hroots
  exact ⟨(MulEquiv.ofBijective σ hbij).trans e.permCongrHom⟩

/-- The bounded modular irreducibility assertion for the degrees beyond the certificate. -/
def H1 : Prop := ∀ n : ℕ, 16 < n →
  ∃ p : ℕ, p.Prime ∧ p ≤ n * (n + 1) ∧ IrredMod (sfPoly n) p

/-- The remaining lower bound on the dimension of the rational splitting field. -/
def H2 : Prop := ∀ n : ℕ, 2 < n →
  n.factorial ≤ Module.finrank ℚ (((sfPoly n).map (Int.castRingHom ℚ)).SplittingField)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220072.main := by
  intro htail hdim
  have hmod : ∀ n : ℕ, 0 < n →
      ∃ p : ℕ, p.Prime ∧ p ≤ n * (n + 1) ∧ IrredMod (sfPoly n) p := by
    intro n hn
    by_cases h : n ≤ 16
    · exact finite_mod n hn h
    · exact htail n (by omega)
  refine ⟨hmod, ?_⟩
  intro n hn
  obtain ⟨p, hp, _, hir⟩ := hmod n hn
  let f := (sfPoly n).map (Int.castRingHom ℚ)
  have hf : Irreducible f := rational_irred hp hir
  have hd : f.natDegree = n := ((sf_monic n).natDegree_map _).trans (sf_degree n)
  apply gal_large hf hd
  by_cases h : 2 < n
  · rw [Gal.card_of_separable hf.separable]
    exact hdim n h
  have hpos : 0 < Nat.card f.Gal := Nat.card_pos
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
  · exact Nat.succ_le_of_lt hpos
  · have hdvd : 2 ∣ Nat.card f.Gal := by
      simpa only [hd] using Gal.prime_degree_dvd_card hf (hd.symm ▸ Nat.prime_two)
    simpa using Nat.le_of_dvd hpos hdvd

end OMA.R_oeis_a220072_R1
