import OMAReductions.R_oeis_a317851_R1

/-!
For Ordowski's pseudoprime problem, apply the character argument of Alford,
Granville and Pomerance, *There are infinitely many Carmichael numbers*
(1994), to the units modulo `L`. The logarithmic Davenport bound is due
to van Emde Boas and Kruyswijk and to Meshulam. The OMA proof for
`Erdos1057.erdos_1057.variants.agp_infinite.R1.H1` formalizes the stronger
general bound. Here we count all assignments of roots of unity directly.
The coordinates are elements of the original index set, so repeated
residues modulo `L` still give separate choices.
-/

namespace Ordowski
open Finset

/-- An assignment hitting every row exists when the union of the missed rows is too small. -/
private theorem cover {I A C : Type*} [Fintype I] [Fintype A] [Fintype C]
    (v : C → I → A)
    (h : Fintype.card C * (Fintype.card A - 1) ^ Fintype.card I <
      Fintype.card A ^ Fintype.card I) :
    ∃ w : I → A, ∀ c, ∃ i, v c i = w i := by
  classical
  by_contra! hn
  let bad (c : C) := Fintype.piFinset (fun i : I => univ.erase (v c i))
  have sub : (univ : Finset (I → A)) ⊆ univ.biUnion bad := by
    intro w _
    obtain ⟨c, hc⟩ := hn w
    exact mem_biUnion.mpr ⟨c, mem_univ _, Fintype.mem_piFinset.mpr
      fun i => mem_erase.mpr ⟨(hc i).symm, mem_univ _⟩⟩
  have card (c : C) : (bad c).card = (Fintype.card A - 1) ^ Fintype.card I := by
    simp [bad, Fintype.card_piFinset]
  have := (card_le_card sub).trans (card_biUnion_le ..)
  simp [Fintype.card_pi, card] at this
  omega

/-- The exponential estimate for the number of assignments missing a given row. -/
private theorem mass {L e s : ℕ} (hL : 0 < L) (he : 0 < e)
    (hs : (e : ℝ) * (1 + Real.log L) < s) :
    L * (e - 1) ^ s < e ^ s := by
  have ep : (0:ℝ) < e := by exact_mod_cast he
  have lp : (0:ℝ) < L := by exact_mod_cast hL
  have xn : 0 ≤ (e:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast he : (1:ℝ) ≤ e)
  have bound : ((e:ℝ)-1)/e ≤ Real.exp (-(1 / (e:ℝ))) := by
    calc
      _ = -(1 / (e:ℝ)) + 1 := by field_simp; ring
      _ ≤ _ := Real.add_one_le_exp _
  have neg : -(1/(e:ℝ)) * (s:ℝ) < -Real.log L := by
    have hh : Real.log L < (s:ℝ)/e := by
      apply (lt_div_iff₀ ep).2
      nlinarith
    linarith [show -(1/(e:ℝ)) * (s:ℝ) = -((s:ℝ)/e) by ring]
  have lt : ((((e:ℝ)-1)/e)^s) < (L:ℝ)⁻¹ := calc
    _ ≤ (Real.exp (-(1 / (e:ℝ))))^s := pow_le_pow_left₀ (div_nonneg xn ep.le) bound _
    _ = Real.exp (-(1/(e:ℝ)) * (s:ℝ)) := by rw [mul_comm, Real.exp_nat_mul]
    _ < Real.exp (-Real.log L) := Real.exp_lt_exp.mpr neg
    _ = _ := by rw [Real.exp_neg, Real.exp_log lp]
  rw [div_pow, ← one_div, div_lt_div_iff₀ (pow_pos ep _) lp] at lt
  rw [one_mul, mul_comm] at lt
  have eq : ((e-1 : ℕ) : ℝ) = (e:ℝ)-1 := by rw [Nat.cast_sub he, Nat.cast_one]
  rw [← eq] at lt
  exact_mod_cast lt

private theorem modular {L : ℕ} (hL : 1 < L) (S : Finset ℕ)
    (hs : S.card = ⌈(ArithmeticFunction.carmichael L : ℝ) * (1 + Real.log L)⌉₊ + 1)
    (hu : ∀ r ∈ S, Nat.Coprime r L) :
    ∃ T ⊆ S, T.Nonempty ∧ (∏ r ∈ T, r) ≡ 1 [MOD L] := by
  classical
  have lpos : 0 < L := by omega
  let : NeZero L := ⟨lpos.ne'⟩
  let e := ArithmeticFunction.carmichael L
  have he : 0 < e := by
    rw [show e = Monoid.exponent (ZMod L)ˣ from ArithmeticFunction.carmichael_eq_exponent' L]
    exact Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := (ZMod L)ˣ))
  let R := Polynomial.nthRootsFinset e (1 : ℂ)
  have sizeR : Fintype.card R = e := by
    rw [Fintype.card_coe]
    exact (Complex.isPrimitiveRoot_exp e he.ne').card_nthRootsFinset
  let C := DirichletCharacter ℂ L
  have sizeC : Fintype.card C = L.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ L
  let v (χ : C) (i : S) : R := ⟨χ (i.val : ZMod L), by
    apply (Polynomial.mem_nthRootsFinset he _).mpr
    rw [← map_pow]
    let u := ZMod.unitOfCoprime i.val (hu _ i.property)
    have eq := congrArg (fun t : (ZMod L)ˣ => (t : ZMod L)) (ArithmeticFunction.pow_carmichael u)
    have eq' : (i.val : ZMod L)^e = 1 := by
      change (u : ZMod L) ^ e = 1
      exact eq
    rw [eq',map_one]⟩
  have large : (e:ℝ) * (1+Real.log L) < S.card := by
    have h := Nat.le_ceil ((e:ℝ) * (1+Real.log L))
    rw [hs, Nat.cast_add, Nat.cast_one]
    change (e:ℝ) * (1+Real.log L) < ↑⌈(e:ℝ) * (1+Real.log L)⌉₊ + 1
    linarith
  have count := mass lpos he large
  have enough : Fintype.card C * (Fintype.card R - 1)^Fintype.card S <
      Fintype.card R ^ Fintype.card S := by
    rw [sizeC, sizeR, Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.totient_le L)) count
  obtain ⟨w,hw⟩ := cover v enough
  let b (i : ℕ) : ℂ := if hi : i ∈ S then -((w ⟨i,hi⟩ : R) : ℂ)⁻¹ else 0
  have kill (χ : C) : (∏ i ∈ S, (1 + b i * χ (i : ZMod L))) = 0 := by
    obtain ⟨i,hi⟩ := hw χ
    apply Finset.prod_eq_zero i.property
    have hit := congrArg Subtype.val hi
    change χ (i.val : ZMod L) = ((w i : R) : ℂ) at hit
    have nz : ((w i : R) : ℂ) ≠ 0 :=
      Polynomial.ne_zero_of_mem_nthRootsFinset one_ne_zero (w i).property
    simp [b, i.property, hit, nz]
  by_contra! hfree
  have orth (I : Finset ℕ) (hI : I ∈ S.powerset) :
      (∑ χ : C, ∏ i ∈ I, b i * χ (i : ZMod L)) =
        if I = ∅ then (L.totient : ℂ) else 0 := by
    by_cases hem : I = ∅
    · subst I
      simp [sizeC]
    · have hn := hfree I (mem_powerset.mp hI) (Finset.nonempty_iff_ne_empty.mpr hem)
      have hmod : ((∏ i ∈ I, i : ℕ) : ZMod L) ≠ 1 := by
        intro eq
        exact hn ((ZMod.natCast_eq_natCast_iff ..).mp (by simpa using eq))
      simp only [prod_mul_distrib, ← mul_sum, if_neg hem]
      have hprod (χ : C) : (∏ i ∈ I, χ (i : ZMod L)) = χ ((∏ i ∈ I, i : ℕ) : ZMod L) := by
        rw [Nat.cast_prod, map_prod]
      simp_rw [hprod]
      rw [DirichletCharacter.sum_characters_eq_zero ℂ hmod, mul_zero]
  have total : (∑ χ : C, ∏ i ∈ S, (1 + b i * χ (i : ZMod L))) = (L.totient : ℂ) := by
    simp_rw [prod_one_add]
    rw [sum_comm, sum_congr rfl orth]
    simp
  simp only [kill, sum_const_zero] at total
  exact (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr lpos).ne') total.symm

end Ordowski

theorem OMA.solution : OMA.R_oeis_a317851_R1.H2 := by
  intro L hL S hs hu
  exact Ordowski.modular hL S hs hu
