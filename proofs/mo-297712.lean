import OMAStatements.S_mo_297712
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Mo297712Proof

open OMA.S_mo_297712 Finset

/-! ### Section 1: Skew-symmetry, Hodge star involution, commutation, and eigenbasis -/

private lemma nat_cast_inv_cancel {R : Type*} [CommRing R] [Algebra ℚ R] {m : ℕ}
    (hm : m ≠ 0) :
    algebraMap ℚ R (1 / (m : ℚ)) * (m : R) = 1 := by
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hcast : (m : R) = algebraMap ℚ R (m : ℚ) := (map_natCast (algebraMap ℚ R) m).symm
  rw [hcast, ← map_mul, one_div_mul_cancel hmQ, map_one]

private lemma eq_of_nat_mul_eq {R : Type*} [CommRing R] [Algebra ℚ R] {m : ℕ}
    (hm : m ≠ 0) {x y : R} (h : (m : R) * x = (m : R) * y) : x = y := by
  have hinv := nat_cast_inv_cancel (R := R) hm
  calc x = 1 * x := (one_mul x).symm
    _ = (algebraMap ℚ R (1 / (m : ℚ)) * (m : R)) * x := by rw [hinv]
    _ = algebraMap ℚ R (1 / (m : ℚ)) * ((m : R) * x) := mul_assoc _ _ _
    _ = algebraMap ℚ R (1 / (m : ℚ)) * ((m : R) * y) := by rw [h]
    _ = (algebraMap ℚ R (1 / (m : ℚ)) * (m : R)) * y := (mul_assoc _ _ _).symm
    _ = y := by rw [hinv, one_mul]

private lemma mul_two_eq_zero_iff {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)
    (h : x = -x) : x = 0 := by
  apply eq_of_nat_mul_eq (R := R) (m := 2) (by decide)
  rw [Nat.cast_ofNat, mul_zero]
  calc (2 : R) * x = x + x := by ring
    _ = x + (-x) := by nth_rw 2 [h]
    _ = 0 := add_neg_cancel x

private lemma skew_apply {R : Type*} [CommRing R] {ι : Type*}
    {A : Matrix ι ι R} (hA : A.transpose = -A) (i j : ι) :
    A j i = -A i j := by
  have h := congr_fun (congr_fun hA i) j
  simpa [Matrix.transpose_apply] using h

private lemma skew_diag {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*}
    {A : Matrix ι ι R} (hA : A.transpose = -A) (i : ι) :
    A i i = 0 :=
  mul_two_eq_zero_iff (A i i) (skew_apply hA i i)

private lemma neg_one_pow_mul_eq_one {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℤ) ^ a * (-1 : ℤ) ^ b = 1 := by
  rw [← pow_add]
  exact h.neg_one_pow

private lemma neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have h1 := neg_one_pow_mul_eq_one h
  have h2 : (-1 : ℤ) ^ b * (-1 : ℤ) ^ b = 1 := by
    rw [← pow_add]; exact (Even.add_self b).neg_one_pow
  calc (-1 : ℤ) ^ a = (-1 : ℤ) ^ a * ((-1 : ℤ) ^ b * (-1 : ℤ) ^ b) := by rw [h2, mul_one]
    _ = ((-1 : ℤ) ^ a * (-1 : ℤ) ^ b) * (-1 : ℤ) ^ b := by ring
    _ = (-1 : ℤ) ^ b := by rw [h1, one_mul]

private lemma hodgeSign_sq {n : ℕ} (S : Finset (Fin n)) :
    hodgeSign S * hodgeSign S = 1 := by
  unfold hodgeSign
  rw [← pow_add]
  exact (Even.add_self _).neg_one_pow

private lemma hodgeSign_compl {k : ℕ} (S : BasisForm (4 * k) (2 * k)) :
    hodgeSign S.1ᶜ = hodgeSign S.1 := by
  unfold hodgeSign
  apply neg_one_pow_eq_of_even_add
  have hcard :
      ((S.1ᶜ ×ˢ S.1ᶜᶜ).filter (fun p => p.2 < p.1)).card +
      ((S.1 ×ˢ S.1ᶜ).filter (fun p => p.2 < p.1)).card = (S.1 ×ˢ S.1ᶜ).card := by
    rw [compl_compl]
    have hbij :
        ((S.1ᶜ ×ˢ S.1).filter (fun p => p.2 < p.1)).card =
        ((S.1 ×ˢ S.1ᶜ).filter (fun p => ¬ p.2 < p.1)).card := by
      refine Finset.card_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rw [mem_coe, mem_filter, mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, not_lt.mpr (le_of_lt hp.2)⟩
      · intro p1 _ p2 _ heq
        ext <;> simp_all
      · intro p hp
        rw [mem_coe, mem_filter, mem_product] at hp
        refine ⟨(p.2, p.1), ?_, by ext <;> rfl⟩
        rw [mem_coe, mem_filter, mem_product]
        have hne : p.1 ≠ p.2 := by
          intro h
          have : p.1 ∈ S.1ᶜ := h ▸ hp.1.2
          exact (mem_compl.mp this) hp.1.1
        have hlt : p.1 < p.2 := lt_of_le_of_ne (not_lt.mp hp.2) hne
        exact ⟨⟨hp.1.2, hp.1.1⟩, hlt⟩
    rw [hbij, add_comm]
    exact Finset.card_filter_add_card_filter_not (s := S.1 ×ˢ S.1ᶜ) (fun p => p.2 < p.1)
  rw [hcard, Finset.card_product, S.2, Finset.card_compl, Fintype.card_fin, S.2]
  have hsub : 4 * k - 2 * k = 2 * k := by omega
  rw [hsub]
  exact ⟨2 * k * k, by ring⟩

private def complBasisForm {k : ℕ} (S : BasisForm (4 * k) (2 * k)) :
    BasisForm (4 * k) (2 * k) :=
  ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩

private lemma complBasisForm_compl {k : ℕ} (S : BasisForm (4 * k) (2 * k)) :
    complBasisForm (complBasisForm S) = S := by
  ext1; exact compl_compl S.1

private lemma hodgeStar_mul_self {R : Type*} [CommRing R] (k : ℕ) :
    hodgeStarMatrix (R := R) k * hodgeStarMatrix (R := R) k = 1 := by
  ext T S
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (complBasisForm S)]
  · unfold hodgeStarMatrix
    by_cases hTS : T = S
    · subst hTS
      have h1 : T.1 = (complBasisForm T).1ᶜ := (compl_compl T.1).symm
      have h2 : (complBasisForm T).1 = T.1ᶜ := rfl
      rw [if_pos h1, if_pos h2, if_pos rfl]
      have hsq : hodgeSign (complBasisForm T).1 * hodgeSign T.1 = 1 := by
        rw [show (complBasisForm T).1 = T.1ᶜ from rfl, hodgeSign_compl T, hodgeSign_sq]
      simpa using congr_arg (Int.cast (R := R)) hsq
    · have hne : T.1 ≠ (complBasisForm S).1ᶜ := by
        intro h
        apply hTS
        ext1
        exact h.trans (compl_compl S.1)
      rw [if_neg hne, zero_mul, if_neg hTS]
  · intro U _ hU
    unfold hodgeStarMatrix
    have hne : U.1 ≠ S.1ᶜ := fun h => hU (Subtype.ext h)
    rw [if_neg hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hodgeStar_transpose {R : Type*} [CommRing R] (k : ℕ) :
    (hodgeStarMatrix (R := R) k).transpose = hodgeStarMatrix (R := R) k := by
  ext T S
  rw [Matrix.transpose_apply]
  unfold hodgeStarMatrix
  by_cases h : T.1 = S.1ᶜ
  · have h' : S.1 = T.1ᶜ := by rw [h, compl_compl]
    rw [if_pos h', if_pos h, h, hodgeSign_compl S]
  · have h' : S.1 ≠ T.1ᶜ := fun hc => h (by rw [hc, compl_compl])
    rw [if_neg h', if_neg h]

private lemma crossingSign_symm {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    crossingSign S i j = crossingSign S j i := by
  unfold crossingSign
  rw [min_comm, max_comm]

private lemma crossingSign_swap {n : ℕ} (S : Finset (Fin n)) {j i : Fin n}
    (_hj : j ∈ S) (_hi : i ∉ S) :
    crossingSign (insert i (S.erase j)) j i = crossingSign S i j := by
  rw [crossingSign_symm (insert i (S.erase j))]
  unfold crossingSign
  congr 2
  ext u
  simp only [mem_filter, mem_insert, mem_erase]
  constructor
  · rintro ⟨hu, hlt⟩
    rcases hu with rfl | ⟨_, huS⟩
    · exfalso; rcases le_total u j with h | h <;> simp_all
    · exact ⟨huS, hlt⟩
  · rintro ⟨huS, hlt⟩
    have hne : u ≠ j := by
      rintro rfl
      rcases le_total i u with h | h <;> simp_all
    exact ⟨Or.inr ⟨hne, huS⟩, hlt⟩

private lemma insert_erase_inj {n : ℕ} {S : Finset (Fin n)} {j1 j2 i1 i2 : Fin n}
    (_hj1 : j1 ∈ S) (hi1 : i1 ∉ S) (hj2 : j2 ∈ S) (_hi2 : i2 ∉ S)
    (heq : insert i1 (S.erase j1) = insert i2 (S.erase j2)) :
    j1 = j2 ∧ i1 = i2 := by
  have hi : i1 = i2 := by
    have : i1 ∈ insert i2 (S.erase j2) := heq ▸ mem_insert_self i1 _
    rcases mem_insert.mp this with rfl | h
    · rfl
    · exact absurd (mem_of_mem_erase h) hi1
  subst hi
  have hj : j1 = j2 := by
    by_contra hne
    have : j2 ∈ insert i1 (S.erase j1) := mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hne, hj2⟩)
    rw [heq] at this
    rcases mem_insert.mp this with h | h
    · exact hi1 (h ▸ hj2)
    · exact (mem_erase.mp h).1 rfl
  exact ⟨hj, rfl⟩

private lemma extDerivMatrix_of_skew {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) R} (hΩ : Ω.transpose = -Ω) (r : ℕ)
    (T S : BasisForm n r) :
    extDerivMatrix Ω r T S =
      ∑ j ∈ S.1, ∑ i ∈ S.1ᶜ,
        if insert i (S.1.erase j) = T.1 then
          (crossingSign S.1 i j : R) * Ω i j
        else 0 := by
  unfold extDerivMatrix
  by_cases hTS : T = S
  · subst hTS
    rw [if_pos rfl]
    have hL : ∑ i ∈ T.1, Ω i i = 0 :=
      Finset.sum_eq_zero (fun i _ => skew_diag hΩ i)
    rw [hL]
    symm
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun i hi => ?_))
    have hi' : i ∉ T.1 := mem_compl.mp hi
    have hne : insert i (T.1.erase j) ≠ T.1 := fun h => hi' (h ▸ mem_insert_self i _)
    rw [if_neg hne]
  · rw [if_neg hTS]

private lemma extDerivMatrix_single {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) R} (hΩ : Ω.transpose = -Ω) {r : ℕ}
    {S T : BasisForm n r} {j i : Fin n} (hj : j ∈ S.1) (hi : i ∈ S.1ᶜ)
    (hT : insert i (S.1.erase j) = T.1) :
    extDerivMatrix Ω r T S = (crossingSign S.1 i j : R) * Ω i j := by
  rw [extDerivMatrix_of_skew hΩ]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · rw [if_pos hT]
    · intro i' hi' hne
      by_cases h : insert i' (S.1.erase j) = T.1
      · exfalso
        exact hne (insert_erase_inj hj (mem_compl.mp hi') hj (mem_compl.mp hi) (h.trans hT.symm)).2
      · rw [if_neg h]
    · intro h; exact absurd hi h
  · intro j' hj' hne
    refine Finset.sum_eq_zero (fun i' hi' => ?_)
    by_cases h : insert i' (S.1.erase j') = T.1
    · exfalso
      exact hne (insert_erase_inj hj' (mem_compl.mp hi') hj (mem_compl.mp hi) (h.trans hT.symm)).1
    · rw [if_neg h]
  · intro h; exact absurd hj h

private lemma extDerivMatrix_transpose {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) R} (hΩ : Ω.transpose = -Ω) (r : ℕ) :
    (extDerivMatrix Ω r).transpose = -extDerivMatrix Ω r := by
  ext T S
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  by_cases hex : ∃ j ∈ S.1, ∃ i ∈ S.1ᶜ, insert i (S.1.erase j) = T.1
  · rcases hex with ⟨j, hj, i, hi, hT⟩
    have hi' : i ∉ S.1 := mem_compl.mp hi
    have hiT : i ∈ T.1 := hT ▸ mem_insert_self i _
    have hjT : j ∈ T.1ᶜ := by
      rw [mem_compl, ← hT, mem_insert, mem_erase]
      rintro (rfl | ⟨h, _⟩)
      · exact hi' hj
      · exact h rfl
    have hS : insert j (T.1.erase i) = S.1 := by
      rw [← hT, erase_insert (fun h => hi' (mem_of_mem_erase h)), insert_erase hj]
    rw [extDerivMatrix_single hΩ hj hi hT, extDerivMatrix_single hΩ hiT hjT hS]
    rw [← hT, crossingSign_swap S.1 hj hi', skew_apply hΩ i j]
    ring
  · have hR : extDerivMatrix Ω r T S = 0 := by
      rw [extDerivMatrix_of_skew hΩ]
      refine Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (fun i hi => ?_))
      have hne : insert i (S.1.erase j) ≠ T.1 := fun h => hex ⟨j, hj, i, hi, h⟩
      rw [if_neg hne]
    have hL : extDerivMatrix Ω r S T = 0 := by
      rw [extDerivMatrix_of_skew hΩ]
      refine Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => ?_))
      have hne : insert j (T.1.erase i) ≠ S.1 := by
        intro hS
        have hj' : j ∉ T.1 := mem_compl.mp hj
        have hjS : j ∈ S.1 := hS ▸ mem_insert_self j _
        have hiS : i ∈ S.1ᶜ := by
          rw [mem_compl, ← hS, mem_insert, mem_erase]
          rintro (rfl | ⟨h, _⟩)
          · exact hj' hi
          · exact h rfl
        have hT : insert i (S.1.erase j) = T.1 := by
          rw [← hS, erase_insert (fun h => hj' (mem_of_mem_erase h)), insert_erase hi]
        exact hex ⟨j, hjS, i, hiS, hT⟩
      rw [if_neg hne]
    rw [hL, hR, neg_zero]

private lemma card_symmDiff_even_parity {α : Type*} [DecidableEq α] (A B : Finset α) :
    Even (A.card + B.card + (A \ B).card + (B \ A).card) := by
  have h1 : (A \ B).card + (A ∩ B).card = A.card := card_sdiff_add_card_inter A B
  have h2 : (B \ A).card + (B ∩ A).card = B.card := card_sdiff_add_card_inter B A
  rw [inter_comm] at h2
  refine ⟨(A \ B).card + (B \ A).card + (A ∩ B).card, ?_⟩
  omega

private lemma hodgeSign_insert_erase {n : ℕ} (S : Finset (Fin n)) {j i : Fin n}
    (hj : j ∈ S) (hi : i ∈ Sᶜ) :
    hodgeSign S * hodgeSign (insert i (S.erase j)) =
      -(crossingSign S i j * crossingSign Sᶜ j i) := by
  have hi' : i ∉ S := mem_compl.mp hi
  have hij : i ≠ j := fun h => hi' (h ▸ hj)
  set A : Finset (Fin n) := S.erase j
  set B : Finset (Fin n) := Sᶜ.erase i
  set T : Finset (Fin n) := insert i A
  have hTc : Tᶜ = insert j B := by
    ext x
    simp only [T, A, B, mem_compl, mem_insert, mem_erase]
    by_cases hxi : x = i
    · subst hxi; simp [hij]
    · by_cases hxj : x = j
      · subst hxj; simp [hxi]
      · simp [hxi, hxj]
  have hSA : S = insert j A := (insert_erase hj).symm
  have hScB : Sᶜ = insert i B := (insert_erase hi).symm
  have hjA : j ∉ A := notMem_erase j S
  have hiA : i ∉ A := fun h => hi' (mem_of_mem_erase h)
  have hiB : i ∉ B := notMem_erase i Sᶜ
  have hjB : j ∉ B := fun h => (mem_compl.mp (mem_of_mem_erase h)) hj
  have hsplit : ∀ (X Y : Finset (Fin n)) (x y : Fin n), x ∉ X → y ∉ Y →
      ((insert x X ×ˢ insert y Y).filter (fun p : Fin n × Fin n => p.2 < p.1)).card =
      ((X ×ˢ Y).filter (fun p => p.2 < p.1)).card +
      (X.filter (fun u => y < u)).card +
      (Y.filter (fun v => v < x)).card +
      (if y < x then 1 else 0) := by
    intro X Y x y hx hy
    have hprod : insert x X ×ˢ insert y Y =
        ((X ×ˢ Y) ∪ (X ×ˢ {y})) ∪ (({x} ×ˢ Y) ∪ ({(x, y)})) := by
      ext ⟨a, b⟩
      simp only [mem_product, mem_insert, mem_union, mem_singleton, Prod.mk.injEq]
      tauto
    rw [hprod]
    repeat rw [filter_union]
    have hd1 : Disjoint ((X ×ˢ Y).filter (fun p => p.2 < p.1))
        ((X ×ˢ {y}).filter (fun p => p.2 < p.1)) :=
      disjoint_filter_filter (by
        rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
        simp only [mem_product, mem_singleton] at h1 h2; exact hy (h2.2 ▸ h1.2))
    have hd2 : Disjoint (({x} ×ˢ Y).filter (fun p => p.2 < p.1))
        (({(x, y)} : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)) :=
      disjoint_filter_filter (by
        rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
        simp only [mem_product, mem_singleton, Prod.mk.injEq] at h1 h2; exact hy (h2.2 ▸ h1.2))
    have hd3 : Disjoint
        (((X ×ˢ Y).filter (fun p => p.2 < p.1)) ∪ ((X ×ˢ {y}).filter (fun p => p.2 < p.1)))
        ((({x} ×ˢ Y).filter (fun p => p.2 < p.1)) ∪
          (({(x, y)} : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1))) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [mem_union, mem_filter, mem_product, mem_singleton, Prod.mk.injEq] at h1 h2
      have ha : a ∈ X := by rcases h1 with ⟨⟨ha, _⟩, _⟩ | ⟨⟨ha, _⟩, _⟩ <;> exact ha
      have hax : a = x := by rcases h2 with ⟨⟨hax, _⟩, _⟩ | ⟨⟨hax, _⟩, _⟩ <;> exact hax
      exact hx (hax ▸ ha)
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd1, card_union_of_disjoint hd2]
    have hc1 : ((X ×ˢ {y}).filter (fun p => p.2 < p.1)).card =
        (X.filter (fun u => y < u)).card := by
      refine Finset.card_nbij Prod.fst ?_ ?_ ?_
      · intro p hp; rw [mem_coe, mem_filter, mem_product, mem_singleton] at hp
        rw [mem_coe, mem_filter]; exact ⟨hp.1.1, hp.1.2 ▸ hp.2⟩
      · intro p1 hp1 p2 hp2 h
        rw [mem_coe, mem_filter, mem_product, mem_singleton] at hp1 hp2
        exact Prod.ext h (hp1.1.2.trans hp2.1.2.symm)
      · intro u hu; rw [mem_coe, mem_filter] at hu
        exact ⟨(u, y), by
          rw [mem_coe, mem_filter, mem_product, mem_singleton]; exact ⟨⟨hu.1, rfl⟩, hu.2⟩, rfl⟩
    have hc2 : (({x} ×ˢ Y).filter (fun p => p.2 < p.1)).card =
        (Y.filter (fun v => v < x)).card := by
      refine Finset.card_nbij Prod.snd ?_ ?_ ?_
      · intro p hp; rw [mem_coe, mem_filter, mem_product, mem_singleton] at hp
        rw [mem_coe, mem_filter]; exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩
      · intro p1 hp1 p2 hp2 h
        rw [mem_coe, mem_filter, mem_product, mem_singleton] at hp1 hp2
        exact Prod.ext (hp1.1.1.trans hp2.1.1.symm) h
      · intro v hv; rw [mem_coe, mem_filter] at hv
        exact ⟨(x, v), by
          rw [mem_coe, mem_filter, mem_product, mem_singleton]; exact ⟨⟨rfl, hv.1⟩, hv.2⟩, rfl⟩
    have hc3 : (({(x, y)} : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)).card =
        if y < x then 1 else 0 := by
      rw [Finset.filter_singleton]
      by_cases h : y < x <;> simp [h]
    rw [hc1, hc2, hc3]; omega
  have hcross_gt : ∀ (X : Finset (Fin n)), i ∉ X → j ∉ X →
      Even ((X.filter (fun u => i < u)).card + (X.filter (fun u => j < u)).card +
            (X.filter (fun u => min i j < u ∧ u < max i j)).card) := by
    intro X hiX hjX
    have heq : (X.filter (fun u => min i j < u ∧ u < max i j)) =
        (X.filter (fun u => i < u) \ X.filter (fun u => j < u)) ∪
        (X.filter (fun u => j < u) \ X.filter (fun u => i < u)) := by
      ext u
      simp only [mem_filter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hu, h1, h2⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt)] at h1; rw [max_eq_right (le_of_lt hlt)] at h2
          exact Or.inl ⟨⟨hu, h1⟩, fun h => not_lt.mpr (le_of_lt h2) h.2⟩
        · rw [min_eq_right (le_of_lt hgt)] at h1; rw [max_eq_left (le_of_lt hgt)] at h2
          exact Or.inr ⟨⟨hu, h1⟩, fun h => not_lt.mpr (le_of_lt h2) h.2⟩
      · rintro (⟨⟨hu, hiu⟩, hju⟩ | ⟨⟨hu, hju⟩, hiu⟩)
        · have hju' : u ≤ j := not_lt.mp (fun h => hju ⟨hu, h⟩)
          have huj : u < j := lt_of_le_of_ne hju' (fun h => hjX (h ▸ hu))
          have hlt : i < j := lt_trans hiu huj
          exact ⟨hu, by rw [min_eq_left (le_of_lt hlt)]; exact hiu,
                     by rw [max_eq_right (le_of_lt hlt)]; exact huj⟩
        · have hiu' : u ≤ i := not_lt.mp (fun h => hiu ⟨hu, h⟩)
          have hui : u < i := lt_of_le_of_ne hiu' (fun h => hiX (h ▸ hu))
          have hgt : j < i := lt_trans hju hui
          exact ⟨hu, by rw [min_eq_right (le_of_lt hgt)]; exact hju,
                     by rw [max_eq_left (le_of_lt hgt)]; exact hui⟩
    have hd : Disjoint (X.filter (fun u => i < u) \ X.filter (fun u => j < u))
        (X.filter (fun u => j < u) \ X.filter (fun u => i < u)) := disjoint_sdiff_sdiff
    rw [heq, card_union_of_disjoint hd, ← add_assoc]
    exact card_symmDiff_even_parity _ _
  have hcross_lt : ∀ (X : Finset (Fin n)), i ∉ X → j ∉ X →
      Even ((X.filter (fun v => v < j)).card + (X.filter (fun v => v < i)).card +
            (X.filter (fun v => min j i < v ∧ v < max j i)).card) := by
    intro X hiX hjX
    have heq : (X.filter (fun v => min j i < v ∧ v < max j i)) =
        (X.filter (fun v => v < j) \ X.filter (fun v => v < i)) ∪
        (X.filter (fun v => v < i) \ X.filter (fun v => v < j)) := by
      ext v
      simp only [mem_filter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hv, h1, h2⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [min_eq_right (le_of_lt hlt)] at h1; rw [max_eq_left (le_of_lt hlt)] at h2
          exact Or.inl ⟨⟨hv, h2⟩, fun h => not_lt.mpr (le_of_lt h1) h.2⟩
        · rw [min_eq_left (le_of_lt hgt)] at h1; rw [max_eq_right (le_of_lt hgt)] at h2
          exact Or.inr ⟨⟨hv, h2⟩, fun h => not_lt.mpr (le_of_lt h1) h.2⟩
      · rintro (⟨⟨hv, hvj⟩, hvi⟩ | ⟨⟨hv, hvi⟩, hvj⟩)
        · have hiv : i ≤ v := not_lt.mp (fun h => hvi ⟨hv, h⟩)
          have hiv' : i < v := lt_of_le_of_ne hiv (fun h => hiX (h ▸ hv))
          have hlt : i < j := lt_trans hiv' hvj
          exact ⟨hv, by rw [min_eq_right (le_of_lt hlt)]; exact hiv',
                     by rw [max_eq_left (le_of_lt hlt)]; exact hvj⟩
        · have hjv : j ≤ v := not_lt.mp (fun h => hvj ⟨hv, h⟩)
          have hjv' : j < v := lt_of_le_of_ne hjv (fun h => hjX (h ▸ hv))
          have hgt : j < i := lt_trans hjv' hvi
          exact ⟨hv, by rw [min_eq_left (le_of_lt hgt)]; exact hjv',
                     by rw [max_eq_right (le_of_lt hgt)]; exact hvi⟩
    have hd : Disjoint (X.filter (fun v => v < j) \ X.filter (fun v => v < i))
        (X.filter (fun v => v < i) \ X.filter (fun v => v < j)) := disjoint_sdiff_sdiff
    rw [heq, card_union_of_disjoint hd, ← add_assoc]
    exact card_symmDiff_even_parity _ _
  have hfiltS : S.filter (fun u => min i j < u ∧ u < max i j) =
      A.filter (fun u => min i j < u ∧ u < max i j) := by
    ext u; simp only [A, mem_filter, mem_erase]
    constructor
    · rintro ⟨hu, h1, h2⟩
      have hne : u ≠ j := by rintro rfl; rcases le_total i u with h | h <;> simp_all
      exact ⟨⟨hne, hu⟩, h1, h2⟩
    · rintro ⟨⟨_, hu⟩, h⟩; exact ⟨hu, h⟩
  have hfiltSc : Sᶜ.filter (fun v => min j i < v ∧ v < max j i) =
      B.filter (fun v => min j i < v ∧ v < max j i) := by
    ext v; simp only [B, mem_filter, mem_erase]
    constructor
    · rintro ⟨hv, h1, h2⟩
      have hne : v ≠ i := by rintro rfl; rcases le_total j v with h | h <;> simp_all
      exact ⟨⟨hne, hv⟩, h1, h2⟩
    · rintro ⟨⟨_, hv⟩, h⟩; exact ⟨hv, h⟩
  have h12 : (if i < j then 1 else 0) + (if j < i then 1 else 0) = 1 := by
    rcases lt_or_gt_of_ne hij with h | h
    · simp [h, not_lt.mpr (le_of_lt h)]
    · simp [h, not_lt.mpr (le_of_lt h)]
  unfold hodgeSign crossingSign
  rw [hTc, hScB, hSA]
  rw [hsplit A B j i hjA hiB, hsplit A B i j hiA hjB]
  rw [← hSA, ← hScB, hfiltS, hfiltSc]
  have hneg : ∀ m : ℕ, -((-1 : ℤ) ^ m) = (-1 : ℤ) ^ (1 + m) := fun m => by rw [pow_add]; ring
  rw [← pow_add, ← pow_add, hneg]
  apply neg_one_pow_eq_of_even_add
  rcases hcross_gt A hiA hjA with ⟨mA, hmA⟩
  rcases hcross_lt B hiB hjB with ⟨mB, hmB⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
    simp only [hlt, hnot, ↓reduceIte]
    refine ⟨((A ×ˢ B).filter (fun p => p.2 < p.1)).card + mA + mB + 1, ?_⟩
    omega
  · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
    simp only [hgt, hnot, ↓reduceIte]
    refine ⟨((A ×ˢ B).filter (fun p => p.2 < p.1)).card + mA + mB + 1, ?_⟩
    omega

private lemma hodgeStar_comm_extDeriv {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ)
    {Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R} (hΩ : Ω.transpose = -Ω) :
    hodgeStarMatrix (R := R) k * extDerivMatrix Ω (2 * k) =
      extDerivMatrix Ω (2 * k) * hodgeStarMatrix (R := R) k := by
  ext T S
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (complBasisForm T)]
  · rw [Finset.sum_eq_single (complBasisForm S)]
    · unfold hodgeStarMatrix
      have h1 : T.1 = (complBasisForm T).1ᶜ := (compl_compl T.1).symm
      have h2 : (complBasisForm S).1 = S.1ᶜ := rfl
      rw [if_pos h1, if_pos h2]
      by_cases hex : ∃ j ∈ S.1, ∃ i ∈ S.1ᶜ, insert i (S.1.erase j) = (complBasisForm T).1
      · rcases hex with ⟨j, hj, i, hi, hTc⟩
        have hi' : i ∉ S.1 := mem_compl.mp hi
        have hT : insert j (S.1ᶜ.erase i) = T.1 := by
          have hij : i ≠ j := fun h => hi' (h ▸ hj)
          have hTc' : T.1ᶜ = insert i (S.1.erase j) := hTc.symm
          ext x
          have hmem := Finset.ext_iff.mp hTc' x
          simp only [mem_compl, mem_insert, mem_erase] at hmem ⊢
          by_cases hxi : x = i
          · subst hxi; tauto
          · by_cases hxj : x = j
            · subst hxj; tauto
            · tauto
        have hjSc : j ∈ (complBasisForm S).1ᶜ := by
          change j ∈ S.1ᶜᶜ; rw [compl_compl]; exact hj
        have hiSc : i ∈ (complBasisForm S).1 := hi
        rw [extDerivMatrix_single hΩ hj hi hTc, extDerivMatrix_single hΩ hiSc hjSc hT]
        rw [show (complBasisForm T).1 = insert i (S.1.erase j) from hTc.symm]
        rw [show (complBasisForm S).1 = S.1ᶜ from rfl, skew_apply hΩ i j]
        have hsgnR : (hodgeSign S.1 : R) * (hodgeSign (insert i (S.1.erase j)) : R) =
            -((crossingSign S.1 i j : R) * (crossingSign S.1ᶜ j i : R)) := by
          simpa using congr_arg (Int.cast (R := R)) (hodgeSign_insert_erase S.1 hj hi)
        have hsqS : (hodgeSign S.1 : R) * (hodgeSign S.1 : R) = 1 := by
          simpa using congr_arg (Int.cast (R := R)) (hodgeSign_sq S.1)
        have hcsq : (crossingSign S.1 i j : R) * (crossingSign S.1 i j : R) = 1 := by
          have : crossingSign S.1 i j * crossingSign S.1 i j = 1 := by
            unfold crossingSign; rw [← pow_add]; exact (Even.add_self _).neg_one_pow
          simpa using congr_arg (Int.cast (R := R)) this
        calc (hodgeSign (insert i (S.1.erase j)) : R) * ((crossingSign S.1 i j : R) * Ω i j)
            = ((hodgeSign S.1 : R) * (hodgeSign S.1 : R)) *
              ((hodgeSign (insert i (S.1.erase j)) : R) *
                ((crossingSign S.1 i j : R) * Ω i j)) := by rw [hsqS, one_mul]
          _ = (hodgeSign S.1 : R) *
              ((hodgeSign S.1 : R) * (hodgeSign (insert i (S.1.erase j)) : R)) *
              ((crossingSign S.1 i j : R) * Ω i j) := by ring
          _ = (hodgeSign S.1 : R) *
              (-((crossingSign S.1 i j : R) * (crossingSign S.1ᶜ j i : R))) *
              ((crossingSign S.1 i j : R) * Ω i j) := by rw [hsgnR]
          _ = ((crossingSign S.1 i j : R) * (crossingSign S.1 i j : R)) *
              ((crossingSign S.1ᶜ j i : R) * -Ω i j * (hodgeSign S.1 : R)) := by ring
          _ = (crossingSign S.1ᶜ j i : R) * -Ω i j * (hodgeSign S.1 : R) := by rw [hcsq, one_mul]
      · have hL : extDerivMatrix Ω (2 * k) (complBasisForm T) S = 0 := by
          rw [extDerivMatrix_of_skew hΩ]
          refine Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (fun i hi => ?_))
          have hne : insert i (S.1.erase j) ≠ (complBasisForm T).1 :=
            fun h => hex ⟨j, hj, i, hi, h⟩
          rw [if_neg hne]
        have hR : extDerivMatrix Ω (2 * k) T (complBasisForm S) = 0 := by
          rw [extDerivMatrix_of_skew hΩ]
          refine Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => ?_))
          have hne : insert j ((complBasisForm S).1.erase i) ≠ T.1 := by
            intro hT
            have hi' : i ∈ S.1ᶜ := hi
            have hj' : j ∈ S.1 := by
              change j ∈ S.1ᶜᶜ at hj; rwa [compl_compl] at hj
            have hTc : insert i (S.1.erase j) = (complBasisForm T).1 := by
              have hij : i ≠ j := fun h => (mem_compl.mp hi') (h ▸ hj')
              change insert i (S.1.erase j) = T.1ᶜ
              rw [← hT]
              ext x
              simp only [complBasisForm, mem_compl, mem_insert, mem_erase]
              by_cases hxi : x = i
              · subst hxi; tauto
              · by_cases hxj : x = j
                · subst hxj; tauto
                · tauto
            exact hex ⟨j, hj', i, hi', hTc⟩
          rw [if_neg hne]
        rw [hL, hR, mul_zero, zero_mul]
    · intro U _ hU
      unfold hodgeStarMatrix
      have hne : U.1 ≠ S.1ᶜ := fun h => hU (Subtype.ext h)
      rw [if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro U _ hU
    unfold hodgeStarMatrix
    have hne : T.1 ≠ U.1ᶜ := fun h =>
      hU (Subtype.ext (by change U.1 = T.1ᶜ; rw [h, compl_compl]))
    rw [if_neg hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Eigenbasis similarity and block diagonalization -/

private def halfSumEquiv (k : ℕ) (hk : 0 < k) :
    HalfBasisForm k hk ⊕ HalfBasisForm k hk ≃ BasisForm (4 * k) (2 * k) where
  toFun
    | Sum.inl S => S.1
    | Sum.inr S => complBasisForm S.1
  invFun T :=
    if h : zeroFin4k k hk ∈ T.1 then Sum.inl ⟨T, h⟩
    else Sum.inr ⟨complBasisForm T, mem_compl.mpr h⟩
  left_inv c := by
    cases c with
    | inl S => simp [S.2]
    | inr S =>
      have hnot : zeroFin4k k hk ∉ (complBasisForm S.1).1 := by
        change zeroFin4k k hk ∉ S.1.1ᶜ; rw [mem_compl]; exact not_not.mpr S.2
      simp [hnot, complBasisForm_compl]
  right_inv T := by
    by_cases h : zeroFin4k k hk ∈ T.1
    · simp [h]
    · simp [h, complBasisForm_compl]

private lemma half_zero_not_compl {k : ℕ} {hk : 0 < k}
    (U S : HalfBasisForm k hk) : U.1.1 ≠ S.1.1ᶜ := by
  intro h
  have h0U : zeroFin4k k hk ∈ U.1.1 := U.2
  rw [h, mem_compl] at h0U
  exact h0U S.2

private lemma hodgeStar_half_eq_zero {R : Type*} [CommRing R] {k : ℕ} {hk : 0 < k}
    (U S : HalfBasisForm k hk) :
    hodgeStarMatrix (R := R) k U.1 S.1 = 0 := by
  unfold hodgeStarMatrix
  rw [if_neg (half_zero_not_compl U S)]

private lemma half_mul_two_cancel {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    algebraMap ℚ R (1 / 2) * (x + x) = x := by
  have hinv := nat_cast_inv_cancel (R := R) (m := 2) (by decide)
  simp only [Nat.cast_ofNat] at hinv
  calc algebraMap ℚ R (1 / 2) * (x + x)
      = (algebraMap ℚ R (1 / 2) * (2 : R)) * x := by ring
    _ = x := by rw [hinv, one_mul]

private lemma sum_ite_eq_mul {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (f : ι → R) :
    ∑ x : ι, (if x = a then (1 : R) else 0) * f x = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; rw [if_neg hx, zero_mul]
  · intro h; exact absurd (mem_univ _) h

private lemma sum_mul_ite_eq {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (f : ι → R) :
    ∑ x : ι, f x * (if x = a then (1 : R) else 0) = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; rw [if_neg hx, mul_zero]
  · intro h; exact absurd (mem_univ _) h

private lemma eigenBasisChangeInv_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : 0 < k) :
    eigenBasisChangeInv (R := R) k hk * eigenBasisChange (R := R) k hk = 1 := by
  have hH2 := hodgeStar_mul_self (R := R) k
  ext c1 c2
  rw [Matrix.mul_apply, Matrix.one_apply]
  cases c1 with
  | inl U =>
    cases c2 with
    | inl S =>
      simp only [eigenBasisChangeInv, eigenBasisChange, Sum.inl.injEq]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      have hsum : ∑ T : BasisForm (4 * k) (2 * k),
          ((if T = U.1 then (1 : R) else 0) + hodgeStarMatrix (R := R) k U.1 T) *
          ((if T = S.1 then 1 else 0) + hodgeStarMatrix (R := R) k T S.1) =
          (if U = S then (1 : R) else 0) + (if U = S then 1 else 0) := by
        simp_rw [add_mul, mul_add, Finset.sum_add_distrib, sum_ite_eq_mul, sum_mul_ite_eq,
          hodgeStar_half_eq_zero]
        have h4 : ∑ T, hodgeStarMatrix (R := R) k U.1 T * hodgeStarMatrix (R := R) k T S.1 =
            if U.1 = S.1 then 1 else 0 := by
          have := congr_fun (congr_fun hH2 U.1) S.1
          rwa [Matrix.mul_apply, Matrix.one_apply] at this
        rw [h4]
        by_cases h : U = S
        · subst h; simp
        · have hne : U.1 ≠ S.1 := fun hc => h (Subtype.ext hc)
          simp [h, hne]
      rw [hsum, half_mul_two_cancel]
    | inr S =>
      simp only [eigenBasisChangeInv, eigenBasisChange, reduceCtorEq, ↓reduceIte]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      have hsum : ∑ T : BasisForm (4 * k) (2 * k),
          ((if T = U.1 then (1 : R) else 0) + hodgeStarMatrix (R := R) k U.1 T) *
          ((if T = S.1 then 1 else 0) - hodgeStarMatrix (R := R) k T S.1) = 0 := by
        simp_rw [add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          sum_ite_eq_mul, sum_mul_ite_eq, hodgeStar_half_eq_zero]
        have h4 : ∑ T, hodgeStarMatrix (R := R) k U.1 T * hodgeStarMatrix (R := R) k T S.1 =
            if U.1 = S.1 then 1 else 0 := by
          have := congr_fun (congr_fun hH2 U.1) S.1
          rwa [Matrix.mul_apply, Matrix.one_apply] at this
        rw [h4]; ring
      rw [hsum, mul_zero]
  | inr U =>
    cases c2 with
    | inl S =>
      simp only [eigenBasisChangeInv, eigenBasisChange, reduceCtorEq, ↓reduceIte]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      have hsum : ∑ T : BasisForm (4 * k) (2 * k),
          ((if T = U.1 then (1 : R) else 0) - hodgeStarMatrix (R := R) k U.1 T) *
          ((if T = S.1 then 1 else 0) + hodgeStarMatrix (R := R) k T S.1) = 0 := by
        simp_rw [sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          sum_ite_eq_mul, sum_mul_ite_eq, hodgeStar_half_eq_zero]
        have h4 : ∑ T, hodgeStarMatrix (R := R) k U.1 T * hodgeStarMatrix (R := R) k T S.1 =
            if U.1 = S.1 then 1 else 0 := by
          have := congr_fun (congr_fun hH2 U.1) S.1
          rwa [Matrix.mul_apply, Matrix.one_apply] at this
        rw [h4]; ring
      rw [hsum, mul_zero]
    | inr S =>
      simp only [eigenBasisChangeInv, eigenBasisChange, Sum.inr.injEq]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      have hsum : ∑ T : BasisForm (4 * k) (2 * k),
          ((if T = U.1 then (1 : R) else 0) - hodgeStarMatrix (R := R) k U.1 T) *
          ((if T = S.1 then 1 else 0) - hodgeStarMatrix (R := R) k T S.1) =
          (if U = S then (1 : R) else 0) + (if U = S then 1 else 0) := by
        simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, sum_ite_eq_mul, sum_mul_ite_eq,
          hodgeStar_half_eq_zero]
        have h4 : ∑ T, hodgeStarMatrix (R := R) k U.1 T * hodgeStarMatrix (R := R) k T S.1 =
            if U.1 = S.1 then 1 else 0 := by
          have := congr_fun (congr_fun hH2 U.1) S.1
          rwa [Matrix.mul_apply, Matrix.one_apply] at this
        rw [h4]
        by_cases h : U = S
        · subst h; simp
        · have hne : U.1 ≠ S.1 := fun hc => h (Subtype.ext hc)
          simp [h, hne]
      rw [hsum, half_mul_two_cancel]

private lemma eigenBasisChange_mul_inv {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : 0 < k) :
    eigenBasisChange (R := R) k hk * eigenBasisChangeInv (R := R) k hk = 1 := by
  ext T U
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  simp only [eigenBasisChange, eigenBasisChangeInv]
  have hcombine : ∀ S : HalfBasisForm k hk,
      ((if T = S.1 then (1 : R) else 0) + hodgeStarMatrix (R := R) k T S.1) *
        (algebraMap ℚ R (1 / 2) *
          ((if U = S.1 then 1 else 0) + hodgeStarMatrix (R := R) k S.1 U)) +
      ((if T = S.1 then (1 : R) else 0) - hodgeStarMatrix (R := R) k T S.1) *
        (algebraMap ℚ R (1 / 2) *
          ((if U = S.1 then 1 else 0) - hodgeStarMatrix (R := R) k S.1 U)) =
      (if T = S.1 then (1 : R) else 0) * (if U = S.1 then 1 else 0) +
      hodgeStarMatrix (R := R) k T S.1 * hodgeStarMatrix (R := R) k S.1 U := by
    intro S
    have h := half_mul_two_cancel (R := R)
      ((if T = S.1 then (1 : R) else 0) * (if U = S.1 then 1 else 0) +
        hodgeStarMatrix (R := R) k T S.1 * hodgeStarMatrix (R := R) k S.1 U)
    calc _ = algebraMap ℚ R (1 / 2) *
          (((if T = S.1 then (1 : R) else 0) * (if U = S.1 then 1 else 0) +
            hodgeStarMatrix (R := R) k T S.1 * hodgeStarMatrix (R := R) k S.1 U) +
           ((if T = S.1 then (1 : R) else 0) * (if U = S.1 then 1 else 0) +
            hodgeStarMatrix (R := R) k T S.1 * hodgeStarMatrix (R := R) k S.1 U)) := by ring
      _ = _ := h
  rw [← Finset.sum_add_distrib]
  simp_rw [hcombine, Finset.sum_add_distrib]
  by_cases h0T : zeroFin4k k hk ∈ T.1
  · let T' : HalfBasisForm k hk := ⟨T, h0T⟩
    have h1 : ∑ S : HalfBasisForm k hk,
        (if T = S.1 then (1 : R) else 0) * (if U = S.1 then 1 else 0) =
        if T = U then 1 else 0 := by
      rw [Finset.sum_eq_single T']
      · by_cases h : T = U
        · subst h; simp [T']
        · have h' : U ≠ T := Ne.symm h
          simp [T', h, h']
      · intro S _ hS
        have : T ≠ S.1 := fun h => hS (Subtype.ext h.symm)
        rw [if_neg this, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    have h2 : ∑ S : HalfBasisForm k hk,
        hodgeStarMatrix (R := R) k T S.1 * hodgeStarMatrix (R := R) k S.1 U = 0 := by
      refine Finset.sum_eq_zero (fun S _ => ?_)
      rw [hodgeStar_half_eq_zero T' S, zero_mul]
    rw [h1, h2, add_zero]
  · have h0Tc : zeroFin4k k hk ∈ (complBasisForm T).1 := mem_compl.mpr h0T
    let Tc' : HalfBasisForm k hk := ⟨complBasisForm T, h0Tc⟩
    have h1 : ∑ S : HalfBasisForm k hk,
        (if T = S.1 then (1 : R) else 0) * (if U = S.1 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun S _ => ?_)
      have : T ≠ S.1 := fun h => h0T (h ▸ S.2)
      rw [if_neg this, zero_mul]
    have h2 : ∑ S : HalfBasisForm k hk,
        hodgeStarMatrix (R := R) k T S.1 * hodgeStarMatrix (R := R) k S.1 U =
        if T = U then 1 else 0 := by
      rw [Finset.sum_eq_single Tc']
      · have hH2 := congr_fun (congr_fun (hodgeStar_mul_self (R := R) k) T) U
        rw [Matrix.mul_apply, Matrix.one_apply] at hH2
        rw [Finset.sum_eq_single (complBasisForm T)] at hH2
        · exact hH2
        · intro V _ hV
          unfold hodgeStarMatrix
          have : T.1 ≠ V.1ᶜ := fun h =>
            hV (Subtype.ext (by change V.1 = T.1ᶜ; rw [h, compl_compl]))
          rw [if_neg this, zero_mul]
        · intro h; exact absurd (mem_univ _) h
      · intro S _ hS
        unfold hodgeStarMatrix
        have : T.1 ≠ S.1.1ᶜ := fun h =>
          hS (Subtype.ext (Subtype.ext (by change S.1.1 = T.1ᶜ; rw [h, compl_compl])))
        rw [if_neg this, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    rw [h1, h2, zero_add]

private lemma eigenBasisChange_conj_comm {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : 0 < k)
    (M : Matrix (BasisForm (4 * k) (2 * k)) (BasisForm (4 * k) (2 * k)) R)
    (hcomm : hodgeStarMatrix (R := R) k * M = M * hodgeStarMatrix (R := R) k) :
    eigenBasisChangeInv (R := R) k hk * M * eigenBasisChange (R := R) k hk =
      Matrix.fromBlocks
        (fun U S => (M + hodgeStarMatrix (R := R) k * M) U.1 S.1) 0 0
        (fun U S => (M - hodgeStarMatrix (R := R) k * M) U.1 S.1) := by
  have hH2 := hodgeStar_mul_self (R := R) k
  have hHMH : hodgeStarMatrix (R := R) k * M * hodgeStarMatrix (R := R) k = M := by
    rw [hcomm, Matrix.mul_assoc, hH2, Matrix.mul_one]
  have hLeft : ∀ (U : HalfBasisForm k hk) (T : BasisForm (4 * k) (2 * k)),
      (eigenBasisChangeInv (R := R) k hk * M) (Sum.inl U) T =
        algebraMap ℚ R (1 / 2) * (M + hodgeStarMatrix (R := R) k * M) U.1 T ∧
      (eigenBasisChangeInv (R := R) k hk * M) (Sum.inr U) T =
        algebraMap ℚ R (1 / 2) * (M - hodgeStarMatrix (R := R) k * M) U.1 T := by
    intro U T
    constructor
    · rw [Matrix.mul_apply, Matrix.add_apply]
      change ∑ V, algebraMap ℚ R (1 / 2) *
          ((if V = U.1 then 1 else 0) + hodgeStarMatrix (R := R) k U.1 V) * M V T = _
      simp_rw [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, sum_ite_eq_mul]
      rfl
    · rw [Matrix.mul_apply, Matrix.sub_apply]
      change ∑ V, algebraMap ℚ R (1 / 2) *
          ((if V = U.1 then 1 else 0) - hodgeStarMatrix (R := R) k U.1 V) * M V T = _
      simp_rw [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, sum_ite_eq_mul]
      rfl
  ext c1 c2
  rw [Matrix.mul_apply]
  cases c1 with
  | inl U =>
    have hL : ∀ T, (eigenBasisChangeInv (R := R) k hk * M) (Sum.inl U) T =
        algebraMap ℚ R (1 / 2) * (M + hodgeStarMatrix (R := R) k * M) U.1 T :=
      fun T => (hLeft U T).1
    simp_rw [hL, mul_assoc, ← Finset.mul_sum]
    cases c2 with
    | inl S =>
      change algebraMap ℚ R (1 / 2) *
          ∑ T, (M + hodgeStarMatrix (R := R) k * M) U.1 T *
            ((if T = S.1 then 1 else 0) + hodgeStarMatrix (R := R) k T S.1) =
        (M + hodgeStarMatrix (R := R) k * M) U.1 S.1
      have hsum : ∑ T, (M + hodgeStarMatrix (R := R) k * M) U.1 T *
          ((if T = S.1 then (1 : R) else 0) + hodgeStarMatrix (R := R) k T S.1) =
          (M + hodgeStarMatrix (R := R) k * M) U.1 S.1 +
          (M + hodgeStarMatrix (R := R) k * M) U.1 S.1 := by
        simp_rw [mul_add, Finset.sum_add_distrib, sum_mul_ite_eq]
        have h2 : ∑ T, (M + hodgeStarMatrix (R := R) k * M) U.1 T *
            hodgeStarMatrix (R := R) k T S.1 =
            ((M + hodgeStarMatrix (R := R) k * M) * hodgeStarMatrix (R := R) k) U.1 S.1 := rfl
        rw [h2, add_mul, hHMH, ← hcomm, add_comm (hodgeStarMatrix (R := R) k * M) M]
      rw [hsum, half_mul_two_cancel]
    | inr S =>
      change algebraMap ℚ R (1 / 2) *
          ∑ T, (M + hodgeStarMatrix (R := R) k * M) U.1 T *
            ((if T = S.1 then 1 else 0) - hodgeStarMatrix (R := R) k T S.1) = 0
      have hsum : ∑ T, (M + hodgeStarMatrix (R := R) k * M) U.1 T *
          ((if T = S.1 then (1 : R) else 0) - hodgeStarMatrix (R := R) k T S.1) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, sum_mul_ite_eq]
        have h2 : ∑ T, (M + hodgeStarMatrix (R := R) k * M) U.1 T *
            hodgeStarMatrix (R := R) k T S.1 =
            ((M + hodgeStarMatrix (R := R) k * M) * hodgeStarMatrix (R := R) k) U.1 S.1 := rfl
        rw [h2, add_mul, hHMH, ← hcomm, add_comm (hodgeStarMatrix (R := R) k * M) M, sub_self]
      rw [hsum, mul_zero]
  | inr U =>
    have hL : ∀ T, (eigenBasisChangeInv (R := R) k hk * M) (Sum.inr U) T =
        algebraMap ℚ R (1 / 2) * (M - hodgeStarMatrix (R := R) k * M) U.1 T :=
      fun T => (hLeft U T).2
    simp_rw [hL, mul_assoc, ← Finset.mul_sum]
    cases c2 with
    | inl S =>
      change algebraMap ℚ R (1 / 2) *
          ∑ T, (M - hodgeStarMatrix (R := R) k * M) U.1 T *
            ((if T = S.1 then 1 else 0) + hodgeStarMatrix (R := R) k T S.1) = 0
      have hsum : ∑ T, (M - hodgeStarMatrix (R := R) k * M) U.1 T *
          ((if T = S.1 then (1 : R) else 0) + hodgeStarMatrix (R := R) k T S.1) = 0 := by
        simp_rw [mul_add, Finset.sum_add_distrib, sum_mul_ite_eq]
        have h2 : ∑ T, (M - hodgeStarMatrix (R := R) k * M) U.1 T *
            hodgeStarMatrix (R := R) k T S.1 =
            ((M - hodgeStarMatrix (R := R) k * M) * hodgeStarMatrix (R := R) k) U.1 S.1 := rfl
        rw [h2, sub_mul, hHMH, ← hcomm, Matrix.sub_apply, Matrix.sub_apply]
        ring
      rw [hsum, mul_zero]
    | inr S =>
      change algebraMap ℚ R (1 / 2) *
          ∑ T, (M - hodgeStarMatrix (R := R) k * M) U.1 T *
            ((if T = S.1 then 1 else 0) - hodgeStarMatrix (R := R) k T S.1) =
        (M - hodgeStarMatrix (R := R) k * M) U.1 S.1
      have hsum : ∑ T, (M - hodgeStarMatrix (R := R) k * M) U.1 T *
          ((if T = S.1 then (1 : R) else 0) - hodgeStarMatrix (R := R) k T S.1) =
          (M - hodgeStarMatrix (R := R) k * M) U.1 S.1 +
          (M - hodgeStarMatrix (R := R) k * M) U.1 S.1 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, sum_mul_ite_eq]
        have h2 : ∑ T, (M - hodgeStarMatrix (R := R) k * M) U.1 T *
            hodgeStarMatrix (R := R) k T S.1 =
            ((M - hodgeStarMatrix (R := R) k * M) * hodgeStarMatrix (R := R) k) U.1 S.1 := rfl
        rw [h2, sub_mul, hHMH, ← hcomm, Matrix.sub_apply, Matrix.sub_apply]
        ring
      rw [hsum, half_mul_two_cancel]

private lemma eigenBasisChange_conj_star {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : 0 < k) :
    eigenBasisChangeInv (R := R) k hk * hodgeStarMatrix (R := R) k *
      eigenBasisChange (R := R) k hk = Matrix.fromBlocks 1 0 0 (-1) := by
  rw [eigenBasisChange_conj_comm k hk (hodgeStarMatrix (R := R) k) rfl,
    hodgeStar_mul_self (R := R) k]
  ext c1 c2
  cases c1 with
  | inl U =>
    cases c2 with
    | inl S =>
      change (hodgeStarMatrix (R := R) k + 1) U.1 S.1 = (1 : Matrix _ _ R) U S
      rw [Matrix.add_apply, hodgeStar_half_eq_zero, zero_add, Matrix.one_apply, Matrix.one_apply]
      by_cases h : U = S
      · subst h; simp
      · have hne : U.1 ≠ S.1 := fun hc => h (Subtype.ext hc)
        simp [h, hne]
    | inr S => rfl
  | inr U =>
    cases c2 with
    | inl S => rfl
    | inr S =>
      change (hodgeStarMatrix (R := R) k - 1) U.1 S.1 = (-1 : Matrix _ _ R) U S
      rw [Matrix.sub_apply, hodgeStar_half_eq_zero, zero_sub, Matrix.neg_apply,
        Matrix.one_apply, Matrix.one_apply]
      by_cases h : U = S
      · subst h; simp
      · have hne : U.1 ≠ S.1 := fun hc => h (Subtype.ext hc)
        simp [h, hne]

private lemma eigenBasisChange_conj_extDeriv {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : 0 < k) {Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R}
    (hΩ : Ω.transpose = -Ω) :
    eigenBasisChangeInv (R := R) k hk * extDerivMatrix Ω (2 * k) *
      eigenBasisChange (R := R) k hk =
      Matrix.fromBlocks (selfDualMatrix k hk Ω) 0 0 (antiSelfDualMatrix k hk Ω) := by
  exact eigenBasisChange_conj_comm k hk (extDerivMatrix Ω (2 * k))
    (hodgeStar_comm_extDeriv k hΩ)

private lemma selfDualMatrix_transpose {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : 0 < k) {Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R}
    (hΩ : Ω.transpose = -Ω) :
    (selfDualMatrix k hk Ω).transpose = -selfDualMatrix k hk Ω := by
  have hM := extDerivMatrix_transpose hΩ (2 * k)
  have hH := hodgeStar_transpose (R := R) k
  have hcomm := hodgeStar_comm_extDeriv k hΩ
  have h1 : (extDerivMatrix Ω (2 * k) +
      hodgeStarMatrix (R := R) k * extDerivMatrix Ω (2 * k)).transpose =
      -(extDerivMatrix Ω (2 * k) + hodgeStarMatrix (R := R) k * extDerivMatrix Ω (2 * k)) := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, hM, hH, Matrix.neg_mul, ← hcomm, neg_add]
  ext U S
  have h2 := congr_fun (congr_fun h1 U.1) S.1
  simpa [selfDualMatrix, Matrix.transpose_apply, Matrix.neg_apply] using h2

private lemma antiSelfDualMatrix_transpose {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : 0 < k) {Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R}
    (hΩ : Ω.transpose = -Ω) :
    (antiSelfDualMatrix k hk Ω).transpose = -antiSelfDualMatrix k hk Ω := by
  have hM := extDerivMatrix_transpose hΩ (2 * k)
  have hH := hodgeStar_transpose (R := R) k
  have hcomm := hodgeStar_comm_extDeriv k hΩ
  have h1 : (extDerivMatrix Ω (2 * k) -
      hodgeStarMatrix (R := R) k * extDerivMatrix Ω (2 * k)).transpose =
      -(extDerivMatrix Ω (2 * k) - hodgeStarMatrix (R := R) k * extDerivMatrix Ω (2 * k)) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, hM, hH, Matrix.neg_mul, ← hcomm,
      neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg]
  ext U S
  have h2 := congr_fun (congr_fun h1 U.1) S.1
  simpa [antiSelfDualMatrix, Matrix.transpose_apply, Matrix.neg_apply] using h2

private lemma det_conj_equiv {S : Type*} [CommRing S] {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (P : Matrix α β S) (Q : Matrix β α S) (M : Matrix β β S)
    (hPQ : P * Q = 1) :
    (P * M * Q).det = M.det := by
  let P' : Matrix β β S := P.submatrix e.symm id
  let Q' : Matrix β β S := Q.submatrix id e.symm
  have hre : Matrix.reindex e e (P * M * Q) = P' * M * Q' := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, P', Q', id]
  have hP'Q' : P' * Q' = 1 := by
    ext i j
    have h := congr_fun (congr_fun hPQ (e.symm i)) (e.symm j)
    simp only [Matrix.mul_apply, Matrix.one_apply, P', Q', Matrix.submatrix_apply, id] at h ⊢
    rw [h]
    simp
  rw [← Matrix.det_reindex_self e (P * M * Q), hre, Matrix.det_mul, Matrix.det_mul,
    mul_comm (P'.det * M.det) Q'.det, ← mul_assoc, mul_comm Q'.det P'.det,
    ← Matrix.det_mul, hP'Q', Matrix.det_one, one_mul]

private lemma pontryaginPoly_split {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : 0 < k) {Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R}
    (hΩ : Ω.transpose = -Ω) :
    pontryaginPoly (selfDualMatrix k hk Ω) * pontryaginPoly (antiSelfDualMatrix k hk Ω) =
      pontryaginPoly (extDerivMatrix Ω (2 * k)) := by
  set C := (eigenBasisChange (R := R) k hk).map Polynomial.C
  set Ci := (eigenBasisChangeInv (R := R) k hk).map Polynomial.C
  have hCiC : Ci * C = 1 := by
    rw [← Matrix.map_mul, eigenBasisChangeInv_mul]
    exact Matrix.map_one Polynomial.C (map_zero _) (map_one _)
  have hconj : Ci * ((1 : Matrix _ _ (Polynomial R)) +
      (Polynomial.X : Polynomial R) • (extDerivMatrix Ω (2 * k)).map Polynomial.C) * C =
      Matrix.fromBlocks
        ((1 : Matrix _ _ (Polynomial R)) +
          (Polynomial.X : Polynomial R) • (selfDualMatrix k hk Ω).map Polynomial.C)
        0 0
        ((1 : Matrix _ _ (Polynomial R)) +
          (Polynomial.X : Polynomial R) • (antiSelfDualMatrix k hk Ω).map Polynomial.C) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hCiC, Matrix.mul_smul, Matrix.smul_mul]
    have hMconj : Ci * (extDerivMatrix Ω (2 * k)).map Polynomial.C * C =
        (Matrix.fromBlocks (selfDualMatrix k hk Ω) 0 0 (antiSelfDualMatrix k hk Ω)).map
          Polynomial.C := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, eigenBasisChange_conj_extDeriv k hk hΩ]
    rw [hMconj, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
    ext c1 c2
    cases c1 <;> cases c2 <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  have hdet := congr_arg Matrix.det hconj
  rw [Matrix.det_fromBlocks_zero₂₁] at hdet
  have hdet_conj : (Ci * ((1 : Matrix _ _ (Polynomial R)) +
      (Polynomial.X : Polynomial R) • (extDerivMatrix Ω (2 * k)).map Polynomial.C) * C).det =
      pontryaginPoly (extDerivMatrix Ω (2 * k)) :=
    det_conj_equiv (halfSumEquiv k hk) Ci C _ hCiC
  exact hdet.symm.trans hdet_conj

private lemma trace_selfDual_sub_antiSelfDual {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : 0 < k) {Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R}
    (hΩ : Ω.transpose = -Ω) (m : ℕ) :
    Matrix.trace (selfDualMatrix k hk Ω ^ m) - Matrix.trace (antiSelfDualMatrix k hk Ω ^ m) =
      Matrix.trace (hodgeStarMatrix (R := R) k * extDerivMatrix Ω (2 * k) ^ m) := by
  set C := eigenBasisChange (R := R) k hk
  set Ci := eigenBasisChangeInv (R := R) k hk
  set M := extDerivMatrix Ω (2 * k)
  set H := hodgeStarMatrix (R := R) k
  set Ap := selfDualMatrix k hk Ω
  set Am := antiSelfDualMatrix k hk Ω
  have hCiC : Ci * C = 1 := eigenBasisChangeInv_mul k hk
  have hCCi : C * Ci = 1 := eigenBasisChange_mul_inv k hk
  have haux : ∀ X Y : Matrix (BasisForm (4 * k) (2 * k)) (BasisForm (4 * k) (2 * k)) R,
      (Ci * X * C) * (Ci * Y * C) = Ci * (X * Y) * C := fun X Y => by
    calc (Ci * X * C) * (Ci * Y * C)
        = (Ci * X) * (C * (Ci * Y * C)) := Matrix.mul_assoc _ _ _
      _ = (Ci * X) * ((C * Ci) * (Y * C)) := by
          rw [Matrix.mul_assoc Ci Y C, ← Matrix.mul_assoc C Ci (Y * C)]
      _ = (Ci * X) * (Y * C) := by rw [hCCi, Matrix.one_mul]
      _ = Ci * (X * Y) * C := by rw [← Matrix.mul_assoc, Matrix.mul_assoc Ci X Y]
  have hMp : ∀ r : ℕ, Ci * M ^ r * C = Matrix.fromBlocks (Ap ^ r) 0 0 (Am ^ r) := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, Matrix.mul_one, hCiC, ← Matrix.fromBlocks_one]
    | succ r ih =>
      calc Ci * M ^ (r + 1) * C
          = (Ci * M ^ r * C) * (Ci * M * C) := by rw [haux, pow_succ]
        _ = Matrix.fromBlocks (Ap ^ r) 0 0 (Am ^ r) * Matrix.fromBlocks Ap 0 0 Am := by
            rw [ih, eigenBasisChange_conj_extDeriv k hk hΩ]
        _ = Matrix.fromBlocks (Ap ^ (r + 1)) 0 0 (Am ^ (r + 1)) := by
            simp [Matrix.fromBlocks_multiply, pow_succ]
  have hHM : Ci * (H * M ^ m) * C = Matrix.fromBlocks (Ap ^ m) 0 0 (-(Am ^ m)) := by
    calc Ci * (H * M ^ m) * C
        = (Ci * H * C) * (Ci * M ^ m * C) := (haux H (M ^ m)).symm
      _ = Matrix.fromBlocks 1 0 0 (-1) * Matrix.fromBlocks (Ap ^ m) 0 0 (Am ^ m) := by
          rw [eigenBasisChange_conj_star k hk, hMp m]
      _ = Matrix.fromBlocks (Ap ^ m) 0 0 (-(Am ^ m)) := by
          simp [Matrix.fromBlocks_multiply]
  have htr : Matrix.trace (Ci * (H * M ^ m) * C) = Matrix.trace (H * M ^ m) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hCCi, Matrix.one_mul]
  rw [← htr, hHM]
  unfold Matrix.trace
  simp [Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks, sub_eq_add_neg]

/-! ### Section 2: Newton's identities for `pontryaginPoly` -/

private lemma pontryaginPoly_coeff_zero {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    (pontryaginPoly A).coeff 0 = 1 := by
  have h := Polynomial.coeff_zero_eq_eval_zero (pontryaginPoly A)
  rw [h]
  unfold pontryaginPoly
  have hev : (Polynomial.evalRingHom (0 : R))
      ((1 : Matrix ι ι (Polynomial R)) +
        (Polynomial.X : Polynomial R) • A.map Polynomial.C).det =
      (((1 : Matrix ι ι (Polynomial R)) +
        (Polynomial.X : Polynomial R) • A.map Polynomial.C).map
          (Polynomial.evalRingHom (0 : R))).det :=
    RingHom.map_det (Polynomial.evalRingHom (0 : R)) _
  change (Polynomial.evalRingHom (0 : R)) _ = 1
  rw [hev]
  have hmat : (((1 : Matrix ι ι (Polynomial R)) +
      (Polynomial.X : Polynomial R) • A.map Polynomial.C).map
        (Polynomial.evalRingHom (0 : R))) = 1 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Polynomial.coe_evalRingHom]
    split_ifs <;> simp
  rw [hmat, Matrix.det_one]

private lemma derivative_pontryaginPoly {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    (pontryaginPoly A).derivative =
      Matrix.trace (A.map Polynomial.C *
        Matrix.adjugate ((1 : Matrix ι ι (Polynomial R)) +
          (Polynomial.X : Polynomial R) • A.map Polynomial.C)) := by
  set M : Matrix ι ι (Polynomial R) :=
    (1 : Matrix ι ι (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C
  have hderivM : ∀ i j : ι, (M i j).derivative = Polynomial.C (A i j) := by
    intro i j
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.derivative_C, one_mul, mul_zero, add_zero]
    have h1 : ((1 : Matrix ι ι (Polynomial R)) i j).derivative = 0 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    rw [h1, zero_add]
  unfold pontryaginPoly
  change Polynomial.derivative M.det = _
  rw [← Matrix.det_transpose, Matrix.det_apply', Polynomial.derivative_sum]
  have hterm : ∀ σ : Equiv.Perm ι,
      Polynomial.derivative ((Equiv.Perm.sign σ : Polynomial R) * ∏ i : ι, M.transpose (σ i) i) =
      ∑ j : ι, (Equiv.Perm.sign σ : Polynomial R) *
        ((∏ i ∈ Finset.univ.erase j, M i (σ i)) * Polynomial.C (A j (σ j))) := by
    intro σ
    have hMtr : ∀ i, M.transpose (σ i) i = M i (σ i) := fun _ => rfl
    simp_rw [hMtr]
    rw [Polynomial.derivative_mul]
    have hds : Polynomial.derivative (Equiv.Perm.sign σ : Polynomial R) = 0 := by
      rw [show (Equiv.Perm.sign σ : Polynomial R) =
        Polynomial.C (Equiv.Perm.sign σ : R) by simp, Polynomial.derivative_C]
    rw [hds, zero_mul, zero_add, Polynomial.derivative_prod_finset, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hderivM j (σ j)]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
  rw [Finset.sum_comm]
  unfold Matrix.trace
  simp only [Matrix.diag]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_apply]
  have hrow : ∀ k : ι,
      Matrix.adjugate M k j =
        ∑ σ : Equiv.Perm ι,
          if σ j = k then
            (Equiv.Perm.sign σ : Polynomial R) * ∏ i ∈ Finset.univ.erase j, M i (σ i)
          else 0 := by
    intro k
    rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have htr_upd : ∀ i, (M.updateRow j (Pi.single k 1)).transpose (σ i) i =
        (M.updateRow j (Pi.single k 1)) i (σ i) := fun _ => rfl
    simp_rw [htr_upd]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (M.updateRow j (Pi.single k 1)) i (σ i))
      (Finset.mem_univ j)]
    have hself : (M.updateRow j (Pi.single k 1)) j (σ j) =
        Pi.single (M := fun _ => Polynomial R) k 1 (σ j) := by
      rw [Matrix.updateRow_self]
    rw [hself]
    have hprod : ∏ i ∈ Finset.univ.erase j, (M.updateRow j (Pi.single k 1)) i (σ i) =
        ∏ i ∈ Finset.univ.erase j, M i (σ i) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi)]
    rw [hprod]
    by_cases h : σ j = k
    · rw [if_pos h, h, Pi.single_eq_same, one_mul]
    · rw [if_neg h, Pi.single_eq_of_ne h, zero_mul, mul_zero]
  simp_rw [Matrix.map_apply, hrow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.sum_eq_single (σ j)]
  · rw [if_pos rfl]; ring
  · intro k _ hk; rw [if_neg (Ne.symm hk), mul_zero]
  · intro h; exact absurd (mem_univ _) h

private lemma adjugate_coeff_rec {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (m : ℕ) :
    (Matrix.adjugate ((1 : Matrix ι ι (Polynomial R)) +
      (Polynomial.X : Polynomial R) • A.map Polynomial.C)).map (fun p => p.coeff m) =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : R) ^ j * (pontryaginPoly A).coeff (m - j)) • A ^ j := by
  set M : Matrix ι ι (Polynomial R) :=
    (1 : Matrix ι ι (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C
  set B : ℕ → Matrix ι ι R := fun r => (Matrix.adjugate M).map (fun p => p.coeff r)
  have hmul : M * Matrix.adjugate M = pontryaginPoly A • (1 : Matrix ι ι (Polynomial R)) :=
    Matrix.mul_adjugate M
  have hB0 : B 0 = 1 := by
    ext i j
    have h := congr_arg (fun p : Polynomial R => p.coeff 0)
      (congr_fun (congr_fun hmul i) j)
    simp only [M, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, Polynomial.coeff_add,
      Polynomial.finsetSum_coeff] at h
    have hL : ∑ x, ((1 : Matrix ι ι (Polynomial R)) i x * Matrix.adjugate M x j).coeff 0 =
        B 0 i j := by
      rw [Finset.sum_eq_single i]
      · simp [B]
      · intro x _ hx; simp [Ne.symm hx]
      · intro hc; exact absurd (mem_univ _) hc
    have hX : ∑ x, (Polynomial.X * Polynomial.C (A i x) * Matrix.adjugate M x j).coeff 0 = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      rw [mul_assoc, Polynomial.coeff_X_mul_zero]
    rw [hL, hX, add_zero] at h
    rw [h, Matrix.one_apply, Matrix.one_apply]
    split_ifs with hij
    · simp [pontryaginPoly_coeff_zero]
    · simp
  have hBsucc : ∀ r : ℕ, B (r + 1) + A * B r = (pontryaginPoly A).coeff (r + 1) • 1 := by
    intro r
    ext i j
    have h := congr_arg (fun p : Polynomial R => p.coeff (r + 1))
      (congr_fun (congr_fun hmul i) j)
    simp only [M, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, Polynomial.coeff_add,
      Polynomial.finsetSum_coeff] at h
    have hL : ∑ x, ((1 : Matrix ι ι (Polynomial R)) i x * Matrix.adjugate M x j).coeff (r + 1) =
        B (r + 1) i j := by
      rw [Finset.sum_eq_single i]
      · simp [B]
      · intro x _ hx; simp [Ne.symm hx]
      · intro hc; exact absurd (mem_univ _) hc
    have hX : ∑ x, (Polynomial.X * Polynomial.C (A i x) * Matrix.adjugate M x j).coeff (r + 1) =
        (A * B r) i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rfl
    rw [hL, hX] at h
    rw [Matrix.add_apply, h, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  change B m = _
  induction m with
  | zero =>
    simp [hB0, pontryaginPoly_coeff_zero]
  | succ r ih =>
    have hrec : B (r + 1) = (pontryaginPoly A).coeff (r + 1) • 1 - A * B r :=
      eq_sub_of_add_eq (hBsucc r)
    rw [hrec, ih, Matrix.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul, sub_eq_add_neg, add_comm]
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.mul_smul, ← neg_smul, ← pow_succ', Nat.succ_sub_succ]
    congr 1
    ring

private lemma newton_identity {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (s : ℕ) :
    ((s + 1 : ℕ) : R) * (pontryaginPoly A).coeff (s + 1) =
      ∑ j ∈ Finset.range (s + 1),
        (-1 : R) ^ j * (pontryaginPoly A).coeff (s - j) * Matrix.trace (A ^ (j + 1)) := by
  have h := congr_arg (fun p : Polynomial R => p.coeff s) (derivative_pontryaginPoly A)
  rw [Polynomial.coeff_derivative, mul_comm] at h
  push_cast
  rw [h]
  set M : Matrix ι ι (Polynomial R) :=
    (1 : Matrix ι ι (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C
  have htr : (Matrix.trace (A.map Polynomial.C * Matrix.adjugate M)).coeff s =
      Matrix.trace (A * (Matrix.adjugate M).map (fun p => p.coeff s)) := by
    unfold Matrix.trace
    simp only [Matrix.diag, Polynomial.finsetSum_coeff, Matrix.mul_apply, Matrix.map_apply,
      Polynomial.coeff_C_mul]
  rw [htr, adjugate_coeff_rec A s, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← pow_succ']

private lemma coeff_eval₂_neg_X {R : Type*} [CommRing R] (p : Polynomial R) (n : ℕ) :
    (Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X) p).coeff n =
      (-1 : R) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial k a =>
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    have hnegX : (-Polynomial.X : Polynomial R) = Polynomial.C (-1 : R) * Polynomial.X := by
      simp
    rw [hnegX, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hkn : k = n
    · subst hkn; simp [mul_comm]
    · have hnk : n ≠ k := Ne.symm hkn
      simp [hkn, hnk]

private lemma pontryaginPoly_odd_coeff_zero {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} (hA : A.transpose = -A) (m : ℕ) :
    (pontryaginPoly A).coeff (2 * m + 1) = 0 := by
  set φ : Polynomial R →+* Polynomial R := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)
  have hcomp : φ (pontryaginPoly A) = pontryaginPoly A := by
    unfold pontryaginPoly
    rw [RingHom.map_det φ]
    have hmat : (((1 : Matrix ι ι (Polynomial R)) +
        (Polynomial.X : Polynomial R) • A.map Polynomial.C).map φ) =
        ((1 : Matrix ι ι (Polynomial R)) +
          (Polynomial.X : Polynomial R) • A.map Polynomial.C).transpose := by
      ext i j
      simp only [φ, Matrix.map_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, Polynomial.coe_eval₂RingHom]
      rw [skew_apply hA i j]
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp [h, h']
    change (((1 : Matrix ι ι (Polynomial R)) +
      (Polynomial.X : Polynomial R) • A.map Polynomial.C).map φ).det = _
    rw [hmat, Matrix.det_transpose]
  have hcoeff := congr_arg (fun p : Polynomial R => p.coeff (2 * m + 1)) hcomp
  rw [coeff_eval₂_neg_X] at hcoeff
  have hodd : (-1 : R) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hodd, neg_one_mul] at hcoeff
  exact mul_two_eq_zero_iff _ hcoeff.symm

private lemma pontryaginClass_rec {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} (hA : A.transpose = -A) {m : ℕ}
    (hm : 0 < m) :
    ((2 * m : ℕ) : R) * pontryaginClass A m =
      -∑ j ∈ Finset.Icc 1 m, pontryaginClass A (m - j) * Matrix.trace (A ^ (2 * j)) := by
  have hnewt := newton_identity A (2 * m - 1)
  have h2m : 2 * m - 1 + 1 = 2 * m := by omega
  rw [h2m] at hnewt
  change ((2 * m : ℕ) : R) * (pontryaginPoly A).coeff (2 * m) = _
  rw [hnewt]
  -- Split range (2 * m) into odd indices (j = 2*r - 1) and even indices (j = 2*r)
  -- For even j = 2*r, 2*m - 1 - 2*r = 2*(m - 1 - r) + 1 is odd, so coeff = 0!
  -- For odd j = 2*r - 1 (r ∈ Icc 1 m), (-1)^(2*r - 1) = -1, s - j = 2*(m - r), j + 1 = 2*r!
  rw [← Finset.sum_neg_distrib]
  have hfilt : ∑ j ∈ Finset.range (2 * m),
      (-1 : R) ^ j * (pontryaginPoly A).coeff (2 * m - 1 - j) * Matrix.trace (A ^ (j + 1)) =
      ∑ j ∈ (Finset.range (2 * m)).filter (fun j => j % 2 = 1),
      (-1 : R) ^ j * (pontryaginPoly A).coeff (2 * m - 1 - j) * Matrix.trace (A ^ (j + 1)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun j hj hnot => ?_)
    have hjlt : j < 2 * m := mem_range.mp hj
    simp only [mem_filter, hj, true_and] at hnot
    have hev : j % 2 = 0 := by omega
    have hsub : 2 * m - 1 - j = 2 * ((2 * m - 1 - j) / 2) + 1 := by omega
    rw [hsub, pontryaginPoly_odd_coeff_zero hA, mul_zero, zero_mul]
  rw [hfilt]
  symm
  refine Finset.sum_nbij (fun r => 2 * r - 1) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_Icc, mem_filter, mem_range] at hr ⊢
    omega
  · intro r1 hr1 r2 hr2 h
    simp only [mem_coe, mem_Icc] at hr1 hr2
    dsimp only at h
    omega
  · intro j hj
    rw [mem_coe, mem_filter, mem_range] at hj
    rw [Set.mem_image]
    refine ⟨(j + 1) / 2, ?_, by omega⟩
    rw [mem_coe, mem_Icc]
    omega
  · intro r hr
    simp only [mem_Icc] at hr
    have h1 : 2 * r - 1 + 1 = 2 * r := by omega
    have h2 : 2 * m - 1 - (2 * r - 1) = 2 * (m - r) := by omega
    have hneg : (-1 : R) ^ (2 * r - 1) = -1 := by
      have : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
      rw [this, pow_succ, pow_mul]; norm_num
    rw [h1, h2, hneg]
    unfold pontryaginClass
    ring

private lemma pontryaginClass_zero {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    pontryaginClass A 0 = 1 := by
  unfold pontryaginClass
  rw [mul_zero, pontryaginPoly_coeff_zero]

private lemma pontryaginClass_one {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} (hA : A.transpose = -A) :
    (2 : R) * pontryaginClass A 1 = -Matrix.trace (A ^ 2) := by
  have h := pontryaginClass_rec hA (m := 1) (by decide)
  simpa [pontryaginClass_zero] using h

private lemma pontryaginClass_two {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} (hA : A.transpose = -A) :
    (8 : R) * pontryaginClass A 2 = (Matrix.trace (A ^ 2)) ^ 2 - 2 * Matrix.trace (A ^ 4) := by
  have h2 := pontryaginClass_rec hA (m := 2) (by decide)
  have h1 := pontryaginClass_one hA
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc] at h2
  simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.sub_self,
    show 2 - 1 = 1 from rfl, pontryaginClass_zero, one_mul,
    show 2 * 2 = 4 from rfl, show 2 * 1 = 2 from rfl, Nat.cast_ofNat] at h2
  calc (8 : R) * pontryaginClass A 2
      = 2 * ((4 : R) * pontryaginClass A 2) := by ring
    _ = 2 * -(pontryaginClass A 1 * Matrix.trace (A ^ 2) + Matrix.trace (A ^ 4)) := by rw [h2]
    _ = -(2 * pontryaginClass A 1) * Matrix.trace (A ^ 2) - 2 * Matrix.trace (A ^ 4) := by ring
    _ = -(-Matrix.trace (A ^ 2)) * Matrix.trace (A ^ 2) - 2 * Matrix.trace (A ^ 4) := by rw [h1]
    _ = (Matrix.trace (A ^ 2)) ^ 2 - 2 * Matrix.trace (A ^ 4) := by ring

private lemma pontryaginClass_eq_of_trace_eq {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R}
    (hA : A.transpose = -A) (hB : B.transpose = -B) (k : ℕ)
    (htr : ∀ j, 1 ≤ j → j < k → Matrix.trace (A ^ (2 * j)) = Matrix.trace (B ^ (2 * j))) :
    (∀ m < k, pontryaginClass A m = pontryaginClass B m) ∧
    ((2 * k : ℕ) : R) * (pontryaginClass A k - pontryaginClass B k) =
      -(Matrix.trace (A ^ (2 * k)) - Matrix.trace (B ^ (2 * k))) := by
  have hlt : ∀ m < k, pontryaginClass A m = pontryaginClass B m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hmk
      by_cases hm0 : m = 0
      · subst hm0; rw [pontryaginClass_zero, pontryaginClass_zero]
      · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
        apply eq_of_nat_mul_eq (R := R) (m := 2 * m) (by omega)
        rw [pontryaginClass_rec hA hpos, pontryaginClass_rec hB hpos]
        congr 1
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [mem_Icc] at hj
        rw [ih (m - j) (by omega) (by omega), htr j hj.1 (by omega)]
  refine ⟨hlt, ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; simp [pontryaginClass_zero]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    rw [mul_sub, pontryaginClass_rec hA hkpos, pontryaginClass_rec hB hkpos]
    have hsplit : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
      ext j; simp only [mem_Icc, mem_insert, mem_Ico]; omega
    have hnot : k ∉ Finset.Ico 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
    have hsame : ∑ j ∈ Finset.Ico 1 k,
        pontryaginClass A (k - j) * Matrix.trace (A ^ (2 * j)) =
        ∑ j ∈ Finset.Ico 1 k,
        pontryaginClass B (k - j) * Matrix.trace (B ^ (2 * j)) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [mem_Ico] at hj
      rw [hlt (k - j) (by omega), htr j hj.1 hj.2]
    rw [hsame, Nat.sub_self, pontryaginClass_zero, pontryaginClass_zero, one_mul, one_mul]
    ring

/-! ### Section 3: Master exterior-derivation power formula -/

private lemma sign_eq_signAux {n : ℕ} (f : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign f = Equiv.Perm.signAux f := by
  induction f using Equiv.Perm.swap_induction_on with
  | one => simp [Equiv.Perm.signAux_one]
  | swap_mul f x y hxy ih =>
    rw [map_mul, Equiv.Perm.sign_swap hxy, Equiv.Perm.signAux_mul, Equiv.Perm.signAux_swap hxy, ih]

private lemma signAux_eq_neg_one_pow {n : ℕ} (f : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign f : ℤ)) =
      (-1 : ℤ) ^ ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n => p.2 < p.1 ∧ f p.1 < f p.2)).card := by
  rw [sign_eq_signAux]
  unfold Equiv.Perm.signAux
  have hprod : ((∏ a ∈ Equiv.Perm.finPairsLT n,
      if f a.1 ≤ f a.2 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) =
      ∏ a ∈ Equiv.Perm.finPairsLT n,
        if f a.1 < f a.2 then (-1 : ℤ) else 1 := by
    change Units.coeHom ℤ (∏ a ∈ Equiv.Perm.finPairsLT n, _) = _
    rw [map_prod (Units.coeHom ℤ)]
    refine Finset.prod_congr rfl (fun a ha => ?_)
    have hlt : a.2 < a.1 := Equiv.Perm.mem_finPairsLT.mp ha
    have hne : f a.1 ≠ f a.2 := fun h => ne_of_gt hlt (f.injective h)
    have hiff : f a.1 ≤ f a.2 ↔ f a.1 < f a.2 := le_iff_lt_or_eq.trans (by simp [hne])
    by_cases h1 : f a.1 ≤ f a.2
    · rw [if_pos h1, if_pos (hiff.mp h1)]; rfl
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]; rfl
  rw [hprod]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  refine Finset.card_nbij (fun a : Σ _ : Fin n, Fin n => (a.1, a.2)) ?_ ?_ ?_
  · intro a ha
    rw [mem_coe, mem_filter] at ha ⊢
    exact ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, Equiv.Perm.mem_finPairsLT.mp ha.1, ha.2⟩
  · intro a1 _ a2 _ h
    rcases a1 with ⟨x1, y1⟩; rcases a2 with ⟨x2, y2⟩
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  · intro p hp
    rw [mem_coe, mem_filter] at hp
    rw [Set.mem_image]
    refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
    rw [mem_coe, mem_filter]
    exact ⟨Equiv.Perm.mem_finPairsLT.mpr hp.2.1, hp.2.2⟩

private lemma orderIsoOfFin_val_symm {n r : ℕ} (S : BasisForm n r) {x : Fin n} (hx : x ∈ S.1) :
    (S.1.orderIsoOfFin S.2 ((S.1.orderIsoOfFin S.2).symm ⟨x, hx⟩)).1 = x :=
  congr_arg Subtype.val ((S.1.orderIsoOfFin S.2).apply_symm_apply ⟨x, hx⟩)

private def altDet {R : Type*} [CommRing R] {n r : ℕ}
    (v : Fin r → Fin n → R) (T : BasisForm n r) : R :=
  (Matrix.of (fun i j : Fin r => v j (T.1.orderIsoOfFin T.2 i).1)).det

private lemma altDet_single_of_perm {R : Type*} [CommRing R] {n r : ℕ}
    (T : BasisForm n r) (π : Equiv.Perm (Fin r)) :
    altDet (R := R) (fun j => Pi.single (M := fun _ => R) (T.1.orderIsoOfFin T.2 (π j)).1 1) T =
      (Equiv.Perm.sign π : R) := by
  unfold altDet
  have hmat : Matrix.of (fun i j : Fin r =>
      (Pi.single (M := fun _ => R) (T.1.orderIsoOfFin T.2 (π j)).1 (1 : R))
        (T.1.orderIsoOfFin T.2 i).1) =
      Matrix.of (fun i j : Fin r => if i = π j then (1 : R) else 0) := by
    ext i j
    simp only [Matrix.of_apply]
    by_cases h : i = π j
    · subst h; simp
    · have hne : (T.1.orderIsoOfFin T.2 i).1 ≠ (T.1.orderIsoOfFin T.2 (π j)).1 :=
        fun hc => h ((T.1.orderIsoOfFin T.2).injective (Subtype.ext hc))
      rw [if_neg h, Pi.single_eq_of_ne hne]
  rw [hmat, Matrix.det_apply']
  rw [Finset.sum_eq_single π]
  · simp
  · intro σ _ hσ
    have hex : ∃ j : Fin r, σ j ≠ π j := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    rcases hex with ⟨j, hj⟩
    have hzero : ∏ u : Fin r, (if σ u = π u then (1 : R) else 0) = 0 :=
      Finset.prod_eq_zero (mem_univ j) (if_neg hj)
    simp [Matrix.of_apply, hzero]
  · intro h; exact absurd (mem_univ _) h

private lemma altDet_stdBasis {R : Type*} [CommRing R] {n r : ℕ}
    (S T : BasisForm n r) :
    altDet (R := R) (fun j => Pi.single (S.1.orderIsoOfFin S.2 j).1 1) T =
      if T = S then 1 else 0 := by
  by_cases hTS : T = S
  · subst hTS
    have h := altDet_single_of_perm (R := R) T (1 : Equiv.Perm (Fin r))
    simpa using h
  · rw [if_neg hTS]
    have hnot : ∃ j : Fin r, (S.1.orderIsoOfFin S.2 j).1 ∉ T.1 := by
      by_contra hall
      push Not at hall
      have hsub : S.1 ⊆ T.1 := by
        intro x hx
        let j := (S.1.orderIsoOfFin S.2).symm ⟨x, hx⟩
        rw [← orderIsoOfFin_val_symm S hx]; exact hall j
      have heq : S.1 = T.1 := Finset.eq_of_subset_of_card_le hsub (by rw [S.2, T.2])
      exact hTS (Subtype.ext heq.symm)
    rcases hnot with ⟨j, hj⟩
    unfold altDet
    refine Matrix.det_eq_zero_of_column_eq_zero j (fun i => ?_)
    have hne : (T.1.orderIsoOfFin T.2 i).1 ≠ (S.1.orderIsoOfFin S.2 j).1 :=
      fun h => hj (h ▸ (T.1.orderIsoOfFin T.2 i).2)
    exact Pi.single_eq_of_ne hne 1

private lemma altDet_eq_sum_single {R : Type*} [CommRing R] {n r : ℕ}
    (v : Fin r → Fin n → R) (T : BasisForm n r) :
    altDet v T =
      ∑ c : Fin r → Fin n,
        (∏ j : Fin r, v j (c j)) * altDet (fun j => Pi.single (c j) 1) T := by
  unfold altDet
  simp_rw [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.sum_eq_single (fun j : Fin r => (T.1.orderIsoOfFin T.2 (σ j)).1)]
  · simp only [Pi.single_eq_same, Finset.prod_const_one]
    ring
  · intro c _ hc
    have hex : ∃ j : Fin r, (T.1.orderIsoOfFin T.2 (σ j)).1 ≠ c j := by
      by_contra hall; push Not at hall; exact hc (funext (fun j => (hall j).symm))
    rcases hex with ⟨j, hj⟩
    have hzero : ∏ u : Fin r,
        (Pi.single (M := fun _ => R) (c u) (1 : R)) (T.1.orderIsoOfFin T.2 (σ u)).1 = 0 :=
      Finset.prod_eq_zero (mem_univ j) (Pi.single_eq_of_ne (M := fun _ => R) hj 1)
    rw [hzero, mul_zero, mul_zero]
  · intro h; exact absurd (mem_univ _) h

private lemma altDet_update_mulVec_eq_sum_single {R : Type*} [CommRing R] {n r : ℕ}
    (Ω : Matrix (Fin n) (Fin n) R) (v : Fin r → Fin n → R) (j : Fin r) (T : BasisForm n r) :
    altDet (Function.update v j (Matrix.mulVec Ω (v j))) T =
      ∑ c : Fin r → Fin n,
        (∏ u : Fin r, v u (c u)) *
          altDet (Function.update (fun u => Pi.single (c u) 1) j
            (Matrix.mulVec Ω (Pi.single (c j) 1))) T := by
  unfold altDet
  simp_rw [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hsingle : ∀ (c : Fin r → Fin n),
      ∏ u : Fin r, (Function.update (fun u => Pi.single (M := fun _ => R) (c u) (1 : R)) j
        (Matrix.mulVec Ω (Pi.single (M := fun _ => R) (c j) 1))) u
          (T.1.orderIsoOfFin T.2 (σ u)).1 =
      Ω (T.1.orderIsoOfFin T.2 (σ j)).1 (c j) *
        ∏ u ∈ Finset.univ.erase j,
          (Pi.single (M := fun _ => R) (c u) (1 : R)) (T.1.orderIsoOfFin T.2 (σ u)).1 := by
    intro c
    rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl (fun u hu => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  simp_rw [hsingle]
  have hLHS : ∏ u : Fin r,
      (Function.update v j (Matrix.mulVec Ω (v j))) u (T.1.orderIsoOfFin T.2 (σ u)).1 =
      (∑ a : Fin n, Ω (T.1.orderIsoOfFin T.2 (σ j)).1 a * v j a) *
        ∏ u ∈ Finset.univ.erase j, v u (T.1.orderIsoOfFin T.2 (σ u)).1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j)]
    congr 1
    · simp [Matrix.mulVec, dotProduct]
    · refine Finset.prod_congr rfl (fun u hu => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  rw [hLHS, Finset.sum_mul, Finset.mul_sum]
  have hRHS : ∑ c : Fin r → Fin n,
      (∏ u : Fin r, v u (c u)) *
        ((Equiv.Perm.sign σ : R) *
          (Ω (T.1.orderIsoOfFin T.2 (σ j)).1 (c j) *
            ∏ u ∈ Finset.univ.erase j,
              (Pi.single (M := fun _ => R) (c u) (1 : R)) (T.1.orderIsoOfFin T.2 (σ u)).1)) =
      ∑ c ∈ Finset.univ.image (fun a : Fin n =>
          Function.update (fun u : Fin r => (T.1.orderIsoOfFin T.2 (σ u)).1) j a),
        (∏ u : Fin r, v u (c u)) *
          ((Equiv.Perm.sign σ : R) *
            (Ω (T.1.orderIsoOfFin T.2 (σ j)).1 (c j) *
              ∏ u ∈ Finset.univ.erase j,
                (Pi.single (M := fun _ => R) (c u) (1 : R)) (T.1.orderIsoOfFin T.2 (σ u)).1)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun c _ hnot => ?_)
    have hex : ∃ u ∈ Finset.univ.erase j, (T.1.orderIsoOfFin T.2 (σ u)).1 ≠ c u := by
      by_contra hall; push Not at hall
      apply hnot
      rw [mem_image]
      refine ⟨c j, mem_univ _, ?_⟩
      funext u
      by_cases huj : u = j
      · subst huj; simp
      · rw [Function.update_of_ne huj]
        exact hall u (mem_erase.mpr ⟨huj, mem_univ u⟩)
    rcases hex with ⟨u, hu, hne⟩
    have hzero : ∏ x ∈ Finset.univ.erase j,
        (Pi.single (M := fun _ => R) (c x) (1 : R)) (T.1.orderIsoOfFin T.2 (σ x)).1 = 0 :=
      Finset.prod_eq_zero hu (Pi.single_eq_of_ne (M := fun _ => R) hne 1)
    rw [hzero, mul_zero, mul_zero, mul_zero]
  rw [hRHS, Finset.sum_image]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    have h1 : ∏ u ∈ Finset.univ.erase j,
        (Pi.single (M := fun _ => R)
          (Function.update (fun x => (T.1.orderIsoOfFin T.2 (σ x)).1) j a u) (1 : R))
          (T.1.orderIsoOfFin T.2 (σ u)).1 = 1 :=
      Finset.prod_eq_one (fun u hu => by
        rw [Function.update_of_ne (ne_of_mem_erase hu), Pi.single_eq_same])
    have h2 : ∏ u : Fin r,
        v u (Function.update (fun x => (T.1.orderIsoOfFin T.2 (σ x)).1) j a u) =
        v j a * ∏ u ∈ Finset.univ.erase j, v u (T.1.orderIsoOfFin T.2 (σ u)).1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl (fun u hu => ?_)
      rw [Function.update_of_ne (ne_of_mem_erase hu)]
    rw [h1, mul_one, h2, Function.update_self]
    ring
  · intro a1 _ a2 _ heq
    have := congr_fun heq j
    simpa using this

private lemma altDet_comp_perm {R : Type*} [CommRing R] {n r : ℕ}
    (v : Fin r → Fin n → R) (π : Equiv.Perm (Fin r)) (T : BasisForm n r) :
    altDet (v ∘ π) T = (Equiv.Perm.sign π : R) * altDet v T := by
  unfold altDet
  let M : Matrix (Fin r) (Fin r) R := Matrix.of (fun i j : Fin r => v j (T.1.orderIsoOfFin T.2 i).1)
  change (M.submatrix id π).det = (Equiv.Perm.sign π : R) * M.det
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose]

private lemma altDet_single_insert_erase {R : Type*} [CommRing R] {n r : ℕ}
    (S T : BasisForm n r) (j : Fin r) (i : Fin n) :
    let s : Fin r → Fin n := fun u => (S.1.orderIsoOfFin S.2 u).1
    altDet (R := R) (fun u => Pi.single (Function.update s j i u) 1) T =
      if i = s j then (if T = S then 1 else 0)
      else if i ∈ S.1 then 0
      else if insert i (S.1.erase (s j)) = T.1 then (crossingSign S.1 i (s j) : R)
      else 0 := by
  intro s
  by_cases his : i = s j
  · subst his
    rw [if_pos rfl]
    have hupd : Function.update s j (s j) = s := Function.update_eq_self j s
    rw [hupd]
    exact altDet_stdBasis S T
  · rw [if_neg his]
    by_cases hiS : i ∈ S.1
    · rw [if_pos hiS]
      let u0 : Fin r := (S.1.orderIsoOfFin S.2).symm ⟨i, hiS⟩
      have hu0 : s u0 = i := orderIsoOfFin_val_symm S hiS
      have hne : u0 ≠ j := fun h => his (by rw [← hu0, h])
      unfold altDet
      refine Matrix.det_zero_of_column_eq hne (fun a => ?_)
      simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hne, hu0]
    · rw [if_neg hiS]
      by_cases hT : insert i (S.1.erase (s j)) = T.1
      · rw [if_pos hT]
        let c : Fin r → Fin n := Function.update s j i
        have hc_mem : ∀ u : Fin r, c u ∈ T.1 := by
          intro u
          rw [← hT, mem_insert, mem_erase]
          by_cases huj : u = j
          · subst huj; left; simp [c]
          · right
            simp only [c, Function.update_of_ne huj]
            exact ⟨fun h => huj ((S.1.orderIsoOfFin S.2).injective (Subtype.ext h)),
              (S.1.orderIsoOfFin S.2 u).2⟩
        have hc_inj : Function.Injective c := by
          intro u1 u2 heq
          by_cases h1 : u1 = j <;> by_cases h2 : u2 = j
          · exact h1.trans h2.symm
          · subst h1; exfalso
            simp only [c, Function.update_self, Function.update_of_ne h2] at heq
            exact hiS (heq ▸ (S.1.orderIsoOfFin S.2 u2).2)
          · subst h2; exfalso
            simp only [c, Function.update_self, Function.update_of_ne h1] at heq
            exact hiS (heq.symm ▸ (S.1.orderIsoOfFin S.2 u1).2)
          · simp only [c, Function.update_of_ne h1, Function.update_of_ne h2] at heq
            exact (S.1.orderIsoOfFin S.2).injective (Subtype.ext heq)
        let f : Fin r → Fin r := fun u => (T.1.orderIsoOfFin T.2).symm ⟨c u, hc_mem u⟩
        have hf_inj : Function.Injective f := fun u1 u2 h =>
          hc_inj (congr_arg Subtype.val ((T.1.orderIsoOfFin T.2).symm.injective h))
        let π : Equiv.Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        have hπ : ∀ u : Fin r, (T.1.orderIsoOfFin T.2 (π u)).1 = c u :=
          fun u => orderIsoOfFin_val_symm T (hc_mem u)
        have heq_det : altDet (R := R) (fun u => Pi.single (c u) 1) T =
            (Equiv.Perm.sign π : R) := by
          have := altDet_single_of_perm (R := R) T π
          simpa [hπ] using this
        rw [heq_det]
        have hsgn : (Equiv.Perm.sign π : ℤ) = crossingSign S.1 i (s j) := by
          rw [signAux_eq_neg_one_pow]
          unfold crossingSign
          congr 1
          have hcard_eq :
              ((Finset.univ ×ˢ Finset.univ).filter
                (fun p : Fin r × Fin r => p.2 < p.1 ∧ π p.1 < π p.2)).card =
              (S.1.filter (fun u => min i (s j) < u ∧ u < max i (s j))).card := by
            have hlt_iff : ∀ a b : Fin r, π a < π b ↔ c a < c b := by
              intro a b
              have h1 : π a < π b ↔ T.1.orderIsoOfFin T.2 (π a) < T.1.orderIsoOfFin T.2 (π b) :=
                (T.1.orderIsoOfFin T.2).lt_iff_lt.symm
              rw [h1, Subtype.mk_lt_mk, hπ a, hπ b]
            refine Finset.card_nbij
              (fun p : Fin r × Fin r => if p.1 = j then s p.2 else s p.1) ?_ ?_ ?_
            · intro p hp
              rw [mem_coe, mem_filter] at hp
              have hlt : p.2 < p.1 := hp.2.1
              have hinv : c p.1 < c p.2 := (hlt_iff p.1 p.2).mp hp.2.2
              rw [mem_coe, mem_filter]
              dsimp only
              by_cases h1 : p.1 = j
              · rw [if_pos h1]
                have h2 : p.2 ≠ j := ne_of_lt (h1 ▸ hlt)
                simp only [c, h1, Function.update_self, Function.update_of_ne h2] at hinv
                have hs2j : s p.2 < s j :=
                  (S.1.orderIsoOfFin S.2).strictMono (h1 ▸ hlt)
                have hij : i < s j := lt_trans hinv hs2j
                exact ⟨(S.1.orderIsoOfFin S.2 p.2).2,
                  by rw [min_eq_left (le_of_lt hij)]; exact hinv,
                  by rw [max_eq_right (le_of_lt hij)]; exact hs2j⟩
              · rw [if_neg h1]
                have h2 : p.2 = j := by
                  by_contra h2
                  simp only [c, Function.update_of_ne h1, Function.update_of_ne h2] at hinv
                  have : s p.2 < s p.1 := (S.1.orderIsoOfFin S.2).strictMono hlt
                  exact not_lt.mpr (le_of_lt this) hinv
                simp only [c, Function.update_of_ne h1, h2, Function.update_self] at hinv
                have hsj1 : s j < s p.1 :=
                  (S.1.orderIsoOfFin S.2).strictMono (h2 ▸ hlt)
                have hji : s j < i := lt_trans hsj1 hinv
                exact ⟨(S.1.orderIsoOfFin S.2 p.1).2,
                  by rw [min_eq_right (le_of_lt hji)]; exact hsj1,
                  by rw [max_eq_left (le_of_lt hji)]; exact hinv⟩
            · intro p1 hp1 p2 hp2 heq
              rw [mem_coe, mem_filter] at hp1 hp2
              have hinv1 : c p1.1 < c p1.2 := (hlt_iff p1.1 p1.2).mp hp1.2.2
              have hinv2 : c p2.1 < c p2.2 := (hlt_iff p2.1 p2.2).mp hp2.2.2
              have hor : ∀ p : Fin r × Fin r, p.2 < p.1 → c p.1 < c p.2 →
                  (p.1 = j ∧ i < s j) ∨ (p.2 = j ∧ s j < i) := by
                intro p hlt hinv
                by_cases h1 : p.1 = j
                · left
                  have h2 : p.2 ≠ j := ne_of_lt (h1 ▸ hlt)
                  simp only [c, h1, Function.update_self, Function.update_of_ne h2] at hinv
                  exact ⟨h1, lt_trans hinv ((S.1.orderIsoOfFin S.2).strictMono (h1 ▸ hlt))⟩
                · right
                  have h2 : p.2 = j := by
                    by_contra h2
                    simp only [c, Function.update_of_ne h1, Function.update_of_ne h2] at hinv
                    exact not_lt.mpr (le_of_lt ((S.1.orderIsoOfFin S.2).strictMono hlt)) hinv
                  simp only [c, Function.update_of_ne h1, h2, Function.update_self] at hinv
                  exact ⟨h2, lt_trans ((S.1.orderIsoOfFin S.2).strictMono (h2 ▸ hlt)) hinv⟩
              rcases hor p1 hp1.2.1 hinv1 with ⟨h1, hij⟩ | ⟨h1, hji⟩
              · rcases hor p2 hp2.2.1 hinv2 with ⟨h2, _⟩ | ⟨_, hji⟩
                · simp only [h1, h2, ↓reduceIte] at heq
                  have hs := (S.1.orderIsoOfFin S.2).injective (Subtype.ext heq)
                  exact Prod.ext (h1.trans h2.symm) hs
                · exact absurd (lt_trans hij hji) (lt_irrefl _)
              · rcases hor p2 hp2.2.1 hinv2 with ⟨_, hij⟩ | ⟨h2, _⟩
                · exact absurd (lt_trans hij hji) (lt_irrefl _)
                · have hn1 : p1.1 ≠ j := ne_of_gt (h1 ▸ hp1.2.1)
                  have hn2 : p2.1 ≠ j := ne_of_gt (h2 ▸ hp2.2.1)
                  simp only [hn1, hn2, ↓reduceIte] at heq
                  have hs := (S.1.orderIsoOfFin S.2).injective (Subtype.ext heq)
                  exact Prod.ext hs (h1.trans h2.symm)
            · intro u hu
              rw [mem_coe, mem_filter] at hu
              rw [Set.mem_image]
              let a : Fin r := (S.1.orderIsoOfFin S.2).symm ⟨u, hu.1⟩
              have hsa : s a = u := orderIsoOfFin_val_symm S hu.1
              rcases lt_or_gt_of_ne his with hij | hji
              · rw [min_eq_left (le_of_lt hij)] at hu
                rw [max_eq_right (le_of_lt hij)] at hu
                have haj : a < j := (S.1.orderIsoOfFin S.2).lt_iff_lt.mp
                  (Subtype.mk_lt_mk.mpr (by
                    change s a < s j
                    rw [hsa]; exact hu.2.2))
                refine ⟨(j, a), ?_, by simp [hsa]⟩
                rw [mem_coe, mem_filter]
                refine ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, haj, (hlt_iff j a).mpr ?_⟩
                simp only [c, Function.update_self, Function.update_of_ne (ne_of_lt haj), hsa]
                exact hu.2.1
              · rw [min_eq_right (le_of_lt hji)] at hu
                rw [max_eq_left (le_of_lt hji)] at hu
                have hja : j < a := (S.1.orderIsoOfFin S.2).lt_iff_lt.mp
                  (Subtype.mk_lt_mk.mpr (by
                    change s j < s a
                    rw [hsa]; exact hu.2.1))
                refine ⟨(a, j), ?_, by simp [ne_of_gt hja, hsa]⟩
                rw [mem_coe, mem_filter]
                refine ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hja, (hlt_iff a j).mpr ?_⟩
                simp only [c, Function.update_of_ne (ne_of_gt hja), Function.update_self, hsa]
                exact hu.2.2
          rw [hcard_eq]
        simpa using congr_arg (Int.cast (R := R)) hsgn
      · rw [if_neg hT]
        have hcard_ins : (insert i (S.1.erase (s j))).card = r := by
          rw [card_insert_of_notMem (fun h => hiS (mem_of_mem_erase h)),
            card_erase_of_mem (S.1.orderIsoOfFin S.2 j).2, S.2]
          have : 0 < r := Fin.pos j
          omega
        have hex : ∃ u : Fin r, Function.update s j i u ∉ T.1 := by
          by_contra hall; push Not at hall
          have hsub : insert i (S.1.erase (s j)) ⊆ T.1 := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hxer
            · simpa using hall j
            · have hxS : x ∈ S.1 := mem_of_mem_erase hxer
              let u := (S.1.orderIsoOfFin S.2).symm ⟨x, hxS⟩
              have hsu : s u = x := orderIsoOfFin_val_symm S hxS
              have huj : u ≠ j := fun h => (mem_erase.mp hxer).1 (by rw [← hsu, h])
              simpa [Function.update_of_ne huj, hsu] using hall u
          exact hT (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_ins, T.2]))
        rcases hex with ⟨u, hu⟩
        unfold altDet
        refine Matrix.det_eq_zero_of_column_eq_zero u (fun a => ?_)
        have hne : (T.1.orderIsoOfFin T.2 a).1 ≠ Function.update s j i u :=
          fun h => hu (h ▸ (T.1.orderIsoOfFin T.2 a).2)
        exact Pi.single_eq_of_ne hne 1

private lemma extDerivMatrix_mulVec_altDet {R : Type*} [CommRing R] {n r : ℕ}
    (Ω : Matrix (Fin n) (Fin n) R) (v : Fin r → Fin n → R) (T : BasisForm n r) :
    (Matrix.mulVec (extDerivMatrix Ω r) (altDet v)) T =
      ∑ j : Fin r, altDet (Function.update v j (Matrix.mulVec Ω (v j))) T := by
  have hLHS : (Matrix.mulVec (extDerivMatrix Ω r) (altDet v)) T =
      ∑ c : Fin r → Fin n, (∏ u : Fin r, v u (c u)) *
        (Matrix.mulVec (extDerivMatrix Ω r) (altDet (fun u => Pi.single (c u) 1))) T := by
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [altDet_eq_sum_single v, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    refine Finset.sum_congr rfl (fun S _ => by ring)
  have hRHS : ∑ j : Fin r, altDet (Function.update v j (Matrix.mulVec Ω (v j))) T =
      ∑ c : Fin r → Fin n, (∏ u : Fin r, v u (c u)) *
        ∑ j : Fin r, altDet (Function.update (fun u => Pi.single (c u) 1) j
          (Matrix.mulVec Ω (Pi.single (c j) 1))) T := by
    simp_rw [altDet_update_mulVec_eq_sum_single Ω v _ T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => (Finset.mul_sum _ _ _).symm)
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  congr 1
  by_cases hinj : Function.Injective c
  · let S : BasisForm n r := ⟨Finset.univ.image c, by rw [card_image_of_injective _ hinj, card_fin]⟩
    let s : Fin r → Fin n := fun u => (S.1.orderIsoOfFin S.2 u).1
    let g : Fin r → Fin r := fun u =>
      (S.1.orderIsoOfFin S.2).symm ⟨c u, mem_image_of_mem c (mem_univ u)⟩
    have hg_inj : Function.Injective g := fun u1 u2 h =>
      hinj (congr_arg Subtype.val ((S.1.orderIsoOfFin S.2).symm.injective h))
    let π : Equiv.Perm (Fin r) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hc_eq : c = s ∘ π := funext (fun u =>
      (orderIsoOfFin_val_symm S (mem_image_of_mem c (mem_univ u))).symm)
    have hL : (Matrix.mulVec (extDerivMatrix Ω r) (altDet (fun u => Pi.single (c u) 1))) T =
        (Equiv.Perm.sign π : R) * extDerivMatrix Ω r T S := by
      simp only [Matrix.mulVec, dotProduct, hc_eq]
      have hperm : ∀ U : BasisForm n r,
          altDet (R := R) (fun u => Pi.single ((s ∘ π) u) 1) U =
            (Equiv.Perm.sign π : R) * (if U = S then 1 else 0) := by
        intro U
        have h1 := altDet_comp_perm (R := R) (fun u => Pi.single (s u) (1 : R)) π U
        have h2 := altDet_stdBasis (R := R) S U
        exact h1.trans (by rw [h2])
      simp_rw [hperm]
      rw [Finset.sum_eq_single S]
      · rw [if_pos rfl, mul_one, mul_comm]
      · intro U _ hU; rw [if_neg hU, mul_zero, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    have hR : ∑ j : Fin r,
        altDet (Function.update (fun u => Pi.single (c u) 1) j
          (Matrix.mulVec Ω (Pi.single (c j) 1))) T =
        (Equiv.Perm.sign π : R) *
          ∑ j : Fin r, altDet (Function.update (fun u => Pi.single (s u) 1) j
            (Matrix.mulVec Ω (Pi.single (s j) 1))) T := by
      rw [Finset.mul_sum]
      refine (Equiv.sum_comp π.symm (fun j => _)).symm.trans ?_
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hupd : Function.update (fun u => Pi.single (c u) (1 : R)) (π.symm j)
          (Matrix.mulVec Ω (Pi.single (c (π.symm j)) 1)) =
          (Function.update (fun u => Pi.single (s u) 1) j
            (Matrix.mulVec Ω (Pi.single (s j) 1))) ∘ π := by
        funext u
        by_cases hu : u = π.symm j
        · subst hu; simp [hc_eq]
        · have hπu : π u ≠ j := fun h => hu (by rw [← h, Equiv.symm_apply_apply])
          simp [Function.update_of_ne hu, Function.update_of_ne hπu, hc_eq]
      rw [hupd, altDet_comp_perm]
    rw [hL, hR]
    congr 1
    have hcol : ∀ j : Fin r,
        altDet (Function.update (fun u => Pi.single (s u) (1 : R)) j
          (Matrix.mulVec Ω (Pi.single (s j) 1))) T =
        ∑ i : Fin n, Ω i (s j) *
          altDet (fun u => Pi.single (Function.update s j i u) 1) T := by
      intro j
      unfold altDet
      rw [Matrix.det_apply']
      simp_rw [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j), Function.update_self]
      have hprod : ∀ i : Fin n,
          ∏ u : Fin r, (Pi.single (M := fun _ => R) (Function.update s j i u) (1 : R))
            (T.1.orderIsoOfFin T.2 (σ u)).1 =
          (Pi.single (M := fun _ => R) i (1 : R)) (T.1.orderIsoOfFin T.2 (σ j)).1 *
            ∏ u ∈ Finset.univ.erase j,
              (Pi.single (M := fun _ => R) (s u) (1 : R)) (T.1.orderIsoOfFin T.2 (σ u)).1 := by
        intro i
        rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ j), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl (fun u hu => ?_)
        rw [Function.update_of_ne (ne_of_mem_erase hu)]
      simp_rw [hprod]
      rw [Finset.sum_eq_single (T.1.orderIsoOfFin T.2 (σ j)).1]
      · have hprod_same : ∏ u ∈ Finset.univ.erase j,
            (Function.update (fun u => Pi.single (M := fun _ => R) (s u) (1 : R)) j
              (Matrix.mulVec Ω (Pi.single (M := fun _ => R) (s j) 1))) u
                (T.1.orderIsoOfFin T.2 (σ u)).1 =
            ∏ u ∈ Finset.univ.erase j,
              (Pi.single (M := fun _ => R) (s u) (1 : R)) (T.1.orderIsoOfFin T.2 (σ u)).1 :=
          Finset.prod_congr rfl (fun u hu => by rw [Function.update_of_ne (ne_of_mem_erase hu)])
        have hmv : Matrix.mulVec Ω (Pi.single (M := fun _ => R) (s j) (1 : R))
            (T.1.orderIsoOfFin T.2 (σ j)).1 = Ω (T.1.orderIsoOfFin T.2 (σ j)).1 (s j) := by
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single (s j)]
          · simp
          · intro x _ hx; rw [Pi.single_eq_of_ne hx, mul_zero]
          · intro hc; exact absurd (mem_univ _) hc
        rw [hprod_same, hmv, Pi.single_eq_same, one_mul]
        ring
      · intro i _ hi
        rw [Pi.single_eq_of_ne (M := fun _ => R) (Ne.symm hi), zero_mul, mul_zero, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    have hcol_rew : ∑ j : Fin r,
        altDet (Function.update (fun u => Pi.single (s u) (1 : R)) j
          (Matrix.mulVec Ω (Pi.single (s j) 1))) T =
        ∑ j : Fin r, ∑ i : Fin n, Ω i (s j) *
          (if i = s j then (if T = S then (1 : R) else 0)
            else if i ∈ S.1 then 0
            else if insert i (S.1.erase (s j)) = T.1 then (crossingSign S.1 i (s j) : R)
            else 0) :=
      Finset.sum_congr rfl (fun j _ => by
        rw [hcol j]
        exact Finset.sum_congr rfl (fun i _ => by rw [altDet_single_insert_erase S T j i]))
    rw [hcol_rew]
    unfold extDerivMatrix
    by_cases hTS : T = S
    · subst hTS
      rw [if_pos rfl]
      have hterm : ∀ j : Fin r,
          ∑ i : Fin n, Ω i (s j) *
            (if i = s j then (if S = S then (1 : R) else 0)
              else if i ∈ S.1 then 0
              else if insert i (S.1.erase (s j)) = S.1 then (crossingSign S.1 i (s j) : R)
              else 0) = Ω (s j) (s j) := by
        intro j
        rw [Finset.sum_eq_single (s j)]
        · simp
        · intro i _ hi
          rw [if_neg hi]
          by_cases hiS : i ∈ S.1
          · rw [if_pos hiS, mul_zero]
          · rw [if_neg hiS]
            have hne : insert i (S.1.erase (s j)) ≠ S.1 :=
              fun h => hiS (h ▸ mem_insert_self i _)
            rw [if_neg hne, mul_zero]
        · intro h; exact absurd (mem_univ _) h
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      symm
      refine Finset.sum_nbij (fun j : Fin r => s j) ?_ ?_ ?_ ?_
      · intro j _; exact (S.1.orderIsoOfFin S.2 j).2
      · intro j1 _ j2 _ h; exact (S.1.orderIsoOfFin S.2).injective (Subtype.ext h)
      · intro x hx
        rw [mem_coe] at hx; rw [Set.mem_image]
        exact ⟨(S.1.orderIsoOfFin S.2).symm ⟨x, hx⟩, mem_coe.mpr (mem_univ _),
          orderIsoOfFin_val_symm S hx⟩
      · intro _ _; rfl
    · rw [if_neg hTS]
      have hterm : ∀ j : Fin r,
          ∑ i : Fin n, Ω i (s j) *
            (if i = s j then (if T = S then (1 : R) else 0)
              else if i ∈ S.1 then 0
              else if insert i (S.1.erase (s j)) = T.1 then (crossingSign S.1 i (s j) : R)
              else 0) =
          ∑ i ∈ S.1ᶜ,
            if insert i (S.1.erase (s j)) = T.1 then
              (crossingSign S.1 i (s j) : R) * Ω i (s j)
            else 0 := by
        intro j
        rw [← Finset.sum_subset (Finset.subset_univ S.1ᶜ)]
        · refine Finset.sum_congr rfl (fun i hi => ?_)
          have hi' : i ∉ S.1 := mem_compl.mp hi
          have hne : i ≠ s j := fun h => hi' (h ▸ (S.1.orderIsoOfFin S.2 j).2)
          rw [if_neg hne, if_neg hi']
          split_ifs <;> ring
        · intro i _ hi
          have hiS : i ∈ S.1 := by simpa [mem_compl] using hi
          by_cases heq : i = s j
          · rw [if_pos heq, if_neg hTS, mul_zero]
          · rw [if_neg heq, if_pos hiS, mul_zero]
      simp_rw [hterm]
      symm
      refine Finset.sum_nbij (fun j : Fin r => s j) ?_ ?_ ?_ ?_
      · intro j _; exact (S.1.orderIsoOfFin S.2 j).2
      · intro j1 _ j2 _ h; exact (S.1.orderIsoOfFin S.2).injective (Subtype.ext h)
      · intro x hx
        rw [mem_coe] at hx; rw [Set.mem_image]
        exact ⟨(S.1.orderIsoOfFin S.2).symm ⟨x, hx⟩, mem_coe.mpr (mem_univ _),
          orderIsoOfFin_val_symm S hx⟩
      · intro _ _; rfl
  · have hex : ∃ p q : Fin r, p ≠ q ∧ c p = c q := by
      unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨p, q, hcpq, hpq⟩
      exact ⟨p, q, hpq, hcpq⟩
    rcases hex with ⟨p, q, hpq, hcpq⟩
    have hL : (Matrix.mulVec (extDerivMatrix Ω r) (altDet (fun u => Pi.single (c u) 1))) T = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero (fun S _ => ?_)
      have h0 : altDet (R := R) (fun u => Pi.single (c u) 1) S = 0 := by
        unfold altDet
        exact Matrix.det_zero_of_column_eq hpq (fun i => by simp [Matrix.of_apply, hcpq])
      rw [h0, mul_zero]
    have hR : ∑ j : Fin r,
        altDet (Function.update (fun u => Pi.single (c u) (1 : R)) j
          (Matrix.mulVec Ω (Pi.single (c j) 1))) T = 0 := by
      have hother : ∀ j : Fin r, j ≠ p → j ≠ q →
          altDet (Function.update (fun u => Pi.single (c u) (1 : R)) j
            (Matrix.mulVec Ω (Pi.single (c j) 1))) T = 0 := by
        intro j hjp hjq
        unfold altDet
        exact Matrix.det_zero_of_column_eq hpq (fun i => by
          simp only [Matrix.of_apply, Function.update_of_ne (Ne.symm hjp),
            Function.update_of_ne (Ne.symm hjq), hcpq])
      rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin r)))]
      · rw [Finset.sum_pair hpq]
        have hswap : Function.update (fun u => Pi.single (c u) (1 : R)) q
            (Matrix.mulVec Ω (Pi.single (c q) 1)) =
            (Function.update (fun u => Pi.single (c u) 1) p
              (Matrix.mulVec Ω (Pi.single (c p) 1))) ∘ Equiv.swap p q := by
          funext u
          by_cases hup : u = p
          · subst hup
            simp [Function.update_of_ne hpq, Function.update_of_ne (Ne.symm hpq),
              Equiv.swap_apply_left, hcpq]
          · by_cases huq : u = q
            · subst huq
              simp [Equiv.swap_apply_right, hcpq]
            · simp [Function.update_of_ne hup, Function.update_of_ne huq,
                Equiv.swap_apply_of_ne_of_ne hup huq]
        rw [hswap, altDet_comp_perm, Equiv.Perm.sign_swap hpq]
        simp
      · intro j _ hj
        simp only [mem_insert, mem_singleton, not_or] at hj
        exact hother j hj.1 hj.2
    rw [hL, hR]

private def finSuccFunEquiv (m r : ℕ) : (Fin (m + 1) → Fin r) ≃ Fin r × (Fin m → Fin r) where
  toFun f := (f 0, fun t => f t.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext t
    refine Fin.cases ?_ ?_ t <;> simp
  right_inv p := by
    rcases p with ⟨a, g⟩
    ext
    · simp
    · simp

private lemma extDerivMatrix_pow_mulVec_altDet {R : Type*} [CommRing R] {n r : ℕ}
    (Ω : Matrix (Fin n) (Fin n) R) (m : ℕ) (v : Fin r → Fin n → R) (T : BasisForm n r) :
    (Matrix.mulVec (extDerivMatrix Ω r ^ m) (altDet v)) T =
      ∑ f : Fin m → Fin r,
        altDet (fun j =>
          Matrix.mulVec (Ω ^ (Finset.univ.filter (fun t => f t = j)).card) (v j)) T := by
  induction m generalizing v with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec]
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin r)]
    · congr 1; funext j; simp
    · intro f _ hf; exfalso; exact hf (funext (fun t => Fin.elim0 t))
    · intro h; exact absurd (mem_univ _) h
  | succ m ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    have hstep : Matrix.mulVec (extDerivMatrix Ω r) (altDet v) =
        fun U => ∑ j : Fin r, altDet (Function.update v j (Matrix.mulVec Ω (v j))) U :=
      funext (extDerivMatrix_mulVec_altDet Ω v)
    rw [hstep]
    have hlin : (Matrix.mulVec (extDerivMatrix Ω r ^ m)
        (fun U => ∑ j : Fin r, altDet (Function.update v j (Matrix.mulVec Ω (v j))) U)) T =
        ∑ j : Fin r, (Matrix.mulVec (extDerivMatrix Ω r ^ m)
          (altDet (Function.update v j (Matrix.mulVec Ω (v j))))) T := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hlin]
    simp_rw [ih]
    rw [← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv (finSuccFunEquiv m r) _ _ (fun f => ?_)
    have h1 : (finSuccFunEquiv m r f).1 = f 0 := rfl
    have h2 : (finSuccFunEquiv m r f).2 = fun t => f t.succ := rfl
    rw [h1, h2]
    congr 1
    funext u
    have hcard : (Finset.univ.filter (fun t : Fin (m + 1) => f t = u)).card =
        (Finset.univ.filter (fun t : Fin m => f t.succ = u)).card +
          (if f 0 = u then 1 else 0) := by
      rw [Fin.card_filter_univ_succ]
      split_ifs <;> omega
    rw [hcard]
    by_cases h0 : f 0 = u
    · subst h0
      simp only [↓reduceIte, Function.update_self, pow_succ, Matrix.mulVec_mulVec]
    · simp only [h0, ↓reduceIte, add_zero, Function.update_of_ne (Ne.symm h0)]

private lemma extDerivMatrix_pow_apply {R : Type*} [CommRing R] {n r : ℕ}
    (Ω : Matrix (Fin n) (Fin n) R) (m : ℕ) (T S : BasisForm n r) :
    (extDerivMatrix Ω r ^ m) T S =
      ∑ f : Fin m → Fin r,
        (Matrix.of (fun i j : Fin r =>
          (Ω ^ (Finset.univ.filter (fun t => f t = j)).card)
            (T.1.orderIsoOfFin T.2 i).1 (S.1.orderIsoOfFin S.2 j).1)).det := by
  have h := extDerivMatrix_pow_mulVec_altDet Ω m
    (fun j => Pi.single (S.1.orderIsoOfFin S.2 j).1 (1 : R)) T
  have hL : (Matrix.mulVec (extDerivMatrix Ω r ^ m)
      (altDet (fun j => Pi.single (S.1.orderIsoOfFin S.2 j).1 (1 : R)))) T =
      (extDerivMatrix Ω r ^ m) T S := by
    simp only [Matrix.mulVec, dotProduct, altDet_stdBasis]
    rw [Finset.sum_eq_single S]
    · simp
    · intro U _ hU; simp [hU]
    · intro hc; exact absurd (mem_univ _) hc
  rw [hL] at h
  rw [h]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  unfold altDet
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (S.1.orderIsoOfFin S.2 j).1]
  · simp
  · intro x _ hx; rw [Pi.single_eq_of_ne hx, mul_zero]
  · intro hc; exact absurd (mem_univ _) hc

/-! ### Section 4: Hodge-twisted trace and exact Pfaffian formula -/

private lemma trace_hodge_mul_pow_lt {R : Type*} [CommRing R] (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R) {m : ℕ} (hm : m < 2 * k) :
    Matrix.trace (hodgeStarMatrix (R := R) k * extDerivMatrix Ω (2 * k) ^ m) = 0 := by
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun S _ => ?_)
  rw [Finset.sum_eq_single (complBasisForm S)]
  · have hpow : (extDerivMatrix Ω (2 * k) ^ m) (complBasisForm S) S = 0 := by
      rw [extDerivMatrix_pow_apply]
      refine Finset.sum_eq_zero (fun f _ => ?_)
      have hnot_surj : ¬ Function.Surjective f := fun hsurj => by
        have hle := Fintype.card_le_of_surjective f hsurj
        simp only [Fintype.card_fin] at hle
        omega
      unfold Function.Surjective at hnot_surj
      push Not at hnot_surj
      rcases hnot_surj with ⟨j, hj⟩
      have hcard0 : (Finset.univ.filter (fun t : Fin m => f t = j)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _; exact hj t
      refine Matrix.det_eq_zero_of_column_eq_zero j (fun i => ?_)
      simp only [Matrix.of_apply, hcard0, pow_zero, Matrix.one_apply]
      have hne : ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 i).1 ≠
          (S.1.orderIsoOfFin S.2 j).1 := by
        intro heq
        have hi : ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 i).1 ∈ S.1ᶜ :=
          ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 i).2
        rw [heq, mem_compl] at hi
        exact hi (S.1.orderIsoOfFin S.2 j).2
      rw [if_neg hne]
    rw [hpow, mul_zero]
  · intro U _ hU
    unfold hodgeStarMatrix
    have hne : S.1 ≠ U.1ᶜ := fun h =>
      hU (Subtype.ext (by change U.1 = S.1ᶜ; rw [h, compl_compl]))
    rw [if_neg hne, zero_mul]
  · intro hc; exact absurd (mem_univ _) hc

private lemma extDerivMatrix_pow_compl {R : Type*} [CommRing R] (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R) (S : BasisForm (4 * k) (2 * k)) :
    (extDerivMatrix Ω (2 * k) ^ (2 * k)) (complBasisForm S) S =
      ((2 * k).factorial : R) *
        (Matrix.of (fun i j : Fin (2 * k) =>
          Ω ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 i).1
            (S.1.orderIsoOfFin S.2 j).1)).det := by
  classical
  rw [extDerivMatrix_pow_apply]
  have hsub : ∑ f : Fin (2 * k) → Fin (2 * k),
      (Matrix.of (fun i j : Fin (2 * k) =>
        (Ω ^ (Finset.univ.filter (fun t => f t = j)).card)
          ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 i).1
          (S.1.orderIsoOfFin S.2 j).1)).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * k) → Fin (2 * k) => Function.Bijective f),
        (Matrix.of (fun i j : Fin (2 * k) =>
          Ω ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 i).1
            (S.1.orderIsoOfFin S.2 j).1)).det := by
    rw [← Finset.sum_subset
      (Finset.filter_subset
        (fun f : Fin (2 * k) → Fin (2 * k) => Function.Bijective f) Finset.univ)]
    · refine Finset.sum_congr rfl (fun f hf => ?_)
      have hbij : Function.Bijective f := (mem_filter.mp hf).2
      congr 1; ext i j
      simp only [Matrix.of_apply]
      have hcard1 : (Finset.univ.filter (fun t : Fin (2 * k) => f t = j)).card = 1 := by
        rcases hbij.2 j with ⟨t0, ht0⟩
        have heq : Finset.univ.filter (fun t : Fin (2 * k) => f t = j) = {t0} := by
          ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun h => hbij.1 (h.trans ht0.symm), fun h => h ▸ ht0⟩
        rw [heq, card_singleton]
      rw [hcard1, pow_one]
    · intro f _ hf
      rw [mem_filter] at hf
      have hnot_surj : ¬ Function.Surjective f := fun hsurj =>
        hf ⟨mem_univ f, (Finite.surjective_iff_bijective.mp hsurj)⟩
      unfold Function.Surjective at hnot_surj; push Not at hnot_surj
      rcases hnot_surj with ⟨j, hj⟩
      have hcard0 : (Finset.univ.filter (fun t : Fin (2 * k) => f t = j)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _; exact hj t
      refine Matrix.det_eq_zero_of_column_eq_zero j (fun i => ?_)
      simp only [Matrix.of_apply, hcard0, pow_zero, Matrix.one_apply]
      have hne : ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 i).1 ≠
          (S.1.orderIsoOfFin S.2 j).1 := by
        intro heq
        have hi : ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 i).1 ∈ S.1ᶜ :=
          ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 i).2
        rw [heq, mem_compl] at hi
        exact hi (S.1.orderIsoOfFin S.2 j).2
      rw [if_neg hne]
  rw [hsub, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun f : Fin (2 * k) → Fin (2 * k) =>
      Function.Bijective f)).card = (2 * k).factorial := by
    have hbij_card : (Finset.univ.filter (fun f : Fin (2 * k) → Fin (2 * k) =>
        Function.Bijective f)).card = Fintype.card (Equiv.Perm (Fin (2 * k))) := by
      refine Finset.card_nbij
        (fun f => if h : Function.Bijective f then Equiv.ofBijective f h else 1) ?_ ?_ ?_
      · intro _ _; exact mem_coe.mpr (mem_univ _)
      · intro f1 hf1 f2 hf2 heq
        have h1 : Function.Bijective f1 := (mem_filter.mp (mem_coe.mp hf1)).2
        have h2 : Function.Bijective f2 := (mem_filter.mp (mem_coe.mp hf2)).2
        simp only [dif_pos h1, dif_pos h2] at heq
        funext x; exact congr_arg (fun e : Equiv.Perm (Fin (2 * k)) => e x) heq
      · intro e _
        rw [Set.mem_image]
        refine ⟨e, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, e.bijective⟩), ?_⟩
        simp only [dif_pos e.bijective]
        exact Equiv.ext (fun _ => rfl)
    rw [hbij_card, Fintype.card_perm, Fintype.card_fin]
  rw [hcard]

private def evenOddEquiv (k : ℕ) : Fin (2 * k) ⊕ Fin (2 * k) ≃ Fin (4 * k) where
  toFun
    | Sum.inl j => evenFin4k k j
    | Sum.inr j => oddFin4k k j
  invFun x :=
    if h : x.1 % 2 = 0 then Sum.inl ⟨x.1 / 2, by omega⟩
    else Sum.inr ⟨x.1 / 2, by omega⟩
  left_inv c := by
    cases c with
    | inl j =>
      have h : (evenFin4k k j).1 % 2 = 0 := by simp [evenFin4k]
      simp only [h, ↓reduceDIte]
      congr 1; ext; simp [evenFin4k]
    | inr j =>
      have h : (oddFin4k k j).1 % 2 ≠ 0 := by simp [oddFin4k]
      simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp [oddFin4k]; omega
  right_inv x := by
    by_cases h : x.1 % 2 = 0
    · simp only [h, ↓reduceDIte, evenFin4k]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte, oddFin4k]; ext; dsimp; omega

private def buildPfFun {k : ℕ} (S : BasisForm (4 * k) (2 * k))
    (τ : Equiv.Perm (Fin (2 * k))) : Fin (2 * k) ⊕ Fin (2 * k) → Fin (4 * k)
  | Sum.inl j => (S.1.orderIsoOfFin S.2 j).1
  | Sum.inr j => ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 (τ j)).1

private lemma buildPfFun_bijective {k : ℕ} (S : BasisForm (4 * k) (2 * k))
    (τ : Equiv.Perm (Fin (2 * k))) : Function.Bijective (buildPfFun S τ) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro c1 c2 heq
    cases c1 with
    | inl j1 =>
      cases c2 with
      | inl j2 =>
        exact congr_arg Sum.inl ((S.1.orderIsoOfFin S.2).injective (Subtype.ext heq))
      | inr j2 =>
        exfalso
        dsimp only [buildPfFun] at heq
        have h1 : (S.1.orderIsoOfFin S.2 j1).1 ∈ S.1 := (S.1.orderIsoOfFin S.2 j1).2
        have h2 : ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 (τ j2)).1 ∈ S.1ᶜ :=
          ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 (τ j2)).2
        rw [← heq, mem_compl] at h2; exact h2 h1
    | inr j1 =>
      cases c2 with
      | inl j2 =>
        exfalso
        dsimp only [buildPfFun] at heq
        have h1 : (S.1.orderIsoOfFin S.2 j2).1 ∈ S.1 := (S.1.orderIsoOfFin S.2 j2).2
        have h2 : ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 (τ j1)).1 ∈ S.1ᶜ :=
          ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 (τ j1)).2
        rw [heq, mem_compl] at h2; exact h2 h1
      | inr j2 =>
        exact congr_arg Sum.inr
          (τ.injective (((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2).injective
            (Subtype.ext heq)))
  · simp; omega

private noncomputable def buildPfPerm {k : ℕ} (S : BasisForm (4 * k) (2 * k))
    (τ : Equiv.Perm (Fin (2 * k))) : Equiv.Perm (Fin (4 * k)) :=
  (evenOddEquiv k).symm.trans (Equiv.ofBijective (buildPfFun S τ) (buildPfFun_bijective S τ))

private lemma buildPfPerm_even {k : ℕ} (S : BasisForm (4 * k) (2 * k))
    (τ : Equiv.Perm (Fin (2 * k))) (j : Fin (2 * k)) :
    buildPfPerm S τ (evenFin4k k j) = (S.1.orderIsoOfFin S.2 j).1 := by
  unfold buildPfPerm
  rw [Equiv.trans_apply]
  change Equiv.ofBijective (buildPfFun S τ) (buildPfFun_bijective S τ)
    ((evenOddEquiv k).symm (evenOddEquiv k (Sum.inl j))) = _
  rw [Equiv.symm_apply_apply]; rfl

private lemma buildPfPerm_odd {k : ℕ} (S : BasisForm (4 * k) (2 * k))
    (τ : Equiv.Perm (Fin (2 * k))) (j : Fin (2 * k)) :
    buildPfPerm S τ (oddFin4k k j) =
      ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 (τ j)).1 := by
  unfold buildPfPerm
  rw [Equiv.trans_apply]
  change Equiv.ofBijective (buildPfFun S τ) (buildPfFun_bijective S τ)
    ((evenOddEquiv k).symm (evenOddEquiv k (Sum.inr j))) = _
  rw [Equiv.symm_apply_apply]; rfl

private def pairPerm (k : ℕ) (α : Equiv.Perm (Fin (2 * k))) : Equiv.Perm (Fin (4 * k)) :=
  (evenOddEquiv k).symm.trans ((Equiv.sumCongr α α).trans (evenOddEquiv k))

private lemma pairPerm_even (k : ℕ) (α : Equiv.Perm (Fin (2 * k))) (j : Fin (2 * k)) :
    pairPerm k α (evenFin4k k j) = evenFin4k k (α j) := by
  unfold pairPerm
  rw [Equiv.trans_apply, Equiv.trans_apply]
  change evenOddEquiv k
    (Equiv.sumCongr α α ((evenOddEquiv k).symm (evenOddEquiv k (Sum.inl j)))) = _
  rw [Equiv.symm_apply_apply]; rfl

private lemma pairPerm_odd (k : ℕ) (α : Equiv.Perm (Fin (2 * k))) (j : Fin (2 * k)) :
    pairPerm k α (oddFin4k k j) = oddFin4k k (α j) := by
  unfold pairPerm
  rw [Equiv.trans_apply, Equiv.trans_apply]
  change evenOddEquiv k
    (Equiv.sumCongr α α ((evenOddEquiv k).symm (evenOddEquiv k (Sum.inr j)))) = _
  rw [Equiv.symm_apply_apply]; rfl

private lemma pairPerm_mul (k : ℕ) (α β : Equiv.Perm (Fin (2 * k))) :
    pairPerm k (α * β) = pairPerm k α * pairPerm k β := by
  refine Equiv.ext (fun x => ?_)
  obtain ⟨c, rfl⟩ := (evenOddEquiv k).surjective x
  cases c with
  | inl j =>
    change pairPerm k (α * β) (evenFin4k k j) = (pairPerm k α * pairPerm k β) (evenFin4k k j)
    simp [Equiv.Perm.mul_apply, pairPerm_even]
  | inr j =>
    change pairPerm k (α * β) (oddFin4k k j) = (pairPerm k α * pairPerm k β) (oddFin4k k j)
    simp [Equiv.Perm.mul_apply, pairPerm_odd]

private lemma sign_pairPerm (k : ℕ) (α : Equiv.Perm (Fin (2 * k))) :
    Equiv.Perm.sign (pairPerm k α) = 1 := by
  induction α using Equiv.Perm.swap_induction_on with
  | one =>
    have : pairPerm k 1 = 1 := by
      refine Equiv.ext (fun x => ?_)
      obtain ⟨c, rfl⟩ := (evenOddEquiv k).surjective x
      cases c with
      | inl j =>
        change pairPerm k 1 (evenFin4k k j) = evenFin4k k j
        rw [pairPerm_even]; rfl
      | inr j =>
        change pairPerm k 1 (oddFin4k k j) = oddFin4k k j
        rw [pairPerm_odd]; rfl
    rw [this, map_one]
  | swap_mul α a b hab ih =>
    rw [pairPerm_mul, map_mul, ih, mul_one]
    have hsw : pairPerm k (Equiv.swap a b) =
        Equiv.swap (evenFin4k k a) (evenFin4k k b) *
          Equiv.swap (oddFin4k k a) (oddFin4k k b) := by
      refine Equiv.ext (fun x => ?_)
      obtain ⟨c, rfl⟩ := (evenOddEquiv k).surjective x
      cases c with
      | inl j =>
        change pairPerm k (Equiv.swap a b) (evenFin4k k j) =
          (Equiv.swap (evenFin4k k a) (evenFin4k k b) *
            Equiv.swap (oddFin4k k a) (oddFin4k k b)) (evenFin4k k j)
        rw [pairPerm_even, Equiv.Perm.mul_apply]
        have hno1 : evenFin4k k j ≠ oddFin4k k a := by
          intro h; have := congr_arg Fin.val h; simp [evenFin4k, oddFin4k] at this; omega
        have hno2 : evenFin4k k j ≠ oddFin4k k b := by
          intro h; have := congr_arg Fin.val h; simp [evenFin4k, oddFin4k] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hno1 hno2]
        by_cases hja : j = a
        · subst hja; simp
        · by_cases hjb : j = b
          · subst hjb; simp
          · have h1 : evenFin4k k j ≠ evenFin4k k a := fun h =>
              hja (Fin.ext (by have := congr_arg Fin.val h; simp [evenFin4k] at this; omega))
            have h2 : evenFin4k k j ≠ evenFin4k k b := fun h =>
              hjb (Fin.ext (by have := congr_arg Fin.val h; simp [evenFin4k] at this; omega))
            rw [Equiv.swap_apply_of_ne_of_ne hja hjb, Equiv.swap_apply_of_ne_of_ne h1 h2]
      | inr j =>
        change pairPerm k (Equiv.swap a b) (oddFin4k k j) =
          (Equiv.swap (evenFin4k k a) (evenFin4k k b) *
            Equiv.swap (oddFin4k k a) (oddFin4k k b)) (oddFin4k k j)
        rw [pairPerm_odd, Equiv.Perm.mul_apply]
        have hsw_odd : Equiv.swap (oddFin4k k a) (oddFin4k k b) (oddFin4k k j) =
            oddFin4k k (Equiv.swap a b j) := by
          by_cases hja : j = a
          · subst hja; simp
          · by_cases hjb : j = b
            · subst hjb; simp
            · have h1 : oddFin4k k j ≠ oddFin4k k a := fun h =>
                hja (Fin.ext (by have := congr_arg Fin.val h; simp [oddFin4k] at this; omega))
              have h2 : oddFin4k k j ≠ oddFin4k k b := fun h =>
                hjb (Fin.ext (by have := congr_arg Fin.val h; simp [oddFin4k] at this; omega))
              rw [Equiv.swap_apply_of_ne_of_ne hja hjb, Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hsw_odd]
        have hno1 : oddFin4k k (Equiv.swap a b j) ≠ evenFin4k k a := by
          intro h; have := congr_arg Fin.val h; simp [evenFin4k, oddFin4k] at this; omega
        have hno2 : oddFin4k k (Equiv.swap a b j) ≠ evenFin4k k b := by
          intro h; have := congr_arg Fin.val h; simp [evenFin4k, oddFin4k] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hno1 hno2]
    have hneE : evenFin4k k a ≠ evenFin4k k b := fun h =>
      hab (Fin.ext (by have := congr_arg Fin.val h; simp [evenFin4k] at this; omega))
    have hneO : oddFin4k k a ≠ oddFin4k k b := fun h =>
      hab (Fin.ext (by have := congr_arg Fin.val h; simp [oddFin4k] at this; omega))
    rw [hsw, map_mul, Equiv.Perm.sign_swap hneE, Equiv.Perm.sign_swap hneO]
    simp

private def halfOf4k {k : ℕ} (x : Fin (4 * k)) : Fin (2 * k) :=
  ⟨x.1 / 2, by have := x.2; omega⟩

private lemma sign_buildPfPerm {k : ℕ} (S : BasisForm (4 * k) (2 * k))
    (τ : Equiv.Perm (Fin (2 * k))) :
    (Equiv.Perm.sign (buildPfPerm S τ) : ℤ) =
      (-1 : ℤ) ^ k * hodgeSign S.1 * (Equiv.Perm.sign τ : ℤ) := by
  set σ := buildPfPerm S τ
  set s := S.1.orderIsoOfFin S.2
  set t := (complBasisForm S).1.orderIsoOfFin (complBasisForm S).2
  rw [signAux_eq_neg_one_pow σ, signAux_eq_neg_one_pow τ, ← hodgeSign_compl S]
  unfold hodgeSign
  rw [← pow_add, ← pow_add]
  apply neg_one_pow_eq_of_even_add
  set Inv := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin (4 * k) × Fin (4 * k) => p.2 < p.1 ∧ σ p.1 < σ p.2)
  set InvEE := Inv.filter (fun p => p.1.1 % 2 = 0 ∧ p.2.1 % 2 = 0)
  set InvOO := Inv.filter (fun p => p.1.1 % 2 = 1 ∧ p.2.1 % 2 = 1)
  set InvEO := Inv.filter (fun p => p.1.1 % 2 = 0 ∧ p.2.1 % 2 = 1)
  set InvOE := Inv.filter (fun p => p.1.1 % 2 = 1 ∧ p.2.1 % 2 = 0)
  have hpart : Inv.card = InvEE.card + InvOO.card + InvEO.card + InvOE.card := by
    have hu : Inv = (InvEE ∪ InvOO) ∪ (InvEO ∪ InvOE) := by
      ext p; simp only [InvEE, InvOO, InvEO, InvOE, mem_union, mem_filter]
      constructor
      · intro hp
        rcases Nat.mod_two_eq_zero_or_one p.1.1 with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one p.2.1 with h2 | h2 <;> tauto
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | (⟨hp, _⟩ | ⟨hp, _⟩)) <;> exact hp
    have hd1 : Disjoint InvEE InvOO := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have a1 := (mem_filter.mp h1).2.1; have a2 := (mem_filter.mp h2).2.1; omega
    have hd2 : Disjoint InvEO InvOE := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have a1 := (mem_filter.mp h1).2.1; have a2 := (mem_filter.mp h2).2.1; omega
    have hd3 : Disjoint (InvEE ∪ InvOO) (InvEO ∪ InvOE) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [InvEE, InvOO, InvEO, InvOE, mem_union, mem_filter] at h1 h2; omega
    rw [hu, card_union_of_disjoint hd3, card_union_of_disjoint hd1, card_union_of_disjoint hd2]
    omega
  have hEE : InvEE.card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨p, q⟩ hp ⟨hp0, hq0⟩
    rw [mem_filter] at hp
    dsimp only at hp hp0 hq0
    have hpa : p = evenFin4k k (halfOf4k p) :=
      Fin.ext (by dsimp [evenFin4k, halfOf4k]; omega)
    have hqb : q = evenFin4k k (halfOf4k q) :=
      Fin.ext (by dsimp [evenFin4k, halfOf4k]; omega)
    have hba : halfOf4k q < halfOf4k p := by
      change q.1 / 2 < p.1 / 2
      have : q.1 < p.1 := hp.2.1; omega
    have hinv : σ p < σ q := hp.2.2
    rw [hpa, hqb, buildPfPerm_even, buildPfPerm_even] at hinv
    have hmono : (s (halfOf4k q)).1 < (s (halfOf4k p)).1 := s.strictMono hba
    exact not_lt.mpr (le_of_lt hmono) hinv
  have hOO : InvOO.card = ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin (2 * k) × Fin (2 * k) => p.2 < p.1 ∧ τ p.1 < τ p.2)).card := by
    refine Finset.card_nbij (fun p => (halfOf4k p.1, halfOf4k p.2)) ?_ ?_ ?_
    · rintro ⟨p, q⟩ hp
      rw [mem_coe, mem_filter, mem_filter] at hp
      rw [mem_coe, mem_filter]
      dsimp only at hp ⊢
      have hp1 : p.1 % 2 = 1 := hp.2.1; have hq1 : q.1 % 2 = 1 := hp.2.2
      have hpa : p = oddFin4k k (halfOf4k p) := Fin.ext (by dsimp [oddFin4k, halfOf4k]; omega)
      have hqb : q = oddFin4k k (halfOf4k q) := Fin.ext (by dsimp [oddFin4k, halfOf4k]; omega)
      have hinv := hp.1.2.2
      rw [hpa, hqb, buildPfPerm_odd, buildPfPerm_odd] at hinv
      exact ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        by change q.1 / 2 < p.1 / 2; have : q.1 < p.1 := hp.1.2.1; omega,
        t.lt_iff_lt.mp hinv⟩
    · rintro ⟨p1, q1⟩ h1 ⟨p2, q2⟩ h2 heq
      rw [mem_coe, mem_filter] at h1 h2
      dsimp only [halfOf4k] at h1 h2 heq
      have a1 : p1.1 % 2 = 1 := h1.2.1; have b1 : q1.1 % 2 = 1 := h1.2.2
      have a2 : p2.1 % 2 = 1 := h2.2.1; have b2 : q2.1 % 2 = 1 := h2.2.2
      have h1' : p1.1 / 2 = p2.1 / 2 := congr_arg (fun z => z.1.1) heq
      have h2' : q1.1 / 2 = q2.1 / 2 := congr_arg (fun z => z.2.1) heq
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    · rintro ⟨a, b⟩ hab
      rw [mem_coe, mem_filter] at hab
      rw [Set.mem_image]
      refine ⟨(oddFin4k k a, oddFin4k k b), ?_,
        Prod.ext (Fin.ext (by dsimp [halfOf4k, oddFin4k]; omega))
                 (Fin.ext (by dsimp [halfOf4k, oddFin4k]; omega))⟩
      rw [mem_coe, mem_filter, mem_filter]
      refine ⟨⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        by change 2 * b.1 + 1 < 2 * a.1 + 1; have : b.1 < a.1 := hab.2.1; omega,
        by rw [buildPfPerm_odd, buildPfPerm_odd]; exact t.strictMono hab.2.2⟩,
        by dsimp [oddFin4k]; omega, by dsimp [oddFin4k]; omega⟩
  have hEO : InvEO.card = ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin (2 * k) × Fin (2 * k) => p.1 < p.2 ∧ (s p.2).1 < (t (τ p.1)).1)).card := by
    refine Finset.card_nbij (fun p => (halfOf4k p.2, halfOf4k p.1)) ?_ ?_ ?_
    · rintro ⟨p, q⟩ hp
      rw [mem_coe, mem_filter, mem_filter] at hp
      rw [mem_coe, mem_filter]
      dsimp only at hp ⊢
      have hp0 : p.1 % 2 = 0 := hp.2.1; have hq1 : q.1 % 2 = 1 := hp.2.2
      have hpb : p = evenFin4k k (halfOf4k p) := Fin.ext (by dsimp [evenFin4k, halfOf4k]; omega)
      have hqa : q = oddFin4k k (halfOf4k q) := Fin.ext (by dsimp [oddFin4k, halfOf4k]; omega)
      have hinv := hp.1.2.2
      rw [hpb, hqa, buildPfPerm_even, buildPfPerm_odd] at hinv
      exact ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        by change q.1 / 2 < p.1 / 2; have : q.1 < p.1 := hp.1.2.1; omega, hinv⟩
    · rintro ⟨p1, q1⟩ h1 ⟨p2, q2⟩ h2 heq
      rw [mem_coe, mem_filter] at h1 h2
      dsimp only [halfOf4k] at h1 h2 heq
      have a1 : p1.1 % 2 = 0 := h1.2.1; have b1 : q1.1 % 2 = 1 := h1.2.2
      have a2 : p2.1 % 2 = 0 := h2.2.1; have b2 : q2.1 % 2 = 1 := h2.2.2
      have h1' : q1.1 / 2 = q2.1 / 2 := congr_arg (fun z => z.1.1) heq
      have h2' : p1.1 / 2 = p2.1 / 2 := congr_arg (fun z => z.2.1) heq
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    · rintro ⟨a, b⟩ hab
      rw [mem_coe, mem_filter] at hab
      rw [Set.mem_image]
      refine ⟨(evenFin4k k b, oddFin4k k a), ?_,
        Prod.ext (Fin.ext (by dsimp [halfOf4k, oddFin4k]; omega))
                 (Fin.ext (by dsimp [halfOf4k, evenFin4k]; omega))⟩
      rw [mem_coe, mem_filter, mem_filter]
      refine ⟨⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        by change 2 * a.1 + 1 < 2 * b.1; have : a.1 < b.1 := hab.2.1; omega,
        by rw [buildPfPerm_even, buildPfPerm_odd]; exact hab.2.2⟩,
        by dsimp [evenFin4k]; omega, by dsimp [oddFin4k]; omega⟩
  have hOE : InvOE.card = ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin (2 * k) × Fin (2 * k) => p.2 ≤ p.1 ∧ (t (τ p.1)).1 < (s p.2).1)).card := by
    refine Finset.card_nbij (fun p => (halfOf4k p.1, halfOf4k p.2)) ?_ ?_ ?_
    · rintro ⟨p, q⟩ hp
      rw [mem_coe, mem_filter, mem_filter] at hp
      rw [mem_coe, mem_filter]
      dsimp only at hp ⊢
      have hp1 : p.1 % 2 = 1 := hp.2.1; have hq0 : q.1 % 2 = 0 := hp.2.2
      have hpa : p = oddFin4k k (halfOf4k p) := Fin.ext (by dsimp [oddFin4k, halfOf4k]; omega)
      have hqb : q = evenFin4k k (halfOf4k q) := Fin.ext (by dsimp [evenFin4k, halfOf4k]; omega)
      have hinv := hp.1.2.2
      rw [hpa, hqb, buildPfPerm_odd, buildPfPerm_even] at hinv
      exact ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        by change q.1 / 2 ≤ p.1 / 2; have : q.1 < p.1 := hp.1.2.1; omega, hinv⟩
    · rintro ⟨p1, q1⟩ h1 ⟨p2, q2⟩ h2 heq
      rw [mem_coe, mem_filter] at h1 h2
      dsimp only [halfOf4k] at h1 h2 heq
      have a1 : p1.1 % 2 = 1 := h1.2.1; have b1 : q1.1 % 2 = 0 := h1.2.2
      have a2 : p2.1 % 2 = 1 := h2.2.1; have b2 : q2.1 % 2 = 0 := h2.2.2
      have h1' : p1.1 / 2 = p2.1 / 2 := congr_arg (fun z => z.1.1) heq
      have h2' : q1.1 / 2 = q2.1 / 2 := congr_arg (fun z => z.2.1) heq
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    · rintro ⟨a, b⟩ hab
      rw [mem_coe, mem_filter] at hab
      rw [Set.mem_image]
      refine ⟨(oddFin4k k a, evenFin4k k b), ?_,
        Prod.ext (Fin.ext (by dsimp [halfOf4k, oddFin4k]; omega))
                 (Fin.ext (by dsimp [halfOf4k, evenFin4k]; omega))⟩
      rw [mem_coe, mem_filter, mem_filter]
      refine ⟨⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        by change 2 * b.1 < 2 * a.1 + 1; have : b.1 ≤ a.1 := hab.2.1; omega,
        by rw [buildPfPerm_odd, buildPfPerm_even]; exact hab.2.2⟩,
        by dsimp [oddFin4k]; omega, by dsimp [evenFin4k]; omega⟩
  have hHodge : (((complBasisForm S).1 ×ˢ (complBasisForm S).1ᶜ).filter
      (fun p => p.2 < p.1)).card =
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin (2 * k) × Fin (2 * k) => (s p.2).1 < (t (τ p.1)).1)).card := by
    symm
    refine Finset.card_nbij (fun p : Fin (2 * k) × Fin (2 * k) => ((t (τ p.1)).1, (s p.2).1))
      ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      rw [mem_coe, mem_filter] at hab ⊢
      refine ⟨mem_product.mpr ⟨(t (τ a)).2, ?_⟩, hab.2⟩
      change (s b).1 ∈ S.1ᶜᶜ; rw [compl_compl]; exact (s b).2
    · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext
        (τ.injective (t.injective (Subtype.ext heq.1)))
        (s.injective (Subtype.ext heq.2))
    · rintro ⟨x, y⟩ hxy
      rw [mem_coe, mem_filter, mem_product] at hxy
      have hyS : y ∈ S.1 := by
        have : y ∈ S.1ᶜᶜ := hxy.1.2; rwa [compl_compl] at this
      rw [Set.mem_image]
      refine ⟨(τ.symm (t.symm ⟨x, hxy.1.1⟩), s.symm ⟨y, hyS⟩), ?_, ?_⟩
      · rw [mem_coe, mem_filter]
        refine ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩
        rw [Equiv.apply_symm_apply, orderIsoOfFin_val_symm (complBasisForm S) hxy.1.1,
          orderIsoOfFin_val_symm S hyS]
        exact hxy.2
      · exact Prod.ext
          (by rw [Equiv.apply_symm_apply]; exact orderIsoOfFin_val_symm (complBasisForm S) hxy.1.1)
          (orderIsoOfFin_val_symm S hyS)
  have hHodge_split :
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin (2 * k) × Fin (2 * k) => (s p.2).1 < (t (τ p.1)).1)).card =
      InvEO.card +
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin (2 * k) × Fin (2 * k) => p.2 ≤ p.1 ∧ (s p.2).1 < (t (τ p.1)).1)).card := by
    rw [hEO, ← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨a, b⟩
      simp only [mem_filter, mem_union, mem_product, mem_univ, true_and]
      constructor
      · intro h; rcases lt_or_ge a b with hlt | hle
        · exact Or.inl ⟨hlt, h⟩
        · exact Or.inr ⟨hle, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
      simp only [mem_filter] at h1 h2
      exact not_lt.mpr h2.2.1 h1.2.1
  have hle_sum :
      InvOE.card +
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin (2 * k) × Fin (2 * k) => p.2 ≤ p.1 ∧ (s p.2).1 < (t (τ p.1)).1)).card =
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin (2 * k) × Fin (2 * k) => p.2 ≤ p.1)).card := by
    rw [hOE, ← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨a, b⟩
      simp only [mem_filter, mem_union, mem_product, mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne : (t (τ a)).1 ≠ (s b).1 := fun heq =>
          (mem_compl.mp (t (τ a)).2) (heq ▸ (s b).2)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
    · rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
      simp only [mem_filter] at h1 h2
      exact not_lt.mpr (le_of_lt h1.2.2) h2.2.2
  have hle_card :
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin (2 * k) × Fin (2 * k) => p.2 ≤ p.1)).card = k * (2 * k + 1) := by
    have htot :
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin (2 * k) × Fin (2 * k) => p.2 ≤ p.1)).card +
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin (2 * k) × Fin (2 * k) => p.1 < p.2)).card = (2 * k) * (2 * k) := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * k))) ×ˢ Finset.univ) (fun p => p.2 ≤ p.1)
      simp only [not_le, card_product, card_univ, Fintype.card_fin] at h1
      exact h1
    have hdiag :
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin (2 * k) × Fin (2 * k) => p.2 ≤ p.1)).card =
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin (2 * k) × Fin (2 * k) => p.2 < p.1)).card + 2 * k := by
      have h2 : (Finset.univ ×ˢ Finset.univ).filter
            (fun p : Fin (2 * k) × Fin (2 * k) => p.2 ≤ p.1) =
          (Finset.univ ×ˢ Finset.univ).filter (fun p => p.2 < p.1) ∪
          (Finset.univ ×ˢ Finset.univ).filter (fun p => p.2 = p.1) := by
        ext ⟨a, b⟩; simp [le_iff_lt_or_eq]
      have hd : Disjoint
          ((Finset.univ ×ˢ Finset.univ).filter
            (fun p : Fin (2 * k) × Fin (2 * k) => p.2 < p.1))
          ((Finset.univ ×ˢ Finset.univ).filter
            (fun p : Fin (2 * k) × Fin (2 * k) => p.2 = p.1)) := by
        rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
        simp only [mem_filter] at h1 h2; exact ne_of_lt h1.2 h2.2
      rw [h2, card_union_of_disjoint hd]
      congr 1
      have hdeq : ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin (2 * k) × Fin (2 * k) => p.2 = p.1)).card =
          (Finset.univ : Finset (Fin (2 * k))).card := by
        refine Finset.card_nbij Prod.fst ?_ ?_ ?_
        · intro _ _; exact mem_coe.mpr (mem_univ _)
        · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 h
          rw [mem_coe, mem_filter] at h1 h2; dsimp at h
          exact Prod.ext h (h1.2.trans (h.trans h2.2.symm))
        · intro a _; rw [Set.mem_image]
          exact ⟨(a, a), by simp, rfl⟩
      rw [hdeq, card_univ, Fintype.card_fin]
    have hsym :
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin (2 * k) × Fin (2 * k) => p.2 < p.1)).card =
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin (2 * k) × Fin (2 * k) => p.1 < p.2)).card := by
      refine Finset.card_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_
      · rintro ⟨a, b⟩ h; rw [mem_coe, mem_filter] at h ⊢; exact ⟨by simp, h.2⟩
      · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · rintro ⟨a, b⟩ h; rw [mem_coe, mem_filter] at h; rw [Set.mem_image]
        exact ⟨(b, a), by simp [h.2], rfl⟩
    have h2 : 2 * ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin (2 * k) × Fin (2 * k) => p.2 ≤ p.1)).card = 2 * (k * (2 * k + 1)) := by
      have : (2 * k) * (2 * k) + 2 * k = 2 * (k * (2 * k + 1)) := by ring
      omega
    omega
  rw [hpart, hEE, zero_add]
  have hHodge' : ((S.1ᶜ ×ˢ S.1ᶜᶜ).filter (fun p => p.2 < p.1)).card =
      InvEO.card +
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin (2 * k) × Fin (2 * k) => p.2 ≤ p.1 ∧ (s p.2).1 < (t (τ p.1)).1)).card := by
    change (((complBasisForm S).1 ×ˢ (complBasisForm S).1ᶜ).filter (fun p => p.2 < p.1)).card = _
    rw [hHodge, hHodge_split]
  rw [hHodge', hOO]
  refine ⟨((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin (2 * k) × Fin (2 * k) => p.2 < p.1 ∧ τ p.1 < τ p.2)).card +
      InvEO.card + k * (k + 1), ?_⟩
  have hk_id : k * (2 * k + 1) + k = 2 * (k * (k + 1)) := by ring
  omega

private lemma trace_hodge_mul_pow_eq_pfaffian {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ)
    {Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R} (hΩ : Ω.transpose = -Ω) :
    Matrix.trace (hodgeStarMatrix (R := R) k * extDerivMatrix Ω (2 * k) ^ (2 * k)) =
      (-1 : R) ^ k * (2 : R) ^ (2 * k) * ((2 * k).factorial : R) * pfaffian k Ω := by
  have htr : Matrix.trace (hodgeStarMatrix (R := R) k * extDerivMatrix Ω (2 * k) ^ (2 * k)) =
      ((2 * k).factorial : R) *
        ∑ S : BasisForm (4 * k) (2 * k),
          (hodgeSign S.1 : R) *
            (Matrix.of (fun i j : Fin (2 * k) =>
              Ω ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 i).1
                (S.1.orderIsoOfFin S.2 j).1)).det := by
    unfold Matrix.trace
    simp only [Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.sum_eq_single (complBasisForm S)]
    · unfold hodgeStarMatrix
      have h1 : S.1 = (complBasisForm S).1ᶜ := (compl_compl S.1).symm
      have hhs : hodgeSign (complBasisForm S).1 = hodgeSign S.1 := hodgeSign_compl S
      rw [if_pos h1, hhs, extDerivMatrix_pow_compl]
      ring
    · intro U _ hU
      unfold hodgeStarMatrix
      have hne : S.1 ≠ U.1ᶜ := fun h =>
        hU (Subtype.ext (by change U.1 = S.1ᶜ; rw [h, compl_compl]))
      rw [if_neg hne, zero_mul]
    · intro hc; exact absurd (mem_univ _) hc
  let Φ : (BasisForm (4 * k) (2 * k) × Equiv.Perm (Fin (2 * k))) × Equiv.Perm (Fin (2 * k)) →
      Equiv.Perm (Fin (4 * k)) :=
    fun x => buildPfPerm x.1.1 x.1.2 * pairPerm k x.2
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rintro ⟨⟨S1, τ1⟩, α1⟩ ⟨⟨S2, τ2⟩, α2⟩ heq
      dsimp only [Φ] at heq
      have hS_eq : S1 = S2 := by
        ext1; ext x
        have hmem : ∀ (S : BasisForm (4 * k) (2 * k)) (τ α : Equiv.Perm (Fin (2 * k))),
            x ∈ S.1 ↔ ∃ j : Fin (2 * k), (buildPfPerm S τ * pairPerm k α) (evenFin4k k j) = x := by
          intro S τ α
          simp only [Equiv.Perm.mul_apply, pairPerm_even, buildPfPerm_even]
          constructor
          · intro hx
            refine ⟨α.symm ((S.1.orderIsoOfFin S.2).symm ⟨x, hx⟩), ?_⟩
            rw [Equiv.apply_symm_apply]
            exact orderIsoOfFin_val_symm S hx
          · rintro ⟨j, rfl⟩; exact (S.1.orderIsoOfFin S.2 (α j)).2
        rw [hmem S1 τ1 α1, hmem S2 τ2 α2, heq]
      subst hS_eq
      have hα_eq : α1 = α2 := Equiv.ext (fun j => by
        have h := congr_arg (fun π : Equiv.Perm (Fin (4 * k)) => π (evenFin4k k j)) heq
        simp only [Equiv.Perm.mul_apply, pairPerm_even, buildPfPerm_even] at h
        exact (S1.1.orderIsoOfFin S1.2).injective (Subtype.ext h))
      subst hα_eq
      have hτ_eq : τ1 = τ2 := Equiv.ext (fun j => by
        have h := congr_arg (fun π : Equiv.Perm (Fin (4 * k)) => π (oddFin4k k (α1.symm j))) heq
        simp only [Equiv.Perm.mul_apply, pairPerm_odd, buildPfPerm_odd,
          Equiv.apply_symm_apply] at h
        exact ((complBasisForm S1).1.orderIsoOfFin (complBasisForm S1).2).injective (Subtype.ext h))
      rw [hτ_eq]
    · intro π
      let Sset : Finset (Fin (4 * k)) :=
        Finset.univ.image (fun j : Fin (2 * k) => π (evenFin4k k j))
      have hinjE : Function.Injective (fun j : Fin (2 * k) => π (evenFin4k k j)) :=
        fun j1 j2 h => by
        have := π.injective h
        exact Fin.ext (by have := congr_arg Fin.val this; simp [evenFin4k] at this; omega)
      let S : BasisForm (4 * k) (2 * k) := ⟨Sset, by rw [card_image_of_injective _ hinjE, card_fin]⟩
      let αf : Fin (2 * k) → Fin (2 * k) := fun j =>
        (S.1.orderIsoOfFin S.2).symm ⟨π (evenFin4k k j), mem_image_of_mem _ (mem_univ j)⟩
      have hα_inj : Function.Injective αf := fun j1 j2 h =>
        hinjE (congr_arg Subtype.val ((S.1.orderIsoOfFin S.2).symm.injective h))
      let α : Equiv.Perm (Fin (2 * k)) :=
        Equiv.ofBijective αf (Finite.injective_iff_bijective.mp hα_inj)
      have hodd_mem : ∀ j : Fin (2 * k), π (oddFin4k k (α.symm j)) ∈ (complBasisForm S).1 := by
        intro j
        change π (oddFin4k k (α.symm j)) ∈ Ssetᶜ
        rw [mem_compl, mem_image]
        rintro ⟨j', _, h⟩
        have := π.injective h
        have := congr_arg Fin.val this; simp [evenFin4k, oddFin4k] at this; omega
      have hinjO : Function.Injective (fun j : Fin (2 * k) => π (oddFin4k k (α.symm j))) :=
        fun j1 j2 h => by
          have := π.injective h
          have h1 : α.symm j1 = α.symm j2 :=
            Fin.ext (by have := congr_arg Fin.val this; simp [oddFin4k] at this; omega)
          exact α.symm.injective h1
      let τf : Fin (2 * k) → Fin (2 * k) := fun j =>
        ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2).symm
          ⟨π (oddFin4k k (α.symm j)), hodd_mem j⟩
      have hτ_inj : Function.Injective τf := fun j1 j2 h =>
        hinjO (congr_arg Subtype.val
          (((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2).symm.injective h))
      let τ : Equiv.Perm (Fin (2 * k)) :=
        Equiv.ofBijective τf (Finite.injective_iff_bijective.mp hτ_inj)
      refine ⟨((S, τ), α), Equiv.ext (fun x => ?_)⟩
      obtain ⟨c, rfl⟩ := (evenOddEquiv k).surjective x
      cases c with
      | inl j =>
        change (buildPfPerm S τ * pairPerm k α) (evenFin4k k j) = π (evenFin4k k j)
        rw [Equiv.Perm.mul_apply, pairPerm_even, buildPfPerm_even]
        exact orderIsoOfFin_val_symm S (mem_image_of_mem _ (mem_univ j))
      | inr j =>
        change (buildPfPerm S τ * pairPerm k α) (oddFin4k k j) = π (oddFin4k k j)
        rw [Equiv.Perm.mul_apply, pairPerm_odd, buildPfPerm_odd]
        have h1 : (τ (α j)) = τf (α j) := rfl
        rw [h1]
        calc ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 (τf (α j))).1
            = π (oddFin4k k (α.symm (α j))) :=
                orderIsoOfFin_val_symm (complBasisForm S) (hodd_mem (α j))
          _ = π (oddFin4k k j) := by rw [Equiv.symm_apply_apply]
  have hsum_pf :
      ∑ σ : Equiv.Perm (Fin (4 * k)),
        (Equiv.Perm.sign σ : R) *
          ∏ j : Fin (2 * k), Ω (σ (evenFin4k k j)) (σ (oddFin4k k j)) =
      ((2 * k).factorial : R) * (-1 : R) ^ k *
        ∑ S : BasisForm (4 * k) (2 * k),
          (hodgeSign S.1 : R) *
            (Matrix.of (fun i j : Fin (2 * k) =>
              Ω ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 i).1
                (S.1.orderIsoOfFin S.2 j).1)).det := by
    rw [← (Equiv.ofBijective Φ hΦ_bij).sum_comp]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hterm : ∀ (S : BasisForm (4 * k) (2 * k)) (τ α : Equiv.Perm (Fin (2 * k))),
        (Equiv.Perm.sign ((Equiv.ofBijective Φ hΦ_bij) ((S, τ), α)) : R) *
          ∏ j : Fin (2 * k),
            Ω (((Equiv.ofBijective Φ hΦ_bij) ((S, τ), α)) (evenFin4k k j))
              (((Equiv.ofBijective Φ hΦ_bij) ((S, τ), α)) (oddFin4k k j)) =
        (-1 : R) ^ k * (hodgeSign S.1 : R) * (Equiv.Perm.sign τ : R) *
          ∏ j : Fin (2 * k),
            Ω ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 (τ j)).1
              (S.1.orderIsoOfFin S.2 j).1 := by
      intro S τ α
      change (Equiv.Perm.sign (buildPfPerm S τ * pairPerm k α) : R) *
          ∏ j : Fin (2 * k),
            Ω ((buildPfPerm S τ * pairPerm k α) (evenFin4k k j))
              ((buildPfPerm S τ * pairPerm k α) (oddFin4k k j)) = _
      rw [map_mul, sign_pairPerm, mul_one]
      have hsgn : (Equiv.Perm.sign (buildPfPerm S τ) : R) =
          (-1 : R) ^ k * (hodgeSign S.1 : R) * (Equiv.Perm.sign τ : R) := by
        simpa using congr_arg (Int.cast (R := R)) (sign_buildPfPerm S τ)
      rw [hsgn]
      have hprod : ∏ j : Fin (2 * k),
          Ω ((buildPfPerm S τ * pairPerm k α) (evenFin4k k j))
            ((buildPfPerm S τ * pairPerm k α) (oddFin4k k j)) =
          ∏ j : Fin (2 * k),
            Ω ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 (τ j)).1
              (S.1.orderIsoOfFin S.2 j).1 := by
        simp only [Equiv.Perm.mul_apply, pairPerm_even, pairPerm_odd, buildPfPerm_even,
          buildPfPerm_odd]
        rw [Equiv.prod_comp α (fun j =>
          Ω (S.1.orderIsoOfFin S.2 j).1
            ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 (τ j)).1)]
        have hskew : ∀ j : Fin (2 * k),
            Ω (S.1.orderIsoOfFin S.2 j).1
              ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 (τ j)).1 =
            (-1 : R) *
              Ω ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 (τ j)).1
                (S.1.orderIsoOfFin S.2 j).1 := by
          intro j
          rw [skew_apply hΩ]; ring
        simp_rw [hskew, Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
        have hev : (-1 : R) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
        rw [hev, one_mul]
      rw [hprod]
    simp_rw [hterm, Finset.sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Matrix.det_apply', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => by simp only [Matrix.of_apply]; ring)
  rw [htr]
  unfold pfaffian
  rw [hsum_pf]
  have hinv : algebraMap ℚ R (1 / ((2 : ℚ) ^ (2 * k) * ((2 * k).factorial : ℚ))) *
      ((2 : R) ^ (2 * k) * ((2 * k).factorial : R)) = 1 := by
    have hne : ((2 : ℚ) ^ (2 * k) * ((2 * k).factorial : ℚ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have h2 : (2 : R) = algebraMap ℚ R 2 := (map_ofNat (algebraMap ℚ R) 2).symm
    have hcast : (2 : R) ^ (2 * k) * ((2 * k).factorial : R) =
        algebraMap ℚ R ((2 : ℚ) ^ (2 * k) * ((2 * k).factorial : ℚ)) := by
      rw [map_mul, map_pow, map_natCast, ← h2]
    rw [hcast, ← map_mul, one_div_mul_cancel hne, map_one]
  have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
    rw [← pow_add, show k + k = 2 * k by ring, pow_mul]; norm_num
  calc ((2 * k).factorial : R) *
        ∑ S : BasisForm (4 * k) (2 * k),
          (hodgeSign S.1 : R) *
            (Matrix.of (fun i j : Fin (2 * k) =>
              Ω ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 i).1
                (S.1.orderIsoOfFin S.2 j).1)).det
      = ((-1 : R) ^ k * (-1 : R) ^ k) *
        (algebraMap ℚ R (1 / ((2 : ℚ) ^ (2 * k) * ((2 * k).factorial : ℚ))) *
          ((2 : R) ^ (2 * k) * ((2 * k).factorial : R))) *
        (((2 * k).factorial : R) *
          ∑ S : BasisForm (4 * k) (2 * k),
            (hodgeSign S.1 : R) *
              (Matrix.of (fun i j : Fin (2 * k) =>
                Ω ((complBasisForm S).1.orderIsoOfFin (complBasisForm S).2 i).1
                  (S.1.orderIsoOfFin S.2 j).1)).det) := by rw [hsq, hinv, one_mul, one_mul]
    _ = _ := by ring

private lemma pontryaginClass_selfDual_sub_antiSelfDual {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : 0 < k) {Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R}
    (hΩ : Ω.transpose = -Ω) :
    (∀ m < k, pontryaginClass (selfDualMatrix k hk Ω) m =
      pontryaginClass (antiSelfDualMatrix k hk Ω) m) ∧
    pontryaginClass (selfDualMatrix k hk Ω) k - pontryaginClass (antiSelfDualMatrix k hk Ω) k =
      (-1 : R) ^ (k - 1) * (2 : R) ^ (2 * k) *
        (((2 * k - 1).factorial : ℕ) : R) * pfaffian k Ω := by
  have htr_lt : ∀ j, 1 ≤ j → j < k →
      Matrix.trace (selfDualMatrix k hk Ω ^ (2 * j)) =
        Matrix.trace (antiSelfDualMatrix k hk Ω ^ (2 * j)) := by
    intro j _ hjk
    apply sub_eq_zero.mp
    rw [trace_selfDual_sub_antiSelfDual k hk hΩ (2 * j)]
    exact trace_hodge_mul_pow_lt k Ω (by omega)
  obtain ⟨hlt, hdiff⟩ := pontryaginClass_eq_of_trace_eq
    (selfDualMatrix_transpose k hk hΩ) (antiSelfDualMatrix_transpose k hk hΩ) k htr_lt
  refine ⟨hlt, ?_⟩
  apply eq_of_nat_mul_eq (R := R) (m := 2 * k) (by omega)
  rw [hdiff, trace_selfDual_sub_antiSelfDual k hk hΩ (2 * k),
    trace_hodge_mul_pow_eq_pfaffian k hΩ]
  have hfac : (2 * k : ℕ) * (2 * k - 1).factorial = (2 * k).factorial := by
    have h2k : 2 * k = (2 * k - 1) + 1 := by omega
    conv_rhs => rw [h2k, Nat.factorial_succ]
    rw [← h2k]
  have hfacR : ((2 * k : ℕ) : R) * (((2 * k - 1).factorial : ℕ) : R) = ((2 * k).factorial : R) := by
    simpa [Nat.cast_mul] using congr_arg (Nat.cast (R := R)) hfac
  have hsign : -((-1 : R) ^ k) = (-1 : R) ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ]
    ring
  calc -((-1 : R) ^ k * (2 : R) ^ (2 * k) * ((2 * k).factorial : R) * pfaffian k Ω)
      = (-((-1 : R) ^ k)) * (2 : R) ^ (2 * k) * ((2 * k).factorial : R) * pfaffian k Ω := by ring
    _ = (-1 : R) ^ (k - 1) * (2 : R) ^ (2 * k) *
        (((2 * k : ℕ) : R) * (((2 * k - 1).factorial : ℕ) : R)) * pfaffian k Ω := by
        rw [hsign, hfacR]
    _ = ((2 * k : ℕ) : R) *
        ((-1 : R) ^ (k - 1) * (2 : R) ^ (2 * k) *
          (((2 * k - 1).factorial : ℕ) : R) * pfaffian k Ω) := by ring

/-! ### Section 5: Universal trace and Pontryagin formulas for `Λ^r` -/

private lemma binomZ_nonneg (n : ℕ) (m : ℤ) : 0 ≤ binomZ n m := by
  unfold binomZ
  split_ifs
  · exact le_refl 0
  · exact Nat.cast_nonneg _

private lemma binomZ_succ (n : ℕ) (m : ℤ) :
    binomZ (n + 1) m = binomZ n m + binomZ n (m - 1) := by
  unfold binomZ
  by_cases hm : m < 0
  · have hm1 : m - 1 < 0 := by omega
    rw [if_pos hm, if_pos hm, if_pos hm1, add_zero]
  · by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : ¬ m - 1 < 0 := by omega
      rw [if_neg hm, if_neg hm, if_neg hm1]
      have hto : m.toNat = (m - 1).toNat + 1 := by omega
      rw [hto, Nat.choose_succ_succ]
      push_cast; ring

private lemma two_mul_choose_two_int (c : ℕ) :
    (2 : ℤ) * (Nat.choose c 2 : ℤ) = (c : ℤ) ^ 2 - (c : ℤ) := by
  have h : 2 * Nat.choose c 2 = c * (c - 1) := by
    rw [Nat.choose_two_right]
    have hev : 2 ∣ c * (c - 1) := Nat.even_mul_pred_self c |>.two_dvd
    exact Nat.mul_div_cancel' hev
  cases c with
  | zero => simp
  | succ c =>
    have hZ : (2 : ℤ) * (Nat.choose (c + 1) 2 : ℤ) = ((c + 1 : ℕ) : ℤ) * ((c : ℕ) : ℤ) := by
      simpa using congr_arg (Nat.cast (R := ℤ)) h
    rw [hZ]; push_cast; ring

private lemma extPerm_bijective {d r : ℕ} (g : Fin d → Fin r) (hg : Function.Injective g)
    (τ : Equiv.Perm (Fin d)) :
    letI := Classical.propDecidable
    Function.Bijective (fun j : Fin r => if h : ∃ u, g u = j then g (τ h.choose) else j) := by
  classical
  refine Finite.injective_iff_bijective.mp (fun j1 j2 heq => ?_)
  by_cases h1 : ∃ u, g u = j1 <;> by_cases h2 : ∃ u, g u = j2
  · simp only [dif_pos h1, dif_pos h2] at heq
    have hu : h1.choose = h2.choose := τ.injective (hg heq)
    rw [← h1.choose_spec, ← h2.choose_spec, hu]
  · simp only [dif_pos h1, dif_neg h2] at heq
    exact absurd ⟨τ h1.choose, heq⟩ h2
  · simp only [dif_neg h1, dif_pos h2] at heq
    exact absurd ⟨τ h2.choose, heq.symm⟩ h1
  · simp only [dif_neg h1, dif_neg h2] at heq
    exact heq

private noncomputable def extPerm {d r : ℕ} (g : Fin d → Fin r) (hg : Function.Injective g)
    (τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin r) :=
  letI := Classical.propDecidable
  Equiv.ofBijective
    (fun j => if h : ∃ u, g u = j then g (τ h.choose) else j)
    (extPerm_bijective g hg τ)

private lemma extPerm_apply_mem {d r : ℕ} {g : Fin d → Fin r} (hg : Function.Injective g)
    (τ : Equiv.Perm (Fin d)) (u : Fin d) :
    extPerm g hg τ (g u) = g (τ u) := by
  classical
  unfold extPerm
  rw [Equiv.ofBijective_apply]
  have h : ∃ v, g v = g u := ⟨u, rfl⟩
  rw [dif_pos h]
  have hch : h.choose = u := hg h.choose_spec
  rw [hch]

private lemma extPerm_apply_notMem {d r : ℕ} {g : Fin d → Fin r} (hg : Function.Injective g)
    (τ : Equiv.Perm (Fin d)) {j : Fin r} (hj : ∀ u, g u ≠ j) :
    extPerm g hg τ j = j := by
  classical
  unfold extPerm
  rw [Equiv.ofBijective_apply]
  have h : ¬ ∃ u, g u = j := fun ⟨u, hu⟩ => hj u hu
  rw [dif_neg h]

private lemma extPerm_mul {d r : ℕ} {g : Fin d → Fin r} (hg : Function.Injective g)
    (τ1 τ2 : Equiv.Perm (Fin d)) :
    extPerm g hg (τ1 * τ2) = extPerm g hg τ1 * extPerm g hg τ2 := by
  refine Equiv.ext (fun j => ?_)
  by_cases h : ∃ u, g u = j
  · rcases h with ⟨u, rfl⟩
    simp [Equiv.Perm.mul_apply, extPerm_apply_mem]
  · have hj : ∀ u, g u ≠ j := fun u hu => h ⟨u, hu⟩
    simp [Equiv.Perm.mul_apply, extPerm_apply_notMem hg _ hj]

private lemma sign_extPerm {d r : ℕ} {g : Fin d → Fin r} (hg : Function.Injective g)
    (τ : Equiv.Perm (Fin d)) :
    Equiv.Perm.sign (extPerm g hg τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : extPerm g hg 1 = 1 := by
      refine Equiv.ext (fun j => ?_)
      by_cases h : ∃ u, g u = j
      · rcases h with ⟨u, rfl⟩; simp [extPerm_apply_mem]
      · exact extPerm_apply_notMem hg 1 (fun u hu => h ⟨u, hu⟩)
    rw [h1, map_one, map_one]
  | swap_mul τ a b hab ih =>
    rw [extPerm_mul, map_mul, map_mul, ih]
    have hsw : extPerm g hg (Equiv.swap a b) = Equiv.swap (g a) (g b) := by
      refine Equiv.ext (fun j => ?_)
      by_cases h : ∃ u, g u = j
      · rcases h with ⟨u, rfl⟩
        rw [extPerm_apply_mem]
        by_cases hua : u = a
        · subst hua; simp
        · by_cases hub : u = b
          · subst hub; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hua hub,
              Equiv.swap_apply_of_ne_of_ne (fun h => hua (hg h)) (fun h => hub (hg h))]
      · have hj : ∀ u, g u ≠ j := fun u hu => h ⟨u, hu⟩
        rw [extPerm_apply_notMem hg _ hj,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm (hj a)) (Ne.symm (hj b))]
    rw [hsw, Equiv.Perm.sign_swap (fun h => hab (hg h)), Equiv.Perm.sign_swap hab]

private lemma det_of_eq_one_outside_range {R : Type*} [CommRing R] {d r : ℕ}
    (B : Matrix (Fin r) (Fin r) R) (g : Fin d → Fin r) (hg : Function.Injective g)
    (hB : ∀ j : Fin r, (∀ u : Fin d, g u ≠ j) → ∀ i : Fin r, B i j = if i = j then 1 else 0) :
    B.det = (Matrix.of (fun u v : Fin d => B (g u) (g v))).det := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply']
  have hsub : ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : R) * ∏ j : Fin r, B (σ j) j =
      ∑ σ ∈ Finset.univ.image (extPerm g hg),
        (Equiv.Perm.sign σ : R) * ∏ j : Fin r, B (σ j) j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun σ _ hnot => ?_)
    by_cases hfix : ∀ j : Fin r, (∀ u : Fin d, g u ≠ j) → σ j = j
    · exfalso; apply hnot
      rw [mem_image]
      have hmem_im : ∀ u : Fin d, ∃ v : Fin d, g v = σ (g u) := by
        intro u
        by_contra hno
        have hall : ∀ v, g v ≠ σ (g u) := fun v hv => hno ⟨v, hv⟩
        have hfx := hfix (σ (g u)) hall
        have : g u = σ (g u) := σ.injective hfx.symm
        exact hall u this
      let τf : Fin d → Fin d := fun u => (hmem_im u).choose
      have hτf : ∀ u, g (τf u) = σ (g u) := fun u => (hmem_im u).choose_spec
      have hτ_inj : Function.Injective τf := fun u1 u2 h =>
        hg (σ.injective (by rw [← hτf u1, ← hτf u2, h]))
      let τ : Equiv.Perm (Fin d) := Equiv.ofBijective τf (Finite.injective_iff_bijective.mp hτ_inj)
      refine ⟨τ, mem_univ _, Equiv.ext (fun j => ?_)⟩
      by_cases hj : ∃ u, g u = j
      · rcases hj with ⟨u, rfl⟩
        rw [extPerm_apply_mem]; exact hτf u
      · have hja : ∀ u, g u ≠ j := fun u hu => hj ⟨u, hu⟩
        rw [extPerm_apply_notMem hg τ hja, hfix j hja]
    · push Not at hfix
      rcases hfix with ⟨j, hj, hne⟩
      have hzero : ∏ x : Fin r, B (σ x) x = 0 :=
        Finset.prod_eq_zero (mem_univ j) (by rw [hB j hj (σ j), if_neg hne])
      rw [hzero, mul_zero]
  rw [hsub, Finset.sum_image]
  · refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [sign_extPerm]
    congr 1
    have hprod_split : ∏ j : Fin r, B (extPerm g hg τ j) j =
        ∏ j ∈ Finset.univ.image g, B (extPerm g hg τ j) j := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) (fun j _ hj => ?_)
      have hja : ∀ u, g u ≠ j := fun u hu => hj (mem_image.mpr ⟨u, mem_univ u, hu⟩)
      rw [extPerm_apply_notMem hg τ hja, hB j hja j, if_pos rfl]
    rw [hprod_split, Finset.prod_image (fun u1 _ u2 _ h => hg h)]
    refine Finset.prod_congr rfl (fun u _ => ?_)
    rw [extPerm_apply_mem]; rfl
  · intro τ1 _ τ2 _ heq
    refine Equiv.ext (fun u => ?_)
    have h := congr_arg (fun π : Equiv.Perm (Fin r) => π (g u)) heq
    rw [extPerm_apply_mem, extPerm_apply_mem] at h
    exact hg h

private lemma card_basisForm_containing {n r d : ℕ} (A : Finset (Fin n)) (hA : A.card = d) :
    ((Finset.univ.filter (fun S : BasisForm n r => A ⊆ S.1)).card : ℤ) =
      binomZ (n - d) ((r : ℤ) - (d : ℤ)) := by
  by_cases hrd : r < d
  · have hneg : (r : ℤ) - (d : ℤ) < 0 := by omega
    unfold binomZ; rw [if_pos hneg]
    have hempty : Finset.univ.filter (fun S : BasisForm n r => A ⊆ S.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S _ hsub
      have hle := Finset.card_le_card hsub
      rw [hA, S.2] at hle; omega
    rw [hempty, card_empty, Nat.cast_zero]
  · have hle : d ≤ r := not_lt.mp hrd
    have hnonneg : ¬ (r : ℤ) - (d : ℤ) < 0 := by omega
    unfold binomZ; rw [if_neg hnonneg]
    have hto : ((r : ℤ) - (d : ℤ)).toNat = r - d := by omega
    rw [hto]
    have hcard : (Finset.univ.filter (fun S : BasisForm n r => A ⊆ S.1)).card =
        (Aᶜ.powersetCard (r - d)).card := by
      refine Finset.card_nbij (fun S : BasisForm n r => S.1 \ A) ?_ ?_ ?_
      · intro S hS
        have hsub : A ⊆ S.1 := (mem_filter.mp (mem_coe.mp hS)).2
        rw [mem_coe, mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [mem_sdiff] at hx; exact mem_compl.mpr hx.2
        · rw [Finset.card_sdiff_of_subset hsub, S.2, hA]
      · intro S1 hS1 S2 hS2 heq
        have h1 : A ⊆ S1.1 := (mem_filter.mp (mem_coe.mp hS1)).2
        have h2 : A ⊆ S2.1 := (mem_filter.mp (mem_coe.mp hS2)).2
        dsimp only at heq
        ext1
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro B hB
        rw [mem_coe, mem_powersetCard] at hB
        rw [Set.mem_image]
        have hdisj : Disjoint B A := by
          rw [Finset.disjoint_left]
          intro x hxB hxA
          exact (mem_compl.mp (hB.1 hxB)) hxA
        have hcardBA : (B ∪ A).card = r := by
          rw [card_union_of_disjoint hdisj, hB.2, hA]; omega
        let S : BasisForm n r := ⟨B ∪ A, hcardBA⟩
        refine ⟨S, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, Finset.subset_union_right⟩), ?_⟩
        dsimp only [S]
        exact Finset.union_sdiff_cancel_right hdisj
    rw [hcard, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hA]

private lemma sum_basisForm_inj {R : Type*} [CommRing R] {n r d : ℕ}
    (F : (Fin d → Fin n) → R) :
    ∑ S : BasisForm n r,
      ∑ g ∈ Finset.univ.filter (fun g : Fin d → Fin r => Function.Injective g),
        F (fun u => (S.1.orderIsoOfFin S.2 (g u)).1) =
    (binomZ (n - d) ((r : ℤ) - (d : ℤ)) : R) *
      ∑ x ∈ Finset.univ.filter (fun x : Fin d → Fin n => Function.Injective x), F x := by
  -- Rewrite inner sum over injective g as sum over injective x with image x ⊆ S.1!
  have hinner : ∀ S : BasisForm n r,
      ∑ g ∈ Finset.univ.filter (fun g : Fin d → Fin r => Function.Injective g),
        F (fun u => (S.1.orderIsoOfFin S.2 (g u)).1) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin d → Fin n => Function.Injective x),
        if Finset.univ.image x ⊆ S.1 then F x else 0 := by
    intro S
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun g u => (S.1.orderIsoOfFin S.2 (g u)).1) ?_ ?_ ?_ ?_
    · intro g hg
      have hginj : Function.Injective g := (mem_filter.mp hg).2
      rw [mem_filter, mem_filter]
      refine ⟨⟨mem_univ _, fun u1 u2 h =>
        hginj ((S.1.orderIsoOfFin S.2).injective (Subtype.ext h))⟩, ?_⟩
      intro y hy
      rw [mem_image] at hy; rcases hy with ⟨u, _, rfl⟩
      exact (S.1.orderIsoOfFin S.2 (g u)).2
    · intro g1 _ g2 _ heq
      funext u
      have := congr_fun heq u
      exact (S.1.orderIsoOfFin S.2).injective (Subtype.ext this)
    · intro x hx
      rw [mem_coe, mem_filter, mem_filter] at hx
      rw [Set.mem_image]
      have hxmem : ∀ u, x u ∈ S.1 := fun u => hx.2 (mem_image_of_mem x (mem_univ u))
      let g : Fin d → Fin r := fun u => (S.1.orderIsoOfFin S.2).symm ⟨x u, hxmem u⟩
      refine ⟨g, ?_, funext (fun u => orderIsoOfFin_val_symm S (hxmem u))⟩
      rw [mem_coe, mem_filter]
      exact ⟨mem_univ _, fun u1 u2 h =>
        hx.1.2 (congr_arg Subtype.val ((S.1.orderIsoOfFin S.2).symm.injective h))⟩
    · intro _ _; rfl
  have hsum_eq :
      ∑ S : BasisForm n r,
        ∑ g ∈ Finset.univ.filter (fun g : Fin d → Fin r => Function.Injective g),
          F (fun u => (S.1.orderIsoOfFin S.2 (g u)).1) =
      ∑ S : BasisForm n r,
        ∑ x ∈ Finset.univ.filter (fun x : Fin d → Fin n => Function.Injective x),
          if Finset.univ.image x ⊆ S.1 then F x else 0 :=
    Finset.sum_congr rfl (fun S _ => hinner S)
  rw [hsum_eq, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hxinj : Function.Injective x := (mem_filter.mp hx).2
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcardA : (Finset.univ.image x).card = d := by
    rw [card_image_of_injective _ hxinj, card_fin]
  have hc := card_basisForm_containing (n := n) (r := r) (Finset.univ.image x) hcardA
  simpa using congr_arg (Int.cast (R := R)) hc

private lemma trace_extDeriv_sq {R : Type*} [CommRing R] [Algebra ℚ R] {n r : ℕ}
    (hn : 2 ≤ n) {Ω : Matrix (Fin n) (Fin n) R} (hΩ : Ω.transpose = -Ω) :
    Matrix.trace (extDerivMatrix Ω r ^ 2) =
      (binomZ (n - 2) ((r : ℤ) - 1) : R) * Matrix.trace (Ω ^ 2) := by
  -- Expand trace using extDerivMatrix_pow_apply for m = 2
  have hdiag : ∀ S : BasisForm n r,
      (extDerivMatrix Ω r ^ 2) S S =
        (∑ g ∈ Finset.univ.filter (fun g : Fin 1 → Fin r => Function.Injective g),
          (Ω ^ 2) (S.1.orderIsoOfFin S.2 (g 0)).1 (S.1.orderIsoOfFin S.2 (g 0)).1) +
        (∑ g ∈ Finset.univ.filter (fun g : Fin 2 → Fin r => Function.Injective g),
          -(Ω (S.1.orderIsoOfFin S.2 (g 0)).1 (S.1.orderIsoOfFin S.2 (g 1)).1 *
            Ω (S.1.orderIsoOfFin S.2 (g 1)).1 (S.1.orderIsoOfFin S.2 (g 0)).1)) := by
    intro S
    rw [extDerivMatrix_pow_apply]
    set s : Fin r → Fin n := fun u => (S.1.orderIsoOfFin S.2 u).1
    have hsplit : ∑ f : Fin 2 → Fin r,
        (Matrix.of (fun i j : Fin r =>
          (Ω ^ (Finset.univ.filter (fun t => f t = j)).card) (s i) (s j))).det =
        (∑ f ∈ Finset.univ.filter (fun f : Fin 2 → Fin r => f 0 = f 1),
          (Matrix.of (fun i j : Fin r =>
            (Ω ^ (Finset.univ.filter (fun t => f t = j)).card) (s i) (s j))).det) +
        (∑ f ∈ Finset.univ.filter (fun f : Fin 2 → Fin r => f 0 ≠ f 1),
          (Matrix.of (fun i j : Fin r =>
            (Ω ^ (Finset.univ.filter (fun t => f t = j)).card) (s i) (s j))).det) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin 2 → Fin r => f 0 = f 1)]
    rw [hsplit]
    congr 1
    · refine Finset.sum_nbij (fun f _ => f 0) ?_ ?_ ?_ ?_
      · intro f _; rw [mem_filter]; exact ⟨mem_univ _, fun u1 u2 _ => Subsingleton.elim u1 u2⟩
      · intro f1 h1 f2 h2 heq
        have hf1 : f1 0 = f1 1 := (mem_filter.mp (mem_coe.mp h1)).2
        have hf2 : f2 0 = f2 1 := (mem_filter.mp (mem_coe.mp h2)).2
        have h0 : f1 0 = f2 0 := congr_fun heq 0
        funext t; fin_cases t
        · exact h0
        · change f1 1 = f2 1; rw [← hf1, ← hf2, h0]
      · intro g _; rw [Set.mem_image]
        refine ⟨fun _ => g 0, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, rfl⟩), ?_⟩
        funext u; fin_cases u; rfl
      · intro f hf
        have hf01 : f 0 = f 1 := (mem_filter.mp hf).2
        let g1 : Fin 1 → Fin r := fun _ => f 0
        have hg1 : Function.Injective g1 := fun u1 u2 _ => Subsingleton.elim u1 u2
        rw [det_of_eq_one_outside_range _ g1 hg1]
        · rw [Matrix.det_fin_one]
          simp only [Matrix.of_apply, g1]
          have hc2 : (Finset.univ.filter (fun t : Fin 2 => f t = f 0)).card = 2 := by
            have heq : Finset.univ.filter (fun t : Fin 2 => f t = f 0) = Finset.univ := by
              ext t; simp only [mem_filter, mem_univ, true_and]
              fin_cases t
              · simp
              · simp [hf01]
            rw [heq, card_univ, Fintype.card_fin]
          rw [hc2]
        · intro j hj i
          have hne : f 0 ≠ j := hj 0
          have hc0 : (Finset.univ.filter (fun t : Fin 2 => f t = j)).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            intro t _; fin_cases t
            · exact hne
            · change f 1 ≠ j; rw [← hf01]; exact hne
          simp only [Matrix.of_apply, hc0, pow_zero, Matrix.one_apply]
          by_cases hij : i = j
          · subst hij; simp
          · have hne' : s i ≠ s j :=
              fun h => hij ((S.1.orderIsoOfFin S.2).injective (Subtype.ext h))
            rw [if_neg hne', if_neg hij]
    · have hfilt_eq : Finset.univ.filter (fun f : Fin 2 → Fin r => f 0 ≠ f 1) =
          Finset.univ.filter (fun g : Fin 2 → Fin r => Function.Injective g) := by
        ext f; simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h u1 u2 heq
          fin_cases u1 <;> fin_cases u2
          · rfl
          · exact absurd heq h
          · exact absurd heq.symm h
          · rfl
        · intro hinj h; exact absurd (hinj h) (by decide)
      rw [hfilt_eq]
      refine Finset.sum_congr rfl (fun f hf => ?_)
      have hfinj : Function.Injective f := (mem_filter.mp hf).2
      rw [det_of_eq_one_outside_range _ f hfinj]
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply]
        have hc1 : ∀ u : Fin 2, (Finset.univ.filter (fun t : Fin 2 => f t = f u)).card = 1 := by
          intro u
          have heq : Finset.univ.filter (fun t : Fin 2 => f t = f u) = {u} := by
            ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            exact ⟨fun h => hfinj h, fun h => h ▸ rfl⟩
          rw [heq, card_singleton]
        rw [hc1 0, hc1 1, pow_one, skew_diag hΩ, zero_mul, zero_sub]
      · intro j hj i
        have hc0 : (Finset.univ.filter (fun t : Fin 2 => f t = j)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro t _; exact hj t
        simp only [Matrix.of_apply, hc0, pow_zero, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne' : s i ≠ s j := fun h => hij ((S.1.orderIsoOfFin S.2).injective (Subtype.ext h))
          rw [if_neg hne', if_neg hij]
  unfold Matrix.trace
  simp only [Matrix.diag]
  rw [Finset.sum_congr rfl (fun S _ => hdiag S), Finset.sum_add_distrib]
  have hs1 := sum_basisForm_inj (n := n) (r := r)
    (F := fun x : Fin 1 → Fin n => (Ω ^ 2) (x 0) (x 0))
  have hs2 := sum_basisForm_inj (n := n) (r := r)
    (F := fun x : Fin 2 → Fin n => -(Ω (x 0) (x 1) * Ω (x 1) (x 0)))
  dsimp only at hs1 hs2
  rw [hs1, hs2]
  have hsum1 : ∑ x ∈ Finset.univ.filter (fun x : Fin 1 → Fin n => Function.Injective x),
      (Ω ^ 2) (x 0) (x 0) = Matrix.trace (Ω ^ 2) := by
    unfold Matrix.trace; simp only [Matrix.diag]
    refine Finset.sum_nbij (fun x => x 0) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x1 _ x2 _ h; funext u; fin_cases u; exact h
    · intro a _; rw [Set.mem_image]
      refine ⟨fun _ => a,
        mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun u1 u2 _ => Subsingleton.elim u1 u2⟩), rfl⟩
    · intro _ _; rfl
  have hsum2 : ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Fin n => Function.Injective x),
      -(Ω (x 0) (x 1) * Ω (x 1) (x 0)) = -Matrix.trace (Ω ^ 2) := by
    rw [Finset.sum_neg_distrib]
    congr 1
    have hdrop : ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Fin n => Function.Injective x),
        Ω (x 0) (x 1) * Ω (x 1) (x 0) =
        ∑ x : Fin 2 → Fin n, Ω (x 0) (x 1) * Ω (x 1) (x 0) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ?_)
      rw [mem_filter] at hx
      have h01 : x 0 = x 1 := by
        by_contra hne
        apply hx
        refine ⟨mem_univ _, fun u1 u2 heq => ?_⟩
        fin_cases u1 <;> fin_cases u2
        · rfl
        · exact absurd heq hne
        · exact absurd heq.symm hne
        · rfl
      rw [h01, skew_diag hΩ, zero_mul]
    rw [hdrop]
    have htr2 : Matrix.trace (Ω ^ 2) = ∑ a : Fin n, ∑ b : Fin n, Ω a b * Ω b a := by
      unfold Matrix.trace; simp only [Matrix.diag, sq, Matrix.mul_apply]
    rw [htr2, ← Fintype.sum_prod_type']
    refine Finset.sum_nbij (fun x => (x 0, x 1)) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x1 _ x2 _ h
      simp only [Prod.mk.injEq] at h
      funext u; fin_cases u
      · exact h.1
      · exact h.2
    · rintro ⟨a, b⟩ _; rw [Set.mem_image]
      refine ⟨![a, b], mem_coe.mpr (mem_univ _), rfl⟩
    · intro _ _; rfl
  rw [hsum1, hsum2]
  have hpas : binomZ (n - 1) ((r : ℤ) - 1) - binomZ (n - 2) ((r : ℤ) - 2) =
      binomZ (n - 2) ((r : ℤ) - 1) := by
    have h := binomZ_succ (n - 2) ((r : ℤ) - 1)
    have hn1 : n - 2 + 1 = n - 1 := by omega
    rw [hn1, show (r : ℤ) - 1 - 1 = (r : ℤ) - 2 by ring] at h; omega
  have hpasR : (binomZ (n - 1) ((r : ℤ) - 1) : R) - (binomZ (n - 2) ((r : ℤ) - 2) : R) =
      (binomZ (n - 2) ((r : ℤ) - 1) : R) := by
    simpa using congr_arg (Int.cast (R := R)) hpas
  calc (binomZ (n - 1) ((r : ℤ) - 1) : R) * Matrix.trace (Ω ^ 2) +
        (binomZ (n - 2) ((r : ℤ) - 2) : R) * -Matrix.trace (Ω ^ 2)
      = ((binomZ (n - 1) ((r : ℤ) - 1) : R) - (binomZ (n - 2) ((r : ℤ) - 2) : R)) *
          Matrix.trace (Ω ^ 2) := by ring
    _ = (binomZ (n - 2) ((r : ℤ) - 1) : R) * Matrix.trace (Ω ^ 2) := by rw [hpasR]

/-! #### Fourth-power trace formula `tr(ρ_r(Ω)^4)` via the 15 set-partitions of `Fin 4` -/

private def pat31 : Fin 4 → Fin 4 → Fin 2
  | 0 => ![0, 0, 0, 1]
  | 1 => ![0, 0, 1, 0]
  | 2 => ![0, 1, 0, 0]
  | 3 => ![1, 0, 0, 0]

private def pat22 : Fin 3 → Fin 4 → Fin 2
  | 0 => ![0, 0, 1, 1]
  | 1 => ![0, 1, 0, 1]
  | 2 => ![0, 1, 1, 0]

private def pat211 : Fin 6 → Fin 4 → Fin 3
  | 0 => ![0, 0, 1, 2]
  | 1 => ![0, 1, 0, 2]
  | 2 => ![0, 1, 2, 0]
  | 3 => ![1, 0, 0, 2]
  | 4 => ![1, 0, 2, 0]
  | 5 => ![1, 2, 0, 0]

private abbrev InjFun (d r : ℕ) := {g : Fin d → Fin r // Function.Injective g}

private def part4ToFun {r : ℕ} :
    InjFun 1 r ⊕ (Fin 4 × InjFun 2 r) ⊕ (Fin 3 × InjFun 2 r) ⊕
      (Fin 6 × InjFun 3 r) ⊕ InjFun 4 r → (Fin 4 → Fin r)
  | Sum.inl g => fun _ => g.1 0
  | Sum.inr (Sum.inl (i, g)) => g.1 ∘ pat31 i
  | Sum.inr (Sum.inr (Sum.inl (i, g))) => g.1 ∘ pat22 i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, g)))) => g.1 ∘ pat211 i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr g))) => g.1

private lemma inj2_of_ne {r : ℕ} {a b : Fin r} (h : a ≠ b) :
    Function.Injective (![a, b] : Fin 2 → Fin r) := by
  intro u1 u2 heq; fin_cases u1 <;> fin_cases u2 <;> simp_all

private lemma inj3_of_ne {r : ℕ} {a b c : Fin r} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → Fin r) := by
  intro u1 u2 heq; fin_cases u1 <;> fin_cases u2 <;> simp_all

private lemma inj4_of_ne {r : ℕ} {f : Fin 4 → Fin r}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h03 : f 0 ≠ f 3)
    (h12 : f 1 ≠ f 2) (h13 : f 1 ≠ f 3) (h23 : f 2 ≠ f 3) :
    Function.Injective f := by
  intro u1 u2 heq; fin_cases u1 <;> fin_cases u2 <;> simp_all

private def funToPart4 {r : ℕ} (f : Fin 4 → Fin r) :
    InjFun 1 r ⊕ (Fin 4 × InjFun 2 r) ⊕ (Fin 3 × InjFun 2 r) ⊕
      (Fin 6 × InjFun 3 r) ⊕ InjFun 4 r :=
  if h01 : f 0 = f 1 then
    if h02 : f 0 = f 2 then
      if h03 : f 0 = f 3 then
        Sum.inl ⟨fun _ => f 0, fun u1 u2 _ => Subsingleton.elim u1 u2⟩
      else
        Sum.inr (Sum.inl (0, ⟨![f 0, f 3], inj2_of_ne h03⟩))
    else
      if h03 : f 0 = f 3 then
        Sum.inr (Sum.inl (1, ⟨![f 0, f 2], inj2_of_ne h02⟩))
      else if h23 : f 2 = f 3 then
        Sum.inr (Sum.inr (Sum.inl (0, ⟨![f 0, f 2], inj2_of_ne h02⟩)))
      else
        Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, ⟨![f 0, f 2, f 3], inj3_of_ne h02 h03 h23⟩))))
  else if h02 : f 0 = f 2 then
    if h03 : f 0 = f 3 then
      Sum.inr (Sum.inl (2, ⟨![f 0, f 1], inj2_of_ne h01⟩))
    else if h13 : f 1 = f 3 then
      Sum.inr (Sum.inr (Sum.inl (1, ⟨![f 0, f 1], inj2_of_ne h01⟩)))
    else
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, ⟨![f 0, f 1, f 3], inj3_of_ne h01 h03 h13⟩))))
  else if h03 : f 0 = f 3 then
    if h12 : f 1 = f 2 then
      Sum.inr (Sum.inr (Sum.inl (2, ⟨![f 0, f 1], inj2_of_ne h01⟩)))
    else
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (2, ⟨![f 0, f 1, f 2], inj3_of_ne h01 h02 h12⟩))))
  else if h12 : f 1 = f 2 then
    if h13 : f 1 = f 3 then
      Sum.inr (Sum.inl (3, ⟨![f 1, f 0], inj2_of_ne (Ne.symm h01)⟩))
    else
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (3,
        ⟨![f 1, f 0, f 3], inj3_of_ne (Ne.symm h01) h13 h03⟩))))
  else if h13 : f 1 = f 3 then
    Sum.inr (Sum.inr (Sum.inr (Sum.inl (4,
      ⟨![f 1, f 0, f 2], inj3_of_ne (Ne.symm h01) h12 h02⟩))))
  else if h23 : f 2 = f 3 then
    Sum.inr (Sum.inr (Sum.inr (Sum.inl (5,
      ⟨![f 2, f 0, f 1], inj3_of_ne (Ne.symm h02) (Ne.symm h12) h01⟩))))
  else
    Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨f, inj4_of_ne h01 h02 h03 h12 h13 h23⟩)))

private def part4Equiv (r : ℕ) :
    InjFun 1 r ⊕ (Fin 4 × InjFun 2 r) ⊕ (Fin 3 × InjFun 2 r) ⊕
      (Fin 6 × InjFun 3 r) ⊕ InjFun 4 r ≃ (Fin 4 → Fin r) where
  toFun := part4ToFun
  invFun := funToPart4
  left_inv x := by
    rcases x with g | ⟨i, g⟩ | ⟨i, g⟩ | ⟨i, g⟩ | g
    · unfold part4ToFun funToPart4
      simp only [↓reduceDIte]
      congr 1; ext u; fin_cases u; rfl
    · have hne : g.1 0 ≠ g.1 1 := fun h => by have := g.2 h; omega
      fin_cases i <;>
        (unfold part4ToFun funToPart4 pat31
         simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val, hne, Ne.symm hne, ↓reduceDIte]
         exact congrArg Sum.inr (congrArg Sum.inl
           (Prod.ext rfl (Subtype.ext (funext (fun u => by fin_cases u <;> rfl))))))
    · have hne : g.1 0 ≠ g.1 1 := fun h => by have := g.2 h; omega
      fin_cases i <;>
        (unfold part4ToFun funToPart4 pat22
         simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val, hne, ↓reduceDIte]
         exact congrArg Sum.inr (congrArg Sum.inr (congrArg Sum.inl
           (Prod.ext rfl (Subtype.ext (funext (fun u => by fin_cases u <;> rfl)))))))
    · have h01 : g.1 0 ≠ g.1 1 := fun h => by have := g.2 h; omega
      have h02 : g.1 0 ≠ g.1 2 := fun h => by have := g.2 h; omega
      have h12 : g.1 1 ≠ g.1 2 := fun h => by have := g.2 h; omega
      fin_cases i <;>
        (unfold part4ToFun funToPart4 pat211
         simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val, h01, h02, h12, Ne.symm h01, Ne.symm h02, ↓reduceDIte]
         exact congrArg Sum.inr (congrArg Sum.inr (congrArg Sum.inr (congrArg Sum.inl
           (Prod.ext rfl (Subtype.ext (funext (fun u => by fin_cases u <;> rfl))))))))
    · have h01 : g.1 0 ≠ g.1 1 := fun h => by have := g.2 h; omega
      have h02 : g.1 0 ≠ g.1 2 := fun h => by have := g.2 h; omega
      have h03 : g.1 0 ≠ g.1 3 := fun h => by have := g.2 h; omega
      have h12 : g.1 1 ≠ g.1 2 := fun h => by have := g.2 h; omega
      have h13 : g.1 1 ≠ g.1 3 := fun h => by have := g.2 h; omega
      have h23 : g.1 2 ≠ g.1 3 := fun h => by have := g.2 h; omega
      unfold part4ToFun funToPart4
      simp only [h01, h02, h03, h12, h13, h23, ↓reduceDIte]
  right_inv f := by
    unfold funToPart4
    by_cases h01 : f 0 = f 1
    · rw [dif_pos h01]
      by_cases h02 : f 0 = f 2
      · rw [dif_pos h02]
        by_cases h03 : f 0 = f 3
        · rw [dif_pos h03]; unfold part4ToFun; funext t; fin_cases t <;> simp_all
        · rw [dif_neg h03]; unfold part4ToFun pat31; funext t; fin_cases t <;> simp_all
      · rw [dif_neg h02]
        by_cases h03 : f 0 = f 3
        · rw [dif_pos h03]; unfold part4ToFun pat31; funext t; fin_cases t <;> simp_all
        · rw [dif_neg h03]
          by_cases h23 : f 2 = f 3
          · rw [dif_pos h23]; unfold part4ToFun pat22; funext t; fin_cases t <;> simp_all
          · rw [dif_neg h23]; unfold part4ToFun pat211; funext t; fin_cases t <;> simp_all
    · rw [dif_neg h01]
      by_cases h02 : f 0 = f 2
      · rw [dif_pos h02]
        by_cases h03 : f 0 = f 3
        · rw [dif_pos h03]; unfold part4ToFun pat31; funext t; fin_cases t <;> simp_all
        · rw [dif_neg h03]
          by_cases h13 : f 1 = f 3
          · rw [dif_pos h13]; unfold part4ToFun pat22; funext t; fin_cases t <;> simp_all
          · rw [dif_neg h13]; unfold part4ToFun pat211; funext t; fin_cases t <;> simp_all
      · rw [dif_neg h02]
        by_cases h03 : f 0 = f 3
        · rw [dif_pos h03]
          by_cases h12 : f 1 = f 2
          · rw [dif_pos h12]; unfold part4ToFun pat22; funext t; fin_cases t <;> simp_all
          · rw [dif_neg h12]; unfold part4ToFun pat211; funext t; fin_cases t <;> simp_all
        · rw [dif_neg h03]
          by_cases h12 : f 1 = f 2
          · rw [dif_pos h12]
            by_cases h13 : f 1 = f 3
            · rw [dif_pos h13]; unfold part4ToFun pat31; funext t; fin_cases t <;> simp_all
            · rw [dif_neg h13]; unfold part4ToFun pat211; funext t; fin_cases t <;> simp_all
          · rw [dif_neg h12]
            by_cases h13 : f 1 = f 3
            · rw [dif_pos h13]; unfold part4ToFun pat211; funext t; fin_cases t <;> simp_all
            · rw [dif_neg h13]
              by_cases h23 : f 2 = f 3
              · rw [dif_pos h23]; unfold part4ToFun pat211; funext t; fin_cases t <;> simp_all
              · rw [dif_neg h23]; rfl

private lemma det_comp_pat {R : Type*} [CommRing R] {n r d m : ℕ}
    (Ω : Matrix (Fin n) (Fin n) R) (S : BasisForm n r)
    (p : Fin m → Fin d) (g : Fin d → Fin r) (hg : Function.Injective g) :
    (Matrix.of (fun i j : Fin r =>
      (Ω ^ (Finset.univ.filter (fun t : Fin m => g (p t) = j)).card)
        (S.1.orderIsoOfFin S.2 i).1 (S.1.orderIsoOfFin S.2 j).1)).det =
    (Matrix.of (fun u v : Fin d =>
      (Ω ^ (Finset.univ.filter (fun t : Fin m => p t = v)).card)
        (S.1.orderIsoOfFin S.2 (g u)).1 (S.1.orderIsoOfFin S.2 (g v)).1)).det := by
  rw [det_of_eq_one_outside_range _ g hg]
  · congr 1; ext u v
    simp only [Matrix.of_apply]
    have hfilt : Finset.univ.filter (fun t : Fin m => g (p t) = g v) =
        Finset.univ.filter (fun t : Fin m => p t = v) := by
      ext t; simp [hg.eq_iff]
    rw [hfilt]
  · intro j hj i
    have hc0 : (Finset.univ.filter (fun t : Fin m => g (p t) = j)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro t _; exact hj (p t)
    simp only [Matrix.of_apply, hc0, pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (S.1.orderIsoOfFin S.2 i).1 ≠ (S.1.orderIsoOfFin S.2 j).1 :=
        fun h => hij ((S.1.orderIsoOfFin S.2).injective (Subtype.ext h))
      rw [if_neg hne, if_neg hij]

private lemma skew_pow_three {R : Type*} [CommRing R] {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) R} (hΩ : Ω.transpose = -Ω) :
    (Ω ^ 3).transpose = -(Ω ^ 3) := by
  rw [show Ω ^ 3 = Ω * Ω * Ω by rw [pow_succ, pow_succ, pow_one],
    Matrix.transpose_mul, Matrix.transpose_mul, hΩ]
  simp [Matrix.mul_assoc]

private lemma skew_sq_symm {R : Type*} [CommRing R] {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) R} (hΩ : Ω.transpose = -Ω) (i j : Fin n) :
    (Ω ^ 2) j i = (Ω ^ 2) i j := by
  have h : (Ω ^ 2).transpose = Ω ^ 2 := by
    rw [sq, Matrix.transpose_mul, hΩ, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact congr_fun (congr_fun h i) j

private lemma sum_inj_cube_eq {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) R} (hΩ : Ω.transpose = -Ω) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Fin n => Function.Injective x),
      (Matrix.of (fun u v : Fin 2 =>
        (Ω ^ (if v = 0 then 3 else 1)) (x u) (x v))).det =
    -Matrix.trace (Ω ^ 4) := by
  have h3 := skew_pow_three hΩ
  have hterm : ∀ x : Fin 2 → Fin n,
      (Matrix.of (fun u v : Fin 2 =>
        (Ω ^ (if v = 0 then 3 else 1)) (x u) (x v))).det =
      -((Ω ^ 3) (x 1) (x 0) * Ω (x 0) (x 1)) := by
    intro x
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, pow_one,
      skew_diag hΩ, skew_diag h3]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_neg_distrib]
  congr 1
  have hdrop : ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Fin n => Function.Injective x),
      (Ω ^ 3) (x 1) (x 0) * Ω (x 0) (x 1) =
      ∑ x : Fin 2 → Fin n, (Ω ^ 3) (x 1) (x 0) * Ω (x 0) (x 1) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ?_)
    rw [mem_filter] at hx
    have h01 : x 0 = x 1 := by
      by_contra hne; apply hx; refine ⟨mem_univ _, fun u1 u2 h => ?_⟩
      fin_cases u1 <;> fin_cases u2 <;> simp_all
    rw [h01, skew_diag hΩ, mul_zero]
  rw [hdrop]
  have htr4 : Matrix.trace (Ω ^ 4) = ∑ a : Fin n, ∑ b : Fin n, (Ω ^ 3) b a * Ω a b := by
    rw [show Ω ^ 4 = Ω * Ω ^ 3 by rw [pow_succ']]
    unfold Matrix.trace; simp only [Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => mul_comm _ _))
  rw [htr4, ← Fintype.sum_prod_type']
  refine Finset.sum_nbij (fun x => (x 0, x 1)) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro x1 _ x2 _ h; simp only [Prod.mk.injEq] at h
    funext u; fin_cases u <;> [exact h.1; exact h.2]
  · rintro ⟨a, b⟩ _; rw [Set.mem_image]; exact ⟨![a, b], mem_coe.mpr (mem_univ _), rfl⟩
  · intro _ _; rfl

private lemma sum_inj_sq_sq_eq {R : Type*} [CommRing R] {n : ℕ}
    (Ω : Matrix (Fin n) (Fin n) R) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Fin n => Function.Injective x),
      (Matrix.of (fun u v : Fin 2 => (Ω ^ 2) (x u) (x v))).det =
    (Matrix.trace (Ω ^ 2)) ^ 2 - Matrix.trace (Ω ^ 4) := by
  have hterm : ∀ x : Fin 2 → Fin n,
      (Matrix.of (fun u v : Fin 2 => (Ω ^ 2) (x u) (x v))).det =
      (Ω ^ 2) (x 0) (x 0) * (Ω ^ 2) (x 1) (x 1) - (Ω ^ 2) (x 0) (x 1) * (Ω ^ 2) (x 1) (x 0) := by
    intro x; rw [Matrix.det_fin_two]; rfl
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  have hdrop : ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Fin n => Function.Injective x),
      ((Ω ^ 2) (x 0) (x 0) * (Ω ^ 2) (x 1) (x 1) - (Ω ^ 2) (x 0) (x 1) * (Ω ^ 2) (x 1) (x 0)) =
      ∑ x : Fin 2 → Fin n,
        ((Ω ^ 2) (x 0) (x 0) * (Ω ^ 2) (x 1) (x 1) -
          (Ω ^ 2) (x 0) (x 1) * (Ω ^ 2) (x 1) (x 0)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ?_)
    rw [mem_filter] at hx
    have h01 : x 0 = x 1 := by
      by_contra hne; apply hx; refine ⟨mem_univ _, fun u1 u2 h => ?_⟩
      fin_cases u1 <;> fin_cases u2 <;> simp_all
    rw [h01, sub_self]
  rw [hdrop]
  have hbij : ∑ x : Fin 2 → Fin n,
      ((Ω ^ 2) (x 0) (x 0) * (Ω ^ 2) (x 1) (x 1) - (Ω ^ 2) (x 0) (x 1) * (Ω ^ 2) (x 1) (x 0)) =
      ∑ p : Fin n × Fin n,
        ((Ω ^ 2) p.1 p.1 * (Ω ^ 2) p.2 p.2 - (Ω ^ 2) p.1 p.2 * (Ω ^ 2) p.2 p.1) := by
    refine Finset.sum_nbij (fun x => (x 0, x 1)) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x1 _ x2 _ h; simp only [Prod.mk.injEq] at h
      funext u; fin_cases u <;> [exact h.1; exact h.2]
    · rintro ⟨a, b⟩ _; rw [Set.mem_image]; exact ⟨![a, b], mem_coe.mpr (mem_univ _), rfl⟩
    · intro _ _; rfl
  rw [hbij, Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · unfold Matrix.trace; simp only [Matrix.diag, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  · rw [show Ω ^ 4 = Ω ^ 2 * Ω ^ 2 by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]]
    unfold Matrix.trace; simp only [Matrix.diag, Matrix.mul_apply]

private lemma sum_inj_two_one_one_eq {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) R} (hΩ : Ω.transpose = -Ω) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin n => Function.Injective x),
      (Matrix.of (fun u v : Fin 3 =>
        (Ω ^ (if v = 0 then 2 else 1)) (x u) (x v))).det =
    -(Matrix.trace (Ω ^ 2)) ^ 2 + 2 * Matrix.trace (Ω ^ 4) := by
  have hterm : ∀ x : Fin 3 → Fin n,
      (Matrix.of (fun u v : Fin 3 =>
        (Ω ^ (if v = 0 then 2 else 1)) (x u) (x v))).det =
      -(Ω ^ 2) (x 0) (x 0) * (Ω (x 1) (x 2) * Ω (x 2) (x 1)) +
      (Ω ^ 2) (x 0) (x 1) * Ω (x 1) (x 2) * Ω (x 2) (x 0) +
      (Ω ^ 2) (x 0) (x 2) * Ω (x 2) (x 1) * Ω (x 1) (x 0) := by
    intro x
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, ↓reduceIte, pow_one,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      skew_diag hΩ]
    rw [skew_sq_symm hΩ (x 0) (x 1), skew_sq_symm hΩ (x 0) (x 2),
      skew_apply hΩ (x 0) (x 1), skew_apply hΩ (x 0) (x 2), skew_apply hΩ (x 1) (x 2)]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  -- Drop injectivity: check all 3 equalities x 0 = x 1, x 0 = x 2, x 1 = x 2!
  -- Wait: if x 1 = x 2, ALL 3 terms have Ω (x 1) (x 1) = 0!
  -- If x 0 = x 1 (and x 1 ≠ x 2): term1 = -(Ω^2)_{a,a} Ω_{a,c} Ω_{c,a},
  --   term2 = (Ω^2)_{a,a} Ω_{a,c} Ω_{c,a}, term3 = (Ω^2)_{a,c} Ω_{c,a} Ω_{a,a} = 0!
  --   TERM1 + TERM2 = 0!!
  -- If x 0 = x 2 (and x 1 ≠ x 2): term1 = -(Ω^2)_{a,a} Ω_{b,a} Ω_{a,b},
  --   term2 = (Ω^2)_{a,b} Ω_{b,a} Ω_{a,a} = 0, term3 = (Ω^2)_{a,a} Ω_{a,b} Ω_{b,a}!
  --   TERM1 + TERM3 = 0!!
  -- SO EVERY SINGLE NON-INJECTIVE 3-TUPLE SUMS TO ZERO IDENTICALLY!!
  have hdrop : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin n => Function.Injective x),
      (-(Ω ^ 2) (x 0) (x 0) * (Ω (x 1) (x 2) * Ω (x 2) (x 1)) +
       (Ω ^ 2) (x 0) (x 1) * Ω (x 1) (x 2) * Ω (x 2) (x 0) +
       (Ω ^ 2) (x 0) (x 2) * Ω (x 2) (x 1) * Ω (x 1) (x 0)) =
      ∑ x : Fin 3 → Fin n,
        (-(Ω ^ 2) (x 0) (x 0) * (Ω (x 1) (x 2) * Ω (x 2) (x 1)) +
         (Ω ^ 2) (x 0) (x 1) * Ω (x 1) (x 2) * Ω (x 2) (x 0) +
         (Ω ^ 2) (x 0) (x 2) * Ω (x 2) (x 1) * Ω (x 1) (x 0)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ?_)
    rw [mem_filter] at hx
    have hnot : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2 := by
      by_contra h; push Not at h
      exact hx ⟨mem_univ _, fun u1 u2 heq => by
        fin_cases u1 <;> fin_cases u2 <;> simp_all [Ne.symm]⟩
    rcases hnot with h | h | h
    · rw [h, skew_diag hΩ]; ring
    · rw [h, skew_diag hΩ]; ring
    · rw [h, skew_diag hΩ]; ring
  rw [hdrop]
  have hbij : ∑ x : Fin 3 → Fin n,
      (-(Ω ^ 2) (x 0) (x 0) * (Ω (x 1) (x 2) * Ω (x 2) (x 1)) +
       (Ω ^ 2) (x 0) (x 1) * Ω (x 1) (x 2) * Ω (x 2) (x 0) +
       (Ω ^ 2) (x 0) (x 2) * Ω (x 2) (x 1) * Ω (x 1) (x 0)) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (-(Ω ^ 2) a a * (Ω b c * Ω c b) +
         (Ω ^ 2) a b * Ω b c * Ω c a +
         (Ω ^ 2) a c * Ω c b * Ω b a) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Finset.sum_nbij (fun x => ((x 0, x 1), x 2)) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x1 _ x2 _ h
      simp only [Prod.mk.injEq] at h
      funext u; fin_cases u <;> [exact h.1.1; exact h.1.2; exact h.2]
    · rintro ⟨⟨a, b⟩, c⟩ _; rw [Set.mem_image]
      exact ⟨![a, b, c], mem_coe.mpr (mem_univ _), rfl⟩
    · intro _ _; rfl
  rw [hbij]
  simp_rw [Finset.sum_add_distrib]
  have hA : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, -((Ω ^ 2) a a) * (Ω b c * Ω c b) =
      -(Matrix.trace (Ω ^ 2)) ^ 2 := by
    have htr2 : Matrix.trace (Ω ^ 2) = ∑ b : Fin n, ∑ c : Fin n, Ω b c * Ω c b := by
      unfold Matrix.trace; simp only [Matrix.diag, sq, Matrix.mul_apply]
    simp_rw [← Finset.mul_sum, ← htr2, ← Finset.sum_mul, Finset.sum_neg_distrib]
    unfold Matrix.trace; simp only [Matrix.diag, sq]
    ring
  have hB : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (Ω ^ 2) a b * Ω b c * Ω c a =
      Matrix.trace (Ω ^ 4) := by
    rw [show Ω ^ 4 = Ω ^ 2 * (Ω * Ω) by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]]
    unfold Matrix.trace; simp only [Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c _ => by ring)))
  have hC : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (Ω ^ 2) a c * Ω c b * Ω b a =
      Matrix.trace (Ω ^ 4) := by
    rw [← hB]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
  rw [hA, hB, hC]; ring

private lemma fin4_ex2 (a : Fin 4) (ha : a ≠ 0) : ∃ b : Fin 4, b ≠ 0 ∧ b ≠ a := by
  revert a ha; decide

private lemma fin4_ex3 (a b : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hba : b ≠ a) :
    ∃ d : Fin 4, d ≠ 0 ∧ d ≠ a ∧ d ≠ b := by
  revert a b ha hb hba; decide

private lemma fin4_all (a b c : Fin 4)
    (ha : a ≠ 0) (hb : b ≠ 0) (hba : b ≠ a)
    (hc : c ≠ 0) (hca : c ≠ a) (hcb : c ≠ b) (y : Fin 4) :
    y = 0 ∨ y = a ∨ y = b ∨ y = c := by
  revert a b c ha hb hba hc hca hcb y; decide

private lemma fin4_vec_inj {a b c : Fin 4}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hba : b ≠ a)
    (hc0 : c ≠ 0) (hca : c ≠ a) (hcb : c ≠ b) :
    Function.Injective (![0, a, b, c] : Fin 4 → Fin 4) := by
  intro u1 u2 heq
  fin_cases u1 <;> fin_cases u2 <;> dsimp only at heq
  · rfl
  · exact absurd heq.symm ha0
  · exact absurd heq.symm hb0
  · exact absurd heq.symm hc0
  · exact absurd heq ha0
  · rfl
  · exact absurd heq.symm hba
  · exact absurd heq.symm hca
  · exact absurd heq hb0
  · exact absurd heq hba
  · rfl
  · exact absurd heq.symm hcb
  · exact absurd heq hc0
  · exact absurd heq hca
  · exact absurd heq hcb
  · rfl

private lemma fin4_derangement_class {σ : Equiv.Perm (Fin 4)}
    (hfix : ¬ ∃ u : Fin 4, σ u = u) :
    (σ * σ = 1 ∧ Equiv.Perm.sign σ = 1 ∧
      ∃ e : Equiv.Perm (Fin 4),
        σ (e 0) = e 1 ∧ σ (e 1) = e 0 ∧ σ (e 2) = e 3 ∧ σ (e 3) = e 2) ∨
    (σ * σ ≠ 1 ∧ Equiv.Perm.sign σ = -1 ∧
      ∃ e : Equiv.Perm (Fin 4),
        σ (e 0) = e 1 ∧ σ (e 1) = e 2 ∧ σ (e 2) = e 3 ∧ σ (e 3) = e 0) := by
  let a := σ 0
  have ha0 : a ≠ 0 := fun h => hfix ⟨0, h⟩
  by_cases hσa : σ a = 0
  · rcases fin4_ex2 a ha0 with ⟨b, hb0, hba⟩
    let c := σ b
    have hcb : c ≠ b := fun h => hfix ⟨b, h⟩
    have hc0 : c ≠ 0 := fun h => hba (σ.injective (h.trans hσa.symm))
    have hca : c ≠ a := fun h => hb0 (σ.injective h)
    have hσc : σ c = b := by
      rcases fin4_all a b c ha0 hb0 hba hc0 hca hcb (σ c) with h | h | h | h
      · exact absurd (σ.injective (h.trans hσa.symm)) hca
      · exact absurd (σ.injective h) hc0
      · exact h
      · exact absurd h (fun hh => hfix ⟨c, hh⟩)
    let e : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (![0, a, b, c])
        (Finite.injective_iff_bijective.mp (fin4_vec_inj ha0 hb0 hba hc0 hca hcb))
    have hσeq : σ = Equiv.swap 0 a * Equiv.swap b c := by
      refine Equiv.ext (fun y => ?_)
      rcases fin4_all a b c ha0 hb0 hba hc0 hca hcb y with rfl | rfl | rfl | rfl
      · simp [a, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hb0) (Ne.symm hc0)]
      · simp [hσa, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hba) (Ne.symm hca)]
      · simp [c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hc0 hca]
      · simp [hσc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hb0 hba]
    left
    refine ⟨?_, ?_, e, rfl, hσa, rfl, hσc⟩
    · rw [hσeq]
      refine Equiv.ext (fun y => ?_)
      rcases fin4_all a b c ha0 hb0 hba hc0 hca hcb y with rfl | rfl | rfl | rfl <;>
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hb0, hba, hc0, hca,
          Ne.symm hb0, Ne.symm hba, Ne.symm hc0, Ne.symm hca]
    · rw [hσeq, map_mul, Equiv.Perm.sign_swap (Ne.symm ha0),
        Equiv.Perm.sign_swap (Ne.symm hcb)]; simp
  · let b := σ a
    have hb0 : b ≠ 0 := hσa
    have hba : b ≠ a := fun h => hfix ⟨a, h⟩
    let c := σ b
    have hcb : c ≠ b := fun h => hfix ⟨b, h⟩
    have hca : c ≠ a := fun h => hb0 (σ.injective h)
    have hc0 : c ≠ 0 := by
      intro h
      rcases fin4_ex3 a b ha0 hb0 hba with ⟨d, hd0, hda, hdb⟩
      rcases fin4_all a b d ha0 hb0 hba hd0 hda hdb (σ d) with hs | hs | hs | hs
      · exact hdb (σ.injective (hs.trans h.symm))
      · exact hd0 (σ.injective hs)
      · exact hda (σ.injective hs)
      · exact hfix ⟨d, hs⟩
    have hσc : σ c = 0 := by
      rcases fin4_all a b c ha0 hb0 hba hc0 hca hcb (σ c) with h | h | h | h
      · exact h
      · exact absurd (σ.injective h) hc0
      · exact absurd (σ.injective h) hca
      · exact absurd h (fun hh => hfix ⟨c, hh⟩)
    let e : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (![0, a, b, c])
        (Finite.injective_iff_bijective.mp (fin4_vec_inj ha0 hb0 hba hc0 hca hcb))
    have hσeq : σ = Equiv.swap 0 c * Equiv.swap 0 b * Equiv.swap 0 a := by
      refine Equiv.ext (fun y => ?_)
      rcases fin4_all a b c ha0 hb0 hba hc0 hca hcb y with rfl | rfl | rfl | rfl
      · simp [a, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, ha0,
          Ne.symm hba, Ne.symm hca]
      · simp [b, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hb0, Ne.symm hcb]
      · simp [c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hb0, hba]
      · simp [hσc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hc0, hca, hcb]
    right
    refine ⟨?_, ?_, e, rfl, rfl, rfl, hσc⟩
    · intro hsq
      have h00 := congr_arg (fun π : Equiv.Perm (Fin 4) => π 0) hsq
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h00
      exact hb0 h00
    · rw [hσeq, map_mul, map_mul, Equiv.Perm.sign_swap (Ne.symm hc0),
        Equiv.Perm.sign_swap (Ne.symm hb0), Equiv.Perm.sign_swap (Ne.symm ha0)]
      simp

private lemma card_fin4_dt :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) =>
      ¬ (∃ u : Fin 4, σ u = u) ∧ σ * σ = 1)).card = 3 := by
  have hS : (Finset.univ.filter (fun a : Fin 4 => a ≠ 0)).card = 3 := by decide
  rw [← hS]
  refine Finset.card_nbij (fun σ => σ 0) ?_ ?_ ?_
  · intro σ hσ
    rw [mem_coe, mem_filter] at hσ ⊢
    exact ⟨mem_univ _, fun h => hσ.2.1 ⟨0, h⟩⟩
  · intro σ1 h1 σ2 h2 heq
    rw [mem_coe, mem_filter] at h1 h2
    have hsq1 : ∀ y, σ1 (σ1 y) = y := fun y => congr_arg (fun π : Equiv.Perm (Fin 4) => π y) h1.2.2
    have hsq2 : ∀ y, σ2 (σ2 y) = y := fun y => congr_arg (fun π : Equiv.Perm (Fin 4) => π y) h2.2.2
    let a := σ1 0
    have ha0 : a ≠ 0 := fun h => h1.2.1 ⟨0, h⟩
    have h20 : σ2 0 = a := heq.symm
    rcases fin4_ex2 a ha0 with ⟨b, hb0, hba⟩
    have h1b_ne : σ1 b ≠ 0 ∧ σ1 b ≠ a ∧ σ1 b ≠ b :=
      ⟨fun h => hba (σ1.injective (h.trans (hsq1 0).symm)),
       fun h => hb0 (σ1.injective h),
       fun h => h1.2.1 ⟨b, h⟩⟩
    have h2b_ne : σ2 b ≠ 0 ∧ σ2 b ≠ a ∧ σ2 b ≠ b :=
      ⟨fun h => hba (σ2.injective (h.trans (by rw [← h20]; exact (hsq2 0).symm))),
       fun h => hb0 (σ2.injective (h.trans h20.symm)),
       fun h => h2.2.1 ⟨b, h⟩⟩
    let c := σ1 b
    have h2bc : σ2 b = c := by
      rcases fin4_all a b c ha0 hb0 hba h1b_ne.1 h1b_ne.2.1 h1b_ne.2.2 (σ2 b) with h | h | h | h
      · exact absurd h h2b_ne.1
      · exact absurd h h2b_ne.2.1
      · exact absurd h h2b_ne.2.2
      · exact h
    refine Equiv.ext (fun y => ?_)
    rcases fin4_all a b c ha0 hb0 hba h1b_ne.1 h1b_ne.2.1 h1b_ne.2.2 y with rfl | rfl | rfl | rfl
    · exact heq
    · rw [hsq1 0, ← h20, hsq2 0]
    · exact h2bc.symm
    · rw [hsq1 b, ← h2bc, hsq2 b]
  · intro a ha
    rw [mem_coe, mem_filter] at ha
    rw [Set.mem_image]
    rcases fin4_ex2 a ha.2 with ⟨b, hb0, hba⟩
    rcases fin4_ex3 a b ha.2 hb0 hba with ⟨c, hc0, hca, hcb⟩
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 a * Equiv.swap b c
    have hσ_vals : σ 0 = a ∧ σ a = 0 ∧ σ b = c ∧ σ c = b :=
      ⟨by simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hb0) (Ne.symm hc0)],
       by simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hba) (Ne.symm hca)],
       by simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hc0 hca],
       by simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hb0 hba]⟩
    refine ⟨σ, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩), hσ_vals.1⟩
    · rintro ⟨u, hu⟩
      rcases fin4_all a b c ha.2 hb0 hba hc0 hca hcb u with rfl | rfl | rfl | rfl
      · exact ha.2 (hσ_vals.1.symm.trans hu)
      · exact ha.2 (hu.symm.trans hσ_vals.2.1)
      · exact hcb (hσ_vals.2.2.1.symm.trans hu)
      · exact hcb (hu.symm.trans hσ_vals.2.2.2)
    · refine Equiv.ext (fun y => ?_)
      rcases fin4_all a b c ha.2 hb0 hba hc0 hca hcb y with rfl | rfl | rfl | rfl <;>
        simp [Equiv.Perm.mul_apply, hσ_vals.1, hσ_vals.2.1, hσ_vals.2.2.1, hσ_vals.2.2.2]

private lemma card_fin4_cy :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) =>
      ¬ (∃ u : Fin 4, σ u = u) ∧ σ * σ ≠ 1)).card = 6 := by
  let S6 : Finset (Fin 4 × Fin 4) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1)
  have hS6 : S6.card = 6 := by decide
  rw [← hS6]
  refine Finset.card_nbij (fun σ => (σ 0, σ (σ 0))) ?_ ?_ ?_
  · intro σ hσ
    rw [mem_coe, mem_filter] at hσ
    rw [mem_coe, mem_filter]
    refine ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, fun h => hσ.2.1 ⟨0, h⟩, ?_,
      fun h => hσ.2.1 ⟨σ 0, h⟩⟩
    intro h0
    rcases fin4_derangement_class hσ.2.1 with ⟨hsq, _, _⟩ | ⟨_, _, e, he0, he1, he2, he3⟩
    · exact hσ.2.2 hsq
    · obtain ⟨j, hj⟩ := e.surjective 0
      rw [← hj] at h0
      fin_cases j
      · change σ (σ (e 0)) = e 0 at h0
        rw [he0, he1] at h0; have := e.injective h0; omega
      · change σ (σ (e 1)) = e 1 at h0
        rw [he1, he2] at h0; have := e.injective h0; omega
      · change σ (σ (e 2)) = e 2 at h0
        rw [he2, he3] at h0; have := e.injective h0; omega
      · change σ (σ (e 3)) = e 3 at h0
        rw [he3, he0] at h0; have := e.injective h0; omega
  · intro σ1 h1 σ2 h2 heq
    rw [mem_coe, mem_filter] at h1 h2
    simp only [Prod.mk.injEq] at heq
    let a := σ1 0; let b := σ1 a
    have h20 : σ2 0 = a := heq.1.symm
    have h2a : σ2 a = b := by rw [← h20]; exact heq.2.symm
    have ha0 : a ≠ 0 := fun h => h1.2.1 ⟨0, h⟩
    have hba : b ≠ a := fun h => h1.2.1 ⟨a, h⟩
    have hb0 : b ≠ 0 := by
      intro h0
      rcases fin4_derangement_class h1.2.1 with ⟨hsq, _, _⟩ | ⟨_, _, e, he0, he1, he2, he3⟩
      · exact h1.2.2 hsq
      · obtain ⟨j, hj⟩ := e.surjective 0
        have h0' : σ1 (σ1 (e j)) = e j := by rw [hj]; exact h0
        fin_cases j
        · change σ1 (σ1 (e 0)) = e 0 at h0'
          rw [he0, he1] at h0'; have := e.injective h0'; omega
        · change σ1 (σ1 (e 1)) = e 1 at h0'
          rw [he1, he2] at h0'; have := e.injective h0'; omega
        · change σ1 (σ1 (e 2)) = e 2 at h0'
          rw [he2, he3] at h0'; have := e.injective h0'; omega
        · change σ1 (σ1 (e 3)) = e 3 at h0'
          rw [he3, he0] at h0'; have := e.injective h0'; omega
    rcases fin4_ex3 a b ha0 hb0 hba with ⟨c, hc0, hca, hcb⟩
    have h1b : σ1 b = c := by
      rcases fin4_all a b c ha0 hb0 hba hc0 hca hcb (σ1 b) with h | h | h | h
      · rcases fin4_all a b c ha0 hb0 hba hc0 hca hcb (σ1 c) with hc' | hc' | hc' | hc'
        · exact absurd (σ1.injective (hc'.trans h.symm)) hcb
        · exact absurd (σ1.injective hc') hc0
        · exact absurd (σ1.injective hc') hca
        · exact absurd hc' (fun hh => h1.2.1 ⟨c, hh⟩)
      · exact absurd (σ1.injective h) hb0
      · exact absurd h (fun hh => h1.2.1 ⟨b, hh⟩)
      · exact h
    have h2b : σ2 b = c := by
      rcases fin4_all a b c ha0 hb0 hba hc0 hca hcb (σ2 b) with h | h | h | h
      · rcases fin4_all a b c ha0 hb0 hba hc0 hca hcb (σ2 c) with hc' | hc' | hc' | hc'
        · exact absurd (σ2.injective (hc'.trans h.symm)) hcb
        · exact absurd (σ2.injective (hc'.trans h20.symm)) hc0
        · exact absurd (σ2.injective (hc'.trans h2a.symm)) hca
        · exact absurd hc' (fun hh => h2.2.1 ⟨c, hh⟩)
      · exact absurd (σ2.injective (h.trans h20.symm)) hb0
      · exact absurd h (fun hh => h2.2.1 ⟨b, hh⟩)
      · exact h
    have h1c : σ1 c = 0 := by
      rcases fin4_all a b c ha0 hb0 hba hc0 hca hcb (σ1 c) with h | h | h | h
      · exact h
      · exact absurd (σ1.injective h) hc0
      · exact absurd (σ1.injective h) hca
      · exact absurd h (fun hh => h1.2.1 ⟨c, hh⟩)
    have h2c : σ2 c = 0 := by
      rcases fin4_all a b c ha0 hb0 hba hc0 hca hcb (σ2 c) with h | h | h | h
      · exact h
      · exact absurd (σ2.injective (h.trans h20.symm)) hc0
      · exact absurd (σ2.injective (h.trans h2a.symm)) hca
      · exact absurd h (fun hh => h2.2.1 ⟨c, hh⟩)
    refine Equiv.ext (fun y => ?_)
    rcases fin4_all a b c ha0 hb0 hba hc0 hca hcb y with rfl | rfl | rfl | rfl
    · exact h20.symm
    · exact h2a.symm
    · exact h1b.trans h2b.symm
    · exact h1c.trans h2c.symm
  · rintro ⟨a, b⟩ hab
    rw [mem_coe, mem_filter] at hab
    rw [Set.mem_image]
    rcases hab.2 with ⟨ha0, hb0, hba⟩
    rcases fin4_ex3 a b ha0 hb0 hba with ⟨c, hc0, hca, hcb⟩
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 c * Equiv.swap 0 b * Equiv.swap 0 a
    have hσ_vals : σ 0 = a ∧ σ a = b ∧ σ b = c ∧ σ c = 0 :=
      ⟨by simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, ha0,
            Ne.symm hba, Ne.symm hca],
       by simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hb0, Ne.symm hcb],
       by simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hb0, hba],
       by simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hc0, hca, hcb]⟩
    refine ⟨σ, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩),
      Prod.ext hσ_vals.1 (by rw [hσ_vals.1, hσ_vals.2.1])⟩
    · rintro ⟨u, hu⟩
      rcases fin4_all a b c ha0 hb0 hba hc0 hca hcb u with rfl | rfl | rfl | rfl
      · exact ha0 (hσ_vals.1.symm.trans hu)
      · exact hba (hσ_vals.2.1.symm.trans hu)
      · exact hcb (hσ_vals.2.2.1.symm.trans hu)
      · exact hc0 (hu.symm.trans hσ_vals.2.2.2)
    · intro hsq
      have h00 := congr_arg (fun π : Equiv.Perm (Fin 4) => π 0) hsq
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hσ_vals.1, hσ_vals.2.1] at h00
      exact hb0 h00

private lemma sum_inj_four_eq {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) R} (hΩ : Ω.transpose = -Ω) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → Fin n => Function.Injective x),
      (Matrix.of (fun u v : Fin 4 => Ω (x u) (x v))).det =
    3 * (Matrix.trace (Ω ^ 2)) ^ 2 - 6 * Matrix.trace (Ω ^ 4) := by
  have hdrop : ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → Fin n => Function.Injective x),
      (Matrix.of (fun u v : Fin 4 => Ω (x u) (x v))).det =
      ∑ x : Fin 4 → Fin n, (Matrix.of (fun u v : Fin 4 => Ω (x u) (x v))).det := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ?_)
    rw [mem_filter] at hx
    have hnot : ¬ Function.Injective x := fun hinj => hx ⟨mem_univ _, hinj⟩
    unfold Function.Injective at hnot; push Not at hnot
    rcases hnot with ⟨p, q, hxpq, hpq⟩
    exact Matrix.det_zero_of_column_eq hpq (fun i => by simp [Matrix.of_apply, hxpq])
  refine hdrop.trans ?_
  have hexp : ∑ x : Fin 4 → Fin n, (Matrix.of (fun u v : Fin 4 => Ω (x u) (x v))).det =
      ∑ x : Fin 4 → Fin n, ∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : R) * ∏ u : Fin 4, Ω (x (σ u)) (x u) :=
    Finset.sum_congr rfl (fun x _ => by simp only [Matrix.det_apply', Matrix.of_apply])
  rw [hexp, Finset.sum_comm]
  have hbij4 : ∀ (F : Fin n → Fin n → Fin n → Fin n → R),
      ∑ x : Fin 4 → Fin n, F (x 0) (x 1) (x 2) (x 3) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, F a b c d := by
    intro F
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Finset.sum_nbij (fun x => (((x 0, x 1), x 2), x 3)) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x1 _ x2 _ h
      simp only [Prod.mk.injEq] at h
      funext u; fin_cases u <;> [exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2]
    · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩ _; rw [Set.mem_image]
      exact ⟨![a, b, c, d], mem_coe.mpr (mem_univ _), rfl⟩
    · intro _ _; rfl
  have hdt : ∀ (e : Equiv.Perm (Fin 4)),
      (∑ x : Fin 4 → Fin n, Ω (x (e 1)) (x (e 0)) * Ω (x (e 0)) (x (e 1)) *
        Ω (x (e 3)) (x (e 2)) * Ω (x (e 2)) (x (e 3))) = (Matrix.trace (Ω ^ 2)) ^ 2 := by
    intro e
    have hre : ∑ x : Fin 4 → Fin n,
        Ω (x (e 1)) (x (e 0)) * Ω (x (e 0)) (x (e 1)) *
          Ω (x (e 3)) (x (e 2)) * Ω (x (e 2)) (x (e 3)) =
        ∑ x : Fin 4 → Fin n,
          Ω (x 1) (x 0) * Ω (x 0) (x 1) * Ω (x 3) (x 2) * Ω (x 2) (x 3) :=
      Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) _ _ (fun x => by
        simp [Equiv.arrowCongr_apply])
    rw [hre, hbij4 (fun a b c d => Ω b a * Ω a b * Ω d c * Ω c d)]
    have htr2 : Matrix.trace (Ω ^ 2) = ∑ a : Fin n, ∑ b : Fin n, Ω b a * Ω a b := by
      unfold Matrix.trace; simp only [Matrix.diag, sq, Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => mul_comm _ _))
    have hmul : ∀ a b c d : Fin n,
        Ω b a * Ω a b * Ω d c * Ω c d = (Ω b a * Ω a b) * (Ω d c * Ω c d) :=
      fun _ _ _ _ => by ring
    simp_rw [hmul, ← Finset.mul_sum, ← htr2, ← Finset.sum_mul, ← htr2, sq]
  have hcy : ∀ (e : Equiv.Perm (Fin 4)),
      (∑ x : Fin 4 → Fin n, Ω (x (e 1)) (x (e 0)) * Ω (x (e 2)) (x (e 1)) *
        Ω (x (e 3)) (x (e 2)) * Ω (x (e 0)) (x (e 3))) = Matrix.trace (Ω ^ 4) := by
    intro e
    have hre : ∑ x : Fin 4 → Fin n,
        Ω (x (e 1)) (x (e 0)) * Ω (x (e 2)) (x (e 1)) *
          Ω (x (e 3)) (x (e 2)) * Ω (x (e 0)) (x (e 3)) =
        ∑ x : Fin 4 → Fin n,
          Ω (x 1) (x 0) * Ω (x 2) (x 1) * Ω (x 3) (x 2) * Ω (x 0) (x 3) :=
      Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) _ _ (fun x => by
        simp [Equiv.arrowCongr_apply])
    rw [hre, hbij4 (fun a b c d => Ω b a * Ω c b * Ω d c * Ω a d)]
    rw [show Ω ^ 4 = Ω * (Ω * (Ω * Ω)) by rw [pow_succ', pow_succ', pow_succ', pow_one]]
    unfold Matrix.trace; simp only [Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun c _ =>
      Finset.sum_congr rfl (fun b _ => by ring)))
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      ∑ x : Fin 4 → Fin n, (Equiv.Perm.sign σ : R) * ∏ u : Fin 4, Ω (x (σ u)) (x u) =
      if ∃ u : Fin 4, σ u = u then 0
      else if σ * σ = 1 then (Matrix.trace (Ω ^ 2)) ^ 2
      else -Matrix.trace (Ω ^ 4) := by
    intro σ
    rw [← Finset.mul_sum]
    by_cases hfix : ∃ u : Fin 4, σ u = u
    · rw [if_pos hfix]
      rcases hfix with ⟨u, hu⟩
      have h0 : ∑ x : Fin 4 → Fin n, ∏ v : Fin 4, Ω (x (σ v)) (x v) = 0 :=
        Finset.sum_eq_zero (fun x _ => Finset.prod_eq_zero (mem_univ u) (by rw [hu, skew_diag hΩ]))
      rw [h0, mul_zero]
    · rw [if_neg hfix]
      rcases fin4_derangement_class hfix with
        ⟨hsq, hsgn, e, he0, he1, he2, he3⟩ | ⟨hsq, hsgn, e, he0, he1, he2, he3⟩
      · rw [if_pos hsq, hsgn]
        have hprod : ∀ x : Fin 4 → Fin n,
            ∏ u : Fin 4, Ω (x (σ u)) (x u) =
              Ω (x (e 1)) (x (e 0)) * Ω (x (e 0)) (x (e 1)) *
              Ω (x (e 3)) (x (e 2)) * Ω (x (e 2)) (x (e 3)) := fun x => by
          rw [← Equiv.prod_comp e (fun u => Ω (x (σ u)) (x u)), Fin.prod_univ_four,
            he0, he1, he2, he3]
        simp_rw [hprod]; rw [hdt e]; simp
      · rw [if_neg hsq, hsgn]
        have hprod : ∀ x : Fin 4 → Fin n,
            ∏ u : Fin 4, Ω (x (σ u)) (x u) =
              Ω (x (e 1)) (x (e 0)) * Ω (x (e 2)) (x (e 1)) *
              Ω (x (e 3)) (x (e 2)) * Ω (x (e 0)) (x (e 3)) := fun x => by
          rw [← Equiv.prod_comp e (fun u => Ω (x (σ u)) (x u)), Fin.prod_univ_four,
            he0, he1, he2, he3]
        simp_rw [hprod]; rw [hcy e]; simp
  simp_rw [hterm]
  have hsum_eval : ∑ σ : Equiv.Perm (Fin 4),
      (if ∃ u : Fin 4, σ u = u then (0 : R)
        else if σ * σ = 1 then (Matrix.trace (Ω ^ 2)) ^ 2
        else -Matrix.trace (Ω ^ 4)) =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) =>
          ¬ (∃ u : Fin 4, σ u = u) ∧ σ * σ = 1)).card : R) * (Matrix.trace (Ω ^ 2)) ^ 2 +
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) =>
          ¬ (∃ u : Fin 4, σ u = u) ∧ σ * σ ≠ 1)).card : R) * (-Matrix.trace (Ω ^ 4)) := by
    have hsplit : ∀ σ : Equiv.Perm (Fin 4),
        (if ∃ u : Fin 4, σ u = u then (0 : R)
          else if σ * σ = 1 then (Matrix.trace (Ω ^ 2)) ^ 2
          else -Matrix.trace (Ω ^ 4)) =
        (if ¬ (∃ u : Fin 4, σ u = u) ∧ σ * σ = 1 then (Matrix.trace (Ω ^ 2)) ^ 2 else 0) +
        (if ¬ (∃ u : Fin 4, σ u = u) ∧ σ * σ ≠ 1 then -Matrix.trace (Ω ^ 4) else 0) := by
      intro σ
      by_cases h1 : ∃ u : Fin 4, σ u = u
      · simp [h1]
      · by_cases h2 : σ * σ = 1 <;> simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eval, card_fin4_dt, card_fin4_cy]
  push_cast; ring

private lemma trace_extDeriv_pow_four {R : Type*} [CommRing R] [Algebra ℚ R] {n r : ℕ}
    (hn : 4 ≤ n) {Ω : Matrix (Fin n) (Fin n) R} (hΩ : Ω.transpose = -Ω) :
    Matrix.trace (extDerivMatrix Ω r ^ 4) =
      3 * (binomZ (n - 4) ((r : ℤ) - 2) : R) * (Matrix.trace (Ω ^ 2)) ^ 2 +
      ((binomZ (n - 4) ((r : ℤ) - 1) - 4 * binomZ (n - 4) ((r : ℤ) - 2) +
        binomZ (n - 4) ((r : ℤ) - 3) : ℤ) : R) * Matrix.trace (Ω ^ 4) := by
  -- Expand diagonal entries of M^4 using part4Equiv!
  have hpat31 : ∀ (i : Fin 4) (v : Fin 2),
      (Finset.univ.filter (fun t : Fin 4 => pat31 i t = v)).card = if v = 0 then 3 else 1 := by
    decide
  have hpat22 : ∀ (i : Fin 3) (v : Fin 2),
      (Finset.univ.filter (fun t : Fin 4 => pat22 i t = v)).card = 2 := by
    decide
  have hpat211 : ∀ (i : Fin 6) (v : Fin 3),
      (Finset.univ.filter (fun t : Fin 4 => pat211 i t = v)).card = if v = 0 then 2 else 1 := by
    decide
  have hdiag : ∀ S : BasisForm n r,
      (extDerivMatrix Ω r ^ 4) S S =
      (∑ g ∈ Finset.univ.filter (fun g : Fin 1 → Fin r => Function.Injective g),
        (Ω ^ 4) (S.1.orderIsoOfFin S.2 (g 0)).1 (S.1.orderIsoOfFin S.2 (g 0)).1) +
      4 * (∑ g ∈ Finset.univ.filter (fun g : Fin 2 → Fin r => Function.Injective g),
        (Matrix.of (fun u v : Fin 2 =>
          (Ω ^ (if v = 0 then 3 else 1))
            (S.1.orderIsoOfFin S.2 (g u)).1 (S.1.orderIsoOfFin S.2 (g v)).1)).det) +
      3 * (∑ g ∈ Finset.univ.filter (fun g : Fin 2 → Fin r => Function.Injective g),
        (Matrix.of (fun u v : Fin 2 =>
          (Ω ^ 2) (S.1.orderIsoOfFin S.2 (g u)).1 (S.1.orderIsoOfFin S.2 (g v)).1)).det) +
      6 * (∑ g ∈ Finset.univ.filter (fun g : Fin 3 → Fin r => Function.Injective g),
        (Matrix.of (fun u v : Fin 3 =>
          (Ω ^ (if v = 0 then 2 else 1))
            (S.1.orderIsoOfFin S.2 (g u)).1 (S.1.orderIsoOfFin S.2 (g v)).1)).det) +
      (∑ g ∈ Finset.univ.filter (fun g : Fin 4 → Fin r => Function.Injective g),
        (Matrix.of (fun u v : Fin 4 =>
          Ω (S.1.orderIsoOfFin S.2 (g u)).1 (S.1.orderIsoOfFin S.2 (g v)).1)).det) := by
    intro S
    rw [extDerivMatrix_pow_apply, ← (part4Equiv r).sum_comp]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hsum_sub : ∀ {d : ℕ} (F : (Fin d → Fin r) → R),
        ∑ g : InjFun d r, F g.1 =
          ∑ g ∈ Finset.univ.filter (fun g : Fin d → Fin r => Function.Injective g), F g := by
      intro d F
      exact (Finset.sum_subtype
        (Finset.univ.filter (fun g : Fin d → Fin r => Function.Injective g))
        (fun g => by simp) F).symm
    -- Term 1: {4}
    have ht1 : ∑ g : InjFun 1 r,
        (Matrix.of (fun i j : Fin r =>
          (Ω ^ (Finset.univ.filter (fun t : Fin 4 => (part4Equiv r (Sum.inl g)) t = j)).card)
            (S.1.orderIsoOfFin S.2 i).1 (S.1.orderIsoOfFin S.2 j).1)).det =
        ∑ g ∈ Finset.univ.filter (fun g : Fin 1 → Fin r => Function.Injective g),
          (Ω ^ 4) (S.1.orderIsoOfFin S.2 (g 0)).1 (S.1.orderIsoOfFin S.2 (g 0)).1 := by
      rw [← hsum_sub]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      change (Matrix.of (fun i j : Fin r =>
        (Ω ^ (Finset.univ.filter (fun t : Fin 4 =>
          g.1 ((fun _ : Fin 4 => (0 : Fin 1)) t) = j)).card)
          (S.1.orderIsoOfFin S.2 i).1 (S.1.orderIsoOfFin S.2 j).1)).det = _
      rw [det_comp_pat Ω S (fun _ : Fin 4 => (0 : Fin 1)) g.1 g.2, Matrix.det_fin_one]
      simp [Matrix.of_apply]
    -- Term 2: {3, 1}
    have ht2 : ∑ x : Fin 4 × InjFun 2 r,
        (Matrix.of (fun i j : Fin r =>
          (Ω ^ (Finset.univ.filter (fun t : Fin 4 =>
            (part4Equiv r (Sum.inr (Sum.inl x))) t = j)).card)
            (S.1.orderIsoOfFin S.2 i).1 (S.1.orderIsoOfFin S.2 j).1)).det =
        4 * ∑ g ∈ Finset.univ.filter (fun g : Fin 2 → Fin r => Function.Injective g),
          (Matrix.of (fun u v : Fin 2 =>
            (Ω ^ (if v = 0 then 3 else 1))
              (S.1.orderIsoOfFin S.2 (g u)).1 (S.1.orderIsoOfFin S.2 (g v)).1)).det := by
      rw [Fintype.sum_prod_type, ← hsum_sub]
      have hconst : ∀ i : Fin 4, ∑ g : InjFun 2 r,
          (Matrix.of (fun a b : Fin r =>
            (Ω ^ (Finset.univ.filter (fun t : Fin 4 =>
              (part4Equiv r (Sum.inr (Sum.inl (i, g)))) t = b)).card)
              (S.1.orderIsoOfFin S.2 a).1 (S.1.orderIsoOfFin S.2 b).1)).det =
          ∑ g : InjFun 2 r, (Matrix.of (fun u v : Fin 2 =>
            (Ω ^ (if v = 0 then 3 else 1))
              (S.1.orderIsoOfFin S.2 (g.1 u)).1 (S.1.orderIsoOfFin S.2 (g.1 v)).1)).det := by
        intro i
        refine Finset.sum_congr rfl (fun g _ => ?_)
        change (Matrix.of (fun a b : Fin r =>
          (Ω ^ (Finset.univ.filter (fun t : Fin 4 => g.1 (pat31 i t) = b)).card)
            (S.1.orderIsoOfFin S.2 a).1 (S.1.orderIsoOfFin S.2 b).1)).det = _
        rw [det_comp_pat Ω S (pat31 i) g.1 g.2]
        congr 1; ext u v; simp only [Matrix.of_apply, hpat31]
      simp_rw [hconst, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    -- Term 3: {2, 2}
    have ht3 : ∑ x : Fin 3 × InjFun 2 r,
        (Matrix.of (fun i j : Fin r =>
          (Ω ^ (Finset.univ.filter (fun t : Fin 4 =>
            (part4Equiv r (Sum.inr (Sum.inr (Sum.inl x)))) t = j)).card)
            (S.1.orderIsoOfFin S.2 i).1 (S.1.orderIsoOfFin S.2 j).1)).det =
        3 * ∑ g ∈ Finset.univ.filter (fun g : Fin 2 → Fin r => Function.Injective g),
          (Matrix.of (fun u v : Fin 2 =>
            (Ω ^ 2) (S.1.orderIsoOfFin S.2 (g u)).1 (S.1.orderIsoOfFin S.2 (g v)).1)).det := by
      rw [Fintype.sum_prod_type, ← hsum_sub]
      have hconst : ∀ i : Fin 3, ∑ g : InjFun 2 r,
          (Matrix.of (fun a b : Fin r =>
            (Ω ^ (Finset.univ.filter (fun t : Fin 4 =>
              (part4Equiv r (Sum.inr (Sum.inr (Sum.inl (i, g))))) t = b)).card)
              (S.1.orderIsoOfFin S.2 a).1 (S.1.orderIsoOfFin S.2 b).1)).det =
          ∑ g : InjFun 2 r, (Matrix.of (fun u v : Fin 2 =>
            (Ω ^ 2) (S.1.orderIsoOfFin S.2 (g.1 u)).1 (S.1.orderIsoOfFin S.2 (g.1 v)).1)).det := by
        intro i
        refine Finset.sum_congr rfl (fun g _ => ?_)
        change (Matrix.of (fun a b : Fin r =>
          (Ω ^ (Finset.univ.filter (fun t : Fin 4 => g.1 (pat22 i t) = b)).card)
            (S.1.orderIsoOfFin S.2 a).1 (S.1.orderIsoOfFin S.2 b).1)).det = _
        rw [det_comp_pat Ω S (pat22 i) g.1 g.2]
        congr 1; ext u v; simp only [Matrix.of_apply, hpat22]
      simp_rw [hconst, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    -- Term 4: {2, 1, 1}
    have ht4 : ∑ x : Fin 6 × InjFun 3 r,
        (Matrix.of (fun i j : Fin r =>
          (Ω ^ (Finset.univ.filter (fun t : Fin 4 =>
            (part4Equiv r (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) t = j)).card)
            (S.1.orderIsoOfFin S.2 i).1 (S.1.orderIsoOfFin S.2 j).1)).det =
        6 * ∑ g ∈ Finset.univ.filter (fun g : Fin 3 → Fin r => Function.Injective g),
          (Matrix.of (fun u v : Fin 3 =>
            (Ω ^ (if v = 0 then 2 else 1))
              (S.1.orderIsoOfFin S.2 (g u)).1 (S.1.orderIsoOfFin S.2 (g v)).1)).det := by
      rw [Fintype.sum_prod_type, ← hsum_sub]
      have hconst : ∀ i : Fin 6, ∑ g : InjFun 3 r,
          (Matrix.of (fun a b : Fin r =>
            (Ω ^ (Finset.univ.filter (fun t : Fin 4 =>
              (part4Equiv r (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, g)))))) t = b)).card)
              (S.1.orderIsoOfFin S.2 a).1 (S.1.orderIsoOfFin S.2 b).1)).det =
          ∑ g : InjFun 3 r, (Matrix.of (fun u v : Fin 3 =>
            (Ω ^ (if v = 0 then 2 else 1))
              (S.1.orderIsoOfFin S.2 (g.1 u)).1 (S.1.orderIsoOfFin S.2 (g.1 v)).1)).det := by
        intro i
        refine Finset.sum_congr rfl (fun g _ => ?_)
        change (Matrix.of (fun a b : Fin r =>
          (Ω ^ (Finset.univ.filter (fun t : Fin 4 => g.1 (pat211 i t) = b)).card)
            (S.1.orderIsoOfFin S.2 a).1 (S.1.orderIsoOfFin S.2 b).1)).det = _
        rw [det_comp_pat Ω S (pat211 i) g.1 g.2]
        congr 1; ext u v; simp only [Matrix.of_apply, hpat211]
      simp_rw [hconst, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    -- Term 5: {1, 1, 1, 1}
    have ht5 : ∑ g : InjFun 4 r,
        (Matrix.of (fun i j : Fin r =>
          (Ω ^ (Finset.univ.filter (fun t : Fin 4 =>
            (part4Equiv r (Sum.inr (Sum.inr (Sum.inr (Sum.inr g))))) t = j)).card)
            (S.1.orderIsoOfFin S.2 i).1 (S.1.orderIsoOfFin S.2 j).1)).det =
        ∑ g ∈ Finset.univ.filter (fun g : Fin 4 → Fin r => Function.Injective g),
          (Matrix.of (fun u v : Fin 4 =>
            Ω (S.1.orderIsoOfFin S.2 (g u)).1 (S.1.orderIsoOfFin S.2 (g v)).1)).det := by
      rw [← hsum_sub]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      change (Matrix.of (fun a b : Fin r =>
        (Ω ^ (Finset.univ.filter (fun t : Fin 4 => g.1 (id t) = b)).card)
          (S.1.orderIsoOfFin S.2 a).1 (S.1.orderIsoOfFin S.2 b).1)).det = _
      rw [det_comp_pat Ω S id g.1 g.2]
      congr 1; ext u v
      have hc1 : (Finset.univ.filter (fun t : Fin 4 => t = v)).card = 1 := by
        rw [Finset.filter_eq', if_pos (mem_univ v), card_singleton]
      simp only [Matrix.of_apply, id, hc1, pow_one]
    rw [ht1, ht2, ht3, ht4, ht5]; ring
  -- Now sum over all S : BasisForm n r using sum_basisForm_inj!
  unfold Matrix.trace; simp only [Matrix.diag]
  rw [Finset.sum_congr rfl (fun S _ => hdiag S)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs1 := sum_basisForm_inj (n := n) (r := r)
    (F := fun x : Fin 1 → Fin n => (Ω ^ 4) (x 0) (x 0))
  have hs2 := sum_basisForm_inj (n := n) (r := r)
    (F := fun x : Fin 2 → Fin n =>
      (Matrix.of (fun u v : Fin 2 => (Ω ^ (if v = 0 then 3 else 1)) (x u) (x v))).det)
  have hs3 := sum_basisForm_inj (n := n) (r := r)
    (F := fun x : Fin 2 → Fin n =>
      (Matrix.of (fun u v : Fin 2 => (Ω ^ 2) (x u) (x v))).det)
  have hs4 := sum_basisForm_inj (n := n) (r := r)
    (F := fun x : Fin 3 → Fin n =>
      (Matrix.of (fun u v : Fin 3 => (Ω ^ (if v = 0 then 2 else 1)) (x u) (x v))).det)
  have hs5 := sum_basisForm_inj (n := n) (r := r)
    (F := fun x : Fin 4 → Fin n =>
      (Matrix.of (fun u v : Fin 4 => Ω (x u) (x v))).det)
  dsimp only at hs1 hs2 hs3 hs4 hs5
  rw [hs1, hs2, hs3, hs4, hs5]
  have hsum1 : ∑ x ∈ Finset.univ.filter (fun x : Fin 1 → Fin n => Function.Injective x),
      (Ω ^ 4) (x 0) (x 0) = Matrix.trace (Ω ^ 4) := by
    unfold Matrix.trace; simp only [Matrix.diag]
    refine Finset.sum_nbij (fun x => x 0) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x1 _ x2 _ h; funext u; fin_cases u; exact h
    · intro a _; rw [Set.mem_image]
      exact ⟨fun _ => a,
        mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun u1 u2 _ => Subsingleton.elim u1 u2⟩), rfl⟩
    · intro _ _; rfl
  rw [hsum1, sum_inj_cube_eq hΩ, sum_inj_sq_sq_eq Ω, sum_inj_two_one_one_eq hΩ, sum_inj_four_eq hΩ]
  -- Apply Pascal's identity for binomZ to simplify the integer coefficients!
  have hb3 : binomZ (n - 3) ((r : ℤ) - 3) =
      binomZ (n - 4) ((r : ℤ) - 3) + binomZ (n - 4) ((r : ℤ) - 4) := by
    have h := binomZ_succ (n - 4) ((r : ℤ) - 3)
    rw [show n - 4 + 1 = n - 3 by omega, show (r : ℤ) - 3 - 1 = (r : ℤ) - 4 by ring] at h
    exact h
  have hb2 : binomZ (n - 2) ((r : ℤ) - 2) =
      binomZ (n - 4) ((r : ℤ) - 2) + 2 * binomZ (n - 4) ((r : ℤ) - 3) +
        binomZ (n - 4) ((r : ℤ) - 4) := by
    have h1 := binomZ_succ (n - 3) ((r : ℤ) - 2)
    have h2 := binomZ_succ (n - 4) ((r : ℤ) - 2)
    rw [show n - 3 + 1 = n - 2 by omega, show (r : ℤ) - 2 - 1 = (r : ℤ) - 3 by ring] at h1
    rw [show n - 4 + 1 = n - 3 by omega, show (r : ℤ) - 2 - 1 = (r : ℤ) - 3 by ring] at h2
    linarith
  have hb1 : binomZ (n - 1) ((r : ℤ) - 1) =
      binomZ (n - 4) ((r : ℤ) - 1) + 3 * binomZ (n - 4) ((r : ℤ) - 2) +
        3 * binomZ (n - 4) ((r : ℤ) - 3) + binomZ (n - 4) ((r : ℤ) - 4) := by
    have h1 := binomZ_succ (n - 2) ((r : ℤ) - 1)
    have h2 := binomZ_succ (n - 3) ((r : ℤ) - 1)
    have h3 := binomZ_succ (n - 4) ((r : ℤ) - 1)
    have h4 := binomZ_succ (n - 4) ((r : ℤ) - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show (r : ℤ) - 1 - 1 = (r : ℤ) - 2 by ring] at h1
    rw [show n - 3 + 1 = n - 2 by omega, show (r : ℤ) - 1 - 1 = (r : ℤ) - 2 by ring] at h2
    rw [show n - 4 + 1 = n - 3 by omega, show (r : ℤ) - 1 - 1 = (r : ℤ) - 2 by ring] at h3
    rw [show n - 4 + 1 = n - 3 by omega, show (r : ℤ) - 2 - 1 = (r : ℤ) - 3 by ring] at h4
    linarith
  have hb3R : (binomZ (n - 3) ((r : ℤ) - 3) : R) =
      (binomZ (n - 4) ((r : ℤ) - 3) : R) + (binomZ (n - 4) ((r : ℤ) - 4) : R) := by
    simpa using congr_arg (Int.cast (R := R)) hb3
  have hb2R : (binomZ (n - 2) ((r : ℤ) - 2) : R) =
      (binomZ (n - 4) ((r : ℤ) - 2) : R) + 2 * (binomZ (n - 4) ((r : ℤ) - 3) : R) +
        (binomZ (n - 4) ((r : ℤ) - 4) : R) := by
    simpa using congr_arg (Int.cast (R := R)) hb2
  have hb1R : (binomZ (n - 1) ((r : ℤ) - 1) : R) =
      (binomZ (n - 4) ((r : ℤ) - 1) : R) + 3 * (binomZ (n - 4) ((r : ℤ) - 2) : R) +
        3 * (binomZ (n - 4) ((r : ℤ) - 3) : R) + (binomZ (n - 4) ((r : ℤ) - 4) : R) := by
    simpa using congr_arg (Int.cast (R := R)) hb1
  push_cast
  rw [hb1R, hb2R, hb3R]
  unfold Matrix.trace; simp only [Matrix.diag]
  ring

private lemma pontryaginClass_extDeriv_one {R : Type*} [CommRing R] [Algebra ℚ R] {n r : ℕ}
    (hn : 2 ≤ n) {Ω : Matrix (Fin n) (Fin n) R} (hΩ : Ω.transpose = -Ω) :
    pontryaginClass (extDerivMatrix Ω r) 1 =
      (binomZ (n - 2) ((r : ℤ) - 1) : R) * pontryaginClass Ω 1 := by
  apply eq_of_nat_mul_eq (R := R) (m := 2) (by decide)
  simp only [Nat.cast_ofNat]
  rw [pontryaginClass_one (extDerivMatrix_transpose hΩ r), trace_extDeriv_sq hn hΩ]
  have h1 := pontryaginClass_one hΩ
  calc -((binomZ (n - 2) ((r : ℤ) - 1) : R) * Matrix.trace (Ω ^ 2))
      = (binomZ (n - 2) ((r : ℤ) - 1) : R) * (-Matrix.trace (Ω ^ 2)) := by ring
    _ = (binomZ (n - 2) ((r : ℤ) - 1) : R) * (2 * pontryaginClass Ω 1) := by rw [← h1]
    _ = 2 * ((binomZ (n - 2) ((r : ℤ) - 1) : R) * pontryaginClass Ω 1) := by ring

private lemma pontryaginClass_extDeriv_two {R : Type*} [CommRing R] [Algebra ℚ R] {n r : ℕ}
    (hn : 4 ≤ n) {Ω : Matrix (Fin n) (Fin n) R} (hΩ : Ω.transpose = -Ω) :
    pontryaginClass (extDerivMatrix Ω r) 2 =
      ((Nat.choose (binomZ (n - 2) ((r : ℤ) - 1)).toNat 2 : ℕ) : R) *
          (pontryaginClass Ω 1) ^ 2 +
        ((binomZ (n - 4) ((r : ℤ) - 1) - 4 * binomZ (n - 4) ((r : ℤ) - 2) +
          binomZ (n - 4) ((r : ℤ) - 3) : ℤ) : R) * pontryaginClass Ω 2 := by
  apply eq_of_nat_mul_eq (R := R) (m := 8) (by decide)
  simp only [Nat.cast_ofNat]
  rw [pontryaginClass_two (extDerivMatrix_transpose hΩ r),
    trace_extDeriv_sq (by omega) hΩ, trace_extDeriv_pow_four hn hΩ]
  have hp1 := pontryaginClass_one hΩ
  have hp2 := pontryaginClass_two hΩ
  have htr2 : Matrix.trace (Ω ^ 2) = -(2 * pontryaginClass Ω 1) := by
    calc Matrix.trace (Ω ^ 2) = -(-Matrix.trace (Ω ^ 2)) := (neg_neg _).symm
      _ = -(2 * pontryaginClass Ω 1) := by rw [← hp1]
  have htr4 : 2 * Matrix.trace (Ω ^ 4) =
      4 * (pontryaginClass Ω 1) ^ 2 - 8 * pontryaginClass Ω 2 := by
    have hsq : (Matrix.trace (Ω ^ 2)) ^ 2 = 4 * (pontryaginClass Ω 1) ^ 2 := by
      rw [htr2]; ring
    rw [hsq] at hp2
    calc 2 * Matrix.trace (Ω ^ 4)
        = 4 * (pontryaginClass Ω 1) ^ 2 -
            (4 * (pontryaginClass Ω 1) ^ 2 - 2 * Matrix.trace (Ω ^ 4)) := by ring
      _ = 4 * (pontryaginClass Ω 1) ^ 2 - 8 * pontryaginClass Ω 2 := by rw [← hp2]
  have hc1_eq : binomZ (n - 2) ((r : ℤ) - 1) =
      binomZ (n - 4) ((r : ℤ) - 1) + 2 * binomZ (n - 4) ((r : ℤ) - 2) +
        binomZ (n - 4) ((r : ℤ) - 3) := by
    have h1 := binomZ_succ (n - 3) ((r : ℤ) - 1)
    have h2 := binomZ_succ (n - 4) ((r : ℤ) - 1)
    have h3 := binomZ_succ (n - 4) ((r : ℤ) - 2)
    rw [show n - 3 + 1 = n - 2 by omega, show (r : ℤ) - 1 - 1 = (r : ℤ) - 2 by ring] at h1
    rw [show n - 4 + 1 = n - 3 by omega, show (r : ℤ) - 1 - 1 = (r : ℤ) - 2 by ring] at h2
    rw [show n - 4 + 1 = n - 3 by omega, show (r : ℤ) - 2 - 1 = (r : ℤ) - 3 by ring] at h3
    linarith
  have hto : ((binomZ (n - 2) ((r : ℤ) - 1)).toNat : ℤ) = binomZ (n - 2) ((r : ℤ) - 1) :=
    Int.toNat_of_nonneg (binomZ_nonneg _ _)
  have hch2 : (2 : ℤ) * (Nat.choose (binomZ (n - 2) ((r : ℤ) - 1)).toNat 2 : ℤ) =
      binomZ (n - 2) ((r : ℤ) - 1) ^ 2 - binomZ (n - 2) ((r : ℤ) - 1) := by
    rw [two_mul_choose_two_int, hto]
  have hch2R : (2 : R) * ((Nat.choose (binomZ (n - 2) ((r : ℤ) - 1)).toNat 2 : ℕ) : R) =
      (binomZ (n - 2) ((r : ℤ) - 1) : R) ^ 2 - (binomZ (n - 2) ((r : ℤ) - 1) : R) := by
    simpa using congr_arg (Int.cast (R := R)) hch2
  have hc1R : (binomZ (n - 2) ((r : ℤ) - 1) : R) =
      (binomZ (n - 4) ((r : ℤ) - 1) : R) + 2 * (binomZ (n - 4) ((r : ℤ) - 2) : R) +
        (binomZ (n - 4) ((r : ℤ) - 3) : R) := by
    simpa using congr_arg (Int.cast (R := R)) hc1_eq
  calc ((binomZ (n - 2) ((r : ℤ) - 1) : R) * Matrix.trace (Ω ^ 2)) ^ 2 -
        2 * (3 * (binomZ (n - 4) ((r : ℤ) - 2) : R) * (Matrix.trace (Ω ^ 2)) ^ 2 +
          ((binomZ (n - 4) ((r : ℤ) - 1) - 4 * binomZ (n - 4) ((r : ℤ) - 2) +
            binomZ (n - 4) ((r : ℤ) - 3) : ℤ) : R) * Matrix.trace (Ω ^ 4))
      = (binomZ (n - 2) ((r : ℤ) - 1) : R) ^ 2 * (Matrix.trace (Ω ^ 2)) ^ 2 -
        6 * (binomZ (n - 4) ((r : ℤ) - 2) : R) * (Matrix.trace (Ω ^ 2)) ^ 2 -
        ((binomZ (n - 4) ((r : ℤ) - 1) - 4 * binomZ (n - 4) ((r : ℤ) - 2) +
          binomZ (n - 4) ((r : ℤ) - 3) : ℤ) : R) * (2 * Matrix.trace (Ω ^ 4)) := by ring
    _ = (binomZ (n - 2) ((r : ℤ) - 1) : R) ^ 2 * (-(2 * pontryaginClass Ω 1)) ^ 2 -
        6 * (binomZ (n - 4) ((r : ℤ) - 2) : R) * (-(2 * pontryaginClass Ω 1)) ^ 2 -
        ((binomZ (n - 4) ((r : ℤ) - 1) - 4 * binomZ (n - 4) ((r : ℤ) - 2) +
          binomZ (n - 4) ((r : ℤ) - 3) : ℤ) : R) *
          (4 * (pontryaginClass Ω 1) ^ 2 - 8 * pontryaginClass Ω 2) := by rw [htr2, htr4]
    _ = 4 * ((binomZ (n - 2) ((r : ℤ) - 1) : R) ^ 2 -
          ((binomZ (n - 4) ((r : ℤ) - 1) : R) + 2 * (binomZ (n - 4) ((r : ℤ) - 2) : R) +
            (binomZ (n - 4) ((r : ℤ) - 3) : R))) * (pontryaginClass Ω 1) ^ 2 +
        8 * ((binomZ (n - 4) ((r : ℤ) - 1) - 4 * binomZ (n - 4) ((r : ℤ) - 2) +
          binomZ (n - 4) ((r : ℤ) - 3) : ℤ) : R) * pontryaginClass Ω 2 := by
        push_cast; ring
    _ = 4 * ((binomZ (n - 2) ((r : ℤ) - 1) : R) ^ 2 - (binomZ (n - 2) ((r : ℤ) - 1) : R)) *
          (pontryaginClass Ω 1) ^ 2 +
        8 * ((binomZ (n - 4) ((r : ℤ) - 1) - 4 * binomZ (n - 4) ((r : ℤ) - 2) +
          binomZ (n - 4) ((r : ℤ) - 3) : ℤ) : R) * pontryaginClass Ω 2 := by rw [← hc1R]
    _ = 4 * (2 * ((Nat.choose (binomZ (n - 2) ((r : ℤ) - 1)).toNat 2 : ℕ) : R)) *
          (pontryaginClass Ω 1) ^ 2 +
        8 * ((binomZ (n - 4) ((r : ℤ) - 1) - 4 * binomZ (n - 4) ((r : ℤ) - 2) +
          binomZ (n - 4) ((r : ℤ) - 3) : ℤ) : R) * pontryaginClass Ω 2 := by rw [← hch2R]
    _ = 8 * (((Nat.choose (binomZ (n - 2) ((r : ℤ) - 1)).toNat 2 : ℕ) : R) *
          (pontryaginClass Ω 1) ^ 2 +
        ((binomZ (n - 4) ((r : ℤ) - 1) - 4 * binomZ (n - 4) ((r : ℤ) - 2) +
          binomZ (n - 4) ((r : ℤ) - 3) : ℤ) : R) * pontryaginClass Ω 2) := by ring

/-! ### Section 6: Recursive sum formula and assembly of `main_proof` -/

private lemma pontryaginClass_selfDual_add_antiSelfDual {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : 0 < k) {Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R}
    (hΩ : Ω.transpose = -Ω) :
    pontryaginClass (selfDualMatrix k hk Ω) k + pontryaginClass (antiSelfDualMatrix k hk Ω) k =
      pontryaginClass (extDerivMatrix Ω (2 * k)) k -
        ∑ j ∈ Finset.Ico 1 k,
          pontryaginClass (selfDualMatrix k hk Ω) j *
            pontryaginClass (selfDualMatrix k hk Ω) (k - j) := by
  have hsplit := congr_arg (fun p : Polynomial R => p.coeff (2 * k)) (pontryaginPoly_split k hk hΩ)
  rw [Polynomial.coeff_mul] at hsplit
  have hAp := selfDualMatrix_transpose k hk hΩ
  have hAm := antiSelfDualMatrix_transpose k hk hΩ
  have hlt := (pontryaginClass_selfDual_sub_antiSelfDual k hk hΩ).1
  -- In antidiagonal (2 * k), odd entries vanish by pontryaginPoly_odd_coeff_zero!
  have hanti : ∑ x ∈ Finset.antidiagonal (2 * k),
      (pontryaginPoly (selfDualMatrix k hk Ω)).coeff x.1 *
        (pontryaginPoly (antiSelfDualMatrix k hk Ω)).coeff x.2 =
      ∑ j ∈ Finset.range (k + 1),
        pontryaginClass (selfDualMatrix k hk Ω) j *
          pontryaginClass (antiSelfDualMatrix k hk Ω) (k - j) := by
    have hfilt : ∑ x ∈ Finset.antidiagonal (2 * k),
        (pontryaginPoly (selfDualMatrix k hk Ω)).coeff x.1 *
          (pontryaginPoly (antiSelfDualMatrix k hk Ω)).coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal (2 * k)).filter (fun x => x.1 % 2 = 0),
          (pontryaginPoly (selfDualMatrix k hk Ω)).coeff x.1 *
            (pontryaginPoly (antiSelfDualMatrix k hk Ω)).coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun x hx hnot => ?_)
      simp only [mem_filter, hx, true_and] at hnot
      have hodd : x.1 = 2 * (x.1 / 2) + 1 := by omega
      rw [hodd, pontryaginPoly_odd_coeff_zero hAp, zero_mul]
    rw [hfilt]
    symm
    refine Finset.sum_nbij (fun j => (2 * j, 2 * (k - j))) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_range] at hj
      rw [mem_filter, Finset.mem_antidiagonal]
      exact ⟨by omega, by omega⟩
    · intro j1 _ j2 _ h
      simp only [Prod.mk.injEq] at h; omega
    · rintro ⟨a, b⟩ hab
      rw [mem_coe, mem_filter, Finset.mem_antidiagonal] at hab
      rw [Set.mem_image]
      refine ⟨a / 2, mem_coe.mpr (mem_range.mpr (by omega)), ?_⟩
      ext <;> dsimp <;> omega
    · intro _ _; rfl
  rw [hanti] at hsplit
  -- Split range (k + 1) into j = 0, j = k, and j ∈ Ico 1 k!
  have hrange : Finset.range (k + 1) = insert 0 (insert k (Finset.Ico 1 k)) := by
    ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
  have h0not : (0 : ℕ) ∉ insert k (Finset.Ico 1 k) := by
    simp only [mem_insert, mem_Ico]; omega
  have hknot : k ∉ Finset.Ico 1 k := by simp
  rw [hrange, Finset.sum_insert h0not, Finset.sum_insert hknot] at hsplit
  simp only [Nat.sub_zero, Nat.sub_self, pontryaginClass_zero, one_mul, mul_one] at hsplit
  have hmid : ∑ j ∈ Finset.Ico 1 k,
      pontryaginClass (selfDualMatrix k hk Ω) j *
        pontryaginClass (antiSelfDualMatrix k hk Ω) (k - j) =
      ∑ j ∈ Finset.Ico 1 k,
        pontryaginClass (selfDualMatrix k hk Ω) j *
          pontryaginClass (selfDualMatrix k hk Ω) (k - j) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [mem_Ico] at hj
    rw [hlt (k - j) (by omega)]
  rw [hmid] at hsplit
  change pontryaginClass (selfDualMatrix k hk Ω) k +
      pontryaginClass (antiSelfDualMatrix k hk Ω) k =
    (pontryaginPoly (extDerivMatrix Ω (2 * k))).coeff (2 * k) - _
  rw [← hsplit]; ring

private lemma main_proof :
    ∀ (R : Type*) [CommRing R] [Algebra ℚ R],
      (∀ (k : ℕ) (hk : 0 < k) (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R),
        Ω.transpose = -Ω →
          hodgeStarMatrix (R := R) k * hodgeStarMatrix (R := R) k = 1 ∧
          hodgeStarMatrix (R := R) k * extDerivMatrix Ω (2 * k) =
            extDerivMatrix Ω (2 * k) * hodgeStarMatrix (R := R) k ∧
          eigenBasisChangeInv (R := R) k hk * eigenBasisChange (R := R) k hk = 1 ∧
          eigenBasisChange (R := R) k hk * eigenBasisChangeInv (R := R) k hk = 1 ∧
          eigenBasisChangeInv (R := R) k hk * hodgeStarMatrix (R := R) k *
            eigenBasisChange (R := R) k hk = Matrix.fromBlocks 1 0 0 (-1) ∧
          eigenBasisChangeInv (R := R) k hk * extDerivMatrix Ω (2 * k) *
            eigenBasisChange (R := R) k hk =
            Matrix.fromBlocks (selfDualMatrix k hk Ω) 0 0 (antiSelfDualMatrix k hk Ω) ∧
          pontryaginPoly (selfDualMatrix k hk Ω) * pontryaginPoly (antiSelfDualMatrix k hk Ω) =
            pontryaginPoly (extDerivMatrix Ω (2 * k)) ∧
          (∀ m < k,
            pontryaginClass (selfDualMatrix k hk Ω) m =
              pontryaginClass (antiSelfDualMatrix k hk Ω) m) ∧
          pontryaginClass (selfDualMatrix k hk Ω) k +
            pontryaginClass (antiSelfDualMatrix k hk Ω) k =
            pontryaginClass (extDerivMatrix Ω (2 * k)) k -
              ∑ j ∈ Finset.Ico 1 k,
                pontryaginClass (selfDualMatrix k hk Ω) j *
                  pontryaginClass (selfDualMatrix k hk Ω) (k - j) ∧
          pontryaginClass (selfDualMatrix k hk Ω) k -
            pontryaginClass (antiSelfDualMatrix k hk Ω) k =
            (-1 : R) ^ (k - 1) * (2 : R) ^ (2 * k) *
              (((2 * k - 1).factorial : ℕ) : R) * pfaffian k Ω) ∧
      (∀ (Ω : Matrix (Fin 4) (Fin 4) R), Ω.transpose = -Ω →
        pontryaginClass (selfDualMatrix 1 Nat.one_pos Ω) 1 =
          pontryaginClass Ω 1 + 2 * pfaffian 1 Ω ∧
        pontryaginClass (antiSelfDualMatrix 1 Nat.one_pos Ω) 1 =
          pontryaginClass Ω 1 - 2 * pfaffian 1 Ω) ∧
      (∀ (Ω : Matrix (Fin 8) (Fin 8) R), Ω.transpose = -Ω →
        pontryaginClass (selfDualMatrix 2 (Nat.zero_lt_succ 1) Ω) 2 =
          45 * (pontryaginClass Ω 1) ^ 2 - 8 * pontryaginClass Ω 2 - 48 * pfaffian 2 Ω ∧
        pontryaginClass (antiSelfDualMatrix 2 (Nat.zero_lt_succ 1) Ω) 2 =
          45 * (pontryaginClass Ω 1) ^ 2 - 8 * pontryaginClass Ω 2 + 48 * pfaffian 2 Ω) ∧
      (∀ (n r : ℕ) (Ω : Matrix (Fin n) (Fin n) R), 2 ≤ n → Ω.transpose = -Ω →
        pontryaginClass (extDerivMatrix Ω r) 1 =
          (binomZ (n - 2) ((r : ℤ) - 1) : R) * pontryaginClass Ω 1) ∧
      (∀ (n r : ℕ) (Ω : Matrix (Fin n) (Fin n) R), 4 ≤ n → Ω.transpose = -Ω →
        pontryaginClass (extDerivMatrix Ω r) 2 =
          ((Nat.choose (binomZ (n - 2) ((r : ℤ) - 1)).toNat 2 : ℕ) : R) *
              (pontryaginClass Ω 1) ^ 2 +
            ((binomZ (n - 4) ((r : ℤ) - 1) - 4 * binomZ (n - 4) ((r : ℤ) - 2) +
              binomZ (n - 4) ((r : ℤ) - 3) : ℤ) : R) * pontryaginClass Ω 2) := by
  intro R _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk Ω hΩ
    obtain ⟨hlt, hdiff⟩ := pontryaginClass_selfDual_sub_antiSelfDual k hk hΩ
    exact ⟨hodgeStar_mul_self k, hodgeStar_comm_extDeriv k hΩ,
      eigenBasisChangeInv_mul k hk, eigenBasisChange_mul_inv k hk,
      eigenBasisChange_conj_star k hk, eigenBasisChange_conj_extDeriv k hk hΩ,
      pontryaginPoly_split k hk hΩ, hlt,
      pontryaginClass_selfDual_add_antiSelfDual k hk hΩ, hdiff⟩
  · -- k = 1
    intro Ω hΩ
    have hadd := pontryaginClass_selfDual_add_antiSelfDual 1 Nat.one_pos hΩ
    have hsub := (pontryaginClass_selfDual_sub_antiSelfDual 1 Nat.one_pos hΩ).2
    have hL2 := pontryaginClass_extDeriv_one (n := 4) (r := 2) (by decide) hΩ
    have hIco : Finset.Ico 1 1 = ∅ := by decide
    have hb21 : binomZ (4 - 2) (((2 : ℕ) : ℤ) - 1) = 2 := by decide
    rw [hIco, Finset.sum_empty, sub_zero, hL2, hb21] at hadd
    norm_num at hadd hsub
    constructor
    · apply eq_of_nat_mul_eq (R := R) (m := 2) (by decide)
      simp only [Nat.cast_ofNat]
      calc 2 * pontryaginClass (selfDualMatrix 1 Nat.one_pos Ω) 1
          = (pontryaginClass (selfDualMatrix 1 Nat.one_pos Ω) 1 +
              pontryaginClass (antiSelfDualMatrix 1 Nat.one_pos Ω) 1) +
            (pontryaginClass (selfDualMatrix 1 Nat.one_pos Ω) 1 -
              pontryaginClass (antiSelfDualMatrix 1 Nat.one_pos Ω) 1) := by ring
        _ = 2 * pontryaginClass Ω 1 + 4 * pfaffian 1 Ω := by rw [hadd, hsub]
        _ = 2 * (pontryaginClass Ω 1 + 2 * pfaffian 1 Ω) := by ring
    · apply eq_of_nat_mul_eq (R := R) (m := 2) (by decide)
      simp only [Nat.cast_ofNat]
      calc 2 * pontryaginClass (antiSelfDualMatrix 1 Nat.one_pos Ω) 1
          = (pontryaginClass (selfDualMatrix 1 Nat.one_pos Ω) 1 +
              pontryaginClass (antiSelfDualMatrix 1 Nat.one_pos Ω) 1) -
            (pontryaginClass (selfDualMatrix 1 Nat.one_pos Ω) 1 -
              pontryaginClass (antiSelfDualMatrix 1 Nat.one_pos Ω) 1) := by ring
        _ = 2 * pontryaginClass Ω 1 - 4 * pfaffian 1 Ω := by rw [hadd, hsub]
        _ = 2 * (pontryaginClass Ω 1 - 2 * pfaffian 1 Ω) := by ring
  · -- k = 2
    intro Ω hΩ
    have h2pos : 0 < 2 := Nat.zero_lt_succ 1
    have hadd := pontryaginClass_selfDual_add_antiSelfDual 2 h2pos hΩ
    obtain ⟨hlt, hsub⟩ := pontryaginClass_selfDual_sub_antiSelfDual 2 h2pos hΩ
    have h1eq : pontryaginClass (selfDualMatrix 2 h2pos Ω) 1 =
        pontryaginClass (antiSelfDualMatrix 2 h2pos Ω) 1 := hlt 1 (by decide)
    -- Compute p_1(Λ^4_+) = 10 * p_1(Ω) from P_+ * P_- = P(Λ^4) at coeff 2!
    have hsp1 := congr_arg (fun p : Polynomial R => p.coeff 2) (pontryaginPoly_split 2 h2pos hΩ)
    rw [Polynomial.coeff_mul] at hsp1
    have hanti2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [hanti2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hsp1
    simp only [pontryaginPoly_coeff_zero, one_mul, mul_one] at hsp1
    have hodd1 : (pontryaginPoly (selfDualMatrix 2 h2pos Ω)).coeff 1 = 0 :=
      pontryaginPoly_odd_coeff_zero (selfDualMatrix_transpose 2 h2pos hΩ) 0
    rw [hodd1, zero_mul, zero_add] at hsp1
    have hp1_4 : pontryaginClass (extDerivMatrix Ω 4) 1 = 20 * pontryaginClass Ω 1 := by
      have h := pontryaginClass_extDeriv_one (n := 8) (r := 4) (by decide) hΩ
      have hb : binomZ (8 - 2) (((4 : ℕ) : ℤ) - 1) = 20 := by decide
      rw [hb] at h; simpa using h
    have hp1_plus : pontryaginClass (selfDualMatrix 2 h2pos Ω) 1 = 10 * pontryaginClass Ω 1 := by
      apply eq_of_nat_mul_eq (R := R) (m := 2) (by decide)
      simp only [Nat.cast_ofNat]
      have hsum1 : pontryaginClass (selfDualMatrix 2 h2pos Ω) 1 +
          pontryaginClass (antiSelfDualMatrix 2 h2pos Ω) 1 = 20 * pontryaginClass Ω 1 := by
        rw [← hp1_4]
        change (pontryaginPoly (selfDualMatrix 2 h2pos Ω)).coeff 2 +
            (pontryaginPoly (antiSelfDualMatrix 2 h2pos Ω)).coeff 2 =
          (pontryaginPoly (extDerivMatrix Ω 4)).coeff 2
        rw [← hsp1]; ring
      rw [← h1eq] at hsum1
      calc 2 * pontryaginClass (selfDualMatrix 2 h2pos Ω) 1
          = pontryaginClass (selfDualMatrix 2 h2pos Ω) 1 +
              pontryaginClass (selfDualMatrix 2 h2pos Ω) 1 := by ring
        _ = 20 * pontryaginClass Ω 1 := hsum1
        _ = 2 * (10 * pontryaginClass Ω 1) := by ring
    have hp2_4 : pontryaginClass (extDerivMatrix Ω 4) 2 =
        190 * (pontryaginClass Ω 1) ^ 2 - 16 * pontryaginClass Ω 2 := by
      have h := pontryaginClass_extDeriv_two (n := 8) (r := 4) (by decide) hΩ
      have hb1 : Nat.choose (binomZ (8 - 2) (((4 : ℕ) : ℤ) - 1)).toNat 2 = 190 := by decide
      have hb2 : binomZ (8 - 4) (((4 : ℕ) : ℤ) - 1) - 4 * binomZ (8 - 4) (((4 : ℕ) : ℤ) - 2) +
          binomZ (8 - 4) (((4 : ℕ) : ℤ) - 3) = -16 := by decide
      rw [hb1, hb2] at h
      push_cast at h
      rw [h]; ring
    have hIco2 : Finset.Ico 1 2 = {1} := by decide
    rw [hIco2, Finset.sum_singleton, show 2 - 1 = 1 from rfl, hp1_plus, hp2_4] at hadd
    have hadd' : pontryaginClass (selfDualMatrix 2 h2pos Ω) 2 +
        pontryaginClass (antiSelfDualMatrix 2 h2pos Ω) 2 =
        90 * (pontryaginClass Ω 1) ^ 2 - 16 * pontryaginClass Ω 2 := by
      rw [hadd]; ring
    have hsub' : pontryaginClass (selfDualMatrix 2 h2pos Ω) 2 -
        pontryaginClass (antiSelfDualMatrix 2 h2pos Ω) 2 = -96 * pfaffian 2 Ω := by
      have hfac3 : (2 * 2 - 1).factorial = 6 := by decide
      rw [hfac3] at hsub
      norm_num at hsub
      rw [hsub]; ring
    constructor
    · apply eq_of_nat_mul_eq (R := R) (m := 2) (by decide)
      simp only [Nat.cast_ofNat]
      calc 2 * pontryaginClass (selfDualMatrix 2 h2pos Ω) 2
          = (pontryaginClass (selfDualMatrix 2 h2pos Ω) 2 +
              pontryaginClass (antiSelfDualMatrix 2 h2pos Ω) 2) +
            (pontryaginClass (selfDualMatrix 2 h2pos Ω) 2 -
              pontryaginClass (antiSelfDualMatrix 2 h2pos Ω) 2) := by ring
        _ = (90 * (pontryaginClass Ω 1) ^ 2 - 16 * pontryaginClass Ω 2) +
            (-96 * pfaffian 2 Ω) := by rw [hadd', hsub']
        _ = 2 * (45 * (pontryaginClass Ω 1) ^ 2 - 8 * pontryaginClass Ω 2 -
              48 * pfaffian 2 Ω) := by ring
    · apply eq_of_nat_mul_eq (R := R) (m := 2) (by decide)
      simp only [Nat.cast_ofNat]
      calc 2 * pontryaginClass (antiSelfDualMatrix 2 h2pos Ω) 2
          = (pontryaginClass (selfDualMatrix 2 h2pos Ω) 2 +
              pontryaginClass (antiSelfDualMatrix 2 h2pos Ω) 2) -
            (pontryaginClass (selfDualMatrix 2 h2pos Ω) 2 -
              pontryaginClass (antiSelfDualMatrix 2 h2pos Ω) 2) := by ring
        _ = (90 * (pontryaginClass Ω 1) ^ 2 - 16 * pontryaginClass Ω 2) -
            (-96 * pfaffian 2 Ω) := by rw [hadd', hsub']
        _ = 2 * (45 * (pontryaginClass Ω 1) ^ 2 - 8 * pontryaginClass Ω 2 +
              48 * pfaffian 2 Ω) := by ring
  · intro n r Ω hn hΩ
    exact pontryaginClass_extDeriv_one hn hΩ
  · intro n r Ω hn hΩ
    exact pontryaginClass_extDeriv_two hn hΩ

end Mo297712Proof

theorem OMA.solution : type_of% @OMA.S_mo_297712.main :=
  Mo297712Proof.main_proof
