import OMAReductions.R_oeis_a085800_R1
import Mathlib.LinearAlgebra.Vandermonde

/-!
Proof of `oeis-a085800.R1.H1`: construction of the extended staircase partition
and equality of zero patterns for its conjugate via beta-set reflection duality
and Murnaghan-Nakayama rim-hook expansion on the Frobenius character formula.
-/

namespace OMA.P_oeis_a085800_R1_H1

open Finset MvPolynomial OMA.S_oeis_a085800

private noncomputable def vand (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
    (X ij.1 - X ij.2)

private noncomputable def psum (n : ℕ) (c : Multiset ℕ) : MvPolynomial (Fin n) ℤ :=
  (c.map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ) ^ r)).prod

private noncomputable def evalF (n : ℕ) (f : Fin n → ℕ) (c : Multiset ℕ) : ℤ :=
  coeff (Finsupp.equivFunOnFinite.symm f) (vand n * psum n c)

private lemma vand_eq_det (n : ℕ) :
    vand n = (Matrix.vandermonde (fun i : Fin n => -(X i : MvPolynomial (Fin n) ℤ))).det := by
  unfold vand
  rw [Matrix.det_vandermonde]
  simp only [neg_sub_neg]
  rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  simp only [← Finset.filter_lt_eq_Ioi, Finset.prod_filter]

private lemma rename_vand_swap {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    rename (Equiv.swap i j) (vand n) = -vand n := by
  rw [vand_eq_det, AlgHom.map_det]
  let M := Matrix.vandermonde (fun t : Fin n => -(X t : MvPolynomial (Fin n) ℤ))
  have he : M.map (rename (Equiv.swap i j)) = M.submatrix (Equiv.swap i j) id := by
    ext a b
    simp [M, Matrix.vandermonde, Matrix.map_apply]
  change (M.map (rename (Equiv.swap i j))).det = -M.det
  rw [he, Matrix.det_permute]
  simp [Equiv.Perm.sign_swap h]

private lemma rename_vand_perm {n : ℕ} (e : Equiv.Perm (Fin n)) :
    rename e (vand n) = (Equiv.Perm.sign e : ℤ) • vand n := by
  rw [vand_eq_det, AlgHom.map_det]
  let M := Matrix.vandermonde (fun t : Fin n => -(X t : MvPolynomial (Fin n) ℤ))
  have he : M.map (rename e) = M.submatrix e id := by
    ext a b
    simp [M, Matrix.vandermonde, Matrix.map_apply]
  change (M.map (rename e)).det = (Equiv.Perm.sign e : ℤ) • M.det
  rw [he, Matrix.det_permute]
  simp [zsmul_eq_mul]

private lemma rename_psum {n : ℕ} (c : Multiset ℕ) (e : Equiv.Perm (Fin n)) :
    rename e (psum n c) = psum n c := by
  unfold psum
  induction c using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sum, map_pow, rename_X] at *
    rw [ih, Equiv.sum_comp e (fun t => (X t : MvPolynomial (Fin n) ℤ) ^ r)]

private lemma evalF_comp_perm {n : ℕ} (f : Fin n → ℕ) (e : Equiv.Perm (Fin n)) (c : Multiset ℕ) :
    evalF n (f ∘ e) c = (Equiv.Perm.sign e : ℤ) * evalF n f c := by
  unfold evalF
  have hemb : (Finsupp.equivFunOnFinite.symm (f ∘ e)).embDomain e.toEmbedding =
      Finsupp.equivFunOnFinite.symm f := by
    ext k
    obtain ⟨j, rfl⟩ := e.surjective k
    change ((Finsupp.equivFunOnFinite.symm (f ∘ e)).embDomain e.toEmbedding) (e.toEmbedding j) =
      f (e j)
    rw [Finsupp.embDomain_apply_self]
    rfl
  have H := coeff_rename_embDomain e.toEmbedding (vand n * psum n c)
    (Finsupp.equivFunOnFinite.symm (f ∘ e))
  rw [hemb] at H
  change coeff (Finsupp.equivFunOnFinite.symm f) (rename e (vand n * psum n c)) = _ at H
  rw [map_mul, rename_vand_perm, rename_psum, smul_mul_assoc, coeff_smul, smul_eq_mul] at H
  have hsq : (Equiv.Perm.sign e : ℤ) * (Equiv.Perm.sign e : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
  calc coeff (Finsupp.equivFunOnFinite.symm (f ∘ e)) (vand n * psum n c)
      = (Equiv.Perm.sign e : ℤ) * coeff (Finsupp.equivFunOnFinite.symm f) (vand n * psum n c) := by
        rw [← H]

private lemma evalF_swap {n : ℕ} (f : Fin n → ℕ) (i j : Fin n) (h : i ≠ j) (c : Multiset ℕ) :
    evalF n (f ∘ Equiv.swap i j) c = -evalF n f c := by
  rw [evalF_comp_perm, Equiv.Perm.sign_swap h]
  simp

private lemma evalF_eq_zero_of_eq {n : ℕ} (f : Fin n → ℕ) (c : Multiset ℕ)
    (i j : Fin n) (h : i ≠ j) (he : f i = f j) : evalF n f c = 0 := by
  have hcomp : f ∘ Equiv.swap i j = f := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [he]
    by_cases hkj : k = j
    · subst hkj; simp [he]
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hs := evalF_swap f i j h c
  rw [hcomp] at hs
  omega

private lemma evalF_cons {n : ℕ} (f : Fin n → ℕ) (r : ℕ) (c : Multiset ℕ) :
    evalF n f (r ::ₘ c) =
      ∑ i : Fin n, if r ≤ f i then evalF n (Function.update f i (f i - r)) c else 0 := by
  unfold evalF psum
  have hmul : vand n * ((r ::ₘ c).map (fun t => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ) ^ t)).prod =
      ∑ i : Fin n, (vand n * (c.map (fun t => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ) ^ t)).prod) *
        X i ^ r := by
    simp only [Multiset.map_cons, Multiset.prod_cons, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hmul, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [X_pow_eq_monomial, coeff_mul_monomial']
  have hcond : (Finsupp.single i r ≤ Finsupp.equivFunOnFinite.symm f) ↔ r ≤ f i := by
    constructor
    · intro h
      have := h i
      simpa using this
    · intro h j
      by_cases hji : j = i
      · subst hji; simpa using h
      · simp [Ne.symm hji]
  by_cases hfi : r ≤ f i
  · rw [if_pos (hcond.mpr hfi), if_pos hfi, mul_one]
    refine congrArg (fun d : Fin n →₀ ℕ =>
      coeff d (vand n * (c.map (fun t => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ) ^ t)).prod)) ?_
    ext j
    by_cases hji : j = i
    · subst hji; simp [Function.update]
    · simp [Function.update, hji]
  · rw [if_neg (fun h => hfi (hcond.mp h)), if_neg hfi]

private lemma coeff_vand_eq_zero_of_not_range {n : ℕ} (f : Fin n → ℕ)
    (hf : Finset.univ.image f ≠ Finset.range n) :
    evalF n f 0 = 0 := by
  unfold evalF psum
  simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
  rw [vand_eq_det, Matrix.det_apply, coeff_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hsmul : coeff (Finsupp.equivFunOnFinite.symm f)
      (Equiv.Perm.sign σ • ∏ i : Fin n, Matrix.vandermonde (fun t : Fin n => -(X t : MvPolynomial (Fin n) ℤ)) (σ i) i) =
      (Equiv.Perm.sign σ : ℤ) * coeff (Finsupp.equivFunOnFinite.symm f)
        (∏ i : Fin n, (-(X (σ i) : MvPolynomial (Fin n) ℤ)) ^ (i : ℕ)) := by
    rw [Units.smul_def, coeff_smul, smul_eq_mul]
    rfl
  rw [hsmul]
  have hprod : (∏ i : Fin n, (-(X (σ i) : MvPolynomial (Fin n) ℤ)) ^ (i : ℕ)) =
      C ((-1 : ℤ) ^ ∑ i : Fin n, (i : ℕ)) *
        monomial (Finsupp.equivFunOnFinite.symm (fun k : Fin n => (σ.symm k : ℕ))) (1 : ℤ) := by
    have h1 : ∀ i : Fin n, (-(X (σ i) : MvPolynomial (Fin n) ℤ)) ^ (i : ℕ) =
        (-1 : MvPolynomial (Fin n) ℤ) ^ (i : ℕ) * (X (σ i) : MvPolynomial (Fin n) ℤ) ^ (i : ℕ) := by
      intro i
      rw [neg_eq_neg_one_mul, mul_pow]
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    · rw [map_pow, map_neg, map_one]
    · simp_rw [X_pow_eq_monomial]
      have hprod_mon : ∀ (s : Finset (Fin n)),
          (∏ i ∈ s, monomial (Finsupp.single (σ i) (i : ℕ)) (1 : ℤ)) =
            monomial (∑ i ∈ s, Finsupp.single (σ i) (i : ℕ)) (1 : ℤ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.monomial_mul, mul_one]
      rw [hprod_mon]
      refine congrArg (fun d : Fin n →₀ ℕ => monomial d (1 : ℤ)) ?_
      ext k
      rw [Finsupp.finsetSum_apply]
      simp only [Finsupp.single_apply]
      rw [Finset.sum_eq_single (σ.symm k)]
      · simp
      · intro b _ hb
        have hne : σ b ≠ k := fun h => hb (by simpa [← h])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hprod, coeff_C_mul, coeff_monomial]
  have hne : Finsupp.equivFunOnFinite.symm (fun k : Fin n => (σ.symm k : ℕ)) ≠
      Finsupp.equivFunOnFinite.symm f := by
    intro heq
    apply hf
    have hfun : (fun k : Fin n => (σ.symm k : ℕ)) = f :=
      Finsupp.equivFunOnFinite.symm.injective heq
    rw [← hfun]
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨k, rfl⟩; exact (σ.symm k).isLt
    · intro hm; exact ⟨σ ⟨m, hm⟩, by simp⟩
  simp [hne]

private lemma bubble_left {n : ℕ} (c : Multiset ℕ) :
    ∀ (m : ℕ) (f : Fin n → ℕ) (k i : Fin n),
      i.val = k.val + m →
      (∀ a b : Fin n, a < b → a ≠ i → b ≠ i → f a < f b) →
      (∀ a : Fin n, a < k → f a < f i) →
      (∀ a : Fin n, k ≤ a → a < i → f i < f a) →
      (∀ a : Fin n, i < a → f i < f a) →
      ∃ g : Fin n → ℕ, StrictMono g ∧
        Finset.univ.image g = Finset.univ.image f ∧
        evalF n f c = (-1 : ℤ) ^ m * evalF n g c := by
  intro m
  induction m with
  | zero =>
    intro f k i hki hord hlt hmid hgt
    have hk : k = i := Fin.ext (by omega)
    subst hk
    refine ⟨f, ?_, rfl, by simp⟩
    intro a b hab
    by_cases ha : a = k
    · subst ha; exact hgt b hab
    by_cases hb : b = k
    · subst hb; exact hlt a hab
    exact hord a b hab ha hb
  | succ m ih =>
    intro f k i hki hord hlt hmid hgt
    have hi_pos : 0 < i.val := by omega
    let i' : Fin n := ⟨i.val - 1, by omega⟩
    have hne : i' ≠ i := by intro h; have := congrArg Fin.val h; dsimp [i'] at this; omega
    let f' : Fin n → ℕ := f ∘ Equiv.swap i' i
    have hswap_eq : evalF n f c = -evalF n f' c := by
      have := evalF_swap f i' i hne c
      change evalF n f' c = -evalF n f c at this
      omega
    have hf'_i' : f' i' = f i := by simp [f']
    have hf'_i : f' i = f i' := by simp [f']
    have hf'_other : ∀ x : Fin n, x ≠ i' → x ≠ i → f' x = f x := by
      intro x hx1 hx2; simp [f', Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    have hord' : ∀ a b : Fin n, a < b → a ≠ i' → b ≠ i' → f' a < f' b := by
      intro a b hab ha hb
      by_cases hai : a = i
      · have hbi : b ≠ i := by rw [← hai]; exact ne_of_gt hab
        rw [hai, hf'_i, hf'_other b hb hbi]
        exact hord i' b (by change i.val - 1 < b.val; have : i.val < b.val := (by rwa [← hai]); omega) hne hbi
      by_cases hbi : b = i
      · have hai' : a < i' := by
          change a.val < i.val - 1
          have h1 : a.val < i.val := by rwa [← hbi]
          have h2 : a.val ≠ i.val - 1 := fun h => ha (Fin.ext h)
          omega
        rw [hf'_other a ha hai, hbi, hf'_i]
        exact hord a i' hai' hai hne
      rw [hf'_other a ha hai, hf'_other b hb hbi]
      exact hord a b hab hai hbi
    have hlt' : ∀ a : Fin n, a < k → f' a < f' i' := by
      intro a ha
      have ha1 : a ≠ i' := by intro h; have := congrArg Fin.val h; dsimp [i'] at this; have : a.val < k.val := ha; omega
      have ha2 : a ≠ i := by intro h; have := congrArg Fin.val h; have : a.val < k.val := ha; omega
      rw [hf'_other a ha1 ha2, hf'_i']
      exact hlt a ha
    have hmid' : ∀ a : Fin n, k ≤ a → a < i' → f' i' < f' a := by
      intro a ha1 ha2
      have ha_ne1 : a ≠ i' := ne_of_lt ha2
      have ha_lt_i : a < i := by change a.val < i.val; have : a.val < i.val - 1 := ha2; omega
      have ha_ne2 : a ≠ i := ne_of_lt ha_lt_i
      rw [hf'_other a ha_ne1 ha_ne2, hf'_i']
      exact hmid a ha1 ha_lt_i
    have hgt' : ∀ a : Fin n, i' < a → f' i' < f' a := by
      intro a ha
      rw [hf'_i']
      by_cases hai : a = i
      · rw [hai, hf'_i]
        exact hmid i' (by change k.val ≤ i.val - 1; omega) (by change i.val - 1 < i.val; omega)
      · have ha_gt : i < a := by
          change i.val < a.val
          have h1 : i.val - 1 < a.val := ha
          have h2 : a.val ≠ i.val := fun h => hai (Fin.ext h)
          omega
        rw [hf'_other a (ne_of_gt ha) hai]
        exact hgt a ha_gt
    obtain ⟨g, hg_mono, hg_img, hfg⟩ := ih f' k i' (by dsimp [i']; omega) hord' hlt' hmid' hgt'
    refine ⟨g, hg_mono, ?_, ?_⟩
    · rw [hg_img]
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f', Function.comp_apply]
      exact ⟨fun ⟨a, ha⟩ => ⟨Equiv.swap i' i a, ha⟩,
        fun ⟨a, ha⟩ => ⟨Equiv.swap i' i a, by simpa using ha⟩⟩
    · rw [hswap_eq, hfg, pow_succ]
      ring

private noncomputable def ascFun {n : ℕ} (S : Finset ℕ) (hS : S.card = n) : Fin n → ℕ :=
  fun i => S.orderEmbOfFin hS i

private lemma ascFun_strictMono {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    StrictMono (ascFun S hS) :=
  (S.orderEmbOfFin hS).strictMono

private lemma ascFun_image {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    Finset.univ.image (ascFun S hS) = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, ascFun]
  constructor
  · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem hS i
  · intro hx
    have hrange := S.range_orderEmbOfFin hS
    have hx' : x ∈ Set.range (S.orderEmbOfFin hS) := by simpa [hrange] using hx
    exact hx'

private lemma eq_ascFun_of_strictMono {n : ℕ} {S : Finset ℕ} (hS : S.card = n)
    {g : Fin n → ℕ} (hg : StrictMono g) (himg : Finset.univ.image g = S) :
    g = ascFun S hS := by
  let e : Fin n ↪o ℕ := OrderEmbedding.ofStrictMono g hg
  have hrange : Set.range e = (S : Set ℕ) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, e, OrderEmbedding.coe_ofStrictMono]
    rw [← himg]
    simp
  have heq : e = S.orderEmbOfFin hS :=
    Finset.orderEmbOfFin_unique' hS (fun i => by
      have : e i ∈ Set.range e := ⟨i, rfl⟩
      rw [hrange] at this
      exact this)
  funext i
  exact congrArg (fun emb : Fin n ↪o ℕ => emb i) heq

private lemma evalF_ascFun_cons {n : ℕ} (S : Finset ℕ) (hS : S.card = n)
    (r : ℕ) (hr : 1 ≤ r) (c : Multiset ℕ) :
    evalF n (ascFun S hS) (r ::ₘ c) =
      ∑ x ∈ S.filter (fun x => r ≤ x ∧ x - r ∉ S),
        if hx : x ∈ S ∧ r ≤ x ∧ x - r ∉ S then
          (-1 : ℤ) ^ (S.filter (fun y => x - r < y ∧ y < x)).card *
            evalF n (ascFun (insert (x - r) (S.erase x)) (by
              rw [Finset.card_insert_of_notMem (by simp [hx.2.2]),
                Finset.card_erase_of_mem hx.1]
              have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx.1⟩
              omega)) c
        else 0 := by
  rw [evalF_cons]
  have hzero : ∀ i : Fin n, r ≤ ascFun S hS i → ascFun S hS i - r ∈ S →
      evalF n (Function.update (ascFun S hS) i (ascFun S hS i - r)) c = 0 := by
    intro i hri hmem
    have hmem' : ascFun S hS i - r ∈ Finset.univ.image (ascFun S hS) := by
      rw [ascFun_image S hS]; exact hmem
    rcases Finset.mem_image.mp hmem' with ⟨j, _, hj⟩
    have hji : i ≠ j := by
      intro h; subst h; omega
    apply evalF_eq_zero_of_eq _ c i j hji
    simp [Function.update, hji.symm, hj]
  have hsum1 : (∑ i : Fin n, if r ≤ ascFun S hS i then
      evalF n (Function.update (ascFun S hS) i (ascFun S hS i - r)) c else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ ascFun S hS i ∧ ascFun S hS i - r ∉ S),
        evalF n (Function.update (ascFun S hS) i (ascFun S hS i - r)) c := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : r ≤ ascFun S hS i
    · by_cases h2 : ascFun S hS i - r ∉ S
      · simp [h1, h2]
      · simp only [h1, h2, and_false, ite_true, ite_false]
        exact hzero i h1 (by push Not at h2; exact h2)
    · simp [h1]
  rw [hsum1]
  refine Finset.sum_bij (fun i _ => ascFun S hS i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨S.orderEmbOfFin_mem hS i, hi.1, hi.2⟩
  · intro i _ j _ hij
    exact (ascFun_strictMono S hS).injective hij
  · intro x hx
    simp only [Finset.mem_filter] at hx
    have hx' := hx.1
    rw [← ascFun_image S hS] at hx'
    rcases Finset.mem_image.mp hx' with ⟨i, _, hi⟩
    refine ⟨i, ?_, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hi]
    exact hx.2
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hxi : ascFun S hS i ∈ S := S.orderEmbOfFin_mem hS i
    have hxcond : ascFun S hS i ∈ S ∧ r ≤ ascFun S hS i ∧ ascFun S hS i - r ∉ S :=
      ⟨hxi, hi.1, hi.2⟩
    rw [dif_pos hxcond]
    set x := ascFun S hS i
    let f := Function.update (ascFun S hS) i (x - r)
    let kVal := (S.filter (fun y => y < x - r)).card
    have hk_le : kVal ≤ i.val := by
      have hsub : S.filter (fun y => y < x - r) ⊆
          (Finset.univ.filter (fun a : Fin n => a < i)).image (ascFun S hS) := by
        intro y hy
        simp only [Finset.mem_filter] at hy
        have hy' := hy.1
        rw [← ascFun_image S hS] at hy'
        rcases Finset.mem_image.mp hy' with ⟨a, _, rfl⟩
        refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (ascFun_strictMono S hS).lt_iff_lt.mp (by omega)
      have hcard_img : ((Finset.univ.filter (fun a : Fin n => a < i)).image (ascFun S hS)).card = i.val := by
        rw [Finset.card_image_of_injective _ (ascFun_strictMono S hS).injective]
        have heq : Finset.univ.filter (fun a : Fin n => a < i) =
            (Finset.range i.val).attach.image (fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) i.isLt⟩) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          constructor
          · intro ha
            exact ⟨a.val, Finset.mem_range.mpr ha, Fin.ext rfl⟩
          · rintro ⟨t, ht, rfl⟩
            exact Finset.mem_range.mp ht
        rw [heq, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      exact (Finset.card_le_card hsub).trans hcard_img.le
    let k : Fin n := ⟨kVal, lt_of_le_of_lt hk_le i.isLt⟩
    have hlt_count : ∀ a : Fin n, a.val < kVal ↔ ascFun S hS a < x - r := by
      intro a
      have hset : S.filter (fun y => y < x - r) =
          (Finset.univ.filter (fun b : Fin n => ascFun S hS b < x - r)).image (ascFun S hS) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hyS, hylt⟩
          rw [← ascFun_image S hS] at hyS
          rcases Finset.mem_image.mp hyS with ⟨b, _, rfl⟩
          exact ⟨b, hylt, rfl⟩
        · rintro ⟨b, hblt, rfl⟩
          exact ⟨S.orderEmbOfFin_mem hS b, hblt⟩
      have hcard_k : kVal = (Finset.univ.filter (fun b : Fin n => ascFun S hS b < x - r)).card := by
        dsimp [kVal]
        rw [hset, Finset.card_image_of_injective _ (ascFun_strictMono S hS).injective]
      constructor
      · intro ha
        by_contra hge
        push Not at hge
        have hsub : Finset.univ.filter (fun b : Fin n => ascFun S hS b < x - r) ⊆
            Finset.univ.filter (fun b : Fin n => b < a) := by
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact (ascFun_strictMono S hS).lt_iff_lt.mp (lt_of_lt_of_le hb hge)
        have hca : (Finset.univ.filter (fun b : Fin n => b < a)).card = a.val := by
          have heq : Finset.univ.filter (fun b : Fin n => b < a) =
              (Finset.range a.val).attach.image (fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) a.isLt⟩) := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists]
            exact ⟨fun hb => ⟨b.val, Finset.mem_range.mpr hb, Fin.ext rfl⟩,
              fun ⟨t, ht, h⟩ => by subst h; exact Finset.mem_range.mp ht⟩
          rw [heq, Finset.card_image_of_injective]
          · rw [Finset.card_attach, Finset.card_range]
          · intro u v huv; exact Subtype.ext (congrArg Fin.val huv)
        have := Finset.card_le_card hsub
        omega
      · intro ha
        have hsub : Finset.univ.filter (fun b : Fin n => b ≤ a) ⊆
            Finset.univ.filter (fun b : Fin n => ascFun S hS b < x - r) := by
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact lt_of_le_of_lt ((ascFun_strictMono S hS).monotone hb) ha
        have hca : (Finset.univ.filter (fun b : Fin n => b ≤ a)).card = a.val + 1 := by
          have heq : Finset.univ.filter (fun b : Fin n => b ≤ a) =
              (Finset.range (a.val + 1)).attach.image (fun t => ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩) := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists]
            exact ⟨fun hb => ⟨b.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hb), Fin.ext rfl⟩,
              fun ⟨t, ht, h⟩ => by subst h; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)⟩
          rw [heq, Finset.card_image_of_injective]
          · rw [Finset.card_attach, Finset.card_range]
          · intro u v huv; exact Subtype.ext (congrArg Fin.val huv)
        have := Finset.card_le_card hsub
        omega
    have hm_eq : (S.filter (fun y => x - r < y ∧ y < x)).card = i.val - kVal := by
      have hpart : S.filter (fun y => y < x) =
          S.filter (fun y => y < x - r) ∪ S.filter (fun y => x - r < y ∧ y < x) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · intro ⟨hyS, hylt⟩
          by_cases h1 : y < x - r
          · exact Or.inl ⟨hyS, h1⟩
          · have hne : y ≠ x - r := fun h => hi.2 (h ▸ hyS)
            exact Or.inr ⟨hyS, by omega, hylt⟩
        · rintro (⟨hyS, h1⟩ | ⟨hyS, _, h2⟩)
          · exact ⟨hyS, by omega⟩
          · exact ⟨hyS, h2⟩
      have hdisj : Disjoint (S.filter (fun y => y < x - r))
          (S.filter (fun y => x - r < y ∧ y < x)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [Finset.mem_filter] at hy1 hy2
        omega
      have hcard_lt : (S.filter (fun y => y < x)).card = i.val := by
        have hset : S.filter (fun y => y < x) =
            (Finset.univ.filter (fun a : Fin n => a < i)).image (ascFun S hS) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hyS, hylt⟩
            rw [← ascFun_image S hS] at hyS
            rcases Finset.mem_image.mp hyS with ⟨a, _, rfl⟩
            exact ⟨a, (ascFun_strictMono S hS).lt_iff_lt.mp hylt, rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ⟨S.orderEmbOfFin_mem hS a, ascFun_strictMono S hS ha⟩
        rw [hset, Finset.card_image_of_injective _ (ascFun_strictMono S hS).injective]
        have heq : Finset.univ.filter (fun a : Fin n => a < i) =
            (Finset.range i.val).attach.image (fun t => ⟨t.1, lt_trans (Finset.mem_range.mp t.2) i.isLt⟩) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          exact ⟨fun ha => ⟨a.val, Finset.mem_range.mpr ha, Fin.ext rfl⟩,
            fun ⟨t, ht, h⟩ => by subst h; exact Finset.mem_range.mp ht⟩
        rw [heq, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro u v huv; exact Subtype.ext (congrArg Fin.val huv)
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [← hpart, hcard_lt] at hsum
      dsimp [kVal]
      omega
    have himg_f : Finset.univ.image f = insert (x - r) (S.erase x) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, f]
      constructor
      · rintro ⟨a, rfl⟩
        by_cases hai : a = i
        · subst hai; simp
        · right
          simp only [Function.update_of_ne hai]
          exact ⟨fun h => hai ((ascFun_strictMono S hS).injective h), S.orderEmbOfFin_mem hS a⟩
      · rintro (rfl | ⟨hne, hyS⟩)
        · exact ⟨i, by simp⟩
        · rw [← ascFun_image S hS] at hyS
          rcases Finset.mem_image.mp hyS with ⟨a, _, rfl⟩
          have hai : a ≠ i := fun h => hne (by subst h; rfl)
          exact ⟨a, by simp [Function.update_of_ne hai]⟩
    obtain ⟨g, hg_mono, hg_img, hfg⟩ := bubble_left c (i.val - kVal) f k i (by dsimp [k]; omega)
      (fun a b hab ha hb => by
        simp only [f, Function.update_of_ne ha, Function.update_of_ne hb]
        exact ascFun_strictMono S hS hab)
      (fun a ha => by
        have hai : a ≠ i := by
          intro h
          have h1 : a.val < kVal := ha
          have h2 : a.val = i.val := congrArg Fin.val h
          omega
        simp only [f, Function.update_of_ne hai, Function.update_self]
        exact (hlt_count a).mp ha)
      (fun a ha1 ha2 => by
        have hai : a ≠ i := ne_of_lt ha2
        simp only [f, Function.update_of_ne hai, Function.update_self]
        have hnotlt : ¬ ascFun S hS a < x - r := by
          intro hlt; have := (hlt_count a).mpr hlt; have : kVal ≤ a.val := ha1; omega
        have hne : ascFun S hS a ≠ x - r := fun h => hi.2 (h ▸ S.orderEmbOfFin_mem hS a)
        omega)
      (fun a ha => by
        have hai : a ≠ i := ne_of_gt ha
        simp only [f, Function.update_of_ne hai, Function.update_self]
        have hgt : x < ascFun S hS a := ascFun_strictMono S hS ha
        omega)
    have hcard_new : (insert (x - r) (S.erase x)).card = n := by
      rw [Finset.card_insert_of_notMem (by simp [hi.2]), Finset.card_erase_of_mem hxi]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hxi⟩
      omega
    have hg_eq : g = ascFun (insert (x - r) (S.erase x)) hcard_new :=
      eq_ascFun_of_strictMono hcard_new hg_mono (hg_img.trans himg_f)
    rw [hfg, hm_eq, hg_eq]

private def dualSet (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (2 * n) \ S).image (fun z => 2 * n - 1 - z)

private lemma mem_dualSet {n : ℕ} {S : Finset ℕ} {w : ℕ} :
    w ∈ dualSet n S ↔ w < 2 * n ∧ 2 * n - 1 - w ∉ S := by
  unfold dualSet
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_range]
  constructor
  · rintro ⟨z, ⟨hzlt, hzS⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    have : 2 * n - 1 - (2 * n - 1 - z) = z := by omega
    rwa [this]
  · intro ⟨hwlt, hwS⟩
    refine ⟨2 * n - 1 - w, ⟨by omega, hwS⟩, by omega⟩

private lemma dualSet_subset {n : ℕ} (S : Finset ℕ) : dualSet n S ⊆ Finset.range (2 * n) := by
  intro w hw
  exact Finset.mem_range.mpr (mem_dualSet.mp hw).1

private lemma dualSet_card {n : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.range (2 * n)) (hcard : S.card = n) :
    (dualSet n S).card = n := by
  unfold dualSet
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range, hcard]
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_range] at ha hb
    dsimp only at hab
    omega

private lemma dualSet_range (n : ℕ) : dualSet n (Finset.range n) = Finset.range n := by
  ext w
  rw [mem_dualSet, Finset.mem_range, Finset.mem_range]
  omega

private lemma dualSet_invol {n : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.range (2 * n)) :
    dualSet n (dualSet n S) = S := by
  ext w
  rw [mem_dualSet, mem_dualSet]
  constructor
  · rintro ⟨hw, hnot⟩
    by_contra hwS
    apply hnot
    exact ⟨by omega, by rwa [show 2 * n - 1 - (2 * n - 1 - w) = w by omega]⟩
  · intro hwS
    have hwlt : w < 2 * n := Finset.mem_range.mp (hsub hwS)
    refine ⟨hwlt, ?_⟩
    intro ⟨_, hnot⟩
    apply hnot
    rwa [show 2 * n - 1 - (2 * n - 1 - w) = w by omega]

private lemma dualSet_move {n : ℕ} {S : Finset ℕ} {x r : ℕ}
    (hxS : x ∈ S) (hsub : S ⊆ Finset.range (2 * n)) (hr : 1 ≤ r) (hrx : r ≤ x) (_hnot : x - r ∉ S) :
    dualSet n (insert (x - r) (S.erase x)) =
      insert (2 * n - 1 - x) ((dualSet n S).erase (2 * n - 1 - (x - r))) := by
  have hxlt : x < 2 * n := Finset.mem_range.mp (hsub hxS)
  ext w
  simp only [mem_dualSet, Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro ⟨hwlt, hnot'⟩
    push Not at hnot'
    by_cases hwx : w = 2 * n - 1 - x
    · exact Or.inl hwx
    · right
      refine ⟨by omega, hwlt, ?_⟩
      intro hmem
      have : 2 * n - 1 - w = x := by
        by_contra hne
        exact hnot'.2 hne hmem
      omega
  · rintro (rfl | ⟨hwne, hwlt, hnotS⟩)
    · refine ⟨by omega, ?_⟩
      have heq : 2 * n - 1 - (2 * n - 1 - x) = x := by omega
      rw [heq]
      simp [show x ≠ x - r by omega]
    · refine ⟨hwlt, ?_⟩
      rintro (h1 | ⟨_, h2⟩)
      · omega
      · exact hnotS h2

private lemma ascFun_congr {n : ℕ} {S T : Finset ℕ} (h : S = T)
    (hS : S.card = n) (hT : T.card = n) : ascFun S hS = ascFun T hT := by
  subst h; rfl

private lemma evalF_ascFun_dualSet {n : ℕ} (c : Multiset ℕ) (hc : ∀ r ∈ c, 1 ≤ r) :
    ∀ (S : Finset ℕ) (hsub : S ⊆ Finset.range (2 * n)) (hcard : S.card = n),
      evalF n (ascFun (dualSet n S) (dualSet_card hsub hcard)) c =
        (-1 : ℤ) ^ (c.map (fun r => r - 1)).sum * evalF n (ascFun S hcard) c := by
  induction c using Multiset.induction_on with
  | empty =>
    intro S hsub hcard
    simp only [Multiset.map_zero, Multiset.sum_zero, pow_zero, one_mul]
    by_cases hS : S = Finset.range n
    · subst hS
      rw [ascFun_congr (dualSet_range n) (dualSet_card hsub hcard) hcard]
    · have hS' : dualSet n S ≠ Finset.range n := by
        intro heq
        apply hS
        rw [← dualSet_invol hsub, heq, dualSet_range]
      rw [coeff_vand_eq_zero_of_not_range _ (by rw [ascFun_image]; exact hS'),
        coeff_vand_eq_zero_of_not_range _ (by rw [ascFun_image]; exact hS)]
  | cons r c ih =>
    intro S hsub hcard
    have hr : 1 ≤ r := hc r (Multiset.mem_cons_self r c)
    have hc' : ∀ t ∈ c, 1 ≤ t := fun t ht => hc t (Multiset.mem_cons_of_mem ht)
    rw [evalF_ascFun_cons (dualSet n S) (dualSet_card hsub hcard) r hr c,
      evalF_ascFun_cons S hcard r hr c, Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => 2 * n - 1 - (u - r)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, mem_dualSet] at hu ⊢
      obtain ⟨⟨hult, hunot⟩, hru, hur_not⟩ := hu
      have hmem : 2 * n - 1 - (u - r) ∈ S := by
        by_contra hnot
        exact hur_not ⟨by omega, hnot⟩
      refine ⟨hmem, by omega, ?_⟩
      rwa [show 2 * n - 1 - (u - r) - r = 2 * n - 1 - u by omega]
    · intro u1 hu1 u2 hu2 heq
      simp only [Finset.mem_filter, mem_dualSet] at hu1 hu2
      omega
    · intro x hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨hxS, hrx, hxr_not⟩ := hx
      have hxlt : x < 2 * n := Finset.mem_range.mp (hsub hxS)
      refine ⟨2 * n - 1 - (x - r), ?_, by omega⟩
      simp only [Finset.mem_filter, mem_dualSet]
      refine ⟨⟨by omega, ?_⟩, by omega, ?_⟩
      · rwa [show 2 * n - 1 - (2 * n - 1 - (x - r)) = x - r by omega]
      · intro ⟨_, hnot⟩
        apply hnot
        rwa [show 2 * n - 1 - (2 * n - 1 - (x - r) - r) = x by omega]
    · intro u hu
      simp only [Finset.mem_filter] at hu
      have hu_cond : u ∈ dualSet n S ∧ r ≤ u ∧ u - r ∉ dualSet n S := ⟨hu.1, hu.2.1, hu.2.2⟩
      rw [dif_pos hu_cond]
      obtain ⟨hult, hunot⟩ := mem_dualSet.mp hu.1
      set x := 2 * n - 1 - (u - r)
      have hxS : x ∈ S := by
        by_contra hnot
        exact hu.2.2 (mem_dualSet.mpr ⟨by omega, hnot⟩)
      have hxlt : x < 2 * n := Finset.mem_range.mp (hsub hxS)
      have hrx : r ≤ x := by omega
      have hxr_eq : x - r = 2 * n - 1 - u := by omega
      have hxr_not : x - r ∉ S := by rw [hxr_eq]; exact hunot
      have hx_cond : x ∈ S ∧ r ≤ x ∧ x - r ∉ S := ⟨hxS, hrx, hxr_not⟩
      rw [dif_pos hx_cond]
      let S' := insert (x - r) (S.erase x)
      have hsub' : S' ⊆ Finset.range (2 * n) := by
        intro y hy
        simp only [S', Finset.mem_insert, Finset.mem_erase] at hy
        rcases hy with rfl | ⟨_, hyS⟩
        · exact Finset.mem_range.mpr (by omega)
        · exact hsub hyS
      have hcard' : S'.card = n := by
        dsimp [S']
        rw [Finset.card_insert_of_notMem (by simp [hxr_not]), Finset.card_erase_of_mem hxS]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hxS⟩
        omega
      have hd_eq : dualSet n S' = insert (u - r) ((dualSet n S).erase u) := by
        have h1 := dualSet_move hxS hsub hr hrx hxr_not
        have hu1 : 2 * n - 1 - x = u - r := by omega
        have hu2 : 2 * n - 1 - (x - r) = u := by omega
        simpa only [S', hu1, hu2] using h1
      have hF_ih := ih hc' S' hsub' hcard'
      have hF_eq : evalF n (ascFun (insert (u - r) ((dualSet n S).erase u))
          (by rw [← hd_eq]; exact dualSet_card hsub' hcard')) c =
          evalF n (ascFun (dualSet n S') (dualSet_card hsub' hcard')) c := by
        rw [ascFun_congr hd_eq.symm]
      rw [hF_eq, hF_ih]
      have hcount_sum :
          ((dualSet n S).filter (fun w => u - r < w ∧ w < u)).card +
            (S.filter (fun y => x - r < y ∧ y < x)).card = r - 1 := by
        have h1 : (dualSet n S).filter (fun w => u - r < w ∧ w < u) =
            ((Finset.Ioo (x - r) x).filter (fun y => y ∉ S)).image (fun y => 2 * n - 1 - y) := by
          ext w
          simp only [Finset.mem_filter, mem_dualSet, Finset.mem_image, Finset.mem_Ioo]
          constructor
          · intro ⟨⟨hwlt, hwnot⟩, h1, h2⟩
            refine ⟨2 * n - 1 - w, ⟨⟨by omega, by omega⟩, hwnot⟩, by omega⟩
          · rintro ⟨y, ⟨⟨hy1, hy2⟩, hynot⟩, rfl⟩
            refine ⟨⟨by omega, ?_⟩, by omega, by omega⟩
            rwa [show 2 * n - 1 - (2 * n - 1 - y) = y by omega]
        have h2 : S.filter (fun y => x - r < y ∧ y < x) =
            (Finset.Ioo (x - r) x).filter (fun y => y ∈ S) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_Ioo]
          tauto
        rw [h1, h2, Finset.card_image_of_injOn]
        · have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Ioo (x - r) x) (p := fun y => y ∈ S)
          have hioo : (Finset.Ioo (x - r) x).card = r - 1 := by
            rw [Nat.card_Ioo]; omega
          linarith
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at ha hb
          dsimp only at hab
          omega
      set a := ((dualSet n S).filter (fun w => u - r < w ∧ w < u)).card
      set b := (S.filter (fun y => x - r < y ∧ y < x)).card
      have hsign : (-1 : ℤ) ^ a = (-1 : ℤ) ^ (r - 1) * (-1 : ℤ) ^ b := by
        have hsq : (-1 : ℤ) ^ b * (-1 : ℤ) ^ b = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℤ) ^ a
            = (-1 : ℤ) ^ a * ((-1 : ℤ) ^ b * (-1 : ℤ) ^ b) := by rw [hsq, mul_one]
          _ = (-1 : ℤ) ^ (a + b) * (-1 : ℤ) ^ b := by rw [← mul_assoc, ← pow_add]
          _ = (-1 : ℤ) ^ (r - 1) * (-1 : ℤ) ^ b := by rw [hcount_sum]
      simp only [Multiset.map_cons, Multiset.sum_cons, pow_add]
      rw [hsign]
      ring

private lemma evalF_desc_dualSet {n : ℕ} (f g : Fin n → ℕ)
    (hf : StrictAnti f) (hg : StrictAnti g)
    (hf_sub : Finset.univ.image f ⊆ Finset.range (2 * n))
    (hdual : Finset.univ.image g = dualSet n (Finset.univ.image f))
    (c : Multiset ℕ) (hc : ∀ r ∈ c, 1 ≤ r) :
    evalF n g c = (-1 : ℤ) ^ (c.map (fun r => r - 1)).sum * evalF n f c := by
  let S := Finset.univ.image f
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  have hrev_mono : ∀ h : Fin n → ℕ, StrictAnti h → StrictMono (h ∘ Fin.revPerm) := by
    intro h hh a b hab
    exact hh (Fin.rev_lt_rev.mpr hab)
  have hrev_img : ∀ h : Fin n → ℕ, Finset.univ.image (h ∘ Fin.revPerm) = Finset.univ.image h := by
    intro h
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ => ⟨Fin.revPerm a, ha⟩, fun ⟨a, ha⟩ => ⟨Fin.revPerm a, by simpa using ha⟩⟩
  have hf_asc : f ∘ Fin.revPerm = ascFun S hScard :=
    eq_ascFun_of_strictMono hScard (hrev_mono f hf) (hrev_img f)
  have hg_asc : g ∘ Fin.revPerm = ascFun (dualSet n S) (dualSet_card hf_sub hScard) :=
    eq_ascFun_of_strictMono (dualSet_card hf_sub hScard) (hrev_mono g hg)
      ((hrev_img g).trans hdual)
  have h1 := evalF_comp_perm f Fin.revPerm c
  have h2 := evalF_comp_perm g Fin.revPerm c
  rw [hf_asc] at h1
  rw [hg_asc] at h2
  have hd := evalF_ascFun_dualSet c hc S hf_sub hScard
  rw [h2, h1] at hd
  have hsq : (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) *
      (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;> simp [h]
  calc evalF n g c
      = (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) *
          ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) * evalF n g c) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) *
          ((-1 : ℤ) ^ (c.map (fun r => r - 1)).sum *
            ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) * evalF n f c)) := by
        rw [hd]
    _ = (-1 : ℤ) ^ (c.map (fun r => r - 1)).sum * evalF n f c := by
        have : (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) *
            ((-1 : ℤ) ^ (c.map (fun r => r - 1)).sum *
              ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) * evalF n f c)) =
            ((-1 : ℤ) ^ (c.map (fun r => r - 1)).sum) *
              (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) *
                (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ)) * evalF n f c) := by ring
        rw [this, hsq, one_mul]

private lemma extendedStaircase_antitone (k : ℕ) : Antitone (extendedStaircase k) := by
  intro a b hab
  unfold extendedStaircase
  split_ifs with ha hb hb <;> omega

private lemma list_range_rev_sum (m : ℕ) :
    ((List.range m).map (fun t => m - t)).sum = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    have hmap : ((List.range m).map ((fun t => m + 1 - t) ∘ Nat.succ)) =
        (List.range m).map (fun t => m - t) := by
      refine List.map_congr_left fun t _ => ?_
      change m + 1 - (t + 1) = m - t
      omega
    rw [hmap, ih]
    simp only [Nat.sub_zero]
    have hev : 2 ∣ m * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (m + 1), by nlinarith⟩
      · exact ⟨m * (r + 1), by nlinarith⟩
    have hev2 : 2 ∣ (m + 1) * (m + 1 + 1) := by
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨(m + 1) * (r + 1), by nlinarith⟩
      · exact ⟨(r + 1) * (m + 1 + 1), by nlinarith⟩
    have hmul : 2 * (m + 1) + m * (m + 1) = (m + 1) * (m + 1 + 1) := by ring
    omega

private lemma exists_extendedStaircase_partition (k : ℕ) (hk : 6 ≤ k) :
    ∃ base : Nat.Partition (k * (k + 1) / 2 + 2),
      ∀ i : Fin (k * (k + 1) / 2 + 2), rowLength base i.val = extendedStaircase k i.val := by
  let L : List ℕ := (k + 2) :: (List.range (k - 1)).map (fun t => k - 1 - t)
  have hL_len : L.length = k := by
    simp [L]; omega
  have hL_get : ∀ i : ℕ, i < k → L[i]? = some (extendedStaircase k i) := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; simp [L, extendedStaircase]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp only [L, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega : j < k - 1)]
      simp only [Option.map_some, Option.some.injEq, extendedStaircase]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      omega
  have hL_pos : ∀ x ∈ L, 0 < x := by
    intro x hx
    simp only [L, List.mem_cons, List.mem_map, List.mem_range] at hx
    rcases hx with rfl | ⟨t, ht, rfl⟩ <;> omega
  have hL_sum : L.sum = k * (k + 1) / 2 + 2 := by
    have hsum_L : L.sum = (k + 2) + ((List.range (k - 1)).map (fun t => k - 1 - t)).sum := rfl
    rw [hsum_L, list_range_rev_sum (k - 1)]
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]
    have hev1 : 2 ∣ (k - 1) * k := by
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨(k - 1) * r, by nlinarith⟩
      · exact ⟨r * k, by nlinarith⟩
    have hev2 : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (k + 1), by nlinarith⟩
      · exact ⟨k * (r + 1), by nlinarith⟩
    have hmul : 2 * (k + 2) + (k - 1) * k = k * (k + 1) + 4 := by
      have : k = (k - 1) + 1 := by omega
      nlinarith
    omega
  have hL_sorted : L.Pairwise (· ≥ ·) := by
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨t, ht, rfl⟩
      omega
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun {a b} hab => by omega
  let base : Nat.Partition (k * (k + 1) / 2 + 2) :=
    { parts := (L : Multiset ℕ)
      parts_pos := fun hx => hL_pos _ (Multiset.mem_coe.mp hx)
      parts_sum := by simpa using hL_sum }
  refine ⟨base, fun i => ?_⟩
  have hsort : base.parts.sort (· ≥ ·) = L := by
    have hperm : (base.parts.sort (· ≥ ·)).Perm L := by
      rw [← Multiset.coe_eq_coe]
      exact base.parts.sort_eq (· ≥ ·)
    exact hperm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1)
      (Multiset.pairwise_sort _ _) hL_sorted
  unfold rowLength
  rw [hsort]
  by_cases hi : i.val < k
  · rw [hL_get i.val hi]; rfl
  · rw [List.getElem?_eq_none (by omega : L.length ≤ i.val)]
    simp [extendedStaircase, show i.val ≠ 0 by omega, Nat.sub_eq_zero_of_le (by omega : k ≤ i.val)]

end OMA.P_oeis_a085800_R1_H1

theorem OMA.solution : OMA.R_oeis_a085800_R1.H1 := by
  intro k hk
  dsimp only
  set n := k * (k + 1) / 2 + 2
  have hkn : k + 2 < n := by
    have hmul : 2 * (k + 1) ≤ k * (k + 1) := by nlinarith
    dsimp [n]
    omega
  obtain ⟨base, hbase⟩ := OMA.P_oeis_a085800_R1_H1.exists_extendedStaircase_partition k hk
  refine ⟨base, hbase, fun dual hdual_or c => ?_⟩
  rcases hdual_or with hsame | hdual
  · have hrow : ∀ i : Fin n, OMA.S_oeis_a085800.rowLength dual i.val =
        OMA.S_oeis_a085800.rowLength base i.val := fun i => (hsame i).trans (hbase i).symm
    have hch : OMA.S_oeis_a085800.characterValue dual c = OMA.S_oeis_a085800.characterValue base c := by
      unfold OMA.S_oeis_a085800.characterValue
      simp only [hrow]
      rfl
    rw [hch]
  let f : Fin n → ℕ := fun i => OMA.S_oeis_a085800.rowLength base i.val + (n - 1 - i.val)
  let g : Fin n → ℕ := fun i => OMA.S_oeis_a085800.rowLength dual i.val + (n - 1 - i.val)
  have hf_anti : StrictAnti f := by
    intro a b hab
    dsimp [f]
    rw [hbase a, hbase b]
    have h1 := OMA.P_oeis_a085800_R1_H1.extendedStaircase_antitone k (le_of_lt hab)
    have h2 : a.val < b.val := hab
    have h3 : b.val < n := b.isLt
    omega
  have hg_anti : StrictAnti g := by
    intro a b hab
    dsimp [g]
    rw [hdual a, hdual b]
    have hsub : (Finset.range k).filter (fun j => b.val < OMA.S_oeis_a085800.extendedStaircase k j) ⊆
        (Finset.range k).filter (fun j => a.val < OMA.S_oeis_a085800.extendedStaircase k j) := by
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, lt_trans hab hj.2⟩
    have h1 := Finset.card_le_card hsub
    have h2 : a.val < b.val := hab
    have h3 : b.val < n := b.isLt
    omega
  have hf_sub : Finset.univ.image f ⊆ Finset.range (2 * n) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    rw [Finset.mem_range]
    dsimp [f]
    rw [hbase i]
    have hle : OMA.S_oeis_a085800.extendedStaircase k i.val ≤ k + 2 := by
      unfold OMA.S_oeis_a085800.extendedStaircase
      split_ifs <;> omega
    omega
  have hg_sub : Finset.univ.image g ⊆ Finset.range (2 * n) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    rw [Finset.mem_range]
    dsimp [g]
    rw [hdual i]
    have hle : ((Finset.range k).filter (fun j => i.val < OMA.S_oeis_a085800.extendedStaircase k j)).card ≤ k :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    omega
  have hdual_img : Finset.univ.image g = OMA.P_oeis_a085800_R1_H1.dualSet n (Finset.univ.image f) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rw [OMA.P_oeis_a085800_R1_H1.mem_dualSet]
      refine ⟨Finset.mem_range.mp (hg_sub (Finset.mem_image_of_mem g (Finset.mem_univ j))), ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      dsimp [f, g] at hi
      rw [hbase i, hdual j] at hi
      have hsum : OMA.S_oeis_a085800.extendedStaircase k i.val +
          ((Finset.range k).filter (fun t => j.val < OMA.S_oeis_a085800.extendedStaircase k t)).card =
          i.val + j.val + 1 := by
        have hi_lt : i.val < n := i.isLt
        have hj_lt : j.val < n := j.isLt
        have hcle : ((Finset.range k).filter (fun t => j.val < OMA.S_oeis_a085800.extendedStaircase k t)).card ≤ k :=
          (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
        omega
      by_cases hjlt : j.val < OMA.S_oeis_a085800.extendedStaircase k i.val
      · have hi_lt_k : i.val < k := by
          by_contra hge
          unfold OMA.S_oeis_a085800.extendedStaircase at hjlt
          simp [show i.val ≠ 0 by omega, Nat.sub_eq_zero_of_le (by omega : k ≤ i.val)] at hjlt
        have hsub : Finset.range (i.val + 1) ⊆
            (Finset.range k).filter (fun t => j.val < OMA.S_oeis_a085800.extendedStaircase k t) := by
          intro t ht
          rw [Finset.mem_range] at ht
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, lt_of_lt_of_le hjlt
            (OMA.P_oeis_a085800_R1_H1.extendedStaircase_antitone k (by omega))⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard
        omega
      · have hsub : (Finset.range k).filter (fun t => j.val < OMA.S_oeis_a085800.extendedStaircase k t) ⊆
            Finset.range i.val := by
          intro t ht
          rw [Finset.mem_filter, Finset.mem_range] at ht
          rw [Finset.mem_range]
          by_contra hge
          have hle := OMA.P_oeis_a085800_R1_H1.extendedStaircase_antitone k (show i.val ≤ t by omega)
          omega
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard
        omega
    · have hfcard : (Finset.univ.image f).card = n := by
        rw [Finset.card_image_of_injective _ hf_anti.injective, Finset.card_fin]
      have hgcard : (Finset.univ.image g).card = n := by
        rw [Finset.card_image_of_injective _ hg_anti.injective, Finset.card_fin]
      rw [OMA.P_oeis_a085800_R1_H1.dualSet_card hf_sub hfcard, hgcard]
  have hc_pos : ∀ r ∈ c.parts, 1 ≤ r := fun r hr => c.parts_pos hr
  have heq := OMA.P_oeis_a085800_R1_H1.evalF_desc_dualSet f g hf_anti hg_anti hf_sub hdual_img c.parts hc_pos
  change OMA.P_oeis_a085800_R1_H1.evalF n g c.parts = 0 ↔
    OMA.P_oeis_a085800_R1_H1.evalF n f c.parts = 0
  rw [heq, mul_eq_zero]
  have hpow : (-1 : ℤ) ^ (c.parts.map (fun r => r - 1)).sum ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  simp [hpow]
