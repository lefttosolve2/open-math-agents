import OMAStatements.S_mo_360017
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace OMA.P_mo_360017

open OMA.S_mo_360017

section SymplecticAlgebra

private lemma h1Add_zero_right {R : Type} [CommRing R] {g : Nat} (u : SurfaceH1 R g) :
    h1Add u (fun _ => (0, 0)) = u := by
  funext i; simp [h1Add]

private lemma h1LinComb_zero {R : Type} [CommRing R] {g k : Nat}
    (v : Fin k → SurfaceH1 R g) :
    h1LinComb (fun _ => (0 : R)) v = (fun _ => (0, 0)) := by
  funext j; simp [h1LinComb]

private lemma omega_self {R : Type} [CommRing R] {g : Nat} (u : SurfaceH1 R g) :
    omega u u = 0 := by
  unfold omega
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [mul_comm (u i).2 (u i).1, sub_self]

private lemma omega_skew {R : Type} [CommRing R] {g : Nat} (u v : SurfaceH1 R g) :
    omega u v = -omega v u := by
  unfold omega
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [neg_sub, mul_comm (v i).1 (u i).2, mul_comm (v i).2 (u i).1]

private lemma sympJ_sympJ {R : Type} [CommRing R] {g : Nat} (u : SurfaceH1 R g) :
    sympJ (sympJ u) = h1Smul (-1 : R) u := by
  funext i
  simp [sympJ, h1Smul]

private lemma omega_add_left {R : Type} [CommRing R] {g : Nat}
    (u1 u2 v : SurfaceH1 R g) :
    omega (h1Add u1 u2) v = omega u1 v + omega u2 v := by
  unfold omega h1Add
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  rw [add_mul, add_mul]
  exact add_sub_add_comm _ _ _ _

private lemma omega_add_right {R : Type} [CommRing R] {g : Nat}
    (u v1 v2 : SurfaceH1 R g) :
    omega u (h1Add v1 v2) = omega u v1 + omega u v2 := by
  rw [omega_skew, omega_add_left, neg_add, ← omega_skew, ← omega_skew]

private lemma omega_smul_left {R : Type} [CommRing R] {g : Nat}
    (c : R) (u v : SurfaceH1 R g) :
    omega (h1Smul c u) v = c * omega u v := by
  unfold omega h1Smul
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  rw [mul_assoc, mul_assoc, ← mul_sub]

private lemma omega_smul_right {R : Type} [CommRing R] {g : Nat}
    (c : R) (u v : SurfaceH1 R g) :
    omega u (h1Smul c v) = c * omega u v := by
  rw [omega_skew, omega_smul_left, ← mul_neg, ← omega_skew]

private lemma omega_linComb_left {R : Type} [CommRing R] {g k : Nat}
    (c : Fin k → R) (v : Fin k → SurfaceH1 R g) (w : SurfaceH1 R g) :
    omega (h1LinComb c v) w = ∑ i : Fin k, c i * omega (v i) w := by
  unfold omega h1LinComb
  calc
    ∑ j : Fin g, ((∑ i : Fin k, c i * (v i j).1) * (w j).2 -
        (∑ i : Fin k, c i * (v i j).2) * (w j).1)
      = ∑ j : Fin g, ∑ i : Fin k,
          (c i * (v i j).1 * (w j).2 - c i * (v i j).2 * (w j).1) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    _ = ∑ i : Fin k, ∑ j : Fin g,
          c i * ((v i j).1 * (w j).2 - (v i j).2 * (w j).1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [mul_sub, mul_assoc, mul_assoc]
    _ = ∑ i : Fin k, c i * ∑ j : Fin g, ((v i j).1 * (w j).2 - (v i j).2 * (w j).1) := by
          refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)

private lemma omega_linComb_right {R : Type} [CommRing R] {g k : Nat}
    (u : SurfaceH1 R g) (c : Fin k → R) (v : Fin k → SurfaceH1 R g) :
    omega u (h1LinComb c v) = ∑ i : Fin k, c i * omega u (v i) := by
  rw [omega_skew, omega_linComb_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_neg, ← omega_skew]

private lemma omega_basisA_basisA {R : Type} [CommRing R] {g : Nat} (i j : Fin g) :
    omega (basisA i : SurfaceH1 R g) (basisA j) = 0 := by
  unfold omega basisA
  refine Finset.sum_eq_zero (fun k _ => ?_)
  split <;> split <;> simp

private lemma omega_basisB_basisB {R : Type} [CommRing R] {g : Nat} (i j : Fin g) :
    omega (basisB i : SurfaceH1 R g) (basisB j) = 0 := by
  unfold omega basisB
  refine Finset.sum_eq_zero (fun k _ => ?_)
  split <;> split <;> simp

private lemma omega_basisA_basisB {R : Type} [CommRing R] {g : Nat} (i j : Fin g) :
    omega (basisA i : SurfaceH1 R g) (basisB j) = if i = j then 1 else 0 := by
  unfold omega basisA basisB
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [if_neg hij]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_cases hki : k = i
    · subst hki
      have hkj : k ≠ j := hij
      simp [hkj]
    · simp [hki]

private lemma omega_eq_basisA {R : Type} [CommRing R] {g : Nat}
    (u : SurfaceH1 R g) (j : Fin g) :
    omega u (basisA j) = -(u j).2 := by
  unfold omega basisA
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma omega_eq_basisB {R : Type} [CommRing R] {g : Nat}
    (u : SurfaceH1 R g) (j : Fin g) :
    omega u (basisB j) = (u j).1 := by
  unfold omega basisB
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma omega_nondegenerate {R : Type} [CommRing R] {g : Nat}
    (u : SurfaceH1 R g) (h : ∀ v : SurfaceH1 R g, omega u v = 0) :
    u = (fun _ => (0, 0)) := by
  funext j
  have h1 : (u j).1 = 0 := by
    rw [← omega_eq_basisB u j]
    exact h (basisB j)
  have h2 : (u j).2 = 0 := by
    have hn : -(u j).2 = 0 := by
      rw [← omega_eq_basisA u j]
      exact h (basisA j)
    exact neg_eq_zero.mp hn
  exact Prod.ext h1 h2

end SymplecticAlgebra

section Parts2And3

private lemma part2_isotropic {R : Type} [CommRing R] (g : Nat)
    (X : Bounding3Manifold R g) (beta1 beta2 : X.H2rel) :
    omega (X.bdry beta1) (X.bdry beta2) = 0 := by
  rw [X.pl_duality beta1 (X.bdry beta2), X.exact_im_ker beta2, X.pl_zero_right beta1]

private lemma part3_genus1 {F : Type} [Field F] (u v : SurfaceH1 F 1)
    (_hu : u ≠ (fun _ => (0, 0))) (hv : ∃ c : F, v = h1Smul c u) :
    omega u v = 0 := by
  rcases hv with ⟨c, rfl⟩
  rw [omega_smul_right, omega_self, mul_zero]

private lemma badHalfBasis_indep {R : Type} [CommRing R] {g : Nat} (hg : 2 ≤ g)
    (_hne : (1 : R) ≠ 0) (c : Fin g → R)
    (hc : h1LinComb c (badHalfBasis hg) = (fun _ => (0, 0))) :
    ∀ i : Fin g, c i = 0 := by
  have h0 : c ⟨0, by omega⟩ = 0 := by
    have hpair := congrArg (fun u => omega u (basisB ⟨0, by omega⟩)) hc
    rw [omega_linComb_left] at hpair
    have hzero : omega (fun _ : Fin g => ((0 : R), (0 : R))) (basisB ⟨0, by omega⟩) = 0 := by
      unfold omega; simp
    rw [hzero, Finset.sum_eq_single ⟨0, by omega⟩] at hpair
    · simpa [badHalfBasis, omega_basisA_basisB] using hpair
    · intro i _ hi
      rcases i with ⟨ival, hilt⟩
      match ival with
      | 0 => exact absurd rfl hi
      | 1 => simp [badHalfBasis, omega_basisB_basisB]
      | m + 2 =>
        have hne0 : (⟨m + 1, by omega⟩ : Fin g) ≠ ⟨0, by omega⟩ := by
          intro heq; cases heq
        simp [badHalfBasis, omega_basisA_basisB, hne0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h1 : c ⟨1, by omega⟩ = 0 := by
    have hpair := congrArg (fun u => omega (basisA ⟨0, by omega⟩) u) hc
    rw [omega_linComb_right] at hpair
    have hzero : omega (basisA ⟨0, by omega⟩) (fun _ : Fin g => ((0 : R), (0 : R))) = 0 := by
      unfold omega; simp
    rw [hzero, Finset.sum_eq_single ⟨1, by omega⟩] at hpair
    · simpa [badHalfBasis, omega_basisA_basisB] using hpair
    · intro i _ hi
      rcases i with ⟨ival, hilt⟩
      match ival with
      | 0 => simp [badHalfBasis, omega_basisA_basisA]
      | 1 => exact absurd rfl hi
      | m + 2 => simp [badHalfBasis, omega_basisA_basisA]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  intro i
  rcases i with ⟨ival, hilt⟩
  match ival with
  | 0 => exact h0
  | 1 => exact h1
  | m + 2 =>
    have hpair := congrArg (fun u => omega u (basisB ⟨m + 1, by omega⟩)) hc
    rw [omega_linComb_left] at hpair
    have hzero : omega (fun _ : Fin g => ((0 : R), (0 : R))) (basisB ⟨m + 1, by omega⟩) = 0 := by
      unfold omega; simp
    rw [hzero, Finset.sum_eq_single ⟨m + 2, hilt⟩] at hpair
    · simpa [badHalfBasis, omega_basisA_basisB] using hpair
    · intro j _ hj
      rcases j with ⟨jval, hjlt⟩
      match jval with
      | 0 =>
        have hne0 : (⟨0, by omega⟩ : Fin g) ≠ ⟨m + 1, by omega⟩ := by
          intro heq; cases heq
        simp [badHalfBasis, omega_basisA_basisB, hne0]
      | 1 => simp [badHalfBasis, omega_basisB_basisB]
      | r + 2 =>
        have hne' : (⟨r + 1, by omega⟩ : Fin g) ≠ ⟨m + 1, by omega⟩ := by
          intro heq
          apply hj
          ext
          have hv1 : r + 1 = m + 1 := congrArg Fin.val heq
          have hv2 : (⟨m + 2, hilt⟩ : Fin g).val = m + 2 := rfl
          have hv3 : (⟨r + 2, hjlt⟩ : Fin g).val = r + 2 := rfl
          omega
        simp [badHalfBasis, omega_basisA_basisB, hne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma badHalfBasis_not_realized {R : Type} [CommRing R] {g : Nat} (hg : 2 ≤ g)
    (hne : (1 : R) ≠ 0) (X : Bounding3Manifold R g) :
    ¬ realizesGenerators X (badHalfBasis hg) := by
  intro hreal
  rcases hreal ⟨0, by omega⟩ with ⟨b0, hb0⟩
  rcases hreal ⟨1, by omega⟩ with ⟨b1, hb1⟩
  have hiso := part2_isotropic g X b0 b1
  rw [hb0, hb1] at hiso
  have hval : omega (badHalfBasis hg ⟨0, by omega⟩) (badHalfBasis hg ⟨1, by omega⟩) = (1 : R) := by
    simp [badHalfBasis, omega_basisA_basisB]
  rw [hval] at hiso
  exact hne hiso

end Parts2And3

section Part4

private def standardHandlebody (R : Type) [CommRing R] (g : Nat) : Bounding3Manifold R g where
  H1X := Fin g → R
  H2rel := Fin g → R
  bdry beta := h1LinComb beta (basisA (R := R) (g := g))
  incl u := fun i => (u i).2
  zeroX := fun _ => 0
  addX x y := fun i => x i + y i
  smulX c x := fun i => c * x i
  incl_add u v := by funext i; simp [h1Add]
  incl_smul c u := by funext i; simp [h1Smul]
  exact_im_ker beta := by
    funext j
    simp only [h1LinComb, basisA]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hji : j ≠ i := fun h => hij h.symm
      simp [hji]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  plPairing beta x := ∑ i : Fin g, beta i * x i
  pl_zero_right beta := by simp
  pl_duality beta v := by
    rw [omega_linComb_left]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [omega_skew, omega_eq_basisA, neg_neg]

private lemma standardHandlebody_realizes {R : Type} [CommRing R] (g : Nat) :
    realizesGenerators (standardHandlebody R g) (basisA (R := R) (g := g)) := by
  intro i
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  funext k
  simp only [standardHandlebody, h1LinComb, basisA]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma dual_vectors_exist {F : Type} [Field F] {g : Nat} :
    ∀ (m : Nat) (v : Fin m → SurfaceH1 F g),
      (∀ c : Fin m → F, h1LinComb c v = (fun _ => (0, 0)) → ∀ i : Fin m, c i = 0) →
      ∃ u : Fin m → SurfaceH1 F g,
        ∀ i j : Fin m, omega (v i) (u j) = if i = j then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro _ _
    exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro v hv
    let v' : Fin k → SurfaceH1 F g := fun i => v i.castSucc
    have hv' : ∀ c : Fin k → F, h1LinComb c v' = (fun _ => (0, 0)) → ∀ i : Fin k, c i = 0 := by
      intro c hc i
      let c_ext : Fin (k + 1) → F := Fin.lastCases 0 c
      have hcext : h1LinComb c_ext v = (fun _ => (0, 0)) := by
        funext j
        have h1 : (h1LinComb c_ext v j).1 = (h1LinComb c v' j).1 := by
          simp [h1LinComb, Fin.sum_univ_castSucc, c_ext, v']
        have h2 : (h1LinComb c_ext v j).2 = (h1LinComb c v' j).2 := by
          simp [h1LinComb, Fin.sum_univ_castSucc, c_ext, v']
        exact Prod.ext (h1.trans (congrArg Prod.fst (congrFun hc j))) (h2.trans (congrArg Prod.snd (congrFun hc j)))
      have hall := hv c_ext hcext i.castSucc
      simpa [c_ext] using hall
    rcases ih v' hv' with ⟨u', hu'⟩
    have hz_ex : ∃ z : SurfaceH1 F g,
        (∀ i : Fin k, omega (v i.castSucc) z = 0) ∧ omega (v (Fin.last k)) z ≠ 0 := by
      by_contra hno
      push Not at hno
      let c' : Fin k → F := fun i => omega (v (Fin.last k)) (u' i)
      have hdiff_zero : ∀ x : SurfaceH1 F g,
          omega (h1Add (v (Fin.last k)) (h1Smul (-1 : F) (h1LinComb c' v'))) x = 0 := by
        intro x
        let z : SurfaceH1 F g :=
          h1Add x (h1Smul (-1 : F) (h1LinComb (fun i : Fin k => omega (v i.castSucc) x) u'))
        have hz_orth : ∀ i : Fin k, omega (v i.castSucc) z = 0 := by
          intro i
          rw [omega_add_right, omega_smul_right, omega_linComb_right]
          rw [Finset.sum_eq_single i]
          · have hii : omega (v i.castSucc) (u' i) = 1 := by
              simpa [v'] using hu' i i
            simp [hii]
          · intro j _ hji
            have hij : i ≠ j := fun h => hji h.symm
            have hij0 : omega (v i.castSucc) (u' j) = 0 := by
              simpa [v', hij] using hu' i j
            simp [hij0]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hz_last := hno z hz_orth
        rw [omega_add_right, omega_smul_right, omega_linComb_right] at hz_last
        rw [omega_add_left, omega_smul_left, omega_linComb_left]
        have hsum : ∑ i : Fin k, c' i * omega (v' i) x =
            ∑ i : Fin k, omega (v i.castSucc) x * omega (v (Fin.last k)) (u' i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp [c', v']
          exact mul_comm _ _
        rw [hsum]
        have hlin : omega (v (Fin.last k)) x +
            (-1 : F) * ∑ i : Fin k, omega (v i.castSucc) x * omega (v (Fin.last k)) (u' i) = 0 :=
          hz_last
        exact hlin
      have hw0 := omega_nondegenerate _ hdiff_zero
      let c_rel : Fin (k + 1) → F := Fin.lastCases 1 (fun i => -c' i)
      have hcrel : h1LinComb c_rel v = (fun _ => (0, 0)) := by
        funext j
        have h1 := congrArg Prod.fst (congrFun hw0 j)
        have h2 := congrArg Prod.snd (congrFun hw0 j)
        simp only [h1Add, h1Smul, h1LinComb, Fin.sum_univ_castSucc, c_rel, v',
          Fin.lastCases_castSucc, Fin.lastCases_last, one_mul, neg_mul] at h1 h2 ⊢
        refine Prod.ext ?_ ?_
        · rw [add_comm, ← Finset.sum_neg_distrib] at *
          simpa [neg_mul, ← Finset.sum_neg_distrib, add_comm] using h1
        · simpa [neg_mul, ← Finset.sum_neg_distrib, add_comm] using h2
      have h10 := hv c_rel hcrel (Fin.last k)
      simp [c_rel] at h10
    rcases hz_ex with ⟨z, hz_orth, hz_last⟩
    let z0 : SurfaceH1 F g := h1Smul (omega (v (Fin.last k)) z)⁻¹ z
    have hz0_orth : ∀ i : Fin k, omega (v i.castSucc) z0 = 0 := by
      intro i
      rw [omega_smul_right, hz_orth i, mul_zero]
    have hz0_last : omega (v (Fin.last k)) z0 = 1 := by
      rw [omega_smul_right, inv_mul_cancel₀ hz_last]
    let u : Fin (k + 1) → SurfaceH1 F g :=
      Fin.lastCases z0 (fun j => h1Add (u' j) (h1Smul (-omega (v (Fin.last k)) (u' j)) z0))
    refine ⟨u, ?_⟩
    intro i j
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · simp [u, hz0_last]
    · intro j'
      simp only [u, Fin.lastCases_castSucc, omega_add_right,
        omega_smul_right, hz0_last, mul_one, add_neg_cancel]
      have hne : Fin.last k ≠ j'.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last j')
      simp [hne]
    · intro i'
      simp only [u, Fin.lastCases_last, hz0_orth i']
      have hne : i'.castSucc ≠ Fin.last k := Fin.ne_of_lt (Fin.castSucc_lt_last i')
      simp [hne]
    · intro j' i'
      simp only [u, Fin.lastCases_castSucc, omega_add_right, omega_smul_right,
        hz0_orth i', mul_zero, add_zero]
      rw [hu' i' j']
      by_cases hij : i' = j'
      · subst hij; simp
      · have hij' : i'.castSucc ≠ j'.castSucc := fun h => hij (Fin.castSucc_injective k h)
        simp [hij, hij']

private lemma symplectic_gram_schmidt {F : Type} [Field F] (g : Nat)
    (v : Fin g → SurfaceH1 F g)
    (hv_indep : ∀ c : Fin g → F, h1LinComb c v = (fun _ => (0, 0)) → ∀ i : Fin g, c i = 0)
    (hv_iso : ∀ i j : Fin g, omega (v i) (v j) = 0) :
    ∃ w : Fin g → SurfaceH1 F g,
      (∀ i j : Fin g, omega (w i) (w j) = 0) ∧
      (∀ i j : Fin g, omega (v i) (w j) = if i = j then 1 else 0) ∧
      (∀ u : SurfaceH1 F g, ∃ a b : Fin g → F,
        u = h1Add (h1LinComb a v) (h1LinComb b w)) := by
  rcases dual_vectors_exist g v hv_indep with ⟨u, hu⟩
  let w : Fin g → SurfaceH1 F g :=
    fun j => h1Add (u j) (h1LinComb (fun i : Fin g => if i.val < j.val then omega (u i) (u j) else 0) v)
  have hvw : ∀ i j : Fin g, omega (v i) (w j) = if i = j then 1 else 0 := by
    intro i j
    simp only [w, omega_add_right, omega_linComb_right]
    have hzero : ∑ k : Fin g, (if k.val < j.val then omega (u k) (u j) else 0) * omega (v i) (v k) = 0 := by
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [hv_iso i k, mul_zero]
    rw [hzero, add_zero, hu i j]
  have hww_lt : ∀ j k : Fin g, j.val < k.val → omega (w j) (w k) = 0 := by
    intro j k hjk
    simp only [w, omega_add_left, omega_add_right, omega_linComb_left, omega_linComb_right]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin g, (if i.val < j.val then omega (u i) (u j) else 0) * omega (v i) (u k) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      split
      · rename_i hij
        have hne : i ≠ k := fun heq => by subst heq; omega
        rw [hu i k, if_neg hne, mul_zero]
      · rw [zero_mul]
    have h2 : ∑ i : Fin g, (if i.val < k.val then omega (u i) (u k) else 0) * omega (v i) (u j) =
        omega (u j) (u k) := by
      rw [Finset.sum_eq_single j]
      · simp [hjk, hu j j]
      · intro i _ hij
        rw [hu i j, if_neg hij, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h3 : ∑ x : Fin g, (if x.val < k.val then omega (u x) (u k) else 0) *
        ∑ i : Fin g, (if i.val < j.val then omega (u i) (u j) else 0) * omega (v i) (v x) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      have hinner : ∑ i : Fin g, (if i.val < j.val then omega (u i) (u j) else 0) * omega (v i) (v x) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [hv_iso i x, mul_zero]
      rw [hinner, mul_zero]
    have h4 : ∑ r : Fin g, (if r.val < k.val then omega (u r) (u k) else 0) * omega (u j) (v r) =
        -omega (u j) (u k) := by
      have heq : ∀ r : Fin g, omega (u j) (v r) = -omega (v r) (u j) := fun r => omega_skew _ _
      simp_rw [heq, mul_neg, Finset.sum_neg_distrib, h2]
    rw [h4, h1, h3, add_zero, add_zero, add_neg_cancel]
  have hww : ∀ i j : Fin g, omega (w i) (w j) = 0 := by
    intro i j
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact hww_lt i j hij
    · have heq : i = j := Fin.ext hij
      subst heq
      exact omega_self (w i)
    · rw [omega_skew, hww_lt j i hij, neg_zero]
  -- Spanning via left-inverse matrix N * M = 1 => det M is a unit => M * M_inv = 1
  let M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F :=
    fun row col =>
      let vec : SurfaceH1 F g := match col with | Sum.inl j => v j | Sum.inr j => w j
      match row with | Sum.inl i => (vec i).1 | Sum.inr i => (vec i).2
  let N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) F :=
    fun row col =>
      let basisVec : SurfaceH1 F g := match col with | Sum.inl i => basisA i | Sum.inr i => basisB i
      match row with
      | Sum.inl r => -omega (w r) basisVec
      | Sum.inr r => omega (v r) basisVec
  have hbasis_eval : ∀ x : SurfaceH1 F g, ∀ r : Fin g,
      ∑ col : Fin g ⊕ Fin g,
        (match col with | Sum.inl i => (x i).1 | Sum.inr i => (x i).2) *
          omega (v r) (match col with | Sum.inl i => basisA i | Sum.inr i => basisB i) =
      omega (v r) x := by
    intro x r
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i : Fin g, (x i).1 * omega (v r) (basisA i) =
        ∑ i : Fin g, -(x i).1 * (v r i).2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [omega_eq_basisA, mul_neg, neg_mul]
    have h2 : ∑ i : Fin g, (x i).2 * omega (v r) (basisB i) =
        ∑ i : Fin g, (x i).2 * (v r i).1 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [omega_eq_basisB]
    rw [h1, h2, ← Finset.sum_add_distrib]
    unfold omega
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [neg_mul, mul_comm (x i).2 (v r i).1, mul_comm (x i).1 (v r i).2,
      ← sub_eq_neg_add]
  have hbasis_eval_w : ∀ x : SurfaceH1 F g, ∀ r : Fin g,
      ∑ col : Fin g ⊕ Fin g,
        (match col with | Sum.inl i => (x i).1 | Sum.inr i => (x i).2) *
          (-omega (w r) (match col with | Sum.inl i => basisA i | Sum.inr i => basisB i)) =
      -omega (w r) x := by
    intro x r
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i : Fin g, (x i).1 * (-omega (w r) (basisA i)) =
        ∑ i : Fin g, (x i).1 * (w r i).2 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [omega_eq_basisA, neg_neg]
    have h2 : ∑ i : Fin g, (x i).2 * (-omega (w r) (basisB i)) =
        ∑ i : Fin g, -(x i).2 * (w r i).1 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [omega_eq_basisB, mul_neg, neg_mul]
    rw [h1, h2, ← Finset.sum_add_distrib]
    unfold omega
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [neg_mul, mul_comm (x i).1 (w r i).2, mul_comm (x i).2 (w r i).1,
      neg_sub, sub_eq_add_neg]
  have hNM : N * M = 1 := by
    ext row col
    rw [Matrix.mul_apply]
    let vec : SurfaceH1 F g := match col with | Sum.inl j => v j | Sum.inr j => w j
    have hrow : ∑ mid : Fin g ⊕ Fin g, N row mid * M mid col =
        match row with | Sum.inl r => -omega (w r) vec | Sum.inr r => omega (v r) vec := by
      rcases row with r | r
      · simpa [N, M, mul_comm] using hbasis_eval_w vec r
      · simpa [N, M, mul_comm] using hbasis_eval vec r
    rw [hrow]
    rcases row with r | r <;> rcases col with c | c
    · simp [vec, Matrix.one_apply, omega_skew (w r) (v c), hvw c r, eq_comm]
    · simp [vec, hww r c]
    · simp [vec, hv_iso r c]
    · simp [vec, Matrix.one_apply, hvw r c]
  have hdet_mul : N.det * M.det = 1 := by
    rw [← Matrix.det_mul, hNM, Matrix.det_one]
  have hdet_ne : M.det ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hdet_mul
    exact zero_ne_one hdet_mul
  refine ⟨w, hww, hvw, ?_⟩
  intro x
  let xVec : Fin g ⊕ Fin g → F := fun row => match row with | Sum.inl i => (x i).1 | Sum.inr i => (x i).2
  let coeff : Fin g ⊕ Fin g → F := (M.det⁻¹ • M.adjugate).mulVec xVec
  refine ⟨fun i => coeff (Sum.inl i), fun i => coeff (Sum.inr i), ?_⟩
  have hmul : M.mulVec coeff = xVec := by
    dsimp [coeff]
    rw [Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
      inv_mul_cancel₀ hdet_ne, one_smul, Matrix.one_mulVec]
  funext i
  have h1 := congrFun hmul (Sum.inl i)
  have h2 := congrFun hmul (Sum.inr i)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, xVec] at h1 h2
  simp only [h1Add, h1LinComb]
  refine Prod.ext ?_ ?_
  · rw [← h1]
    congr 1 <;> refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  · rw [← h2]
    congr 1 <;> refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)

end Part4

end OMA.P_mo_360017

open OMA.S_mo_360017 OMA.P_mo_360017 in
theorem OMA.solution : type_of% @OMA.S_mo_360017.main :=
  ⟨fun _ _ _ u v => ⟨omega_self u, omega_skew u v, sympJ_sympJ u⟩,
   fun _ _ g X b1 b2 => part2_isotropic g X b1 b2,
   fun _ _ u v hu hv => part3_genus1 u v hu hv,
   fun _ _ _ hg => ⟨fun hne c hc i => badHalfBasis_indep hg hne c hc i,
                    fun hne X => badHalfBasis_not_realized hg hne X⟩,
   fun R _ g => ⟨standardHandlebody R g, standardHandlebody_realizes g⟩,
   fun _ _ g v hv_indep hv_iso => symplectic_gram_schmidt g v hv_indep hv_iso⟩
