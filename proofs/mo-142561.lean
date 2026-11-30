import OMAStatements.S_mo_142561
import Mathlib

namespace OMA.P_mo_142561

open Filter Finset OMA.S_mo_142561
open scoped BigOperators Topology

private lemma signValue_sq (b : Bool) : signValue b * signValue b = 1 := by
  cases b <;> simp [signValue]

private lemma sum_bool_signValue : ∑ b : Bool, signValue b = 0 := by
  simp [signValue]

private lemma rowSum_comp_perm {n : ℕ} (y : Signs n) (σ : Equiv.Perm (Fin n)) :
    rowSum (fun i => y (σ i)) = rowSum y := by
  unfold rowSum
  exact Fintype.sum_equiv σ (fun i => signValue (y (σ i))) (fun j => signValue (y j)) (fun _ => rfl)

private noncomputable def pairWeight (c : ℝ) (a b : Bool) : ℝ :=
  (1 + c * signValue a * signValue b) / 4

private lemma pairWeight_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (a b : Bool) :
    0 ≤ pairWeight c a b := by
  cases a <;> cases b <;> simp [pairWeight, signValue] <;> linarith

private lemma sum_pairWeight_snd (c : ℝ) (a : Bool) :
    ∑ b : Bool, pairWeight c a b = 1 / 2 := by
  cases a <;> simp [pairWeight, signValue] <;> ring

private lemma sum_pairWeight_fst (c : ℝ) (b : Bool) :
    ∑ a : Bool, pairWeight c a b = 1 / 2 := by
  cases b <;> simp [pairWeight, signValue] <;> ring

private lemma sum_pairWeight_mul_snd (c : ℝ) (a : Bool) :
    ∑ b : Bool, pairWeight c a b * signValue b = c * signValue a / 2 := by
  cases a <;> simp [pairWeight, signValue] <;> ring

private lemma sum_pairWeight_mul_both (c : ℝ) :
    ∑ a : Bool, ∑ b : Bool, pairWeight c a b * signValue a * signValue b = c := by
  simp [pairWeight, signValue]; ring

private noncomputable def iidLaw (c : ℝ) (n : ℕ) : RowLaw n :=
  fun x z => ∏ i : Fin n, pairWeight c (x i) (z i)

private noncomputable def symLaw (c : ℝ) : Laws :=
  fun n x y =>
    ((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), iidLaw c n x (fun i => y (σ i))

private lemma iidLaw_sum_snd (c : ℝ) (n : ℕ) (x : Signs n) :
    ∑ z : Signs n, iidLaw c n x z = (1 / 2 : ℝ) ^ n := by
  unfold iidLaw
  rw [← Fintype.prod_sum]
  simp_rw [sum_pairWeight_snd]
  simp

private lemma iidLaw_sum_fst (c : ℝ) (n : ℕ) (z : Signs n) :
    ∑ x : Signs n, iidLaw c n x z = (1 / 2 : ℝ) ^ n := by
  unfold iidLaw
  rw [← Fintype.prod_sum (fun i b => pairWeight c b (z i))]
  simp_rw [sum_pairWeight_fst]
  simp

private lemma iidLaw_cov_eq (c : ℝ) (n : ℕ) (i j : Fin n) :
    ∑ x : Signs n, ∑ z : Signs n, iidLaw c n x z * signValue (x i) * signValue (z j) =
      if i = j then c else 0 := by
  have hsplit : ∑ x : Signs n, ∑ z : Signs n, iidLaw c n x z * signValue (x i) * signValue (z j) =
      ∑ p : Fin n → Bool × Bool,
        (∏ k : Fin n, pairWeight c (p k).1 (p k).2) * signValue (p i).1 * signValue (p j).2 := by
    let e : (Signs n × Signs n) ≃ (Fin n → Bool × Bool) :=
      ⟨fun p i => (p.1 i, p.2 i), fun f => (fun i => (f i).1, fun i => (f i).2),
       fun _ => rfl, fun _ => rfl⟩
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ (fun ⟨x, z⟩ => rfl)
  rw [hsplit]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have hprod : ∑ p : Fin n → Bool × Bool,
        (∏ k : Fin n, pairWeight c (p k).1 (p k).2) * signValue (p i).1 * signValue (p i).2 =
        ∑ p : Fin n → Bool × Bool,
          ∏ k : Fin n, (if k = i then pairWeight c (p k).1 (p k).2 * signValue (p k).1 * signValue (p k).2
            else pairWeight c (p k).1 (p k).2) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [ite_true]
      have hrest : ∏ k ∈ Finset.univ.erase i,
          (if k = i then pairWeight c (p k).1 (p k).2 * signValue (p k).1 * signValue (p k).2
            else pairWeight c (p k).1 (p k).2) =
          ∏ k ∈ Finset.univ.erase i, pairWeight c (p k).1 (p k).2 := by
        apply Finset.prod_congr rfl
        intro k hk
        simp [Finset.ne_of_mem_erase hk]
      rw [hrest]; ring
    rw [hprod, ← Fintype.prod_sum (fun k (ab : Bool × Bool) =>
      if k = i then pairWeight c ab.1 ab.2 * signValue ab.1 * signValue ab.2
      else pairWeight c ab.1 ab.2), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hi : ∑ ab : Bool × Bool,
        (if i = i then pairWeight c ab.1 ab.2 * signValue ab.1 * signValue ab.2
          else pairWeight c ab.1 ab.2) = c := by
      simp only [ite_true, Fintype.sum_prod_type]
      exact sum_pairWeight_mul_both c
    have hother : ∏ k ∈ Finset.univ.erase i,
        ∑ ab : Bool × Bool,
          (if k = i then pairWeight c ab.1 ab.2 * signValue ab.1 * signValue ab.2
            else pairWeight c ab.1 ab.2) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      simp only [Finset.ne_of_mem_erase hk, ite_false, Fintype.sum_prod_type]
      simp [pairWeight, signValue]; ring
    rw [hi, hother, mul_one]
  · simp only [hij, ite_false]
    have hprod : ∑ p : Fin n → Bool × Bool,
        (∏ k : Fin n, pairWeight c (p k).1 (p k).2) * signValue (p i).1 * signValue (p j).2 =
        ∑ p : Fin n → Bool × Bool,
          ∏ k : Fin n,
            (if k = i then pairWeight c (p k).1 (p k).2 * signValue (p k).1
             else if k = j then pairWeight c (p k).1 (p k).2 * signValue (p k).2
             else pairWeight c (p k).1 (p k).2) := by
      apply Finset.sum_congr rfl
      intro p _
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ hj_mem]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ hj_mem]
      simp only [ite_true, Ne.symm hij, ite_false]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
          (if k = i then pairWeight c (p k).1 (p k).2 * signValue (p k).1
           else if k = j then pairWeight c (p k).1 (p k).2 * signValue (p k).2
           else pairWeight c (p k).1 (p k).2) =
          ∏ k ∈ (Finset.univ.erase i).erase j, pairWeight c (p k).1 (p k).2 := by
        apply Finset.prod_congr rfl
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hki, hkj]
      rw [hrest]; ring
    rw [hprod, ← Fintype.prod_sum (fun k (ab : Bool × Bool) =>
      if k = i then pairWeight c ab.1 ab.2 * signValue ab.1
      else if k = j then pairWeight c ab.1 ab.2 * signValue ab.2
      else pairWeight c ab.1 ab.2), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hi : ∑ ab : Bool × Bool,
        (if i = i then pairWeight c ab.1 ab.2 * signValue ab.1
         else if i = j then pairWeight c ab.1 ab.2 * signValue ab.2
         else pairWeight c ab.1 ab.2) = 0 := by
      simp only [ite_true, Fintype.sum_prod_type]
      simp [pairWeight, signValue]; ring
    rw [hi, zero_mul]

private lemma card_perm_apply_eq {n : ℕ} (i j : Fin n) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j).card : ℝ) * (n : ℝ) =
      (n.factorial : ℝ) := by
  have hsum : ∑ k : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = k).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ; simp
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have hconst : ∀ k : Fin n,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = k).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j).card := by
    intro k
    refine Finset.card_bij (fun σ _ => Equiv.swap k j * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [hσ]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      refine ⟨Equiv.swap k j * τ, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      simp [hτ]
  simp_rw [hconst] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Fintype.card_perm] at hsum
  have hnat : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j).card * n = n.factorial := by
    linarith
  exact_mod_cast hnat

private lemma symLaw_sourceHypotheses {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    SourceHypotheses c (symLaw c) := by
  intro n hn
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold symLaw iidLaw
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => pairWeight_nonneg hc0 hc1 _ _)
  · intro x
    unfold symLaw
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        ∑ y : Signs n, iidLaw c n x (fun i => y (σ i)) = (1 / 2 : ℝ) ^ n := by
      intro σ
      let e : Signs n ≃ Signs n :=
        { toFun := fun y i => y (σ i)
          invFun := fun z i => z (σ.symm i)
          left_inv := fun y => by ext i; simp
          right_inv := fun z => by ext i; simp }
      exact (Fintype.sum_equiv e (fun y => iidLaw c n x (fun i => y (σ i)))
        (fun z => iidLaw c n x z) (fun _ => rfl)).trans (iidLaw_sum_snd c n x)
    simp_rw [hinner]
    simp [Fintype.card_perm, inv_mul_cancel_left₀ hfac]
  · intro y
    unfold symLaw
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [iidLaw_sum_fst]
    simp [Fintype.card_perm, inv_mul_cancel_left₀ hfac]
  · intro i j
    unfold symLaw
    have hswap :
        ∑ x : Signs n, ∑ y : Signs n,
          ((n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), iidLaw c n x (fun k => y (σ k))) *
            signValue (x i) * signValue (y j) =
        (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
          ∑ x : Signs n, ∑ y : Signs n,
            iidLaw c n x (fun k => y (σ k)) * signValue (x i) * signValue (y j) := by
      calc
        ∑ x : Signs n, ∑ y : Signs n,
            ((n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), iidLaw c n x (fun k => y (σ k))) *
              signValue (x i) * signValue (y j)
          = ∑ x : Signs n, ∑ y : Signs n, (n.factorial : ℝ)⁻¹ *
              ∑ σ : Equiv.Perm (Fin n),
                iidLaw c n x (fun k => y (σ k)) * signValue (x i) * signValue (y j) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            rw [mul_assoc, mul_assoc, ← mul_assoc (∑ σ, _), Finset.sum_mul, Finset.sum_mul]
        _ = (n.factorial : ℝ)⁻¹ * ∑ x : Signs n, ∑ y : Signs n,
              ∑ σ : Equiv.Perm (Fin n),
                iidLaw c n x (fun k => y (σ k)) * signValue (x i) * signValue (y j) := by
            simp_rw [← Finset.mul_sum]
        _ = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
              ∑ x : Signs n, ∑ y : Signs n,
                iidLaw c n x (fun k => y (σ k)) * signValue (x i) * signValue (y j) := by
            congr 1
            trans (∑ x : Signs n, ∑ σ : Equiv.Perm (Fin n), ∑ y : Signs n,
              iidLaw c n x (fun k => y (σ k)) * signValue (x i) * signValue (y j))
            · apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
            · exact Finset.sum_comm
    rw [hswap]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        ∑ x : Signs n, ∑ y : Signs n,
          iidLaw c n x (fun k => y (σ k)) * signValue (x i) * signValue (y j) =
        if σ i = j then c else 0 := by
      intro σ
      let e : Signs n ≃ Signs n :=
        { toFun := fun y k => y (σ k)
          invFun := fun z k => z (σ.symm k)
          left_inv := fun y => by ext k; simp
          right_inv := fun z => by ext k; simp }
      have heq : ∀ x : Signs n,
          ∑ y : Signs n, iidLaw c n x (fun k => y (σ k)) * signValue (x i) * signValue (y j) =
          ∑ z : Signs n, iidLaw c n x z * signValue (x i) * signValue (z (σ.symm j)) := by
        intro x
        exact Fintype.sum_equiv e _ _ (fun y => by simp [e])
      simp_rw [heq]
      rw [iidLaw_cov_eq c n i (σ.symm j)]
      by_cases h : σ i = j
      · have h' : i = σ.symm j := by rw [← h]; simp
        simp [h, h']
      · have h' : i ≠ σ.symm j := fun he => h (by rw [he]; simp)
        simp [h, h']
    simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard := card_perm_apply_eq i j
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hfac, hn0]
    calc
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j).card : ℝ) * c * (n : ℝ)
        = ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j).card : ℝ) * (n : ℝ) * c := by ring
      _ = (n.factorial : ℝ) * c := by rw [hcard]

private lemma symLaw_admits {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) :
    AdmitsIndependentPairing c (symLaw c n) := by
  classical
  let w : Signs n → Signs n → Signs n → ℝ := fun x y z =>
    ((n.factorial : ℝ)⁻¹) *
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i, z i = y (σ i)).card : ℝ) *
      iidLaw c n x z
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro x y z
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun _ _ => pairWeight_nonneg hc0 hc1 _ _)
  · intro x y
    unfold symLaw
    dsimp only [w]
    have h1 : ∀ z : Signs n,
        (n.factorial : ℝ)⁻¹ *
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i, z i = y (σ i)).card : ℝ) *
          iidLaw c n x z =
        (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
          if (∀ i, z i = y (σ i)) then iidLaw c n x z else 0 := by
      intro z
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_eq_single (fun i => y (σ i))]
    · simp
    · intro z _ hne
      rw [if_neg]; intro hall; exact hne (funext hall)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x z
    dsimp only [w]
    have h1 : ∀ y : Signs n,
        (n.factorial : ℝ)⁻¹ *
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i, z i = y (σ i)).card : ℝ) *
          iidLaw c n x z =
        ((n.factorial : ℝ)⁻¹ * iidLaw c n x z) *
          ∑ σ : Equiv.Perm (Fin n), if (∀ i, z i = y (σ i)) then (1 : ℝ) else 0 := by
      intro y
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    simp_rw [h1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        ∑ y : Signs n, (if (∀ i, z i = y (σ i)) then (1 : ℝ) else 0) = 1 := by
      intro σ
      rw [Finset.sum_eq_single (fun j => z (σ.symm j))]
      · simp
      · intro y _ hne
        rw [if_neg]; intro hall; apply hne; ext j
        have := hall (σ.symm j); simp at this; exact this.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    simp [Fintype.card_perm, iidLaw, pairWeight]
    field_simp [hfac]
  · intro x y z hpos
    dsimp only [w] at hpos
    have hcard : 0 < (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i, z i = y (σ i)).card := by
      by_contra h0
      push Not at h0
      have hc0' : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i, z i = y (σ i)).card = 0 :=
        Nat.eq_zero_of_le_zero h0
      simp [hc0'] at hpos
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hcard
    exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

private lemma sumsChar_of_pairing {n : ℕ} {c : ℝ} {p : RowLaw n}
    (hp : AdmitsIndependentPairing c p) (s t : ℝ) :
    sumsChar p s t =
      (((1 + c) / 2 * Real.cos ((s + t) / Real.sqrt n) +
        (1 - c) / 2 * Real.cos ((s - t) / Real.sqrt n) : ℝ) : ℂ) ^ n := by
  obtain ⟨w, hw_nn, hw_xy, hw_xz, hw_perm⟩ := hp
  unfold sumsChar
  have h1 : ∑ x : Signs n, ∑ y : Signs n,
      (p x y : ℂ) * Complex.exp
        (Complex.I * (((s * rowSum x + t * rowSum y) / Real.sqrt n : ℝ) : ℂ)) =
      ∑ x : Signs n, ∑ z : Signs n,
        ((∏ i : Fin n, pairWeight c (x i) (z i)) : ℂ) * Complex.exp
          (Complex.I * (((s * rowSum x + t * rowSum z) / Real.sqrt n : ℝ) : ℂ)) := by
    apply Finset.sum_congr rfl
    intro x _
    have hxy : ∀ y : Signs n,
        (p x y : ℂ) * Complex.exp
          (Complex.I * (((s * rowSum x + t * rowSum y) / Real.sqrt n : ℝ) : ℂ)) =
        ∑ z : Signs n, (w x y z : ℂ) * Complex.exp
          (Complex.I * (((s * rowSum x + t * rowSum z) / Real.sqrt n : ℝ) : ℂ)) := by
      intro y
      rw [← hw_xy x y, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hw0 : w x y z = 0
      · simp [hw0]
      · have hpos : 0 < w x y z := lt_of_le_of_ne (hw_nn x y z) (Ne.symm hw0)
        obtain ⟨σ, hσ⟩ := hw_perm x y z hpos
        have hz : z = fun i => y (σ i) := funext hσ
        rw [hz, rowSum_comp_perm]
    simp_rw [hxy]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hw_xz x z, Complex.ofReal_prod]
    rfl
  rw [h1]
  have h2 : ∑ x : Signs n, ∑ z : Signs n,
      ((∏ i : Fin n, pairWeight c (x i) (z i)) : ℂ) * Complex.exp
        (Complex.I * (((s * rowSum x + t * rowSum z) / Real.sqrt n : ℝ) : ℂ)) =
      ∑ p : Fin n → Bool × Bool,
        ∏ i : Fin n,
          ((pairWeight c (p i).1 (p i).2 : ℂ) *
            Complex.exp (Complex.I * (((s * signValue (p i).1 + t * signValue (p i).2) / Real.sqrt n : ℝ) : ℂ))) := by
    let e : (Signs n × Signs n) ≃ (Fin n → Bool × Bool) :=
      ⟨fun p i => (p.1 i, p.2 i), fun f => (fun i => (f i).1, fun i => (f i).2),
       fun _ => rfl, fun _ => rfl⟩
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ (fun ⟨x, z⟩ => ?_)
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [h2]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (ab : Bool × Bool) =>
    (pairWeight c ab.1 ab.2 : ℂ) *
      Complex.exp (Complex.I * (((s * signValue ab.1 + t * signValue ab.2) / Real.sqrt n : ℝ) : ℂ)))]
  have hsingle :
      ∑ ab : Bool × Bool,
        ((pairWeight c ab.1 ab.2 : ℂ) *
          Complex.exp (Complex.I * (((s * signValue ab.1 + t * signValue ab.2) / Real.sqrt n : ℝ) : ℂ))) =
      (((1 + c) / 2 * Real.cos ((s + t) / Real.sqrt n) +
        (1 - c) / 2 * Real.cos ((s - t) / Real.sqrt n) : ℝ) : ℂ) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, pairWeight, signValue, Bool.false_eq_true, ite_true, ite_false]
    have hcos : ∀ u : ℝ,
        Complex.exp (Complex.I * (u : ℂ)) + Complex.exp (Complex.I * ((-u : ℝ) : ℂ)) =
        2 * (Real.cos u : ℂ) := by
      intro u
      rw [Complex.ofReal_neg, mul_neg, Complex.ofReal_cos, Complex.cos]
      have h1 : Complex.I * (u : ℂ) = (u : ℂ) * Complex.I := mul_comm _ _
      rw [h1]; ring
    have hu1 : (s * 1 + t * 1) / Real.sqrt n = (s + t) / Real.sqrt n := by ring
    have hu2 : (s * -1 + t * -1) / Real.sqrt n = -((s + t) / Real.sqrt n) := by ring
    have hu3 : (s * 1 + t * -1) / Real.sqrt n = (s - t) / Real.sqrt n := by ring
    have hu4 : (s * -1 + t * 1) / Real.sqrt n = -((s - t) / Real.sqrt n) := by ring
    rw [hu1, hu2, hu3, hu4]
    have hc1 : ((1 + c * 1 * 1) / 4 : ℝ) = (1 + c) / 4 := by ring
    have hc2 : ((1 + c * -1 * -1) / 4 : ℝ) = (1 + c) / 4 := by ring
    have hc3 : ((1 + c * 1 * -1) / 4 : ℝ) = (1 - c) / 4 := by ring
    have hc4 : ((1 + c * -1 * 1) / 4 : ℝ) = (1 - c) / 4 := by ring
    rw [hc1, hc2, hc3, hc4]
    have hst := hcos ((s + t) / Real.sqrt n)
    have hsm := hcos ((s - t) / Real.sqrt n)
    have ha4 : (((1 + c) / 4 : ℝ) : ℂ) = (1 + (c : ℂ)) / 4 := by push_cast; rfl
    have hb4 : (((1 - c) / 4 : ℝ) : ℂ) = (1 - (c : ℂ)) / 4 := by push_cast; rfl
    have ha2 : (((1 + c) / 2 : ℝ) : ℂ) = (1 + (c : ℂ)) / 2 := by push_cast; rfl
    have hb2 : (((1 - c) / 2 : ℝ) : ℂ) = (1 - (c : ℂ)) / 2 := by push_cast; rfl
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, ha4, hb4, ha2, hb2]
    linear_combination ((1 + (c : ℂ)) / 4) * hst + ((1 - (c : ℂ)) / 4) * hsm
  rw [Finset.prod_congr rfl (fun _ _ => hsingle), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma cos_lower_bound (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y := by
    intro y hy
    have hsin : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
    have hmono : MonotoneOn (fun t => Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
      · exact ((Real.differentiable_cos.sub (differentiable_const _ |>.sub ((differentiable_pow 2).div_const 2))).differentiableOn)
      · intro t ht
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        have hd : HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2)) (-Real.sin t + t) t := by
          have h1 := (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
          have heq : -Real.sin t - (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) = -Real.sin t + t := by
            norm_num
          exact heq ▸ h1
        rw [hd.deriv]; linarith [hsin t ht0]
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hy hy
    simp at h0; linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have := hnonneg (-x) (neg_nonneg.mpr hx)
    simpa [Real.cos_neg] using this

private lemma cos_upper_bound (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    intro y hy
    have hsin : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
      intro t ht
      have hmono : MonotoneOn (fun u => Real.sin u - (u - u ^ 3 / 6)) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
        · exact ((Real.differentiable_sin.sub (differentiable_id.sub ((differentiable_pow 3).div_const 6))).differentiableOn)
        · intro u hu
          have hd : HasDerivAt (fun v => Real.sin v - (v - v ^ 3 / 6)) (Real.cos u - (1 - u ^ 2 / 2)) u := by
            have h1 := (Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))
            have heq : Real.cos u - (1 - ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6) = Real.cos u - (1 - u ^ 2 / 2) := by
              norm_num; ring
            exact heq ▸ h1
          rw [hd.deriv]; linarith [cos_lower_bound u]
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
      simp at h0; linarith
    have hmono : MonotoneOn (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_const.sub ((continuous_pow 2).div_const 2)).add ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
      · exact ((((differentiable_const _).sub ((differentiable_pow 2).div_const 2)).add ((differentiable_pow 4).div_const 24)).sub Real.differentiable_cos).differentiableOn
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        have hd : HasDerivAt (fun v => (1 - v ^ 2 / 2 + v ^ 4 / 24) - Real.cos v)
            (Real.sin u - (u - u ^ 3 / 6)) u := by
          have h1 := (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
            ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
          have heq : 0 - ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2 + ((4 : ℕ) : ℝ) * u ^ (4 - 1) / 24 - -Real.sin u =
              Real.sin u - (u - u ^ 3 / 6) := by
            norm_num; ring
          exact heq ▸ h1
        rw [hd.deriv]; linarith [hsin u hu0]
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hy hy
    simp at h0; linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have := hnonneg (-x) (neg_nonneg.mpr hx)
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    simpa [Real.cos_neg, h4] using this

private lemma tendsto_cos_pow {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (s t : ℝ) :
    Tendsto (fun n : ℕ =>
      ((1 + c) / 2 * Real.cos ((s + t) / Real.sqrt n) +
        (1 - c) / 2 * Real.cos ((s - t) / Real.sqrt n)) ^ n)
      atTop (𝓝 (Real.exp (-(s ^ 2 + 2 * c * s * t + t ^ 2) / 2))) := by
  let α : ℝ := (s ^ 2 + 2 * c * s * t + t ^ 2) / 2
  let C : ℝ := ((1 + c) / 2 * (s + t) ^ 4 + (1 - c) / 2 * (s - t) ^ 4) / 24
  let f : ℕ → ℝ := fun n =>
    (1 + c) / 2 * Real.cos ((s + t) / Real.sqrt n) +
    (1 - c) / 2 * Real.cos ((s - t) / Real.sqrt n)
  have hα_nn : 0 ≤ α := by
    have : s ^ 2 + 2 * c * s * t + t ^ 2 = (1 + c) / 2 * (s + t) ^ 2 + (1 - c) / 2 * (s - t) ^ 2 := by ring
    dsimp only [α]; rw [this]
    have h1 : 0 ≤ (1 + c) / 2 := by linarith
    have h2 : 0 ≤ (1 - c) / 2 := by linarith
    positivity
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ (1 + c) / 2 := by linarith
    have h2 : 0 ≤ (1 - c) / 2 := by linarith
    dsimp only [C]; positivity
  have hlog : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (f n)) atTop (𝓝 (-α)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => -α - 2 * α ^ 2 / (n : ℝ))
      (h := fun n : ℕ => -α + C / (n : ℝ)) ?_ ?_ ?_ ?_
    · have h0 : Tendsto (fun n : ℕ => 2 * α ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub h0
    · have h0 : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add h0
    · filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (2 * α) + 1)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn_gt : 2 * α < (n : ℝ) := by
        have h1 : Nat.ceil (2 * α) < n := by omega
        have h2 : (Nat.ceil (2 * α) : ℝ) < n := by exact_mod_cast h1
        linarith [Nat.le_ceil (2 * α)]
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hlo : 1 - α / (n : ℝ) ≤ f n := by
        have hb1 := cos_lower_bound ((s + t) / Real.sqrt n)
        have hb2 := cos_lower_bound ((s - t) / Real.sqrt n)
        have hp1 : 0 ≤ (1 + c) / 2 := by linarith
        have hp2 : 0 ≤ (1 - c) / 2 := by linarith
        have hcomb := add_le_add (mul_le_mul_of_nonneg_left hb1 hp1) (mul_le_mul_of_nonneg_left hb2 hp2)
        have halg : (1 + c) / 2 * (1 - ((s + t) / Real.sqrt n) ^ 2 / 2) +
            (1 - c) / 2 * (1 - ((s - t) / Real.sqrt n) ^ 2 / 2) = 1 - α / (n : ℝ) := by
          dsimp only [α]; rw [div_pow, div_pow, hsq]; field_simp [hn_pos.ne']; ring
        change _ ≤ f n at hcomb
        linarith
      have hhalf : (1 / 2 : ℝ) ≤ 1 - α / (n : ℝ) := by
        have : α / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith
        linarith
      have hfpos : 0 < f n := by linarith
      have hlog_ge : 1 - (f n)⁻¹ ≤ Real.log (f n) := Real.one_sub_inv_le_log_of_pos hfpos
      have hinv : (f n)⁻¹ ≤ (1 - α / (n : ℝ))⁻¹ := inv_anti₀ (by linarith) hlo
      have hrat : 1 - (1 - α / (n : ℝ))⁻¹ ≥ -(α / (n : ℝ)) - 2 * (α / (n : ℝ)) ^ 2 := by
        have hden : (1 / 2 : ℝ) ≤ 1 - α / (n : ℝ) := hhalf
        have hden_pos : 0 < 1 - α / (n : ℝ) := by linarith
        rw [ge_iff_le]
        have hna : (n : ℝ) - α ≠ 0 := by linarith
        have h1 : (1 - α / (n : ℝ))⁻¹ - 1 = (α / (n : ℝ)) / (1 - α / (n : ℝ)) := by
          field_simp [hden_pos.ne', hn_pos.ne', hna]; ring
        have h2 : (α / (n : ℝ)) / (1 - α / (n : ℝ)) - α / (n : ℝ) =
            (α / (n : ℝ)) ^ 2 / (1 - α / (n : ℝ)) := by
          field_simp [hden_pos.ne', hn_pos.ne', hna]; ring
        have h3 : (α / (n : ℝ)) ^ 2 / (1 - α / (n : ℝ)) ≤ 2 * (α / (n : ℝ)) ^ 2 := by
          rw [div_le_iff₀ hden_pos]
          nlinarith [sq_nonneg (α / (n : ℝ))]
        linarith
      have hmul := mul_le_mul_of_nonneg_left (show -(α / (n : ℝ)) - 2 * (α / (n : ℝ)) ^ 2 ≤ Real.log (f n) by linarith) hn_pos.le
      have hlhs : (n : ℝ) * (-(α / (n : ℝ)) - 2 * (α / (n : ℝ)) ^ 2) = -α - 2 * α ^ 2 / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    · filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (2 * α) + 1)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn_gt : 2 * α < (n : ℝ) := by
        have h1 : Nat.ceil (2 * α) < n := by omega
        have h2 : (Nat.ceil (2 * α) : ℝ) < n := by exact_mod_cast h1
        linarith [Nat.le_ceil (2 * α)]
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hpow4 : Real.sqrt (n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
        calc Real.sqrt (n : ℝ) ^ 4 = (Real.sqrt (n : ℝ) ^ 2) ^ 2 := by ring
          _ = (n : ℝ) ^ 2 := by rw [hsq]
      have hlo : 1 - α / (n : ℝ) ≤ f n := by
        have hb1 := cos_lower_bound ((s + t) / Real.sqrt n)
        have hb2 := cos_lower_bound ((s - t) / Real.sqrt n)
        have hp1 : 0 ≤ (1 + c) / 2 := by linarith
        have hp2 : 0 ≤ (1 - c) / 2 := by linarith
        have hcomb := add_le_add (mul_le_mul_of_nonneg_left hb1 hp1) (mul_le_mul_of_nonneg_left hb2 hp2)
        have halg : (1 + c) / 2 * (1 - ((s + t) / Real.sqrt n) ^ 2 / 2) +
            (1 - c) / 2 * (1 - ((s - t) / Real.sqrt n) ^ 2 / 2) = 1 - α / (n : ℝ) := by
          dsimp only [α]; rw [div_pow, div_pow, hsq]; field_simp [hn_pos.ne']; ring
        change _ ≤ f n at hcomb
        linarith
      have hhi : f n ≤ 1 - α / (n : ℝ) + C / (n : ℝ) ^ 2 := by
        have hb1 := cos_upper_bound ((s + t) / Real.sqrt n)
        have hb2 := cos_upper_bound ((s - t) / Real.sqrt n)
        have hp1 : 0 ≤ (1 + c) / 2 := by linarith
        have hp2 : 0 ≤ (1 - c) / 2 := by linarith
        have hcomb := add_le_add (mul_le_mul_of_nonneg_left hb1 hp1) (mul_le_mul_of_nonneg_left hb2 hp2)
        have halg : (1 + c) / 2 * (1 - ((s + t) / Real.sqrt n) ^ 2 / 2 + ((s + t) / Real.sqrt n) ^ 4 / 24) +
            (1 - c) / 2 * (1 - ((s - t) / Real.sqrt n) ^ 2 / 2 + ((s - t) / Real.sqrt n) ^ 4 / 24) =
            1 - α / (n : ℝ) + C / (n : ℝ) ^ 2 := by
          dsimp only [α, C]
          rw [div_pow, div_pow, div_pow, div_pow, hsq, hpow4]
          field_simp [hn_pos.ne']; ring
        change f n ≤ _ at hcomb
        linarith
      have hfpos : 0 < f n := by
        have : α / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith
        linarith
      have hlog_le : Real.log (f n) ≤ f n - 1 := Real.log_le_sub_one_of_pos hfpos
      have hneg : -(α / (n : ℝ)) = -α / (n : ℝ) := by ring
      have hmul := mul_le_mul_of_nonneg_left (show Real.log (f n) ≤ -α / (n : ℝ) + C / (n : ℝ) ^ 2 by linarith) hn_pos.le
      have hrhs : (n : ℝ) * (-α / (n : ℝ) + C / (n : ℝ) ^ 2) = -α + C / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
  have hα_eq : -α = -(s ^ 2 + 2 * c * s * t + t ^ 2) / 2 := by dsimp only [α]; ring
  rw [← hα_eq]
  have hexp := (Real.continuous_exp.tendsto (-α)).comp hlog
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (2 * α) + 1)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_gt : 2 * α < (n : ℝ) := by
    have h1 : Nat.ceil (2 * α) < n := by omega
    have h2 : (Nat.ceil (2 * α) : ℝ) < n := by exact_mod_cast h1
    linarith [Nat.le_ceil (2 * α)]
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hlo : 1 - α / (n : ℝ) ≤ f n := by
    have hb1 := cos_lower_bound ((s + t) / Real.sqrt n)
    have hb2 := cos_lower_bound ((s - t) / Real.sqrt n)
    have hp1 : 0 ≤ (1 + c) / 2 := by linarith
    have hp2 : 0 ≤ (1 - c) / 2 := by linarith
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hb1 hp1) (mul_le_mul_of_nonneg_left hb2 hp2)
    have halg : (1 + c) / 2 * (1 - ((s + t) / Real.sqrt n) ^ 2 / 2) +
        (1 - c) / 2 * (1 - ((s - t) / Real.sqrt n) ^ 2 / 2) = 1 - α / (n : ℝ) := by
      dsimp only [α]; rw [div_pow, div_pow, hsq]; field_simp [hn_pos.ne']; ring
    change _ ≤ f n at hcomb
    linarith
  have hfpos : 0 < f n := by
    have : α / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith
    linarith
  change Real.exp ((n : ℝ) * Real.log (f n)) = (f n) ^ n
  rw [← Real.log_pow, Real.exp_log (pow_pos hfpos n)]

private lemma gaussianLimit_of_pairing {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {p : Laws} (hpair : ∀ n : ℕ, 0 < n → AdmitsIndependentPairing c (p n)) :
    GaussianLimit c p := by
  intro s t
  have hR := tendsto_cos_pow hc0 hc1 s t
  have hC := (Complex.continuous_ofReal.tendsto _).comp hR
  refine hC.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_apply]
  rw [sumsChar_of_pairing (hpair n hn), Complex.ofReal_pow]

private noncomputable def mixLaw (c : ℝ) : Laws :=
  fun n x y => c * symLaw 1 n x y + (1 - c) * symLaw 0 n x y

private lemma mixLaw_sourceHypotheses {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    SourceHypotheses c (mixLaw c) := by
  have h1 := symLaw_sourceHypotheses (c := 1) zero_le_one le_rfl
  have h0 := symLaw_sourceHypotheses (c := 0) le_rfl zero_le_one
  intro n hn
  obtain ⟨h1nn, h1x, h1y, h1c⟩ := h1 n hn
  obtain ⟨h0nn, h0x, h0y, h0c⟩ := h0 n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y; unfold mixLaw
    exact add_nonneg (mul_nonneg hc0.le (h1nn x y)) (mul_nonneg (by linarith) (h0nn x y))
  · intro x; unfold mixLaw
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1x x, h0x x]; ring
  · intro y; unfold mixLaw
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1y y, h0y y]; ring
  · intro i j; unfold mixLaw
    have hsplit : ∑ x : Signs n, ∑ y : Signs n,
        (c * symLaw 1 n x y + (1 - c) * symLaw 0 n x y) * signValue (x i) * signValue (y j) =
        c * (∑ x : Signs n, ∑ y : Signs n, symLaw 1 n x y * signValue (x i) * signValue (y j)) +
        (1 - c) * (∑ x : Signs n, ∑ y : Signs n, symLaw 0 n x y * signValue (x i) * signValue (y j)) := by
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit, h1c i j, h0c i j]; ring

private lemma mixLaw_not_gaussian {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ¬ GaussianLimit c (mixLaw c) := by
  intro hlim
  have hG := hlim 1 (-1)
  have h1 : Tendsto (fun n : ℕ => sumsChar (symLaw 1 n) 1 (-1)) atTop
      (𝓝 ((Real.exp (-(1 ^ 2 + 2 * 1 * 1 * (-1) + (-1) ^ 2) / 2) : ℝ) : ℂ)) :=
    gaussianLimit_of_pairing zero_le_one le_rfl (fun n _ => symLaw_admits zero_le_one le_rfl n) 1 (-1)
  have h0 : Tendsto (fun n : ℕ => sumsChar (symLaw 0 n) 1 (-1)) atTop
      (𝓝 ((Real.exp (-(1 ^ 2 + 2 * 0 * 1 * (-1) + (-1) ^ 2) / 2) : ℝ) : ℂ)) :=
    gaussianLimit_of_pairing le_rfl zero_le_one (fun n _ => symLaw_admits le_rfl zero_le_one n) 1 (-1)
  have hmix : ∀ n : ℕ, sumsChar (mixLaw c n) 1 (-1) =
      (c : ℂ) * sumsChar (symLaw 1 n) 1 (-1) + ((1 - c : ℝ) : ℂ) * sumsChar (symLaw 0 n) 1 (-1) := by
    intro n
    unfold sumsChar mixLaw
    simp_rw [Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hM : Tendsto (fun n : ℕ => sumsChar (mixLaw c n) 1 (-1)) atTop
      (𝓝 ((c : ℂ) * ((Real.exp (-(1 ^ 2 + 2 * 1 * 1 * (-1) + (-1) ^ 2) / 2) : ℝ) : ℂ) +
        ((1 - c : ℝ) : ℂ) * ((Real.exp (-(1 ^ 2 + 2 * 0 * 1 * (-1) + (-1) ^ 2) / 2) : ℝ) : ℂ))) := by
    simp_rw [hmix]
    exact (h1.const_mul (c : ℂ)).add (h0.const_mul ((1 - c : ℝ) : ℂ))
  have heqC := tendsto_nhds_unique hG hM
  have heqR : Real.exp (-(1 - c)) = c + (1 - c) * Real.exp (-1) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add] at heqC
    have hR := Complex.ofReal_injective heqC
    have h1' : -((1 : ℝ) ^ 2 + 2 * c * 1 * (-1) + (-1) ^ 2) / 2 = -(1 - c) := by ring
    have h2' : -((1 : ℝ) ^ 2 + 2 * 1 * 1 * (-1) + (-1) ^ 2) / 2 = 0 := by ring
    have h3' : -((1 : ℝ) ^ 2 + 2 * 0 * 1 * (-1) + (-1) ^ 2) / 2 = -1 := by ring
    rw [h1', h2', h3', Real.exp_zero, mul_one] at hR
    exact hR
  have hstrict : Real.exp (-(1 - c)) < c * Real.exp 0 + (1 - c) * Real.exp (-1) := by
    have hconv := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (by norm_num) hc0 (show 0 < 1 - c by linarith) (show c + (1 - c) = 1 by ring)
    simpa [smul_eq_mul, show c * 0 + (1 - c) * (-1 : ℝ) = -(1 - c) by ring] using hconv
  simp only [Real.exp_zero, mul_one] at hstrict
  linarith

end OMA.P_mo_142561

theorem OMA.solution : type_of% @OMA.S_mo_142561.main := by
  intro c hc0 hc1
  refine ⟨⟨OMA.P_mo_142561.symLaw c,
      OMA.P_mo_142561.symLaw_sourceHypotheses hc0.le hc1,
      fun n _ => OMA.P_mo_142561.symLaw_admits hc0.le hc1 n⟩,
    fun _ _ hpair => OMA.P_mo_142561.gaussianLimit_of_pairing hc0.le hc1 hpair,
    fun hlt => ⟨OMA.P_mo_142561.mixLaw c,
      OMA.P_mo_142561.mixLaw_sourceHypotheses hc0 hlt,
      OMA.P_mo_142561.mixLaw_not_gaussian hc0 hlt⟩⟩
