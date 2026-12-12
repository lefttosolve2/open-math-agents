import OMAReductions.R_wpc_vp_vs_vnp_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Proof of H1 for `wpc-vp-vs-vnp.R2`: VNP membership of Permanent and Hamiltonian Cycle

We prove two general VNP membership theorems over every field `F`:
1. `isVNP_permanent`: the `n × n` matrix permanent family is in `VNP`, via Ryser's
   characteristic-free inclusion-exclusion formula.
2. `isVNP_hc`: the `(n + 1)`-vertex directed Hamiltonian cycle family is in `VNP`, via
   step-vertex permutation-matrix witness variables with the characteristic-free indicator
   `(∑ y_i) ∏_{i < j} (1 - y_i y_j)`.

Combining these for `ℚ`, `ZMod p` (for prime `p`), and `ZMod 2` yields `OMA.R_wpc_vp_vs_vnp_R2.H1`.
-/

namespace OMA.P_wpc_vp_vs_vnp_R2_H1

open OMA.S_wpc_vp_vs_vnp
open scoped Classical

section CircuitCombinators

variable {F σ : Type*} [Field F]

lemma computes_X (j : σ) : Computes (F := F) 0 (MvPolynomial.X j) := by
  refine ⟨Fin.elim0, ?_, fun i => i.elim0⟩
  exact Or.inl ⟨j, rfl⟩

lemma computes_C (a : F) : Computes (F := F) (σ := σ) 0 (MvPolynomial.C a) := by
  refine ⟨Fin.elim0, ?_, fun i => i.elim0⟩
  exact Or.inr (Or.inl ⟨a, rfl⟩)

lemma computes_binop {s₁ s₂ : ℕ} {p₁ p₂ q : MvPolynomial σ F}
    (h₁ : Computes s₁ p₁) (h₂ : Computes s₂ p₂)
    (hop : q = p₁ + p₂ ∨ q = p₁ - p₂ ∨ q = p₁ * p₂) :
    Computes (s₁ + s₂ + 1) q := by
  obtain ⟨v₁, hout₁, hgates₁⟩ := h₁
  obtain ⟨v₂, hout₂, hgates₂⟩ := h₂
  dsimp only at hout₁ hgates₁ hout₂ hgates₂
  let v : Fin (s₁ + s₂ + 1) → MvPolynomial σ F := fun i =>
    if h1 : i.val < s₁ then
      v₁ ⟨i.val, h1⟩
    else if h2 : i.val < s₁ + s₂ then
      v₂ ⟨i.val - s₁, by omega⟩
    else
      q
  have hv1 : ∀ (j : Fin s₁), v ⟨j.val, by omega⟩ = v₁ j := by
    intro j
    simp [v, j.isLt]
  have hv2 : ∀ (j : Fin s₂), v ⟨s₁ + j.val, by omega⟩ = v₂ j := by
    intro j
    have hnot : ¬ (s₁ + j.val < s₁) := by omega
    have hlt : s₁ + j.val < s₁ + s₂ := by omega
    simp [v, hnot, hlt]
  have hvq : v ⟨s₁ + s₂, by omega⟩ = q := by
    have h1 : ¬ (s₁ + s₂ < s₁) := by omega
    simp [v, h1]
  have lift1 : ∀ (k : ℕ) (x : MvPolynomial σ F),
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s₁, j.val < k ∧ v₁ j = x) →
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin (s₁ + s₂ + 1), j.val < k ∧ v j = x) := by
    intro k x hx
    rcases hx with hX | hC | ⟨j, hjk, rfl⟩
    · exact Or.inl hX
    · exact Or.inr (Or.inl hC)
    · exact Or.inr (Or.inr ⟨⟨j.val, by omega⟩, hjk, hv1 j⟩)
  have lift2 : ∀ (k : ℕ) (x : MvPolynomial σ F),
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s₂, j.val < k ∧ v₂ j = x) →
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin (s₁ + s₂ + 1), j.val < s₁ + k ∧ v j = x) := by
    intro k x hx
    rcases hx with hX | hC | ⟨j, hjk, rfl⟩
    · exact Or.inl hX
    · exact Or.inr (Or.inl hC)
    · exact Or.inr (Or.inr ⟨⟨s₁ + j.val, by omega⟩, by dsimp; omega, hv2 j⟩)
  have mono : ∀ (k₁ k₂ : ℕ) (x : MvPolynomial σ F), k₁ ≤ k₂ →
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin (s₁ + s₂ + 1), j.val < k₁ ∧ v j = x) →
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin (s₁ + s₂ + 1), j.val < k₂ ∧ v j = x) := by
    intro k₁ k₂ x hle hx
    rcases hx with hX | hC | ⟨j, hjk, rfl⟩
    · exact Or.inl hX
    · exact Or.inr (Or.inl hC)
    · exact Or.inr (Or.inr ⟨j, lt_of_lt_of_le hjk hle, rfl⟩)
  refine ⟨v, ?_, ?_⟩
  · dsimp only
    exact Or.inr (Or.inr ⟨⟨s₁ + s₂, by omega⟩, by omega, hvq⟩)
  · intro i
    dsimp only
    by_cases h1 : i.val < s₁
    · obtain ⟨a, b, ha, hb, hiop⟩ := hgates₁ ⟨i.val, h1⟩
      refine ⟨a, b, lift1 i.val a ha, lift1 i.val b hb, ?_⟩
      simpa [v, h1] using hiop
    · by_cases h2 : i.val < s₁ + s₂
      · obtain ⟨a, b, ha, hb, hiop⟩ := hgates₂ ⟨i.val - s₁, by omega⟩
        have heq : s₁ + (i.val - s₁) = i.val := by omega
        refine ⟨a, b, ?_, ?_, ?_⟩
        · simpa [heq] using lift2 (i.val - s₁) a ha
        · simpa [heq] using lift2 (i.val - s₁) b hb
        · simpa [v, h1, h2] using hiop
      · have hi_eq : i.val = s₁ + s₂ := by omega
        refine ⟨p₁, p₂, ?_, ?_, ?_⟩
        · exact mono s₁ i.val p₁ (by omega) (lift1 s₁ p₁ hout₁)
        · simpa [hi_eq] using lift2 s₂ p₂ hout₂
        · simpa [v, h1, h2] using hop

lemma computes_add {s₁ s₂ : ℕ} {p₁ p₂ : MvPolynomial σ F}
    (h₁ : Computes s₁ p₁) (h₂ : Computes s₂ p₂) :
    Computes (s₁ + s₂ + 1) (p₁ + p₂) :=
  computes_binop h₁ h₂ (Or.inl rfl)

lemma computes_sub {s₁ s₂ : ℕ} {p₁ p₂ : MvPolynomial σ F}
    (h₁ : Computes s₁ p₁) (h₂ : Computes s₂ p₂) :
    Computes (s₁ + s₂ + 1) (p₁ - p₂) :=
  computes_binop h₁ h₂ (Or.inr (Or.inl rfl))

lemma computes_mul {s₁ s₂ : ℕ} {p₁ p₂ : MvPolynomial σ F}
    (h₁ : Computes s₁ p₁) (h₂ : Computes s₂ p₂) :
    Computes (s₁ + s₂ + 1) (p₁ * p₂) :=
  computes_binop h₁ h₂ (Or.inr (Or.inr rfl))

lemma computes_sum {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial σ F) (b : ℕ)
    (hf : ∀ i ∈ S, Computes b (f i)) :
    Computes (S.card * (b + 1)) (∑ i ∈ S, f i) := by
  induction S using Finset.induction with
  | empty =>
    simpa [MvPolynomial.C_0] using computes_C (F := F) (σ := σ) 0
  | @insert a s ha ih =>
    have hfa : Computes b (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Computes (s.card * (b + 1)) (∑ i ∈ s, f i) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hcard : (s.card + 1) * (b + 1) = b + s.card * (b + 1) + 1 := by ring
    rw [hcard]
    exact computes_add hfa hfs

lemma computes_prod {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial σ F) (b : ℕ)
    (hf : ∀ i ∈ S, Computes b (f i)) :
    Computes (S.card * (b + 1)) (∏ i ∈ S, f i) := by
  induction S using Finset.induction with
  | empty =>
    simpa [MvPolynomial.C_1] using computes_C (F := F) (σ := σ) 1
  | @insert a s ha ih =>
    have hfa : Computes b (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Computes (s.card * (b + 1)) (∏ i ∈ s, f i) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hcard : (s.card + 1) * (b + 1) = b + s.card * (b + 1) + 1 := by ring
    rw [hcard]
    exact computes_mul hfa hfs

end CircuitCombinators

section PermanentVNP

variable (F : Type) [Field F]

noncomputable def permVerifier (n : ℕ) : MvPolynomial ((Fin n × Fin n) ⊕ Fin n) F :=
  (∏ j : Fin n,
    (MvPolynomial.C (2 : F) * MvPolynomial.X (Sum.inr j) - MvPolynomial.C (1 : F))) *
  (∏ i : Fin n,
    ∑ j : Fin n, MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inl (i, j)))

lemma ryser_coeff (n : ℕ) (f : Fin n → Fin n) :
    (∑ y : Fin n → Bool,
      (∏ j : Fin n, (if y j then (1 : F) else -1)) *
      (∏ i : Fin n, (if y (f i) then (1 : F) else 0))) =
    if Function.Surjective f then (1 : F) else 0 := by
  have hprod : ∀ y : Fin n → Bool,
      (∏ i : Fin n, (if y (f i) then (1 : F) else 0)) =
      (∏ j : Fin n, (if j ∈ Set.range f then (if y j then (1 : F) else 0) else 1)) := by
    intro y
    by_cases h : ∀ i : Fin n, y (f i) = true
    · have hl : (∏ i : Fin n, (if y (f i) then (1 : F) else 0)) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [h i]
      have hr : (∏ j : Fin n, (if j ∈ Set.range f then (if y j then (1 : F) else 0) else 1)) = 1 :=
        Finset.prod_eq_one fun j _ => by
          by_cases hj : j ∈ Set.range f
          · obtain ⟨i, rfl⟩ := hj
            simp [h i]
          · simp [hj]
      rw [hl, hr]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hfi : y (f i) = false := Bool.eq_false_iff.mpr hi
      have hl : (∏ k : Fin n, (if y (f k) then (1 : F) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hfi])
      have hr : (∏ j : Fin n, (if j ∈ Set.range f then (if y j then (1 : F) else 0) else 1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (f i)) (by simp [hfi])
      rw [hl, hr]
  simp_rw [hprod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (f := fun (j : Fin n) (b : Bool) =>
    (if b then (1 : F) else -1) * (if j ∈ Set.range f then (if b then (1 : F) else 0) else 1))]
  have hterm : ∀ j : Fin n,
      (∑ b : Bool,
        (if b then (1 : F) else -1) *
        (if j ∈ Set.range f then (if b then (1 : F) else 0) else 1)) =
      if j ∈ Set.range f then (1 : F) else 0 := by
    intro j
    by_cases hj : j ∈ Set.range f <;> simp [hj]
  simp_rw [hterm]
  by_cases hsurj : Function.Surjective f
  · rw [if_pos hsurj]
    exact Finset.prod_eq_one fun j _ => by simp [hsurj j]
  · rw [if_neg hsurj]
    have hnot : ∃ j : Fin n, j ∉ Set.range f := by
      unfold Function.Surjective at hsurj
      push Not at hsurj
      obtain ⟨j, hj⟩ := hsurj
      exact ⟨j, fun ⟨i, hi⟩ => hj i hi⟩
    obtain ⟨j, hj⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma permVerifier_eval_sum (n : ℕ) :
    (Matrix.mvPolynomialX (Fin n) (Fin n) F).permanent =
    ∑ y : Fin n → Bool, MvPolynomial.eval₂Hom MvPolynomial.C
      (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0)))
      (permVerifier F n) := by
  let e : (Fin n → Bool) →
      MvPolynomial ((Fin n × Fin n) ⊕ Fin n) F →+* MvPolynomial (Fin n × Fin n) F :=
    fun y => MvPolynomial.eval₂Hom MvPolynomial.C
      (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0)))
  have heval : ∀ y : Fin n → Bool,
      e y (permVerifier F n) =
      (∏ j : Fin n, MvPolynomial.C (if y j then (1 : F) else -1)) *
      (∏ i : Fin n, ∑ j : Fin n,
        MvPolynomial.C (if y j then (1 : F) else 0) * MvPolynomial.X (i, j)) := by
    intro y
    simp only [e, permVerifier, map_mul, map_prod, map_sum, map_sub,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    cases y j <;> simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, zero_sub,
      map_one, map_neg, map_zero, map_ofNat] <;> ring
  simp_rw [show ∀ y, MvPolynomial.eval₂Hom MvPolynomial.C
      (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0)))
      (permVerifier F n) = e y (permVerifier F n) from fun _ => rfl]
  simp_rw [heval, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin n → Fin n,
      (∑ y : Fin n → Bool,
        (∏ j : Fin n, MvPolynomial.C (if y j then (1 : F) else -1)) *
        ((∏ i : Fin n, MvPolynomial.C (if y (f i) then (1 : F) else 0)) *
         (∏ i : Fin n, MvPolynomial.X (i, f i)))) =
      if Function.Surjective f then (∏ i : Fin n, MvPolynomial.X (i, f i)) else 0 := by
    intro f
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    have hmap : ∀ y : Fin n → Bool,
        (∏ j : Fin n, (MvPolynomial.C (if y j then (1 : F) else -1) :
            MvPolynomial (Fin n × Fin n) F)) *
        (∏ i : Fin n, MvPolynomial.C (if y (f i) then (1 : F) else 0)) =
        MvPolynomial.C ((∏ j : Fin n, (if y j then (1 : F) else -1)) *
          (∏ i : Fin n, (if y (f i) then (1 : F) else 0))) := by
      intro y
      simp [map_mul, map_prod]
    simp_rw [hmap, ← map_sum, ryser_coeff F n f]
    split_ifs <;> simp
  simp_rw [hinner]
  rw [Matrix.permanent]
  simp only [Matrix.mvPolynomialX, Matrix.of_apply]
  rw [← Finset.sum_filter (p := Function.Surjective) (s := Finset.univ)]
  refine Finset.sum_bij (fun (π : Equiv.Perm (Fin n)) _ => ((π⁻¹ : Equiv.Perm (Fin n)) : Fin n → Fin n))
    (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, π⁻¹.surjective⟩)
    (fun π₁ _ π₂ _ h => inv_injective (Equiv.ext (congr_fun h)))
    (fun f hf => ?_)
    (fun π _ => ?_)
  · have hsurj : Function.Surjective f := (Finset.mem_filter.mp hf).2
    have hbij : Function.Bijective f :=
      ⟨(Finite.injective_iff_surjective (f := f)).mpr hsurj, hsurj⟩
    refine ⟨(Equiv.ofBijective f hbij)⁻¹, Finset.mem_univ _, ?_⟩
    funext x
    simp
  · rw [← Equiv.prod_comp π (fun i : Fin n =>
      (MvPolynomial.X (i, π⁻¹ i) : MvPolynomial (Fin n × Fin n) F))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp

lemma permVerifier_totalDegree (n : ℕ) :
    (permVerifier F n).totalDegree ≤ 3 * n := by
  unfold permVerifier
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (∏ j : Fin n,
      (MvPolynomial.C (2 : F) * MvPolynomial.X (Sum.inr j) -
        MvPolynomial.C (1 : F) : MvPolynomial ((Fin n × Fin n) ⊕ Fin n) F)).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ j : Fin n, (MvPolynomial.C (2 : F) * MvPolynomial.X (Sum.inr j) -
          MvPolynomial.C (1 : F) : MvPolynomial ((Fin n × Fin n) ⊕ Fin n) F).totalDegree
        ≤ ∑ _j : Fin n, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [sub_eq_add_neg]
          refine (MvPolynomial.totalDegree_add _ _).trans ?_
          rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]
          simp only [Nat.max_zero]
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      _ = n := by simp
  have h2 : (∏ i : Fin n, ∑ j : Fin n,
      (MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inl (i, j)) :
        MvPolynomial ((Fin n × Fin n) ⊕ Fin n) F)).totalDegree ≤ 2 * n := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ i : Fin n, (∑ j : Fin n,
          (MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inl (i, j)) :
            MvPolynomial ((Fin n × Fin n) ⊕ Fin n) F)).totalDegree
        ≤ ∑ _i : Fin n, 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
      _ = 2 * n := by simp [mul_comm]
  omega

lemma permVerifier_computes (n : ℕ) :
    Computes (3 * n + n * (2 * n + 1) + 1) (permVerifier F n) := by
  unfold permVerifier
  apply computes_mul
  · have h := computes_prod (F := F) (σ := (Fin n × Fin n) ⊕ Fin n) Finset.univ
      (fun j : Fin n =>
        MvPolynomial.C (2 : F) * MvPolynomial.X (Sum.inr j) - MvPolynomial.C (1 : F)) 2
      (fun j _ => computes_sub
        (computes_mul (computes_C (2 : F)) (computes_X (Sum.inr j)))
        (computes_C (1 : F)))
    simpa [mul_comm] using h
  · have h := computes_prod (F := F) (σ := (Fin n × Fin n) ⊕ Fin n) Finset.univ
      (fun i : Fin n =>
        ∑ j : Fin n, MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inl (i, j))) (2 * n)
      (fun i _ => by
        have hs := computes_sum (F := F) (σ := (Fin n × Fin n) ⊕ Fin n) Finset.univ
          (fun j : Fin n => MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inl (i, j))) 1
          (fun j _ => computes_mul (computes_X (Sum.inr j)) (computes_X (Sum.inl (i, j))))
        simpa [mul_comm] using hs)
    simpa using h

lemma isVNP_permanent :
    IsVNP (σ := fun n => Fin n × Fin n)
      (fun n => (Matrix.mvPolynomialX (Fin n) (Fin n) F).permanent) := by
  refine ⟨⟨⟨1, 2, 0, fun n _ => by simp [sq]⟩, ⟨1, 1, 0, fun n _ => ?_⟩⟩,
    fun n => Fin n, fun _ => inferInstance, permVerifier F,
    ⟨1, 1, 0, fun n _ => by simp⟩, ?_, fun n => by convert permVerifier_eval_sum F n⟩
  · dsimp only
    rw [Matrix.permanent]
    simp only [Matrix.mvPolynomialX, Matrix.of_apply, one_mul, pow_one]
    refine MvPolynomial.totalDegree_finsetSum_le fun π _ => ?_
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ i : Fin n, (MvPolynomial.X (π i, i) : MvPolynomial (Fin n × Fin n) F).totalDegree
        ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by rw [MvPolynomial.totalDegree_X]
      _ = n := by simp
  · refine ⟨⟨⟨2, 2, 1, fun n hn => ?_⟩, ⟨3, 1, 0, fun n _ => ?_⟩⟩,
      fun n => 3 * n + n * (2 * n + 1) + 1,
      ⟨7, 2, 1, fun n hn => ?_⟩,
      fun n => permVerifier_computes F n⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      nlinarith
    · simpa using permVerifier_totalDegree F n
    · nlinarith

end PermanentVNP

section HamiltonianCycleVNP

variable (F : Type) [Field F]

noncomputable def hcPoly (n : ℕ) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) F :=
  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) => π.IsCycleOn Set.univ),
    ∏ i : Fin (n + 1), MvPolynomial.X (i, π i)

def extendPerm {n : ℕ} (u : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i => (u i).succ)
  invFun := Fin.cases 0 (fun i => (u.symm i).succ)
  left_inv x := by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro i
      simp
  right_inv x := by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro i
      simp

@[simp] lemma extendPerm_zero {n : ℕ} (u : Equiv.Perm (Fin n)) :
    extendPerm u 0 = 0 := rfl

@[simp] lemma extendPerm_succ {n : ℕ} (u : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPerm u i.succ = (u i).succ := rfl

@[simp] lemma extendPerm_symm_zero {n : ℕ} (u : Equiv.Perm (Fin n)) :
    (extendPerm u)⁻¹ 0 = 0 := rfl

def shiftPerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.addRight (1 : Fin (n + 1))

lemma shiftPerm_apply {n : ℕ} (x : Fin (n + 1)) :
    shiftPerm n x = x + 1 := rfl

lemma shiftPerm_pow_apply {n : ℕ} (k : ℕ) (x : Fin (n + 1)) :
    ((shiftPerm n) ^ k) x = x + Fin.ofNat (n + 1) k := by
  induction k with
  | zero =>
    simp [Fin.ofNat]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, shiftPerm_apply, add_assoc]
    congr 1
    ext
    simp [Fin.val_add, Fin.ofNat]

lemma shiftPerm_pow_val_zero {n : ℕ} (t : Fin (n + 1)) :
    ((shiftPerm n) ^ t.val) 0 = t := by
  rw [shiftPerm_pow_apply, zero_add]
  ext
  simp [Fin.ofNat, Nat.mod_eq_of_lt t.isLt]

lemma shiftPerm_isCycleOn (n : ℕ) : (shiftPerm n).IsCycleOn Set.univ := by
  refine ⟨(shiftPerm n).bijective.bijOn_univ, fun x _ y _ => ?_⟩
  refine ⟨((y - x).val : ℤ), ?_⟩
  rw [zpow_natCast, shiftPerm_pow_apply]
  have hof : Fin.ofNat (n + 1) (y - x).val = y - x := by
    ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt (y - x).isLt]
  rw [hof, add_sub_cancel]

def toCycle {n : ℕ} (u : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  extendPerm u * shiftPerm n * (extendPerm u)⁻¹

lemma toCycle_apply_extend {n : ℕ} (u : Equiv.Perm (Fin n)) (t : Fin (n + 1)) :
    toCycle u (extendPerm u t) = extendPerm u (t + 1) := by
  simp [toCycle, shiftPerm_apply]

lemma toCycle_pow_zero {n : ℕ} (u : Equiv.Perm (Fin n)) (t : Fin (n + 1)) :
    ((toCycle u) ^ t.val) 0 = extendPerm u t := by
  rw [toCycle, conj_pow]
  simp only [Equiv.Perm.mul_apply, extendPerm_symm_zero, shiftPerm_pow_val_zero]

lemma toCycle_isCycleOn {n : ℕ} (u : Equiv.Perm (Fin n)) :
    (toCycle u).IsCycleOn Set.univ := by
  refine ⟨(toCycle u).bijective.bijOn_univ, fun x _ y _ => ?_⟩
  obtain ⟨k, hk⟩ := (shiftPerm_isCycleOn n).2 (Set.mem_univ ((extendPerm u)⁻¹ x))
    (Set.mem_univ ((extendPerm u)⁻¹ y))
  refine ⟨k, ?_⟩
  rw [toCycle, conj_zpow]
  simp only [Equiv.Perm.mul_apply, hk]
  exact Equiv.apply_symm_apply (extendPerm u) y

lemma toCycle_injective (n : ℕ) : Function.Injective (@toCycle n) := by
  intro u₁ u₂ h
  ext i
  have h1 := congr_arg (fun π : Equiv.Perm (Fin (n + 1)) => (π ^ i.succ.val) 0) h
  rw [toCycle_pow_zero, toCycle_pow_zero, extendPerm_succ, extendPerm_succ] at h1
  exact congr_arg Fin.val (Fin.succ_injective _ h1)

lemma toCycle_surjective {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hπ : π.IsCycleOn Set.univ) :
    ∃ u : Equiv.Perm (Fin n), toCycle u = π := by
  have hπ' : π.IsCycleOn (Finset.univ : Finset (Fin (n + 1))) := by
    simpa using hπ
  let fFun : Fin (n + 1) → Fin (n + 1) := fun t => (π ^ t.val) 0
  have hf_surj : Function.Surjective fFun := by
    intro y
    obtain ⟨k, hk_lt, hk_eq⟩ := hπ'.exists_pow_eq (Finset.mem_univ (0 : Fin (n + 1)))
      (Finset.mem_univ y)
    have hk_lt' : k < n + 1 := by simpa using hk_lt
    exact ⟨⟨k, hk_lt'⟩, hk_eq⟩
  have hf_bij : Function.Bijective fFun :=
    ⟨(Finite.injective_iff_surjective (f := fFun)).mpr hf_surj, hf_surj⟩
  let f : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective fFun hf_bij
  have hf0 : f 0 = 0 := by simp [f, fFun]
  have hf_succ : ∀ i : Fin n, f i.succ ≠ 0 := by
    intro i hi
    have h0 : i.succ = 0 := f.injective (hi.trans hf0.symm)
    exact Fin.succ_ne_zero i h0
  let uFun : Fin n → Fin n := fun i => (f i.succ).pred (hf_succ i)
  have hu_inj : Function.Injective uFun := by
    intro i j hij
    have hsucc : f i.succ = f j.succ := by
      have h1 := congr_arg Fin.succ hij
      simpa [uFun] using h1
    exact Fin.succ_injective _ (f.injective hsucc)
  have hu_bij : Function.Bijective uFun :=
    ⟨hu_inj, (Finite.injective_iff_surjective (f := uFun)).mp hu_inj⟩
  let u : Equiv.Perm (Fin n) := Equiv.ofBijective uFun hu_bij
  have hext : extendPerm u = f := by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp [hf0]
    · intro i
      simp [u, uFun]
  refine ⟨u, Equiv.ext fun x => ?_⟩
  have hx : ∃ t : Fin (n + 1), f t = x := f.surjective x
  obtain ⟨t, rfl⟩ := hx
  rw [← hext, toCycle_apply_extend, hext]
  change (π ^ (t + 1).val) 0 = π ((π ^ t.val) 0)
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  have hmod : (t + 1).val ≡ t.val + 1 [MOD (Finset.univ : Finset (Fin (n + 1))).card] := by
    simp only [Finset.card_univ, Fintype.card_fin]
    have hval : (t + 1).val = (t.val + 1) % (n + 1) := by
      cases n with
      | zero =>
        fin_cases t
        rfl
      | succ m =>
        rw [Fin.val_add]
        simp
    rw [hval]
    exact Nat.mod_modEq (t.val + 1) (n + 1)
  exact (hπ'.pow_apply_eq_pow_apply (Finset.mem_univ (0 : Fin (n + 1)))).mpr hmod

lemma hcPoly_eq_sum_perm (n : ℕ) :
    hcPoly F n =
    ∑ u : Equiv.Perm (Fin n),
      ∏ t : Fin (n + 1), MvPolynomial.X (extendPerm u t, extendPerm u (t + 1)) := by
  unfold hcPoly
  symm
  refine Finset.sum_bij (fun (u : Equiv.Perm (Fin n)) _ => toCycle u)
    (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, toCycle_isCycleOn u⟩)
    (fun u₁ _ u₂ _ h => toCycle_injective n h)
    (fun π hπ => ?_)
    (fun u _ => ?_)
  · obtain ⟨u, rfl⟩ := toCycle_surjective π (Finset.mem_filter.mp hπ).2
    exact ⟨u, Finset.mem_univ _, rfl⟩
  · rw [← Equiv.prod_comp (extendPerm u)
      (fun i : Fin (n + 1) => (MvPolynomial.X (i, toCycle u i) :
        MvPolynomial (Fin (n + 1) × Fin (n + 1)) F))]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [toCycle_apply_extend]

def ltPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)

noncomputable def hcVarY (n : ℕ) (t v : Fin (n + 1)) :
    MvPolynomial ((Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) F :=
  Fin.cases
    (Fin.cases (MvPolynomial.C (1 : F)) (fun _ => MvPolynomial.C (0 : F)) v)
    (fun t' => Fin.cases (MvPolynomial.C (0 : F))
      (fun v' => MvPolynomial.X (Sum.inr (t', v'))) v)
    t

noncomputable def hcRowInd (n : ℕ) (t : Fin n) :
    MvPolynomial ((Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) F :=
  (∑ v : Fin n, MvPolynomial.X (Sum.inr (t, v))) *
  (∏ p ∈ ltPairs n,
    (MvPolynomial.C (1 : F) -
      MvPolynomial.X (Sum.inr (t, p.1)) * MvPolynomial.X (Sum.inr (t, p.2))))

noncomputable def hcColInd (n : ℕ) (v : Fin n) :
    MvPolynomial ((Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) F :=
  ∏ p ∈ ltPairs n,
    (MvPolynomial.C (1 : F) -
      MvPolynomial.X (Sum.inr (p.1, v)) * MvPolynomial.X (Sum.inr (p.2, v)))

noncomputable def hcEdgeStep (n : ℕ) (t : Fin (n + 1)) :
    MvPolynomial ((Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) F :=
  ∑ p : Fin (n + 1) × Fin (n + 1),
    (hcVarY F n t p.1 * hcVarY F n (t + 1) p.2) * MvPolynomial.X (Sum.inl (p.1, p.2))

noncomputable def hcVerifier (n : ℕ) :
    MvPolynomial ((Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) F :=
  ((∏ t : Fin n, hcRowInd F n t) * (∏ v : Fin n, hcColInd F n v)) *
  (∏ t : Fin (n + 1), hcEdgeStep F n t)

def permMat {n : ℕ} (u : Equiv.Perm (Fin n)) : Fin n × Fin n → Bool :=
  fun p => decide (u p.1 = p.2)

def isPermMat {n : ℕ} (y : Fin n × Fin n → Bool) : Prop :=
  ∃ u : Equiv.Perm (Fin n), y = permMat u

lemma permMat_injective (n : ℕ) : Function.Injective (@permMat n) := by
  intro u₁ u₂ h
  ext t
  have ht := congr_fun h (t, u₁ t)
  simp only [permMat, decide_true] at ht
  exact congr_arg Fin.val (of_decide_eq_true ht.symm).symm

lemma hcInd_eval_scalar (n : ℕ) (y : Fin n × Fin n → Bool) :
    (∏ t : Fin n,
      (∑ v : Fin n, (if y (t, v) then (1 : F) else 0)) *
      (∏ p ∈ ltPairs n,
        (1 - (if y (t, p.1) then (1 : F) else 0) * (if y (t, p.2) then (1 : F) else 0)))) *
    (∏ v : Fin n,
      ∏ p ∈ ltPairs n,
        (1 - (if y (p.1, v) then (1 : F) else 0) * (if y (p.2, v) then (1 : F) else 0))) =
    if isPermMat y then (1 : F) else 0 := by
  by_cases hpm : isPermMat y
  · rw [if_pos hpm]
    obtain ⟨u, rfl⟩ := hpm
    have hrow : ∀ t : Fin n,
        (∑ v : Fin n, (if permMat u (t, v) then (1 : F) else 0)) *
        (∏ p ∈ ltPairs n,
          (1 - (if permMat u (t, p.1) then (1 : F) else 0) *
               (if permMat u (t, p.2) then (1 : F) else 0))) = 1 := by
      intro t
      have hsum : (∑ v : Fin n, (if permMat u (t, v) then (1 : F) else 0)) = 1 := by
        simp [permMat]
      have hprod : (∏ p ∈ ltPairs n,
          (1 - (if permMat u (t, p.1) then (1 : F) else 0) *
               (if permMat u (t, p.2) then (1 : F) else 0))) = 1 := by
        refine Finset.prod_eq_one fun p hp => ?_
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        by_cases h1 : u t = p.1
        · simp [permMat, h1, ne_of_lt hlt]
        · simp [permMat, h1]
      rw [hsum, hprod, mul_one]
    have hcol : ∀ v : Fin n,
        (∏ p ∈ ltPairs n,
          (1 - (if permMat u (p.1, v) then (1 : F) else 0) *
               (if permMat u (p.2, v) then (1 : F) else 0))) = 1 := by
      intro v
      refine Finset.prod_eq_one fun p hp => ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      by_cases h1 : u p.1 = v
      · have h2 : u p.2 ≠ v := fun h2 => ne_of_lt hlt (u.injective (h1.trans h2.symm))
        simp [permMat, h1, h2]
      · simp [permMat, h1]
    rw [Finset.prod_eq_one (fun t _ => hrow t), Finset.prod_eq_one (fun v _ => hcol v), mul_one]
  · rw [if_neg hpm]
    by_cases hzero : ∃ t : Fin n, ∀ v : Fin n, y (t, v) = false
    · obtain ⟨t, ht⟩ := hzero
      have hrt : (∑ v : Fin n, (if y (t, v) then (1 : F) else 0)) *
          (∏ p ∈ ltPairs n,
            (1 - (if y (t, p.1) then (1 : F) else 0) * (if y (t, p.2) then (1 : F) else 0))) = 0 := by
        simp [ht]
      rw [Finset.prod_eq_zero (Finset.mem_univ t) hrt, zero_mul]
    · by_cases hrowdup : ∃ t : Fin n, ∃ v₁ v₂ : Fin n, v₁ < v₂ ∧ y (t, v₁) = true ∧ y (t, v₂) = true
      · obtain ⟨t, v₁, v₂, hlt, h1, h2⟩ := hrowdup
        have hmem : (v₁, v₂) ∈ ltPairs n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hp0 : (∏ p ∈ ltPairs n,
            (1 - (if y (t, p.1) then (1 : F) else 0) * (if y (t, p.2) then (1 : F) else 0))) = 0 :=
          Finset.prod_eq_zero hmem (by simp [h1, h2])
        have hrt : (∑ v : Fin n, (if y (t, v) then (1 : F) else 0)) *
            (∏ p ∈ ltPairs n,
              (1 - (if y (t, p.1) then (1 : F) else 0) * (if y (t, p.2) then (1 : F) else 0))) = 0 := by
          rw [hp0, mul_zero]
        rw [Finset.prod_eq_zero (Finset.mem_univ t) hrt, zero_mul]
      · by_cases hcoldup : ∃ v : Fin n, ∃ t₁ t₂ : Fin n, t₁ < t₂ ∧ y (t₁, v) = true ∧ y (t₂, v) = true
        · obtain ⟨v, t₁, t₂, hlt, h1, h2⟩ := hcoldup
          have hmem : (t₁, t₂) ∈ ltPairs n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          have hp0 : (∏ p ∈ ltPairs n,
              (1 - (if y (p.1, v) then (1 : F) else 0) * (if y (p.2, v) then (1 : F) else 0))) = 0 :=
            Finset.prod_eq_zero hmem (by simp [h1, h2])
          have hcol0 : (∏ v' : Fin n,
              ∏ p ∈ ltPairs n,
                (1 - (if y (p.1, v') then (1 : F) else 0) * (if y (p.2, v') then (1 : F) else 0))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ v) hp0
          rw [hcol0, mul_zero]
        · exfalso
          apply hpm
          have hex : ∀ t : Fin n, ∃ v : Fin n, y (t, v) = true := by
            intro t
            by_contra hno
            apply hzero
            refine ⟨t, fun v => ?_⟩
            cases htv : y (t, v)
            · rfl
            · exact absurd ⟨v, htv⟩ hno
          let uFun : Fin n → Fin n := fun t => (hex t).choose
          have hu_true : ∀ t : Fin n, y (t, uFun t) = true := fun t => (hex t).choose_spec
          have hu_uniq : ∀ t v : Fin n, y (t, v) = true → uFun t = v := by
            intro t v hv
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hrowdup ⟨t, uFun t, v, hlt, hu_true t, hv⟩
            · exact hrowdup ⟨t, v, uFun t, hgt, hv, hu_true t⟩
          have hu_inj : Function.Injective uFun := by
            intro t₁ t₂ heq
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hcoldup ⟨uFun t₁, t₁, t₂, hlt, hu_true t₁, heq ▸ hu_true t₂⟩
            · exact hcoldup ⟨uFun t₁, t₂, t₁, hgt, heq ▸ hu_true t₂, hu_true t₁⟩
          have hu_bij : Function.Bijective uFun :=
            ⟨hu_inj, (Finite.injective_iff_surjective (f := uFun)).mp hu_inj⟩
          refine ⟨Equiv.ofBijective uFun hu_bij, ?_⟩
          funext ⟨t, v⟩
          cases htv : y (t, v)
          · simp only [permMat, Equiv.ofBijective_apply]
            symm
            rw [decide_eq_false_iff_not]
            intro heq
            rw [← heq, hu_true t] at htv
            exact Bool.noConfusion htv
          · simp only [permMat, Equiv.ofBijective_apply]
            symm
            rw [decide_eq_true_eq]
            exact hu_uniq t v htv

lemma hcVarY_eval_permMat (n : ℕ) (u : Equiv.Perm (Fin n)) (t a : Fin (n + 1)) :
    MvPolynomial.eval₂Hom MvPolynomial.C
      (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if permMat u i then (1 : F) else 0)))
      (hcVarY F n t a) =
    MvPolynomial.C (if a = extendPerm u t then (1 : F) else 0) := by
  refine Fin.cases ?_ ?_ t
  · refine Fin.cases ?_ ?_ a
    · simp [hcVarY]
    · intro a'
      simp [hcVarY, Fin.succ_ne_zero]
  · intro t'
    refine Fin.cases ?_ ?_ a
    · simp [hcVarY, (Fin.succ_ne_zero _).symm]
    · intro a'
      simp only [hcVarY, Fin.cases_succ, MvPolynomial.eval₂Hom_X', Sum.elim_inr,
        extendPerm_succ, permMat]
      by_cases h : u t' = a'
      · simp [h]
      · have h' : a'.succ ≠ (u t').succ := fun heq => h (Fin.succ_injective _ heq).symm
        simp [h, h']

lemma hcVerifier_eval_sum (n : ℕ) :
    hcPoly F n =
    ∑ y : Fin n × Fin n → Bool, MvPolynomial.eval₂Hom MvPolynomial.C
      (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0)))
      (hcVerifier F n) := by
  let e : (Fin n × Fin n → Bool) →
      MvPolynomial ((Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) F →+*
      MvPolynomial (Fin (n + 1) × Fin (n + 1)) F :=
    fun y => MvPolynomial.eval₂Hom MvPolynomial.C
      (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0)))
  have hind : ∀ y : Fin n × Fin n → Bool,
      e y ((∏ t : Fin n, hcRowInd F n t) * (∏ v : Fin n, hcColInd F n v)) =
      MvPolynomial.C (if isPermMat y then (1 : F) else 0) := by
    intro y
    have h1 : e y ((∏ t : Fin n, hcRowInd F n t) * (∏ v : Fin n, hcColInd F n v)) =
        MvPolynomial.C
          ((∏ t : Fin n,
            (∑ v : Fin n, (if y (t, v) then (1 : F) else 0)) *
            (∏ p ∈ ltPairs n,
              (1 - (if y (t, p.1) then (1 : F) else 0) * (if y (t, p.2) then (1 : F) else 0)))) *
           (∏ v : Fin n,
            ∏ p ∈ ltPairs n,
              (1 - (if y (p.1, v) then (1 : F) else 0) * (if y (p.2, v) then (1 : F) else 0)))) := by
      simp only [e, hcRowInd, hcColInd, map_mul, map_prod, map_sum, map_sub,
        MvPolynomial.eval₂Hom_X', Sum.elim_inr, map_one]
    rw [h1, hcInd_eval_scalar F n y]
  have hedge : ∀ u : Equiv.Perm (Fin n),
      e (permMat u) (∏ t : Fin (n + 1), hcEdgeStep F n t) =
      ∏ t : Fin (n + 1), MvPolynomial.X (extendPerm u t, extendPerm u (t + 1)) := by
    intro u
    rw [map_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [hcEdgeStep, map_sum, map_mul]
    have hstep : ∀ p : Fin (n + 1) × Fin (n + 1),
        e (permMat u) (hcVarY F n t p.1) * e (permMat u) (hcVarY F n (t + 1) p.2) *
          e (permMat u) (MvPolynomial.X (Sum.inl (p.1, p.2))) =
        if p = (extendPerm u t, extendPerm u (t + 1)) then
          MvPolynomial.X (extendPerm u t, extendPerm u (t + 1))
        else 0 := by
      intro ⟨a, b⟩
      rw [hcVarY_eval_permMat F n u t a, hcVarY_eval_permMat F n u (t + 1) b]
      simp only [e, MvPolynomial.eval₂Hom_X', Sum.elim_inl]
      by_cases ha : a = extendPerm u t <;> by_cases hb : b = extendPerm u (t + 1) <;>
        simp [ha, hb]
    simp_rw [hstep]
    simp
  have hterm : ∀ y : Fin n × Fin n → Bool,
      e y (hcVerifier F n) =
      if isPermMat y then e y (∏ t : Fin (n + 1), hcEdgeStep F n t) else 0 := by
    intro y
    rw [hcVerifier, map_mul, hind y]
    split_ifs <;> simp
  simp_rw [show ∀ y, MvPolynomial.eval₂Hom MvPolynomial.C
      (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0)))
      (hcVerifier F n) = e y (hcVerifier F n) from fun _ => rfl]
  simp_rw [hterm]
  rw [← Finset.sum_filter (p := isPermMat) (s := Finset.univ)]
  rw [hcPoly_eq_sum_perm F n]
  refine Finset.sum_bij (fun (u : Equiv.Perm (Fin n)) _ => permMat u)
    (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩)
    (fun u₁ _ u₂ _ h => permMat_injective n h)
    (fun y hy => ?_)
    (fun u _ => (hedge u).symm)
  obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hy).2
  exact ⟨u, Finset.mem_univ _, rfl⟩

lemma ltPairs_card_le (n : ℕ) : (ltPairs n).card ≤ n * n := by
  calc
    (ltPairs n).card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
    _ = n * n := by simp

lemma hcVarY_totalDegree (n : ℕ) (t a : Fin (n + 1)) :
    (hcVarY F n t a).totalDegree ≤ 1 := by
  refine Fin.cases ?_ ?_ t
  · refine Fin.cases ?_ ?_ a
    · simp [hcVarY]
    · intro a'; simp [hcVarY]
  · intro t'
    refine Fin.cases ?_ ?_ a
    · simp [hcVarY]
    · intro a'; simp [hcVarY]

lemma hcVarY_computes (n : ℕ) (t a : Fin (n + 1)) :
    Computes 0 (hcVarY F n t a) := by
  refine Fin.cases ?_ ?_ t
  · refine Fin.cases ?_ ?_ a
    · exact computes_C (1 : F)
    · intro a'; exact computes_C (0 : F)
  · intro t'
    refine Fin.cases ?_ ?_ a
    · exact computes_C (0 : F)
    · intro a'; exact computes_X (Sum.inr (t', a'))

lemma hcVerifier_totalDegree (n : ℕ) :
    (hcVerifier F n).totalDegree ≤
      n * (1 + 2 * (ltPairs n).card) + n * (2 * (ltPairs n).card) + 3 * (n + 1) := by
  unfold hcVerifier
  have h1m2 : ∀ (p q : MvPolynomial ((Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) F),
      (MvPolynomial.C (1 : F) - p * q).totalDegree ≤ p.totalDegree + q.totalDegree := by
    intro p q
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_neg]
    simp only [Nat.zero_max]
    exact MvPolynomial.totalDegree_mul p q
  have hrow : (∏ t : Fin n, hcRowInd F n t).totalDegree ≤ n * (1 + 2 * (ltPairs n).card) := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ t : Fin n, (hcRowInd F n t).totalDegree
        ≤ ∑ _t : Fin n, (1 + 2 * (ltPairs n).card) := by
          refine Finset.sum_le_sum fun t _ => ?_
          unfold hcRowInd
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          refine Nat.add_le_add ?_ ?_
          · exact MvPolynomial.totalDegree_finsetSum_le fun v _ => by
              rw [MvPolynomial.totalDegree_X]
          · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
            calc
              ∑ p ∈ ltPairs n,
                  (MvPolynomial.C (1 : F) -
                    MvPolynomial.X (Sum.inr (t, p.1)) * MvPolynomial.X (Sum.inr (t, p.2)) :
                    MvPolynomial ((Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) F).totalDegree
                ≤ ∑ _p ∈ ltPairs n, 2 := Finset.sum_le_sum fun p _ => by
                    refine (h1m2 _ _).trans ?_
                    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
              _ = 2 * (ltPairs n).card := by simp [mul_comm]
      _ = n * (1 + 2 * (ltPairs n).card) := by simp
  have hcol : (∏ v : Fin n, hcColInd F n v).totalDegree ≤ n * (2 * (ltPairs n).card) := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ v : Fin n, (hcColInd F n v).totalDegree
        ≤ ∑ _v : Fin n, (2 * (ltPairs n).card) := by
          refine Finset.sum_le_sum fun v _ => ?_
          unfold hcColInd
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          calc
            ∑ p ∈ ltPairs n,
                (MvPolynomial.C (1 : F) -
                  MvPolynomial.X (Sum.inr (p.1, v)) * MvPolynomial.X (Sum.inr (p.2, v)) :
                  MvPolynomial ((Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) F).totalDegree
              ≤ ∑ _p ∈ ltPairs n, 2 := Finset.sum_le_sum fun p _ => by
                  refine (h1m2 _ _).trans ?_
                  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
            _ = 2 * (ltPairs n).card := by simp [mul_comm]
      _ = n * (2 * (ltPairs n).card) := by simp
  have hedge : (∏ t : Fin (n + 1), hcEdgeStep F n t).totalDegree ≤ 3 * (n + 1) := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ t : Fin (n + 1), (hcEdgeStep F n t).totalDegree
        ≤ ∑ _t : Fin (n + 1), 3 := by
          refine Finset.sum_le_sum fun t _ => ?_
          unfold hcEdgeStep
          refine MvPolynomial.totalDegree_finsetSum_le fun p _ => ?_
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X]
          have hmul := MvPolynomial.totalDegree_mul (hcVarY F n t p.1) (hcVarY F n (t + 1) p.2)
          have h1 := hcVarY_totalDegree F n t p.1
          have h2 := hcVarY_totalDegree F n (t + 1) p.2
          omega
      _ = 3 * (n + 1) := by simp [mul_comm]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hrow hcol)) hedge

lemma hcVerifier_computes (n : ℕ) :
    Computes
      ((n * (n + (ltPairs n).card * 3 + 2) + n * ((ltPairs n).card * 3 + 1) + 1) +
        (n + 1) * ((n + 1) * (n + 1) * 3 + 1) + 1)
      (hcVerifier F n) := by
  unfold hcVerifier
  apply computes_mul
  · apply computes_mul
    · have h := computes_prod (F := F)
        (σ := (Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) Finset.univ
        (fun t : Fin n => hcRowInd F n t) (n + (ltPairs n).card * 3 + 1)
        (fun t _ => by
          unfold hcRowInd
          apply computes_mul
          · have hs := computes_sum (F := F)
              (σ := (Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) Finset.univ
              (fun v : Fin n => MvPolynomial.X (Sum.inr (t, v))) 0
              (fun v _ => computes_X (Sum.inr (t, v)))
            simpa using hs
          · have hp := computes_prod (F := F)
              (σ := (Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) (ltPairs n)
              (fun p : Fin n × Fin n =>
                MvPolynomial.C (1 : F) -
                  MvPolynomial.X (Sum.inr (t, p.1)) * MvPolynomial.X (Sum.inr (t, p.2))) 2
              (fun p _ => computes_sub (computes_C (1 : F))
                (computes_mul (computes_X (Sum.inr (t, p.1))) (computes_X (Sum.inr (t, p.2)))))
            simpa using hp)
      simpa [add_assoc] using h
    · have h := computes_prod (F := F)
        (σ := (Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) Finset.univ
        (fun v : Fin n => hcColInd F n v) ((ltPairs n).card * 3)
        (fun v _ => by
          unfold hcColInd
          have hp := computes_prod (F := F)
            (σ := (Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) (ltPairs n)
            (fun p : Fin n × Fin n =>
              MvPolynomial.C (1 : F) -
                MvPolynomial.X (Sum.inr (p.1, v)) * MvPolynomial.X (Sum.inr (p.2, v))) 2
            (fun p _ => computes_sub (computes_C (1 : F))
              (computes_mul (computes_X (Sum.inr (p.1, v))) (computes_X (Sum.inr (p.2, v)))))
          simpa using hp)
      simpa using h
  · have h := computes_prod (F := F)
      (σ := (Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) Finset.univ
      (fun t : Fin (n + 1) => hcEdgeStep F n t) ((n + 1) * (n + 1) * 3)
      (fun t _ => by
        unfold hcEdgeStep
        have hs := computes_sum (F := F)
          (σ := (Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n × Fin n)) Finset.univ
          (fun p : Fin (n + 1) × Fin (n + 1) =>
            (hcVarY F n t p.1 * hcVarY F n (t + 1) p.2) * MvPolynomial.X (Sum.inl (p.1, p.2))) 2
          (fun p _ => computes_mul
            (computes_mul (hcVarY_computes F n t p.1) (hcVarY_computes F n (t + 1) p.2))
            (computes_X (Sum.inl (p.1, p.2))))
        simpa using hs)
    simpa using h

lemma isVNP_hc :
    IsVNP (σ := fun n => Fin (n + 1) × Fin (n + 1)) (hcPoly F) := by
  refine ⟨⟨⟨4, 2, 1, fun n hn => ?_⟩, ⟨2, 1, 1, fun n hn => ?_⟩⟩,
    fun n => Fin n × Fin n, fun _ => inferInstance, hcVerifier F,
    ⟨1, 2, 0, fun n _ => by simp [sq]⟩, ?_, fun n => by convert hcVerifier_eval_sum F n⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  · unfold hcPoly
    refine (MvPolynomial.totalDegree_finsetSum_le (d := n + 1) fun π _ => ?_).trans ?_
    · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc
        ∑ i : Fin (n + 1),
            (MvPolynomial.X (i, π i) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) F).totalDegree
          ≤ ∑ _i : Fin (n + 1), 1 := Finset.sum_le_sum fun i _ => by
              rw [MvPolynomial.totalDegree_X]
        _ = n + 1 := by simp
    · simp only [pow_one]
      omega
  · refine ⟨⟨⟨5, 2, 1, fun n hn => ?_⟩, ⟨11, 3, 1, fun n hn => ?_⟩⟩,
      fun n =>
        (n * (n + (ltPairs n).card * 3 + 2) + n * ((ltPairs n).card * 3 + 1) + 1) +
          (n + 1) * ((n + 1) * (n + 1) * 3 + 1) + 1,
      ⟨40, 3, 1, fun n hn => ?_⟩,
      fun n => hcVerifier_computes F n⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      nlinarith
    · have hc := ltPairs_card_le n
      have hdeg := hcVerifier_totalDegree F n
      have h1 : n * (1 + 2 * (ltPairs n).card) ≤ n * (1 + 2 * (n * n)) :=
        Nat.mul_le_mul_left n (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hc) 1)
      have h2 : n * (2 * (ltPairs n).card) ≤ n * (2 * (n * n)) :=
        Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 hc)
      nlinarith
    · have hc := ltPairs_card_le n
      have h1 : n * (n + (ltPairs n).card * 3 + 2) ≤ n * (n + n * n * 3 + 2) :=
        Nat.mul_le_mul_left n (by omega)
      have h2 : n * ((ltPairs n).card * 3 + 1) ≤ n * (n * n * 3 + 1) :=
        Nat.mul_le_mul_left n (by omega)
      nlinarith

end HamiltonianCycleVNP

end OMA.P_wpc_vp_vs_vnp_R2_H1

theorem OMA.solution : OMA.R_wpc_vp_vs_vnp_R2.H1 :=
  ⟨OMA.P_wpc_vp_vs_vnp_R2_H1.isVNP_permanent ℚ,
   fun p _ => OMA.P_wpc_vp_vs_vnp_R2_H1.isVNP_permanent (ZMod p),
   OMA.P_wpc_vp_vs_vnp_R2_H1.isVNP_hc (ZMod 2)⟩
