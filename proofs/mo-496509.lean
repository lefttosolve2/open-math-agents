import OMAStatements.S_mo_496509
import Mathlib

/-!
# Proof of mo-496509

Proves the equivalence between equality of affine Hamming weights on `V` over
`ZMod 2` and equality of signed multiplicities of linear coordinate forms via
Walsh–Hadamard character orthogonality over `ℤ`.
-/

namespace OMA.P_mo_496509

open OMA.S_mo_496509

private def chi (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

private lemma chi_add (u v : ZMod 2) : chi (u + v) = chi u * chi v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma weight_eq_chi {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {m : ℕ}
    (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (x : V) :
    (m : ℤ) - 2 * weight l b x = ∑ i : Fin m, chi (b i) * chi (l i x) := by
  simp only [weight]
  have hm : (m : ℤ) = ∑ _i : Fin m, (1 : ℤ) := by simp
  rw [hm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (l i x) with hli | hli <;> rcases zmod2_cases (b i) with hbi | hbi <;>
    simp [hli, hbi, chi]; decide

private lemma sum_chi_linear {V : Type} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    (h : V →ₗ[ZMod 2] ZMod 2) :
    ∑ x : V, chi (h x) = if h = 0 then (Fintype.card V : ℤ) else 0 := by
  by_cases h0 : h = 0
  · subst h0
    simp [chi]
  · simp only [h0, ↓reduceIte]
    have hex : ∃ v : V, h v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h0 (LinearMap.ext hall)
    rcases hex with ⟨v, hv⟩
    have hv1 : h v = 1 := by
      rcases zmod2_cases (h v) with hvv | hvv
      · exact (hv hvv).elim
      · exact hvv
    have hshift : ∑ x : V, chi (h (x + v)) = ∑ x : V, chi (h x) :=
      Fintype.sum_equiv (Equiv.addRight v) _ _ fun _ => rfl
    have hneg : ∑ x : V, chi (h (x + v)) = -∑ x : V, chi (h x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_add, hv1, chi_add]
      have h1 : chi (1 : ZMod 2) = -1 := rfl
      rw [h1]
      ring
    linarith

private lemma signedMultiplicity_eq {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {m : ℕ}
    (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (f : V →ₗ[ZMod 2] ZMod 2) :
    signedMultiplicity l b f =
      letI := Classical.propDecidable
      ∑ i : Fin m, if l i = f then chi (b i) else 0 := by
  classical
  simp only [signedMultiplicity]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (by ext i; simp) fun i _ => ?_
  rcases zmod2_cases (b i) with hb | hb <;> simp [hb, chi]

private lemma sum_chi_weight_identity {V : Type} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2)
    (f : V →ₗ[ZMod 2] ZMod 2) :
    ∑ x : V, chi (f x) * ((m : ℤ) - 2 * weight l b x) =
      (Fintype.card V : ℤ) * signedMultiplicity l b f := by
  classical
  simp_rw [weight_eq_chi, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hlhs :
      ∑ i : Fin m, ∑ x : V, chi (f x) * (chi (b i) * chi (l i x)) =
        ∑ i : Fin m, chi (b i) * (if l i = f then (Fintype.card V : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm : (fun x : V => chi (f x) * (chi (b i) * chi (l i x))) =
        (fun x : V => chi (b i) * chi ((f + l i) x)) := by
      ext x
      rw [LinearMap.add_apply, chi_add]
      ring
    rw [hterm, ← Finset.mul_sum, sum_chi_linear (f + l i)]
    have heq : (f + l i = 0) ↔ l i = f := by
      constructor
      · intro hsum
        ext x
        have hx := congrArg (fun g : V →ₗ[ZMod 2] ZMod 2 => g x) hsum
        simp only [LinearMap.add_apply, LinearMap.zero_apply] at hx
        rcases zmod2_cases (f x) with hf0 | hf1 <;> rcases zmod2_cases (l i x) with hl0 | hl1 <;>
          simp_all
      · intro hli
        subst hli
        ext x
        rcases zmod2_cases (l i x) with hl0 | hl1
        · simp [hl0]
        · simp [hl1]; decide
    simp [heq]
  rw [hlhs, signedMultiplicity_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hli : l i = f <;> simp [hli, mul_comm]

private lemma sum_chi_eq_signed_sum {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {m : ℕ}
    (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2)
    (S : Finset (V →ₗ[ZMod 2] ZMod 2)) (hS : ∀ i, l i ∈ S) (x : V) :
    ∑ i : Fin m, chi (b i) * chi (l i x) =
      ∑ f ∈ S, signedMultiplicity l b f * chi (f x) := by
  classical
  simp_rw [signedMultiplicity_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hite :
      ∑ f ∈ S, (if l i = f then chi (b i) else 0) * chi (f x) =
        ∑ f ∈ S, if f = l i then chi (b i) * chi (f x) else 0 := by
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : l i = f
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hite, Finset.sum_ite_eq' S (l i)]
  simp [hS i]

/-- Walsh–Hadamard transform over `ℤ` establishes both directions of the equivalence. -/
private theorem main_proof : type_of% @OMA.S_mo_496509.main := by
  classical
  intro V _ _ _ m l₀ l₁ b₀ b₁
  constructor
  · intro hw f
    have hcard : (Fintype.card V : ℤ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := V)).ne'
    have hid0 := sum_chi_weight_identity l₀ b₀ f
    have hid1 := sum_chi_weight_identity l₁ b₁ f
    have hsum :
        ∑ x : V, chi (f x) * ((m : ℤ) - 2 * weight l₀ b₀ x) =
          ∑ x : V, chi (f x) * ((m : ℤ) - 2 * weight l₁ b₁ x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hw x]
    rw [hid0, hid1] at hsum
    exact mul_left_cancel₀ hcard hsum
  · intro hm x
    let S : Finset (V →ₗ[ZMod 2] ZMod 2) := Finset.univ.image l₀ ∪ Finset.univ.image l₁
    have hS0 : ∀ i, l₀ i ∈ S := fun i =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem l₀ (Finset.mem_univ i))
    have hS1 : ∀ i, l₁ i ∈ S := fun i =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem l₁ (Finset.mem_univ i))
    have hw0 := weight_eq_chi l₀ b₀ x
    have hw1 := weight_eq_chi l₁ b₁ x
    rw [sum_chi_eq_signed_sum l₀ b₀ S hS0 x] at hw0
    rw [sum_chi_eq_signed_sum l₁ b₁ S hS1 x] at hw1
    have hsum :
        ∑ f ∈ S, signedMultiplicity l₀ b₀ f * chi (f x) =
          ∑ f ∈ S, signedMultiplicity l₁ b₁ f * chi (f x) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hm f]
    linarith

end OMA.P_mo_496509

theorem OMA.solution : type_of% @OMA.S_mo_496509.main := OMA.P_mo_496509.main_proof
