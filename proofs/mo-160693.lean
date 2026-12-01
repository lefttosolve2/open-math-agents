import OMAStatements.S_mo_160693
import Mathlib

/-!
Proof of mo-160693: expand `X ^ |R(a)| = ((X - 1) + 1) ^ |R(a)|` as a sum over the subsets of the
root set `R(a)`, swap the sums, and count the coefficient vectors `a` whose root set contains a
given `s`. These are the solutions of the linear system `evaluation d s a = (-(x ^ d))_{x ∈ s}`,
an affine subspace: empty, or a translate of the kernel, with `2 ^ dim ker` elements.
Credit: @yhay81
-/

open OMA.S_mo_160693 Polynomial

open Classical in
private theorem fiber_card {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K] (d : ℕ)
    (s : Finset K) :
    (Finset.univ.filter (fun a : Coeffs d => s ⊆ rootsOf (K := K) a)).card =
      subsetWeight d s := by
  classical
  set L := evaluation (K := K) d s with hL
  set t : s → K := fun x => -(x.val ^ d) with ht
  have hiff : ∀ a : Coeffs d, s ⊆ rootsOf (K := K) a ↔ L a = t := by
    intro a
    constructor
    · intro h
      funext x
      have hx := h x.2
      simp only [rootsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      show low a x.val = -(x.val ^ d)
      linear_combination hx
    · intro h x hx
      have hx' := congrFun h ⟨x, hx⟩
      change low a x = -(x ^ d) at hx'
      simp only [rootsOf, Finset.mem_filter, Finset.mem_univ, true_and]
      linear_combination hx'
  rw [Finset.filter_congr (fun a _ => hiff a)]
  unfold subsetWeight
  dsimp only
  split_ifs with hr
  · obtain ⟨a0, ha0⟩ := hr
    replace ha0 : L a0 = t := ha0
    have : Module.Finite (ZMod 2) (LinearMap.ker L) := Module.Finite.of_finite
    rw [← Fintype.card_subtype]
    have e : {a : Coeffs d // L a = t} ≃ LinearMap.ker L :=
      { toFun := fun a => ⟨a.1 - a0, by simp [LinearMap.mem_ker, a.2, ha0]⟩
        invFun := fun k => ⟨k.1 + a0, by
          have := k.2
          rw [LinearMap.mem_ker] at this
          simp [this, ha0]⟩
        left_inv := fun a => by ext; simp
        right_inv := fun k => by ext; simp }
    rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _ ha
    exact hr ⟨a, ha⟩

theorem OMA.solution : type_of% @OMA.S_mo_160693.main := by
  intro d K _ _ _
  classical
  have h1 : ∀ a : Coeffs d, ((X : ℤ[X]) ^ (rootsOf (K := K) a).card) =
      ∑ u : Finset K, if u ⊆ rootsOf (K := K) a then (X - 1 : ℤ[X]) ^ u.card else 0 := by
    intro a
    have h := Finset.sum_pow_mul_eq_add_pow (X - 1 : ℤ[X]) 1 (rootsOf (K := K) a)
    simp only [one_pow, mul_one, sub_add_cancel] at h
    rw [← h, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fiber_card]
