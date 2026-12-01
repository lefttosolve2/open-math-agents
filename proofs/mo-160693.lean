import OMAStatements.S_mo_160693
import Mathlib
open Polynomial OMA.S_mo_160693
open scoped Classical

private theorem fiber_count (d : ℕ) (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K] (s : Finset K) :
    subsetWeight d s = (Finset.univ.filter (fun a : Coeffs d => s ⊆ rootsOf (K := K) a)).card := by
  let L := evaluation d s
  let b : s → K := fun x => -(x.val ^ d)
  have iff' (a : Coeffs d) : s ⊆ rootsOf (K := K) a ↔ L a = b := by
    constructor
    · intro h
      funext x
      apply eq_neg_of_add_eq_zero_right
      simpa [rootsOf, L, evaluation] using h x.property
    · intro h x hx
      have e := congrFun h (⟨x,hx⟩ : s)
      change low a x = -(x^d) at e
      simp [rootsOf, e]
  have eqf : (Finset.univ.filter (fun a : Coeffs d => s ⊆ rootsOf (K := K) a)) = Finset.univ.filter (fun a => L a = b) := by
    ext a; simp [iff']
  rw [eqf]
  change (if b ∈ L.range then 2 ^ Module.finrank (ZMod 2) L.ker else 0) = _
  by_cases hb : b ∈ L.range
  · rw [if_pos hb, ← Fintype.card_subtype]
    obtain ⟨c,hc⟩ := hb
    let equiv : {a // L a = b} ≃ L.ker := {
      toFun := fun a => ⟨a.val - c, by simp [LinearMap.mem_ker, map_sub, a.property,hc]⟩
      invFun := fun x => ⟨x.val + c, by simp [map_add, LinearMap.mem_ker.mp x.property,hc]⟩
      left_inv := by intro a; ext1; simp
      right_inv := by intro x; ext1; simp }
    rw [Fintype.card_congr equiv, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  · rw [if_neg hb]
    simp [show ∀ a, L a ≠ b from fun a ha => hb ⟨a,ha⟩]

private theorem expansion {K : Type} [Fintype K] (r : Finset K) :
    (X : ℤ[X]) ^ r.card = ∑ s : Finset K, if s ⊆ r then (X-1)^s.card else 0 := by
  have h := Finset.prod_add (fun _ : K => (X : ℤ[X]) - 1) (fun _ => 1) r
  simp only [sub_add_cancel, Finset.prod_const, one_pow, mul_one] at h
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun s : Finset K => s ⊆ r) = r.powerset := by ext; simp
  rw [he]; exact h

theorem OMA.solution : type_of% @OMA.S_mo_160693.main := by
  classical
  intro d K _ _ _
  simp_rw [expansion (rootsOf (K := K) _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← fiber_count d K s]