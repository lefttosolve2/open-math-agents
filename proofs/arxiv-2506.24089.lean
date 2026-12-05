import OMAStatements.S_arxiv_2506_24089
import Mathlib

/-!
Both products are computed explicitly: unipotent u * representative 0 * unipotent v is
!![p, p * v + u; 0, 1] and representative i * unipotent t is !![p, p * t + i; 0, 1].
So everything reduces to: each x in ℤ_[p] is p * t + i for a unique i < p (existence from
PadicInt.exists_mem_range, uniqueness by reducing mod p with PadicInt.toZMod).
-/

open OMA.S_arxiv_2506_24089 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_24089.main := by
  intro p _ A
  have m4 : ∀ a b c d a' b' c' d' : ℤ_[p], a = a' → b = b' → c = c' → d = d' →
      !![a, b; c, d] = !![a', b'; c', d'] := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl
    rfl
  have hU : ∀ u v : ℤ_[p], unipotent u * representative 0 * unipotent v =
      !![(p : ℤ_[p]), p * v + u; 0, 1] := by
    intro u v
    simp only [unipotent, representative, Matrix.mul_fin_two]
    exact m4 _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
  have hR : ∀ i t : ℤ_[p], representative i * unipotent t = !![(p : ℤ_[p]), p * t + i; 0, 1] := by
    intro i t
    simp only [unipotent, representative, Matrix.mul_fin_two]
    exact m4 _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
  have hex : ∀ x : ℤ_[p], ∃ i : Fin p, ∃ t : ℤ_[p], x = p * t + (i.val : ℤ_[p]) := by
    intro x
    obtain ⟨n, hn, hx⟩ := PadicInt.exists_mem_range x
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hx
    obtain ⟨t, ht⟩ := hx
    exact ⟨⟨n, hn⟩, t, show x = p * t + (n : ℤ_[p]) by linear_combination -ht⟩
  have huniq : ∀ (i j : Fin p) (t s : ℤ_[p]),
      (p : ℤ_[p]) * t + (i.val : ℤ_[p]) = p * s + (j.val : ℤ_[p]) → i = j := by
    intro i j t s h
    have h2 := congrArg PadicInt.toZMod h
    simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, zero_add] at h2
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h2
    exact Fin.ext h2
  constructor
  · rintro ⟨u, v, rfl⟩
    rw [hU]
    obtain ⟨i, t, ht⟩ := hex (p * v + u)
    refine ⟨i, ⟨t, by rw [hR, ← ht]⟩, ?_⟩
    rintro j ⟨s, hs⟩
    rw [hR] at hs
    have h01 : (p : ℤ_[p]) * v + u = p * s + (j.val : ℤ_[p]) := congrFun (congrFun hs 0) 1
    exact huniq j i s t (h01.symm.trans ht)
  · rintro ⟨i, ⟨t, rfl⟩, -⟩
    exact ⟨p * t + (i.val : ℤ_[p]), 0, by rw [hR, hU, mul_zero, zero_add]⟩
