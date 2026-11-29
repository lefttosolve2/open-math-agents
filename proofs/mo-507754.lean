import OMAStatements.S_mo_507754
import Mathlib

/-!
# Proof of mo-507754

Any finite subgroup `G` of the multiplicative group `Fˣ` of a field `F` is cyclic, so it has a
generator `t` of order `Fintype.card G`. For any natural number `i`, the sum of `i`-th powers of
elements of `G` in `F` equals `Fintype.card G` when `Fintype.card G ∣ i`, and `0` otherwise.
-/

theorem OMA.solution : type_of% @OMA.S_mo_507754.main := by
  intro F _ G _
  let φ : G →* F := (Units.coeHom F).comp G.subtype
  have hφ : Function.Injective φ := fun _ _ h => Subtype.ext (Units.ext h)
  have : IsCyclic G := isCyclic_of_injective_ringHom φ hφ
  obtain ⟨t, ht⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf t = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ht, Nat.card_eq_fintype_card]
  refine ⟨t, hord, fun i => ?_⟩
  split_ifs with hdiv
  · rcases hdiv with ⟨k, rfl⟩
    have h1 : ∀ g : G, (g.val.val : F) ^ (Fintype.card G * k) = 1 := by
      intro g
      rw [pow_mul]
      have hgf : (g.val.val : F) ^ Fintype.card G = 1 := by
        change φ g ^ Fintype.card G = 1
        rw [← map_pow, pow_card_eq_one, map_one]
      rw [hgf, one_pow]
    simp [h1]
  · have ht_ne : t ^ i ≠ 1 := by
      intro h
      exact hdiv (hord ▸ orderOf_dvd_of_pow_eq_one h)
    have htf_ne : (t.val.val : F) ^ i ≠ 1 := by
      intro h
      apply ht_ne
      apply hφ
      rw [map_pow, map_one]
      exact h
    have hmul : (t.val.val : F) ^ i * (∑ g : G, (g.val.val : F) ^ i) =
        ∑ g : G, (g.val.val : F) ^ i := by
      rw [Finset.mul_sum]
      have hrew : ∀ g : G, (t.val.val : F) ^ i * (g.val.val : F) ^ i =
          ((t * g).val.val : F) ^ i := by
        intro g
        rw [← mul_pow]
        rfl
      simp_rw [hrew]
      exact Equiv.sum_comp (Equiv.mulLeft t) (fun g : G => (g.val.val : F) ^ i)
    have hsub : ((t.val.val : F) ^ i - 1) * (∑ g : G, (g.val.val : F) ^ i) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr htf_ne)
