import OMAStatements.S_mo_251258
import Mathlib

-- Problem: mo-251258
-- Upstream: https://mathoverflow.net/questions/251258
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux251258

lemma key (p : ℕ) [Fact p.Prime] (t : ℕ) (x : ZMod p) : x ^ (1 + t * (p - 1)) = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [pow_add, pow_mul', ZMod.pow_card_sub_one_eq_one hx]; simp

lemma inj (p : ℕ) [Fact p.Prime] (h : p % 5 = 2 ∨ p % 5 = 3) :
    Function.Injective (fun x : ZMod p => x ^ 5) := by
  obtain ⟨k, t, hk⟩ : ∃ k t, 5 * k = 1 + t * (p - 1) := by
    have := (Fact.out : p.Prime).two_le
    rcases h with h | h
    · exact ⟨(4 * p - 3) / 5, 4, by omega⟩
    · exact ⟨(2 * p - 1) / 5, 2, by omega⟩
  intro x y hxy
  have hxy' : x ^ 5 = y ^ 5 := hxy
  have h2 : (x ^ 5) ^ k = (y ^ 5) ^ k := by rw [hxy']
  rwa [← pow_mul, ← pow_mul, hk, key, key] at h2

end OMA.Aux251258

theorem OMA.solution : type_of% @OMA.S_mo_251258.main := by
  intro p _ h
  have hb : Function.Bijective (fun x : ZMod p => x ^ 5) :=
    (OMA.Aux251258.inj p h).bijective_of_finite
  have hs : ∀ u : ZMod p, ∃ x : ZMod p, x ^ 5 = u := hb.2
  choose r hr using hs
  have hcard : Fintype.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 5 - 1}
      = Fintype.card (ZMod p) := by
    refine Fintype.card_congr
      { toFun := fun q => q.1.2
        invFun := fun y => ⟨(r (y ^ 2 + 1), y), ?_⟩
        left_inv := ?_
        right_inv := fun y => rfl }
    · show y ^ 2 = (r (y ^ 2 + 1)) ^ 5 - 1
      rw [hr]; ring
    · rintro ⟨⟨x, y⟩, hq⟩
      have hq' : y ^ 2 = x ^ 5 - 1 := hq
      apply Subtype.ext
      show (r (y ^ 2 + 1), y) = (x, y)
      congr 1
      apply hb.1
      show (r (y ^ 2 + 1)) ^ 5 = x ^ 5
      rw [hr, hq']; ring
  rw [hcard, ZMod.card]
