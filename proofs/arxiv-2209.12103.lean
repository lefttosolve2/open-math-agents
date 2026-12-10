import OMAStatements.S_arxiv_2209_12103
import Mathlib

namespace OMA.W283A

open OMA.S_arxiv_2209_12103

lemma three_ne (p : ℕ) [Fact p.Prime] (hp : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_three).mp h')

lemma adj_iff (p : ℕ) (u w : ZMod p × ZMod p) :
    (cubicCayley p).Adj u w ↔ ∃ x : ZMod p, x ≠ 0 ∧ w = u + (x, x ^ 3) := by
  show (∃ x : ZMod p, x ≠ 0 ∧ w - u = (x, x ^ 3)) ↔ _
  simp only [sub_eq_iff_eq_add']

theorem sol : ∀ (p : ℕ) [Fact p.Prime], p ≠ 3 →
    (cubicCayley p).CliqueFree 3 ∧
    (∀ u v : ZMod p × ZMod p, u ≠ v →
      {w | (cubicCayley p).Adj u w ∧ (cubicCayley p).Adj v w}.ncard ≤ 2) ∧
    (∀ u : ZMod p × ZMod p, {w | (cubicCayley p).Adj u w}.ncard = p - 1) := by
  intro p _ hp
  have h3 := three_ne p hp
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [SimpleGraph.is3Clique_iff] at ht
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := ht
    rw [adj_iff] at hab hac hbc
    obtain ⟨x, hx, rfl⟩ := hab
    obtain ⟨y, hy, hy'⟩ := hac
    obtain ⟨z, hz, hz'⟩ := hbc
    rw [hz', add_assoc] at hy'
    have e := (add_left_cancel hy').symm
    have e1 : x + z = y := by simpa using (congrArg Prod.fst e).symm
    have e2 : x ^ 3 + z ^ 3 = y ^ 3 := by simpa using (congrArg Prod.snd e).symm
    have key : 3 * x * z * y = 0 := by
      rw [← e1] at e2 ⊢
      linear_combination -e2
    simp [h3, hx, hy, hz] at key
  · intro u v huv
    by_contra hlt
    push Not at hlt
    rw [Set.two_lt_ncard_iff (Set.toFinite _)] at hlt
    obtain ⟨w1, w2, w3, h1, h2, h3', n12, n13, n23⟩ := hlt
    obtain ⟨h1u, h1v⟩ := h1
    obtain ⟨h2u, h2v⟩ := h2
    obtain ⟨h3u, h3v⟩ := h3'
    rw [adj_iff] at h1u h1v h2u h2v h3u h3v
    obtain ⟨a1, -, rfl⟩ := h1u
    obtain ⟨a2, -, rfl⟩ := h2u
    obtain ⟨a3, -, rfl⟩ := h3u
    have n12' : a1 ≠ a2 := fun h => n12 (by rw [h])
    have n13' : a1 ≠ a3 := fun h => n13 (by rw [h])
    have n23' : a2 ≠ a3 := fun h => n23 (by rw [h])
    obtain ⟨b1, -, e1⟩ := h1v
    obtain ⟨b2, -, e2⟩ := h2v
    obtain ⟨b3, -, e3⟩ := h3v
    obtain ⟨u1, u2⟩ := u
    obtain ⟨v1, v2⟩ := v
    clear n12 n13 n23
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at e1 e2 e3
    obtain ⟨f1, g1⟩ := e1
    obtain ⟨f2, g2⟩ := e2
    obtain ⟨f3, g3⟩ := e3
    set d := v1 - u1 with hd
    have hb1 : b1 = a1 - d := by rw [hd]; linear_combination -f1
    have hb2 : b2 = a2 - d := by rw [hd]; linear_combination -f2
    have hb3 : b3 = a3 - d := by rw [hd]; linear_combination -f3
    have hd0 : d ≠ 0 := by
      intro hd0
      apply huv
      have : v1 = u1 := by rw [hd] at hd0; linear_combination hd0
      refine Prod.ext this.symm ?_
      show u2 = v2
      rw [hd0, sub_zero] at hb1
      rw [hb1] at g1
      linear_combination g1
    have q : ∀ i j : ZMod p, ∀ bi bj : ZMod p, bi = i - d → bj = j - d →
        u2 + i ^ 3 = v2 + bi ^ 3 → u2 + j ^ 3 = v2 + bj ^ 3 → i ≠ j → i + j = d := by
      intro i j bi bj hi hj gi gj nij
      have : 3 * d * (i - j) * (i + j - d) = 0 := by
        subst hi hj
        linear_combination gi - gj
      have hij : i - j ≠ 0 := sub_ne_zero.mpr nij
      simp only [mul_eq_zero, h3, hd0, hij, false_or] at this
      linear_combination this
    have s12 := q a1 a2 b1 b2 hb1 hb2 g1 g2 n12'
    have s13 := q a1 a3 b1 b3 hb1 hb3 g1 g3 n13'
    exact n23' (by linear_combination s12 - s13)
  · intro u
    have hset : {w | (cubicCayley p).Adj u w} =
        (fun x : ZMod p => u + (x, x ^ 3)) '' ((Finset.univ.erase (0 : ZMod p) : Finset _) : Set _) := by
      ext w
      simp only [Set.mem_ofPred_eq, adj_iff, Set.mem_image, Finset.coe_erase, Finset.coe_univ,
        Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [hset, Set.ncard_image_of_injective, Set.ncard_coe_finset, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    intro x y hxy
    have := congrArg Prod.fst (add_left_cancel hxy)
    exact this

end OMA.W283A

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_12103.main := OMA.W283A.sol
