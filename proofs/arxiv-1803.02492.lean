import OMAStatements.S_arxiv_1803_02492

-- Proof (Doğa Özden and Claude) of Corollary 4.12 of arXiv:1803.02492 (Sherman-Bennett).
-- Every quadrilateral in a closed half-disk has a unique "first" vertex a (in clockwise order)
-- with all its vertices in the arc a, ..., a + n + 1; uniqueness holds because two such first
-- vertices a ≠ b would force the set into {a, b}. For fixed a the other three vertices are any
-- 3 of the n + 1 vertices a+1, ..., a+n+1. Hence |Q₁| = (2n+2)·binom(n+1,3), and
-- 2(2n+2)binom(n+1,3) + binom(n+1,2) = binom(2n+2,4).

namespace OMA.P1803_02492

open OMA.S_arxiv_1803_02492 Finset

theorem val_sub_cases {M : ℕ} [NeZero M] (y z : ZMod M) :
    (z.val ≤ y.val ∧ (y - z).val = y.val - z.val) ∨
      (y.val < z.val ∧ (y - z).val = y.val + M - z.val) := by
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt z
  have h : (y - z).val = (y.val + (M - z.val)) % M := by
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val]
    split_ifs with h0
    · subst h0
      simp
    · rfl
  rw [h]
  by_cases hle : z.val ≤ y.val
  · left
    refine ⟨hle, ?_⟩
    rw [show y.val + (M - z.val) = (y.val - z.val) + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem main_proof (n : ℕ) (hn : 1 ≤ n) :
    ((Q₁ n).card : ℚ) = (((2 * n + 2).choose 4 : ℕ) - ((n + 1).choose 2 : ℕ) : ℚ) / 2 := by
  classical
  -- quadrilaterals whose clockwise-first vertex is `a`
  let F : ZMod (2 * n + 2) → Finset (Finset (ZMod (2 * n + 2))) := fun a =>
    (univ.powersetCard 4).filter fun S => a ∈ S ∧ ∀ x ∈ S, (x - a).val ≤ n + 1
  let arc : ZMod (2 * n + 2) → Finset (ZMod (2 * n + 2)) := fun a =>
    univ.filter fun x => x ≠ a ∧ (x - a).val ≤ n + 1
  have hsubself : ∀ a : ZMod (2 * n + 2), (a - a).val = 0 := by intro a; simp
  have hval0 : ∀ x a : ZMod (2 * n + 2), (x - a).val = 0 ↔ x = a := by
    intro x a; rw [ZMod.val_eq_zero, sub_eq_zero]
  -- the arc after `a` has n + 1 vertices
  have harc : ∀ a, (arc a).card = n + 1 := by
    intro a
    have himg : (arc a).image (fun x => (x - a).val) = Icc 1 (n + 1) := by
      ext t
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_Icc, arc]
      constructor
      · rintro ⟨x, ⟨hxa, hx⟩, rfl⟩
        refine ⟨?_, hx⟩
        by_contra h0
        exact hxa ((hval0 x a).1 (by omega))
      · rintro ⟨h1, h2⟩
        have hval : ((t : ZMod (2 * n + 2))).val = t := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        refine ⟨a + (t : ZMod (2 * n + 2)), ⟨?_, ?_⟩, ?_⟩
        · intro h
          have : ((t : ZMod (2 * n + 2))) = 0 := by
            have := congrArg (fun y => y - a) h
            simpa using this
          rw [← ZMod.val_eq_zero, hval] at this
          omega
        · rw [add_sub_cancel_left, hval]; exact h2
        · rw [add_sub_cancel_left, hval]
    have hinj : Set.InjOn (fun x : ZMod (2 * n + 2) => (x - a).val) (arc a) := by
      intro x _ y _ h
      have := ZMod.val_injective _ h
      simpa using this
    have := card_image_of_injOn hinj
    rw [himg, Nat.card_Icc] at this
    omega
  -- each fiber has binom(n+1, 3) elements
  have hF : ∀ a, (F a).card = (n + 1).choose 3 := by
    intro a
    have heq : F a = ((arc a).powersetCard 3).image (insert a) := by
      ext S
      simp only [F, arc, mem_filter, mem_powersetCard, mem_image, subset_univ, true_and]
      constructor
      · rintro ⟨hS4, haS, hS⟩
        refine ⟨S.erase a, ⟨?_, ?_⟩, insert_erase haS⟩
        · intro x hx
          rw [mem_erase] at hx
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨hx.1, hS x hx.2⟩
        · rw [card_erase_of_mem haS, hS4]
      · rintro ⟨T, ⟨hT, hT3⟩, rfl⟩
        have haT : a ∉ T := by
          intro h
          have := hT h
          simp at this
        refine ⟨by rw [card_insert_of_notMem haT, hT3], mem_insert_self a T, ?_⟩
        intro x hx
        rw [mem_insert] at hx
        rcases hx with rfl | hx
        · rw [hsubself]; omega
        · have := hT hx
          simp only [mem_filter, mem_univ, true_and] at this
          exact this.2
    rw [heq, card_image_of_injOn, card_powersetCard, harc]
    intro T hT T' hT' h
    have ha : ∀ U ∈ ((arc a).powersetCard 3 : Set (Finset (ZMod (2 * n + 2)))), a ∉ U := by
      intro U hU h'
      rw [mem_coe, mem_powersetCard] at hU
      have := hU.1 h'
      simp [arc] at this
    have h1 : (insert a T).erase a = (insert a T').erase a := by rw [h]
    rwa [erase_insert (ha T hT), erase_insert (ha T' hT')] at h1
  -- Q₁ is the disjoint union of the fibers
  have hQ : Q₁ n = univ.biUnion F := by
    ext S
    rw [Q₁, mem_filter, mem_biUnion]
    simp only [mem_univ, true_and, F, mem_filter]
    constructor
    · rintro ⟨hS, i, hi⟩
      have hS4 := (mem_powersetCard.1 hS).2
      have hne : S.Nonempty := by
        rw [← card_pos, hS4]; norm_num
      obtain ⟨a, haS, hmin⟩ := S.exists_min_image (fun x => (x - i).val) hne
      refine ⟨a, hS, haS, ?_⟩
      intro x hx
      have hxi := hi hx
      rw [halfDisk, mem_filter] at hxi
      have hxa : x - a = (x - i) - (a - i) := by ring
      rw [hxa]
      rcases val_sub_cases (x - i) (a - i) with ⟨_, h⟩ | ⟨hlt, _⟩
      · rw [h]; omega
      · exact absurd (hmin x hx) (by omega)
    · rintro ⟨a, hS, haS, hA⟩
      refine ⟨hS, a, fun x hx => ?_⟩
      rw [halfDisk, mem_filter]
      exact ⟨mem_univ _, hA x hx⟩
  have hdisj : ((univ : Finset (ZMod (2 * n + 2))) : Set (ZMod (2 * n + 2))).PairwiseDisjoint F := by
    intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro S hSa hSb
    simp only [F, mem_filter, mem_powersetCard] at hSa hSb
    obtain ⟨⟨_, hS4⟩, haS, hA⟩ := hSa
    obtain ⟨_, hbS, hB⟩ := hSb
    have hub : (b - a).val ≤ n + 1 := hA b hbS
    have hba : (a - b).val ≤ n + 1 := hB a haS
    have hb0 : (b - a).val ≠ 0 := fun h => hab ((hval0 b a).1 h).symm
    have hab' : a - b = (a - a) - (b - a) := by ring
    have hub2 : (b - a).val = n + 1 := by
      rw [hab'] at hba
      rcases val_sub_cases (a - a) (b - a) with ⟨hle, _⟩ | ⟨_, h⟩
      · rw [hsubself] at hle; omega
      · rw [h, hsubself] at hba; omega
    have hsub : S ⊆ {a, b} := by
      intro x hx
      have hxa := hA x hx
      have hxb := hB x hx
      have hxb' : x - b = (x - a) - (b - a) := by ring
      rw [hxb'] at hxb
      rw [mem_insert, mem_singleton]
      rcases val_sub_cases (x - a) (b - a) with ⟨hle, _⟩ | ⟨hlt, h⟩
      · right
        have : (x - a).val = (b - a).val := by omega
        have := ZMod.val_injective _ this
        simpa using this
      · left
        rw [h] at hxb
        exact (hval0 x a).1 (by omega)
    have := card_le_card hsub
    have := card_insert_le a ({b} : Finset (ZMod (2 * n + 2)))
    simp at this
    omega
  have hcard : (Q₁ n).card = (2 * n + 2) * (n + 1).choose 3 := by
    rw [hQ, card_biUnion hdisj, sum_congr rfl (fun a _ => hF a), sum_const, card_univ,
      ZMod.card, smul_eq_mul]
  rw [hcard]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) + 2 = 2 * m + 4 by ring, show m + 1 + 1 = m + 2 by ring]
  have h4 := Nat.descFactorial_eq_factorial_mul_choose (2 * m + 4) 4
  have h3 := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 2
  rw [show (2 * m + 4).descFactorial 4 = (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) by
    simp [Nat.descFactorial_succ]; ring] at h4
  rw [show (m + 2).descFactorial 3 = (m + 2) * (m + 1) * m by
    simp [Nat.descFactorial_succ]; ring] at h3
  rw [show (m + 2).descFactorial 2 = (m + 2) * (m + 1) by
    simp [Nat.descFactorial_succ]; ring] at h2
  have q4 : ((2 * m + 4 : ℕ) : ℚ) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) =
      24 * ((2 * m + 4).choose 4 : ℚ) := by exact_mod_cast h4
  have q3 : ((m + 2 : ℕ) : ℚ) * (m + 1) * m = 6 * ((m + 2).choose 3 : ℚ) := by exact_mod_cast h3
  have q2 : ((m + 2 : ℕ) : ℚ) * (m + 1) = 2 * ((m + 2).choose 2 : ℚ) := by exact_mod_cast h2
  push_cast at q4 q3 q2 ⊢
  rw [eq_div_iff (by norm_num)]
  linear_combination (-(2 * (m : ℚ) + 4) / 3) * q3 + q4 / 24 - q2 / 2

end OMA.P1803_02492

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_02492.main :=
  fun n hn => OMA.P1803_02492.main_proof n hn
