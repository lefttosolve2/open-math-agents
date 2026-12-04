import OMAStatements.S_mo_499443
import Mathlib

-- Problem: mo-499443, nilpotency class minus one of the difference is an extended metric on a commutative ring
-- Upstream: formal-conjectures statements/mo-499443.lean:0 (declaration OMA.S_mo_499443.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: class 1 means zero; (-r) has the class of r; if a^p = 0 and b^q = 0 then (a+b)^(p+q-1) = 0.

theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  have hdeg_nil : ∀ r : R, IsNilpotent r →
      OMA.S_mo_499443.deg r = (nilpotencyClass r : ℕ∞) := fun r h => by
    unfold OMA.S_mo_499443.deg
    rw [if_pos h]
  have hdeg_not : ∀ r : R, ¬ IsNilpotent r → OMA.S_mo_499443.deg r = ⊤ := fun r h => by
    unfold OMA.S_mo_499443.deg
    rw [if_neg h]
  rcases subsingleton_or_nontrivial R with hS | hN
  · have hde : ∀ x y : R, OMA.S_mo_499443.de x y = 0 := by
      intro x y
      have hn : IsNilpotent (x - y) := ⟨1, Subsingleton.elim _ _⟩
      unfold OMA.S_mo_499443.de
      rw [hdeg_nil _ hn, nilpotencyClass_eq_zero_of_subsingleton]
      simp
    refine ⟨fun x y => ⟨fun _ => Subsingleton.elim x y, fun _ => hde x y⟩,
      fun x y => by rw [hde, hde], fun x y z => by rw [hde, hde, hde]; simp⟩
  · have hneg : ∀ r : R, OMA.S_mo_499443.deg (-r) = OMA.S_mo_499443.deg r := by
      intro r
      have hc : nilpotencyClass (-r) = nilpotencyClass r := by
        unfold nilpotencyClass
        congr 1
        ext k
        simp only [Set.mem_setOf_eq]
        rcases Nat.even_or_odd k with hk | hk
        · rw [hk.neg_pow]
        · rw [hk.neg_pow, neg_eq_zero]
      by_cases h : IsNilpotent r
      · rw [hdeg_nil _ h, hdeg_nil _ h.neg, hc]
      · rw [hdeg_not _ h, hdeg_not _ (fun h' => h (by simpa using h'.neg))]
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      unfold OMA.S_mo_499443.de
      rw [tsub_eq_zero_iff_le]
      by_cases h : IsNilpotent (x - y)
      · rw [hdeg_nil _ h]
        have hpos : 0 < nilpotencyClass (x - y) := pos_nilpotencyClass_iff.mpr h
        constructor
        · intro hle
          have h1 : nilpotencyClass (x - y) ≤ 1 := by exact_mod_cast hle
          have h2 : nilpotencyClass (x - y) = 1 := by omega
          exact sub_eq_zero.mp (nilpotencyClass_eq_one.mp h2)
        · intro hxy
          rw [hxy, sub_self, nilpotencyClass_zero]
          simp
      · rw [hdeg_not _ h]
        constructor
        · intro hle
          exact absurd hle (by simp)
        · intro hxy
          exact absurd (by rw [hxy, sub_self]; exact IsNilpotent.zero) h
    · intro x y
      unfold OMA.S_mo_499443.de
      rw [← neg_sub y x, hneg]
    · intro x y z
      unfold OMA.S_mo_499443.de
      by_cases ha : IsNilpotent (x - y)
      · by_cases hb : IsNilpotent (y - z)
        · have hab : IsNilpotent (x - z) := by
            have h := Commute.isNilpotent_add (Commute.all (x - y) (y - z)) ha hb
            simpa using h
          rw [hdeg_nil _ ha, hdeg_nil _ hb, hdeg_nil _ hab]
          have hp : 0 < nilpotencyClass (x - y) := pos_nilpotencyClass_iff.mpr ha
          have hq : 0 < nilpotencyClass (y - z) := pos_nilpotencyClass_iff.mpr hb
          have hpow : (x - z) ^ (nilpotencyClass (x - y) + nilpotencyClass (y - z) - 1) = 0 := by
            have h := Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
              (Commute.all (x - y) (y - z)) (pow_nilpotencyClass ha) (pow_nilpotencyClass hb)
              (k := nilpotencyClass (x - y) + nilpotencyClass (y - z) - 1) (by omega)
            simpa using h
          have hs : nilpotencyClass (x - z) ≤
              nilpotencyClass (x - y) + nilpotencyClass (y - z) - 1 := Nat.sInf_le hpow
          have hfin : nilpotencyClass (x - z) - 1 ≤
              (nilpotencyClass (x - y) - 1) + (nilpotencyClass (y - z) - 1) := by omega
          exact_mod_cast hfin
        · rw [hdeg_not _ hb]
          simp
      · rw [hdeg_not _ ha]
        simp
