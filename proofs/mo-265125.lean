import OMAStatements.S_mo_265125
import Mathlib

theorem opus37_cast_inj (n j j' : ℕ) (hj : j ≤ n) (hj' : j' ≤ n)
    (h : (j : ZMod (n + 1)) = (j' : ZMod (n + 1))) : j = j' := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h

theorem opus37_sum_ne (n j j' : ℕ) (h1 : 1 ≤ j + j') (h2 : j + j' ≤ n) :
    (j : ZMod (n + 1)) + (j' : ZMod (n + 1)) ≠ 0 := by
  intro h
  have : ((j + j' : ℕ) : ZMod (n + 1)) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by omega) this
  omega

/-- the jump set -/
noncomputable def opus37_J (n r : ℕ) (T : Finset ℕ) : Finset (ZMod (n + 1)) :=
  T.image (fun j : ℕ => ((j : ℕ) : ZMod (n + 1))) ∪ T.image (fun j : ℕ => -((j : ℕ) : ZMod (n + 1))) ∪
    (if r % 2 = 1 then {((n / 2 + 1 : ℕ) : ZMod (n + 1))} else ∅)

theorem opus37_J_neg (n r : ℕ) (hc : ¬ (r % 2 = 1 ∧ n % 2 = 0)) (T : Finset ℕ) (z : ZMod (n + 1))
    (hz : z ∈ opus37_J n r T) : -z ∈ opus37_J n r T := by
  unfold opus37_J at hz ⊢
  simp only [Finset.mem_union, Finset.mem_image] at hz ⊢
  rcases hz with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | hz
  · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
  · exact Or.inl (Or.inl ⟨j, hj, by simp⟩)
  · right
    by_cases hr : r % 2 = 1
    · rw [if_pos hr, Finset.mem_singleton] at hz ⊢
      subst hz
      have hn : n % 2 = 1 := by omega
      rw [neg_eq_iff_add_eq_zero]
      have : ((n / 2 + 1 : ℕ) : ZMod (n + 1)) + ((n / 2 + 1 : ℕ) : ZMod (n + 1)) =
          ((n + 1 : ℕ) : ZMod (n + 1)) := by
        rw [← Nat.cast_add]; congr 1; omega
      rw [this, ZMod.natCast_self]
    · rw [if_neg hr] at hz; simp at hz

theorem opus37_J_zero (n r : ℕ) (hc : ¬ (r % 2 = 1 ∧ n % 2 = 0)) (T : Finset ℕ)
    (hT : T ⊆ Finset.Icc 1 (n / 2)) : (0 : ZMod (n + 1)) ∉ opus37_J n r T := by
  unfold opus37_J
  simp only [Finset.mem_union, Finset.mem_image, not_or]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨j, hj, h⟩
    have hj' := Finset.mem_Icc.mp (hT hj)
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  · rintro ⟨j, hj, h⟩
    have hj' := Finset.mem_Icc.mp (hT hj)
    rw [neg_eq_zero, ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  · by_cases hr : r % 2 = 1
    · rw [if_pos hr, Finset.mem_singleton]
      intro h
      rw [eq_comm, ZMod.natCast_eq_zero_iff] at h
      have := Nat.le_of_dvd (by omega) h
      omega
    · rw [if_neg hr]; simp

theorem opus37_J_mem (n r : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 (n / 2)) (j : ℕ)
    (hj : j ∈ Finset.Icc 1 (n / 2)) : ((j : ℕ) : ZMod (n + 1)) ∈ opus37_J n r T ↔ j ∈ T := by
  have hj' := Finset.mem_Icc.mp hj
  constructor
  · intro h
    unfold opus37_J at h
    simp only [Finset.mem_union, Finset.mem_image] at h
    rcases h with (⟨i, hi, he⟩ | ⟨i, hi, he⟩) | h
    · have hi' := Finset.mem_Icc.mp (hT hi)
      rw [opus37_cast_inj n i j (by omega) (by omega) he] at hi
      exact hi
    · exfalso
      have hi' := Finset.mem_Icc.mp (hT hi)
      apply opus37_sum_ne n i j (by omega) (by omega)
      rw [← he]; ring
    · exfalso
      by_cases hr : r % 2 = 1
      · rw [if_pos hr, Finset.mem_singleton] at h
        have := opus37_cast_inj n j (n / 2 + 1) (by omega) (by omega) h
        omega
      · rw [if_neg hr] at h; simp at h
  · intro h
    unfold opus37_J
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))

theorem opus37_J_card (n r : ℕ) (hc : ¬ (r % 2 = 1 ∧ n % 2 = 0)) (T : Finset ℕ)
    (hT : T ⊆ Finset.Icc 1 (n / 2)) (hk : T.card = r / 2) : (opus37_J n r T).card = r := by
  classical
  have hb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n / 2 := fun i hi => Finset.mem_Icc.mp (hT hi)
  have hA : (T.image (fun j : ℕ => ((j : ℕ) : ZMod (n + 1)))).card = r / 2 := by
    rw [Finset.card_image_of_injOn, hk]
    intro i hi j hj h
    exact opus37_cast_inj n i j (by have := hb i hi; omega) (by have := hb j hj; omega) h
  have hB : (T.image (fun j : ℕ => -((j : ℕ) : ZMod (n + 1)))).card = r / 2 := by
    rw [Finset.card_image_of_injOn, hk]
    intro i hi j hj h
    exact opus37_cast_inj n i j (by have := hb i hi; omega) (by have := hb j hj; omega)
      (neg_inj.mp h)
  have hAB : Disjoint (T.image (fun j : ℕ => ((j : ℕ) : ZMod (n + 1))))
      (T.image (fun j : ℕ => -((j : ℕ) : ZMod (n + 1)))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hx2
    have := hb i hi; have := hb j hj
    apply opus37_sum_ne n j i (by omega) (by omega)
    rw [← he]; ring
  unfold opus37_J
  by_cases hr : r % 2 = 1
  · rw [if_pos hr, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hAB, hA, hB,
      Finset.card_singleton]
    · omega
    · rw [Finset.disjoint_singleton_right, Finset.mem_union, not_or]
      constructor
      · intro h
        obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
        have := hb i hi
        have := opus37_cast_inj n i (n / 2 + 1) (by omega) (by omega) he
        omega
      · intro h
        obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
        have := hb i hi
        apply opus37_sum_ne n (n / 2 + 1) i (by omega) (by omega)
        rw [← he]; ring
  · rw [if_neg hr, Finset.union_empty, Finset.card_union_of_disjoint hAB, hA, hB]
    omega

noncomputable def opus37_G (n r : ℕ) (T : Finset ℕ) : SimpleGraph (ZMod (n + 1)) :=
  SimpleGraph.fromRel (fun a b => b - a ∈ opus37_J n r T)

theorem opus37_nbr (n r : ℕ) (hc : ¬ (r % 2 = 1 ∧ n % 2 = 0)) (T : Finset ℕ)
    (hT : T ⊆ Finset.Icc 1 (n / 2)) (a : ZMod (n + 1)) :
    (opus37_G n r T).neighborSet a = (fun z => a + z) '' (opus37_J n r T : Set (ZMod (n + 1))) := by
  ext b
  simp only [SimpleGraph.mem_neighborSet, opus37_G, SimpleGraph.fromRel_adj, Set.mem_image,
    Finset.mem_coe]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨b - a, h, by ring⟩
    · refine ⟨b - a, ?_, by ring⟩
      have := opus37_J_neg n r hc T _ h
      simpa using this
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun h => ?_, Or.inl (by simpa using hz)⟩
    have : z = 0 := by
      have := congrArg (fun w => w - a) h
      simpa using this.symm
    exact opus37_J_zero n r hc T hT (this ▸ hz)

theorem OMA.solution : type_of% @OMA.S_mo_265125.main := by
  classical
  intro n r
  split_ifs with hc
  · exact Nat.zero_le _
  let f : ↥((Finset.Icc 1 (n / 2)).powersetCard (r / 2)) → OMA.S_mo_265125.RegularGraphs n r :=
    fun T => ⟨opus37_G n r T.1, fun v => by
      have hT := Finset.mem_powersetCard.mp T.2
      rw [opus37_nbr n r hc T.1 hT.1 v, Set.ncard_image_of_injective _ (add_right_injective v),
        Set.ncard_coe_finset, opus37_J_card n r hc T.1 hT.1 hT.2]⟩
  have hf : Function.Injective f := by
    intro T T' h
    have hG : opus37_G n r T.1 = opus37_G n r T'.1 := congrArg Subtype.val h
    have hT := Finset.mem_powersetCard.mp T.2
    have hT' := Finset.mem_powersetCard.mp T'.2
    have hJ : (opus37_J n r T.1 : Set (ZMod (n + 1))) = opus37_J n r T'.1 := by
      have h1 := opus37_nbr n r hc T.1 hT.1 0
      have h2 := opus37_nbr n r hc T'.1 hT'.1 0
      rw [hG, h2] at h1
      simpa using h1.symm
    apply Subtype.ext
    ext j
    constructor
    · intro hj
      have hjI := hT.1 hj
      rw [← opus37_J_mem n r T'.1 hT'.1 j hjI, ← Finset.mem_coe, ← hJ, Finset.mem_coe,
        opus37_J_mem n r T.1 hT.1 j hjI]
      exact hj
    · intro hj
      have hjI := hT'.1 hj
      rw [← opus37_J_mem n r T.1 hT.1 j hjI, ← Finset.mem_coe, hJ, Finset.mem_coe,
        opus37_J_mem n r T'.1 hT'.1 j hjI]
      exact hj
  have hfin : Finite (OMA.S_mo_265125.RegularGraphs n r) := by
    unfold OMA.S_mo_265125.RegularGraphs
    infer_instance
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Nat.card_Icc,
    Nat.add_sub_cancel] at this
  exact this
