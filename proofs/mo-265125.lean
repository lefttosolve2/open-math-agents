import OMAStatements.S_mo_265125

namespace OMA.X_mo_265125
open OMA.S_mo_265125

/-- Jump values as natural numbers in [1, n]. -/
def T (n r : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S ∪ S.image (fun d => n + 1 - d) ∪ (if r % 2 = 1 then {(n + 1) / 2} else ∅)

noncomputable def J (n r : ℕ) (S : Finset ℕ) : Finset (ZMod (n + 1)) :=
  (T n r S).image (fun t : ℕ => (t : ZMod (n + 1)))

lemma cast_inj (n a b : ℕ) (ha : a < n + 1) (hb : b < n + 1)
    (h : (a : ZMod (n + 1)) = (b : ZMod (n + 1))) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

lemma mem_T (n r : ℕ) (S : Finset ℕ) (t : ℕ) :
    t ∈ T n r S ↔ t ∈ S ∨ (∃ d ∈ S, n + 1 - d = t) ∨ (r % 2 = 1 ∧ t = (n + 1) / 2) := by
  unfold T
  split_ifs with h
  · simp only [h, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    rw [true_and, or_assoc]
  · simp [h]

lemma T_range (n r : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2))
    (hr : r % 2 = 1 → n % 2 = 1) (t : ℕ) (ht : t ∈ T n r S) : 1 ≤ t ∧ t < n + 1 := by
  rw [mem_T] at ht
  rcases ht with h | ⟨d, hd, rfl⟩ | ⟨h1, rfl⟩
  · have := Finset.mem_Icc.mp (hS h); omega
  · have := Finset.mem_Icc.mp (hS hd); omega
  · have := hr h1; omega

lemma T_neg (n r : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2))
    (hr : r % 2 = 1 → n % 2 = 1) (t : ℕ) (ht : t ∈ T n r S) : n + 1 - t ∈ T n r S := by
  rw [mem_T] at ht ⊢
  rcases ht with h | ⟨d, hd, rfl⟩ | ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨t, h, rfl⟩)
  · have := Finset.mem_Icc.mp (hS hd)
    left; rwa [show n + 1 - (n + 1 - d) = d by omega]
  · have := hr h1
    right; right; exact ⟨h1, by omega⟩

lemma J_neg (n r : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2))
    (hr : r % 2 = 1 → n % 2 = 1) (x : ZMod (n + 1)) (hx : x ∈ J n r S) : -x ∈ J n r S := by
  unfold J at hx ⊢
  rw [Finset.mem_image] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx
  refine ⟨n + 1 - t, T_neg n r S hS hr t ht, ?_⟩
  have := T_range n r S hS hr t ht
  rw [Nat.cast_sub (by omega)]
  simp

lemma zero_notin (n r : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2))
    (hr : r % 2 = 1 → n % 2 = 1) : (0 : ZMod (n + 1)) ∉ J n r S := by
  unfold J
  rw [Finset.mem_image]
  rintro ⟨t, ht, h⟩
  have := T_range n r S hS hr t ht
  have := cast_inj n t 0 (by omega) (by omega) (by simpa using h)
  omega

lemma card_T (n r : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2))
    (hr : r % 2 = 1 → n % 2 = 1) (hc : S.card = r / 2) : (T n r S).card = r := by
  unfold T
  have hinj : Set.InjOn (fun d => n + 1 - d) (S : Set ℕ) := by
    intro a ha b hb h
    have := Finset.mem_Icc.mp (hS ha); have := Finset.mem_Icc.mp (hS hb)
    simp only at h; omega
  have d1 : Disjoint S (S.image (fun d => n + 1 - d)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
    have := Finset.mem_Icc.mp (hS ha); have := Finset.mem_Icc.mp (hS hd); omega
  have c1 : (S ∪ S.image (fun d => n + 1 - d)).card = 2 * (r / 2) := by
    rw [Finset.card_union_of_disjoint d1, Finset.card_image_of_injOn hinj, hc]; ring
  split_ifs with h
  · have hn := hr h
    have d2 : Disjoint (S ∪ S.image (fun d => n + 1 - d)) {(n + 1) / 2} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union]
      rintro (ha | hb)
      · have := Finset.mem_Icc.mp (hS ha); omega
      · obtain ⟨d, hd, he⟩ := Finset.mem_image.mp hb
        have := Finset.mem_Icc.mp (hS hd); omega
    rw [Finset.card_union_of_disjoint d2, c1, Finset.card_singleton]; omega
  · rw [Finset.union_empty, c1]; omega

lemma card_J (n r : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2))
    (hr : r % 2 = 1 → n % 2 = 1) (hc : S.card = r / 2) : (J n r S).card = r := by
  unfold J
  rw [Finset.card_image_of_injOn, card_T n r S hS hr hc]
  intro a ha b hb h
  have := T_range n r S hS hr a ha; have := T_range n r S hS hr b hb
  exact cast_inj n a b (by omega) (by omega) h

noncomputable def graph (n r : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2))
    (hr : r % 2 = 1 → n % 2 = 1) : SimpleGraph (ZMod (n + 1)) where
  Adj u v := v - u ∈ J n r S
  symm := ⟨fun u v h => by
    have := J_neg n r S hS hr _ h
    simpa using this⟩
  loopless := ⟨fun u h => by
    simp only [sub_self] at h
    exact zero_notin n r S hS hr h⟩

lemma degree (n r : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2))
    (hr : r % 2 = 1 → n % 2 = 1) (hc : S.card = r / 2) (v : ZMod (n + 1)) :
    ((graph n r S hS hr).neighborSet v).ncard = r := by
  have e : (graph n r S hS hr).neighborSet v = (fun x => v + x) '' (J n r S : Set (ZMod (n + 1))) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Finset.mem_coe]
    constructor
    · intro h; exact ⟨w - v, h, by ring⟩
    · rintro ⟨x, hx, rfl⟩
      show v + x - v ∈ J n r S
      simpa using hx
  rw [e, Set.ncard_image_of_injective _ (add_right_injective v), Set.ncard_coe_finset,
    card_J n r S hS hr hc]

lemma recover (n r : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n / 2))
    (hr : r % 2 = 1 → n % 2 = 1) (d : ℕ) (hd : d ∈ Finset.Icc 1 (n / 2)) :
    (graph n r S hS hr).Adj 0 (d : ZMod (n + 1)) ↔ d ∈ S := by
  have hd' := Finset.mem_Icc.mp hd
  show (d : ZMod (n + 1)) - 0 ∈ J n r S ↔ d ∈ S
  rw [sub_zero]
  unfold J
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, h⟩
    have := T_range n r S hS hr t ht
    have htd := cast_inj n t d (by omega) (by omega) h
    subst htd
    rw [mem_T] at ht
    rcases ht with h | ⟨e, he, rfl⟩ | ⟨h1, rfl⟩
    · exact h
    · have := Finset.mem_Icc.mp (hS he); omega
    · have := hr h1; omega
  · intro h
    exact ⟨d, by rw [mem_T]; exact Or.inl h, rfl⟩

theorem lower (n r : ℕ) (hr : r % 2 = 1 → n % 2 = 1) :
    (n / 2).choose (r / 2) ≤ Nat.card (RegularGraphs n r) := by
  classical
  let P := (Finset.Icc 1 (n / 2)).powersetCard (r / 2)
  let f : P → RegularGraphs n r := fun S =>
    ⟨graph n r S.1 (Finset.mem_powersetCard.mp S.2).1 hr,
      degree n r S.1 _ hr (Finset.mem_powersetCard.mp S.2).2⟩
  have hf : Function.Injective f := by
    rintro ⟨S, hS⟩ ⟨S', hS'⟩ h
    have hg := congrArg Subtype.val h
    simp only [f] at hg
    apply Subtype.ext
    simp only
    have h1 := (Finset.mem_powersetCard.mp hS).1
    have h2 := (Finset.mem_powersetCard.mp hS').1
    ext d
    constructor
    · intro hd
      have hdI := h1 hd
      rw [← recover n r S' h2 hr d hdI, ← hg, recover n r S h1 hr d hdI]; exact hd
    · intro hd
      have hdI := h2 hd
      rw [← recover n r S h1 hr d hdI, hg, recover n r S' h2 hr d hdI]; exact hd
  have : Finite (RegularGraphs n r) :=
    Finite.of_injective (fun G : RegularGraphs n r => G.1.Adj) (fun a b h => Subtype.ext (SimpleGraph.ext h))
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Nat.card_Icc] at this
  simpa using this

end OMA.X_mo_265125

theorem OMA.solution : type_of% @OMA.S_mo_265125.main := by
  intro n r
  split_ifs with h
  · exact Nat.zero_le _
  · exact OMA.X_mo_265125.lower n r (by omega)
