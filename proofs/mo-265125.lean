import OMAStatements.S_mo_265125
import Mathlib

namespace MO265125P

theorem cast_inj (n a b : ℕ) (ha : a < n + 1) (hb : b < n + 1) :
    ((a : ZMod (n + 1)) = b ↔ a = b) := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem cast_zero (n a : ℕ) (ha : a < n + 1) : ((a : ZMod (n + 1)) = 0 ↔ a = 0) := by
  have := cast_inj n a 0 ha (by omega)
  simpa using this

theorem sum_ne (n a b : ℕ) (h1 : a + b < n + 1) (h2 : 0 < a + b) :
    (a : ZMod (n + 1)) ≠ -(b : ZMod (n + 1)) := by
  intro h
  have : ((a + b : ℕ) : ZMod (n + 1)) = 0 := by push_cast; rw [h]; ring
  rw [cast_zero n _ h1] at this
  omega

theorem anti_neg (n : ℕ) (hn : n % 2 = 1) :
    -((((n + 1) / 2 : ℕ)) : ZMod (n + 1)) = (((n + 1) / 2 : ℕ) : ZMod (n + 1)) := by
  have : ((((n + 1) / 2 + (n + 1) / 2 : ℕ)) : ZMod (n + 1)) = 0 := by
    rw [show (n + 1) / 2 + (n + 1) / 2 = n + 1 by omega]
    exact ZMod.natCast_self (n + 1)
  push_cast at this
  exact neg_eq_of_add_eq_zero_right this

/-- signed jump set -/
def S (n r : ℕ) (J : Finset (Fin (n / 2))) : Finset (ZMod (n + 1)) :=
  J.image (fun j => (((j.val + 1 : ℕ)) : ZMod (n + 1))) ∪
    J.image (fun j => -(((j.val + 1 : ℕ)) : ZMod (n + 1))) ∪
    (if r % 2 = 1 then {(((n + 1) / 2 : ℕ) : ZMod (n + 1))} else ∅)

theorem zero_not_mem (n r : ℕ) (hodd : r % 2 = 1 → n % 2 = 1) (J : Finset (Fin (n / 2))) :
    (0 : ZMod (n + 1)) ∉ S n r J := by
  simp only [S, Finset.mem_union, Finset.mem_image]
  rintro ((⟨j, _, e⟩ | ⟨j, _, e⟩) | ha)
  · have := j.isLt
    rw [cast_zero n _ (by omega)] at e
    omega
  · have := j.isLt
    rw [neg_eq_zero, cast_zero n _ (by omega)] at e
    omega
  · split_ifs at ha with hr
    · have hn := hodd hr
      rw [Finset.mem_singleton, eq_comm, cast_zero n _ (by omega)] at ha
      omega
    · simp at ha

theorem neg_mem (n r : ℕ) (hodd : r % 2 = 1 → n % 2 = 1) (J : Finset (Fin (n / 2)))
    (x : ZMod (n + 1)) (hx : x ∈ S n r J) : -x ∈ S n r J := by
  simp only [S, Finset.mem_union, Finset.mem_image] at hx ⊢
  rcases hx with ((⟨j, hj, e⟩ | ⟨j, hj, e⟩) | ha)
  · exact Or.inl (Or.inr ⟨j, hj, by rw [e]⟩)
  · exact Or.inl (Or.inl ⟨j, hj, by rw [← e, neg_neg]⟩)
  · right
    split_ifs at ha ⊢ with hr
    · rw [Finset.mem_singleton] at ha ⊢
      rw [ha]
      exact anti_neg n (hodd hr)
    · simp at ha

theorem card_S (n r : ℕ) (hodd : r % 2 = 1 → n % 2 = 1) (J : Finset (Fin (n / 2)))
    (hJ : J.card = r / 2) : (S n r J).card = r := by
  have inj1 : Function.Injective (fun j : Fin (n / 2) => (((j.val + 1 : ℕ)) : ZMod (n + 1))) := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    simp only at h
    rw [cast_inj n _ _ (by omega) (by omega)] at h
    exact Fin.ext (by omega)
  have inj2 : Function.Injective (fun j : Fin (n / 2) => -(((j.val + 1 : ℕ)) : ZMod (n + 1))) := by
    intro i j h
    simp only [neg_inj] at h
    exact inj1 h
  have d12 : Disjoint (J.image (fun j => (((j.val + 1 : ℕ)) : ZMod (n + 1))))
      (J.image (fun j => -(((j.val + 1 : ℕ)) : ZMod (n + 1)))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨i, _, rfl⟩ := hx
    obtain ⟨j, _, e⟩ := hx'
    have hi := i.isLt
    have hj := j.isLt
    exact sum_ne n (i.val + 1) (j.val + 1) (by omega) (by omega) e.symm
  unfold S
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint d12,
    Finset.card_image_of_injective _ inj1, Finset.card_image_of_injective _ inj2, hJ]
  · split_ifs with hr
    · simp; omega
    · simp; omega
  · split_ifs with hr
    · have hn := hodd hr
      rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_union, Finset.mem_image]
      rintro (⟨j, _, e⟩ | ⟨j, _, e⟩)
      · have := j.isLt
        rw [cast_inj n _ _ (by omega) (by omega)] at e
        omega
      · have := j.isLt
        apply sum_ne n (j.val + 1) ((n + 1) / 2) (by omega) (by omega)
        rw [← e, neg_neg]
    · exact Finset.disjoint_empty_right _

theorem S_inj (n r : ℕ) (hodd : r % 2 = 1 → n % 2 = 1) :
    Function.Injective (S n r) := by
  have key : ∀ (J : Finset (Fin (n / 2))) (j : Fin (n / 2)),
      ((((j.val + 1 : ℕ)) : ZMod (n + 1)) ∈ S n r J ↔ j ∈ J) := by
    intro J j
    have hj := j.isLt
    constructor
    · intro h
      simp only [S, Finset.mem_union, Finset.mem_image] at h
      rcases h with ((⟨i, hi, e⟩ | ⟨i, hi, e⟩) | ha)
      · have := i.isLt
        rw [cast_inj n _ _ (by omega) (by omega)] at e
        have : i = j := Fin.ext (by omega)
        rwa [← this]
      · have := i.isLt
        exact absurd e.symm (sum_ne n (j.val + 1) (i.val + 1) (by omega) (by omega))
      · split_ifs at ha with hr
        · have hn := hodd hr
          rw [Finset.mem_singleton, cast_inj n _ _ (by omega) (by omega)] at ha
          omega
        · simp at ha
    · intro h
      simp only [S, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl ⟨j, h, rfl⟩)
  intro J J' h
  ext j
  rw [← key J j, ← key J' j, h]

def graphOf (n : ℕ) (T : Finset (ZMod (n + 1))) (h0 : (0 : ZMod (n + 1)) ∉ T)
    (hneg : ∀ x ∈ T, -x ∈ T) : SimpleGraph (ZMod (n + 1)) where
  Adj u v := v - u ∈ T
  symm := ⟨fun u v h => by
    have := hneg _ h
    rwa [neg_sub] at this⟩
  loopless := ⟨fun u h => h0 (by simpa using h)⟩

theorem graphOf_adj (n : ℕ) (T : Finset (ZMod (n + 1))) (h0 : (0 : ZMod (n + 1)) ∉ T)
    (hneg : ∀ x ∈ T, -x ∈ T) (u v : ZMod (n + 1)) :
    (graphOf n T h0 hneg).Adj u v ↔ v - u ∈ T := Iff.rfl

theorem graphOf_ncard (n : ℕ) (T : Finset (ZMod (n + 1))) (h0 : (0 : ZMod (n + 1)) ∉ T)
    (hneg : ∀ x ∈ T, -x ∈ T) (v : ZMod (n + 1)) :
    ((graphOf n T h0 hneg).neighborSet v).ncard = T.card := by
  have : (graphOf n T h0 hneg).neighborSet v = (fun s => s + v) '' (T : Set (ZMod (n + 1))) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, graphOf_adj, Set.mem_image, Finset.mem_coe]
    constructor
    · intro h
      exact ⟨w - v, h, sub_add_cancel w v⟩
    · rintro ⟨s, hs, rfl⟩
      rwa [add_sub_cancel_right]
  rw [this, Set.ncard_image_of_injective _ (add_left_injective v), Set.ncard_coe_finset]

end MO265125P

open MO265125P in
theorem OMA.solution : type_of% @OMA.S_mo_265125.main := by
  intro n r
  haveI : Finite (SimpleGraph (ZMod (n + 1))) :=
    Finite.of_injective (fun G : SimpleGraph (ZMod (n + 1)) => G.Adj)
      (fun G H h => SimpleGraph.ext h)
  haveI : Finite (OMA.S_mo_265125.RegularGraphs n r) := by
    unfold OMA.S_mo_265125.RegularGraphs; infer_instance
  split_ifs with hc
  · exact Nat.zero_le _
  · have hodd : r % 2 = 1 → n % 2 = 1 := fun hr => by
      by_contra hn
      exact hc ⟨hr, by omega⟩
    let φ : (Finset.powersetCard (r / 2) (Finset.univ : Finset (Fin (n / 2)))) →
        OMA.S_mo_265125.RegularGraphs n r := fun J =>
      ⟨graphOf n (S n r J.1) (zero_not_mem n r hodd J.1) (neg_mem n r hodd J.1), fun v => by
        rw [graphOf_ncard]
        exact card_S n r hodd J.1 (Finset.mem_powersetCard.mp J.2).2⟩
    have hφ : Function.Injective φ := by
      intro J J' h
      have h1 := congrArg Subtype.val h
      have h2 : S n r J.1 = S n r J'.1 := by
        ext x
        have := congrArg (fun G : SimpleGraph (ZMod (n + 1)) => G.Adj 0 x) h1
        simp only [φ, graphOf_adj, sub_zero] at this
        exact Iff.of_eq this
      exact Subtype.ext (S_inj n r hodd h2)
    have := Nat.card_le_card_of_injective φ hφ
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin] at this
    exact this
