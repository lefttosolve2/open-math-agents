import OMAStatements.S_mo_491610
import Mathlib

-- Problem mo-491610: yes for q = 3, m = 3, n = 3, k = 2, with the nine-point cap
-- A = {000, 200, 020, 220, 101, 011, 211, 121, 112} of 𝔽_3^3 given in the answer on
-- MathOverflow. Three distinct points of 𝔽_3^3 are collinear exactly when they sum to zero,
-- so both conditions become a finite check.

open OMA.S_mo_491610

namespace OMA.P_mo_491610

abbrev V := Fin 3 → ZMod 3

lemma key (x y : ZMod 3) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) : x + y = 0 := by
  revert x y; decide

lemma three_eq : (3 : ZMod 3) = 0 := by decide

lemma collinear_iff (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Collinear (ZMod 3) ({a, b, c} : Set V) ↔ a + b + c = 0 := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv b (by simp)
    obtain ⟨t, ht⟩ := hv c (by simp)
    rw [vadd_eq_add] at hr ht
    have hr0 : r ≠ 0 := by
      rintro rfl; apply hab; rw [hr]; simp
    have ht0 : t ≠ 0 := by
      rintro rfl; apply hac; rw [ht]; simp
    have hrt : r ≠ t := by
      rintro rfl; apply hbc; rw [hr, ht]
    have hk := key r t hr0 ht0 hrt
    rw [hr, ht]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination (v i) * hk + (a i) * three_eq
  · intro h
    refine ⟨b - a, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨2, ?_⟩
      rw [vadd_eq_add]
      ext i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      linear_combination hi - (b i) * three_eq

lemma three_V : (3 : V) = 0 := by
  ext i
  simp only [Pi.ofNat_apply, Pi.zero_apply]
  exact three_eq

/-- For a three-point set, collinearity is the closure condition `-(x + y) ∈ S`. -/
def Q (S : Finset V) : Prop := ∀ u ∈ S, ∀ w ∈ S, u ≠ w → -(u + w) ∈ S

instance (S : Finset V) : Decidable (Q S) := by unfold Q; infer_instance

lemma Q_iff (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Q {a, b, c} ↔ a + b + c = 0 := by
  constructor
  · intro h
    have hm := h a (by simp) b (by simp) hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with e | e | e
    · exact absurd (by linear_combination (-1 : V) * e - a * three_V : b = a) (Ne.symm hab)
    · exact absurd (by linear_combination (-1 : V) * e - b * three_V : a = b) hab
    · linear_combination (-1 : V) * e
  · intro h u hu w hw huw
    have e1 : -(a + b) = c := by linear_combination (-1 : V) * h
    have e2 : -(b + a) = c := by linear_combination (-1 : V) * h
    have e3 : -(a + c) = b := by linear_combination (-1 : V) * h
    have e4 : -(c + a) = b := by linear_combination (-1 : V) * h
    have e5 : -(b + c) = a := by linear_combination (-1 : V) * h
    have e6 : -(c + b) = a := by linear_combination (-1 : V) * h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first
      | exact absurd rfl huw
      | simp [e1, e2, e3, e4, e5, e6]

lemma inFlat_iff (S : Finset V) (hS : S.card = 3) : InFlat S (3 - 2) ↔ Q S := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hS
  have h : InFlat ({a, b, c} : Finset V) (3 - 2) ↔ Collinear (ZMod 3) ({a, b, c} : Set V) := by
    unfold InFlat Collinear
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    norm_num
  rw [h, collinear_iff a b c hab hac hbc, Q_iff a b c hab hac hbc]

def A : Finset V :=
  {![0, 0, 0], ![2, 0, 0], ![0, 2, 0], ![2, 2, 0], ![1, 0, 1], ![0, 1, 1], ![2, 1, 1],
    ![1, 2, 1], ![1, 1, 2]}

lemma check_general :
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0 := by
  decide +kernel

lemma check_mult :
    ∀ x y z : ZMod 3, (![x, y, z] : V) ∉ A →
      (((insert (![x, y, z] : V) A).powersetCard 3).filter Q).card = 2 := by
  unfold Q
  decide +kernel

lemma vec_eq (w : V) : w = ![w 0, w 1, w 2] := by
  ext j
  fin_cases j <;> rfl

end OMA.P_mo_491610

open OMA.P_mo_491610 in
theorem OMA.solution : type_of% @OMA.S_mo_491610.main := by
  refine ⟨3, 3, 3, 2, A, Nat.prime_three, by norm_num, le_rfl, by norm_num, ?_,
    ⟨![1, 0, 0], by decide +kernel⟩, by norm_num, ?_⟩
  · refine ⟨by decide +kernel, fun S hS hc => ?_⟩
    rw [inFlat_iff S hc]
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    rw [Q_iff a b c hab hac hbc]
    exact check_general a (hS (by simp)) b (hS (by simp)) c (hS (by simp)) hab hac hbc
  · intro p hp
    unfold mult
    have hc := check_mult (p 0) (p 1) (p 2) (by rwa [← vec_eq p])
    rw [← vec_eq p, Finset.powersetCard_eq_filter, Finset.filter_filter] at hc
    classical
    refine Eq.trans (congrArg Finset.card (Finset.filter_congr ?_)) hc
    intro S _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (inFlat_iff S h1).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (inFlat_iff S h1).2 h2⟩
