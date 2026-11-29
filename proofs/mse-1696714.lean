import OMAStatements.S_mse_1696714
import Mathlib

/-!
Counterexample of order 96 (found with GAP, then checked here by `decide`):
`G₁ = C₂ × D₄ × D₃` has `|G₁'| = 6` and `|Z(G₁)| = 4`, while
`G₂ = C₃ × D₁₆` has `|G₂'| = 8` and `|Z(G₂)| = 6`.
-/

namespace MSE1696714

open DihedralGroup

abbrev G₁ := Multiplicative (ZMod 2) × DihedralGroup 4 × DihedralGroup 3
abbrev G₂ := Multiplicative (ZMod 3) × DihedralGroup 16

lemma card_le_of_mem {G : Type} [Group G] [Fintype G] (H : Subgroup G) (S : Finset G)
    (h : ∀ x ∈ H, x ∈ S) : Nat.card H ≤ S.card := by
  show Nat.card ((H : Set G)) ≤ S.card
  rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun x hx => h x hx) (Finset.finite_toSet S)

lemma le_card_of_mem {G : Type} [Group G] [Fintype G] (H : Subgroup G) (S : Finset G)
    (h : ∀ x ∈ S, x ∈ H) : S.card ≤ Nat.card H := by
  show S.card ≤ Nat.card ((H : Set G))
  rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun x hx => h x hx) (Set.toFinite _)

def A₁ : Finset (DihedralGroup 4) := {r 0, r 2}
def B₁ : Finset (DihedralGroup 3) := {r 0, r 1, r 2}
def S₁ : Finset G₁ := ({1} : Finset (Multiplicative (ZMod 2))) ×ˢ (A₁ ×ˢ B₁)

lemma A₁_comm : ∀ g h : DihedralGroup 4, g * h * g⁻¹ * h⁻¹ ∈ A₁ := by decide
lemma B₁_comm : ∀ g h : DihedralGroup 3, g * h * g⁻¹ * h⁻¹ ∈ B₁ := by decide
lemma C_comm : ∀ g h : Multiplicative (ZMod 2), g * h * g⁻¹ * h⁻¹ = 1 := by decide

def Z₁ : Finset G₁ := {(1, r 0, r 0), (1, r 2, r 0), (Multiplicative.ofAdd 1, r 0, r 0),
  (Multiplicative.ofAdd 1, r 2, r 0)}

def Z₂ : Finset G₂ := {(1, r 0), (1, r 8), (Multiplicative.ofAdd 1, r 0),
  (Multiplicative.ofAdd 1, r 8), (Multiplicative.ofAdd 2, r 0), (Multiplicative.ofAdd 2, r 8)}

def c₂ (k : ZMod 16) : G₂ :=
  ((1 : Multiplicative (ZMod 3)), r k) * (1, sr 0) * ((1 : Multiplicative (ZMod 3)), r k)⁻¹ *
    (1, sr 0)⁻¹

def C₂ : Finset G₂ := Finset.univ.image c₂

lemma S₁_mul : ∀ a ∈ S₁, ∀ b ∈ S₁, a * b ∈ S₁ := by decide
lemma S₁_inv : ∀ a ∈ S₁, a⁻¹ ∈ S₁ := by decide
lemma S₁_one : (1 : G₁) ∈ S₁ := by decide
lemma S₁_comm (g h : G₁) : g * h * g⁻¹ * h⁻¹ ∈ S₁ := by
  simp only [S₁, Finset.mem_product, Finset.mem_singleton, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_inv, Prod.snd_inv]
  exact ⟨C_comm _ _, A₁_comm _ _, B₁_comm _ _⟩
set_option maxRecDepth 100000 in
lemma Z₁_spec : ∀ z : G₁, (∀ g : G₁, g * z = z * g) → z ∈ Z₁ := by decide
set_option maxRecDepth 100000 in
lemma Z₂_spec : ∀ z ∈ Z₂, ∀ g : G₂, g * z = z * g := by decide
lemma card_S₁ : S₁.card = 6 := by decide
lemma card_Z₁ : Z₁.card = 4 := by decide
lemma card_Z₂ : Z₂.card = 6 := by decide
lemma card_C₂ : C₂.card = 8 := by decide

def N₁ : Subgroup G₁ where
  carrier := {x | x ∈ S₁}
  mul_mem' {a b} ha hb := S₁_mul a ha b hb
  one_mem' := S₁_one
  inv_mem' {a} ha := S₁_inv a ha

lemma comm₁_le : Nat.card (commutator G₁) ≤ 6 := by
  have hle : commutator G₁ ≤ N₁ := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    rw [commutatorElement_def]
    exact S₁_comm g h
  exact (card_le_of_mem _ _ fun x hx => hle hx).trans card_S₁.le

lemma comm₂_ge : 8 ≤ Nat.card (commutator G₂) := by
  refine card_C₂.symm.le.trans (le_card_of_mem _ _ fun x hx => ?_)
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
  rw [commutator_def, c₂, ← commutatorElement_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma center₁_le : Nat.card (Subgroup.center G₁) ≤ 4 := by
  exact (card_le_of_mem _ _ fun z hz => Z₁_spec z fun g => (Subgroup.mem_center_iff.1 hz g)).trans
    card_Z₁.le

lemma center₂_ge : 6 ≤ Nat.card (Subgroup.center G₂) := by
  exact card_Z₂.symm.le.trans (le_card_of_mem _ _ fun z hz => Subgroup.mem_center_iff.2 (Z₂_spec z hz))

lemma card_eq : Nat.card G₁ = Nat.card G₂ := by
  simp only [Nat.card_eq_fintype_card]; rfl

end MSE1696714

open MSE1696714 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_1696714.main) := by
  intro h
  have := h G₁ G₂ card_eq (by have := comm₁_le; have := comm₂_ge; omega)
  have := center₁_le
  have := center₂_ge
  omega
