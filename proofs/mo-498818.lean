import OMAStatements.S_mo_498818
import Mathlib

open OMA.S_mo_498818

theorem OMA.card_sup_dvd498818 {G : Type} [Group G] [Finite G] (K L : Subgroup G) [K.Normal] :
    Nat.card (K ⊔ L : Subgroup G) ∣ Nat.card K * Nat.card L := by
  have h1 := Subgroup.card_mul_index (K.subgroupOf (K ⊔ L))
  have h2 : Nat.card (K.subgroupOf (K ⊔ L)) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv
  have h3 : (K.subgroupOf (K ⊔ L)).index = K.relIndex L := by
    rw [← Subgroup.relIndex_sup_left]
    rfl
  rw [← h1, h2, h3]
  exact Nat.mul_dvd_mul_left _ (Subgroup.relIndex_dvd_card K L)

theorem OMA.val_sup498818 {G : Type} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (K L : Subgroup G) [K.Normal] :
    padicValNat p (Nat.card (K ⊔ L : Subgroup G)) ≤ padicValNat p (Nat.card K) + padicValNat p (Nat.card L) := by
  have := Fact.mk hp
  have hK : Nat.card K ≠ 0 := Nat.card_pos.ne'
  have hL : Nat.card L ≠ 0 := Nat.card_pos.ne'
  have hKL : Nat.card K * Nat.card L ≠ 0 := Nat.mul_ne_zero hK hL
  rw [← padicValNat.mul hK hL]
  have hd := OMA.card_sup_dvd498818 K L
  have h1 : p ^ padicValNat p (Nat.card (K ⊔ L : Subgroup G)) ∣ Nat.card K * Nat.card L :=
    (pow_padicValNat_dvd).trans hd
  exact (padicValNat_dvd_iff_le hKL).mp h1

theorem OMA.solution : type_of% @OMA.S_mo_498818.main := by
  intro G _ _ p hp a b c
  constructor
  · -- conjugation distance
    rcases Set.eq_empty_or_nonempty {k | ∃ H : Subgroup G, H.Normal ∧ (∃ h ∈ H, h⁻¹ * a * h = b) ∧
        k = (padicValNat p (Nat.card H) : ℕ∞)} with h0 | hne
    · have : dc p a b = ⊤ := by
        unfold dc
        rw [h0, sInf_empty]
      rw [this, top_add]
      exact le_top
    rcases Set.eq_empty_or_nonempty {k | ∃ H : Subgroup G, H.Normal ∧ (∃ h ∈ H, h⁻¹ * b * h = c) ∧
        k = (padicValNat p (Nat.card H) : ℕ∞)} with h0' | hne'
    · have : dc p b c = ⊤ := by
        unfold dc
        rw [h0', sInf_empty]
      rw [this, add_top]
      exact le_top
    obtain ⟨K, hKn, ⟨h, hh, hab⟩, hk⟩ := csInf_mem hne
    obtain ⟨L, hLn, ⟨l, hl, hbc⟩, hl'⟩ := csInf_mem hne'
    have e1 : dc p a b = (padicValNat p (Nat.card K) : ℕ∞) := hk
    have e2 : dc p b c = (padicValNat p (Nat.card L) : ℕ∞) := hl'
    rw [e1, e2]
    have hmem : ((padicValNat p (Nat.card (K ⊔ L : Subgroup G)) : ℕ) : ℕ∞) ∈
        {k | ∃ H : Subgroup G, H.Normal ∧ (∃ h ∈ H, h⁻¹ * a * h = c) ∧
          k = (padicValNat p (Nat.card H) : ℕ∞)} := by
      refine ⟨K ⊔ L, Subgroup.sup_normal K L, ⟨h * l, ?_, ?_⟩, rfl⟩
      · exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hl)
      · rw [← hbc, ← hab]
        group
    calc dc p a c ≤ ((padicValNat p (Nat.card (K ⊔ L : Subgroup G)) : ℕ) : ℕ∞) := sInf_le hmem
      _ ≤ ((padicValNat p (Nat.card K) + padicValNat p (Nat.card L) : ℕ) : ℕ∞) := by
          exact_mod_cast OMA.val_sup498818 p hp K L
      _ = _ := by push_cast; rfl
  · -- translation distance
    have hne : {k | ∃ H : Subgroup G, H.Normal ∧ a * b⁻¹ ∈ H ∧
        k = (padicValNat p (Nat.card H) : ℕ∞)}.Nonempty :=
      ⟨_, ⊤, inferInstance, Subgroup.mem_top _, rfl⟩
    have hne' : {k | ∃ H : Subgroup G, H.Normal ∧ b * c⁻¹ ∈ H ∧
        k = (padicValNat p (Nat.card H) : ℕ∞)}.Nonempty :=
      ⟨_, ⊤, inferInstance, Subgroup.mem_top _, rfl⟩
    obtain ⟨K, hKn, hab, hk⟩ := csInf_mem hne
    obtain ⟨L, hLn, hbc, hl'⟩ := csInf_mem hne'
    have e1 : dt p a b = (padicValNat p (Nat.card K) : ℕ∞) := hk
    have e2 : dt p b c = (padicValNat p (Nat.card L) : ℕ∞) := hl'
    rw [e1, e2]
    have hmem : ((padicValNat p (Nat.card (K ⊔ L : Subgroup G)) : ℕ) : ℕ∞) ∈
        {k | ∃ H : Subgroup G, H.Normal ∧ a * c⁻¹ ∈ H ∧
          k = (padicValNat p (Nat.card H) : ℕ∞)} := by
      refine ⟨K ⊔ L, Subgroup.sup_normal K L, ?_, rfl⟩
      have : a * c⁻¹ = (a * b⁻¹) * (b * c⁻¹) := by group
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hab) (Subgroup.mem_sup_right hbc)
    calc dt p a c ≤ ((padicValNat p (Nat.card (K ⊔ L : Subgroup G)) : ℕ) : ℕ∞) := sInf_le hmem
      _ ≤ ((padicValNat p (Nat.card K) + padicValNat p (Nat.card L) : ℕ) : ℕ∞) := by
          exact_mod_cast OMA.val_sup498818 p hp K L
      _ = _ := by push_cast; rfl
