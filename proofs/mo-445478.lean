import OMAStatements.S_mo_445478
import Mathlib

section
variable {L : Type*} [Order.Frame L]

def OMA.kk (a b : L) : Nucleus L where
  toFun z := b ⇨ (a ⊔ z)
  map_inf' z w := by
    show b ⇨ (a ⊔ z ⊓ w) = (b ⇨ (a ⊔ z)) ⊓ (b ⇨ (a ⊔ w))
    rw [sup_inf_left, himp_inf_distrib]
  idempotent' z := by
    show b ⇨ (a ⊔ (b ⇨ (a ⊔ z))) ≤ b ⇨ (a ⊔ z)
    rw [le_himp_iff, himp_inf_self, inf_sup_right, himp_inf_self]
    exact sup_le (inf_le_of_left_le le_sup_left) inf_le_left
  le_apply' z := le_himp_iff.2 (inf_le_of_left_le le_sup_right)

def OMA.ll (a b : L) : Nucleus L where
  toFun z := (a ⇨ z) ⊓ (b ⊔ z)
  map_inf' z w := by
    show (a ⇨ z ⊓ w) ⊓ (b ⊔ z ⊓ w) = (a ⇨ z) ⊓ (b ⊔ z) ⊓ ((a ⇨ w) ⊓ (b ⊔ w))
    rw [himp_inf_distrib, sup_inf_left, inf_inf_inf_comm]
  idempotent' z := by
    show (a ⇨ (a ⇨ z) ⊓ (b ⊔ z)) ⊓ (b ⊔ (a ⇨ z) ⊓ (b ⊔ z)) ≤ (a ⇨ z) ⊓ (b ⊔ z)
    refine le_inf (inf_le_of_left_le ?_) (inf_le_of_right_le ?_)
    · rw [himp_inf_distrib, himp_idem]
      exact inf_le_left
    · exact sup_le le_sup_left inf_le_right
  le_apply' z := le_inf (le_himp_iff.2 inf_le_left) le_sup_right

lemma OMA.kl_compl (a b : L) : IsCompl (OMA.kk a b) (OMA.ll a b) := by
  constructor
  · rw [disjoint_iff_inf_le]
    refine Nucleus.coe_le_coe.1 fun z => ?_
    show (b ⇨ (a ⊔ z)) ⊓ ((a ⇨ z) ⊓ (b ⊔ z)) ≤ z
    rw [← inf_assoc, inf_sup_left]
    refine sup_le ?_ inf_le_right
    calc (b ⇨ a ⊔ z) ⊓ (a ⇨ z) ⊓ b = ((b ⇨ a ⊔ z) ⊓ b) ⊓ (a ⇨ z) := inf_right_comm _ _ _
      _ = (a ⊔ z) ⊓ b ⊓ (a ⇨ z) := by rw [himp_inf_self]
      _ ≤ (a ⊔ z) ⊓ (a ⇨ z) := inf_le_inf_right _ inf_le_left
      _ = a ⊓ (a ⇨ z) ⊔ z ⊓ (a ⇨ z) := inf_sup_right _ _ _
      _ ≤ z := sup_le inf_himp_le inf_le_left
  · intro m hk hl
    have hk' : ∀ z, b ⇨ (a ⊔ z) ≤ m z := fun z => hk z
    have hl' : ∀ z, (a ⇨ z) ⊓ (b ⊔ z) ≤ m z := fun z => hl z
    have ha : a ≤ m ⊥ := le_trans (le_himp_iff.2 (inf_le_of_left_le le_sup_left)) (hk' ⊥)
    have hb : b ≤ m ⊥ := by
      have h1 := hl' (m ⊥)
      rw [m.idempotent] at h1
      exact le_trans (le_inf (le_himp_iff.2 (inf_le_of_right_le ha)) le_sup_left) h1
    have htop : ⊤ ≤ m ⊥ := by
      have h2 := hk' (m ⊥)
      rw [m.idempotent] at h2
      exact le_trans (le_himp_iff.2 (inf_le_of_right_le (le_sup_of_le_right hb))) h2
    refine Nucleus.coe_le_coe.1 fun z => ?_
    show ⊤ ≤ m z
    exact htop.trans (m.monotone bot_le)

end

theorem OMA.solution : type_of% @OMA.S_mo_445478.main := by
  intro L _ j
  constructor
  · intro hreg
    have hreg' : jᶜᶜ = j := hreg
    have hjn : ∀ w, j w ⊓ jᶜ w = w := fun w =>
      show (j ⊓ jᶜ) w = (⊥ : Nucleus L) w by rw [inf_compl_self]
    apply le_antisymm
    · exact le_sInf fun k hk => hk.1
    · have hd : sInf {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l} ≤ jᶜᶜ := by
        rw [le_compl_iff_disjoint_right, disjoint_iff_inf_le]
        refine Nucleus.coe_le_coe.1 fun x => ?_
        have hmem : OMA.kk x (jᶜ x) ∈ {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l} := by
          refine ⟨Nucleus.coe_le_coe.1 fun z => ?_, OMA.ll x (jᶜ x), OMA.kl_compl x (jᶜ x)⟩
          show j z ≤ jᶜ x ⇨ (x ⊔ z)
          rw [le_himp_iff]
          calc j z ⊓ jᶜ x ≤ j (x ⊔ z) ⊓ jᶜ (x ⊔ z) :=
                inf_le_inf (j.monotone le_sup_right) ((jᶜ).monotone le_sup_left)
            _ = x ⊔ z := hjn _
        have h1 : sInf {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l} ≤ OMA.kk x (jᶜ x) :=
          sInf_le hmem
        have h2 : (sInf {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l}) x ≤ jᶜ x ⇨ (x ⊔ x) := h1 x
        show (sInf {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l}) x ⊓ jᶜ x ≤ x
        calc _ ≤ (jᶜ x ⇨ (x ⊔ x)) ⊓ jᶜ x := inf_le_inf_right _ h2
          _ ≤ x ⊔ x := himp_inf_le
          _ = x := sup_idem x
      rwa [hreg'] at hd
  · intro h
    have key : (sInf {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l})ᶜᶜ =
        sInf {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l} := by
      apply le_antisymm _ le_compl_compl
      apply le_sInf
      rintro k ⟨hjk, l, hl⟩
      have hk : kᶜᶜ = k := by rw [hl.compl_eq, hl.symm.compl_eq]
      rw [← hk]
      exact compl_le_compl (compl_le_compl (sInf_le ⟨hjk, l, hl⟩))
    rw [← h] at key
    exact key
