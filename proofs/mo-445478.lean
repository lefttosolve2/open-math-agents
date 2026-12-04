import OMAStatements.S_mo_445478

namespace OMA.X_mo_445478

variable {L : Type*} [Order.Frame L]

def cl (b : L) : Nucleus L where
  toFun x := b ⊔ x
  map_inf' x y := sup_inf_left b x y
  idempotent' x := le_of_eq (by rw [← sup_assoc, sup_idem])
  le_apply' _ := le_sup_right

def op (a : L) : Nucleus L where
  toFun x := a ⇨ x
  map_inf' x y := himp_inf_distrib a x y
  idempotent' _ := le_of_eq himp_idem
  le_apply' _ := le_himp

theorem cl_apply (b x : L) : cl b x = b ⊔ x := rfl
theorem op_apply (a x : L) : op a x = a ⇨ x := rfl

theorem isCompl_cl_op (b : L) : IsCompl (cl b) (op b) := by
  refine IsCompl.of_eq ?_ ?_
  · ext x
    rw [Nucleus.inf_apply, cl_apply, op_apply, Nucleus.bot_apply]
    apply le_antisymm
    · calc (b ⊔ x) ⊓ (b ⇨ x) = (b ⊓ (b ⇨ x)) ⊔ (x ⊓ (b ⇨ x)) := inf_sup_right _ _ _
        _ ≤ x := sup_le (by rw [inf_himp]; exact inf_le_right) inf_le_left
    · exact le_inf le_sup_right le_himp
  · apply top_unique
    rw [← Nucleus.coe_le_coe]
    intro x
    set N := cl b ⊔ op b
    have h1 : cl b ≤ N := le_sup_left
    have h2 : op b ≤ N := le_sup_right
    have hb : b ≤ N x := le_trans le_sup_left (h1 x)
    have h3 : op b (N x) ≤ N (N x) := h2 (N x)
    rw [op_apply, himp_eq_top_iff.2 hb, N.idempotent] at h3
    simpa using h3

theorem lc_le (m : Nucleus L) (a : L) : cl (m a) ⊓ op a ≤ m := by
  rw [← Nucleus.coe_le_coe]
  intro x
  rw [Nucleus.coe_inf, Pi.inf_apply, cl_apply, op_apply]
  calc (m a ⊔ x) ⊓ (a ⇨ x) ≤ (m a ⊔ x) ⊓ (m a ⇨ m x) :=
        inf_le_inf_left _ (le_himp_iff.2 (calc
          (a ⇨ x) ⊓ m a ≤ m (a ⇨ x) ⊓ m a := inf_le_inf_right _ m.le_apply
          _ = m ((a ⇨ x) ⊓ a) := m.map_inf.symm
          _ ≤ m x := m.monotone himp_inf_le))
    _ = (m a ⊓ (m a ⇨ m x)) ⊔ (x ⊓ (m a ⇨ m x)) := inf_sup_right _ _ _
    _ ≤ m x := sup_le (by rw [inf_himp]; exact inf_le_right) (inf_le_left.trans m.le_apply)

theorem le_iSup_lc (m : Nucleus L) : m ≤ ⨆ a, cl (m a) ⊓ op a := by
  rw [← Nucleus.coe_le_coe]
  intro x
  have h : cl (m x) ⊓ op x ≤ ⨆ a, cl (m a) ⊓ op a := le_iSup (fun a => cl (m a) ⊓ op a) x
  calc m x = (cl (m x) ⊓ op x) x := by
        rw [Nucleus.inf_apply, cl_apply, op_apply, himp_self, inf_top_eq,
          sup_eq_left.2 m.le_apply]
    _ ≤ _ := h x

theorem compl_iSup' {ι : Type*} (f : ι → Nucleus L) : (⨆ i, f i)ᶜ = ⨅ i, (f i)ᶜ := by
  simp only [← himp_bot, iSup_himp_eq]

theorem main' : ∀ (L : Type*) [Order.Frame L] (j : Nucleus L),
    Heyting.IsRegular j ↔ j = sInf {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l} := by
  intro L _ j
  constructor
  · intro hj
    apply le_antisymm
    · exact le_sInf fun k hk => hk.1
    · set m := jᶜ with hm
      have hjm : j = mᶜ := hj.symm
      have hS : ∀ a, (cl (m a) ⊓ op a)ᶜ ∈ {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l} := by
        intro a
        have hc : IsCompl (cl (m a) ⊓ op a) (op (m a) ⊔ cl a) :=
          (isCompl_cl_op (m a)).inf_sup (isCompl_cl_op a).symm
        refine ⟨?_, ⟨cl (m a) ⊓ op a, ?_⟩⟩
        · rw [hjm]; exact compl_le_compl (lc_le m a)
        · rw [hc.compl_eq]; exact hc.symm
      calc sInf {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l} ≤ ⨅ a, (cl (m a) ⊓ op a)ᶜ :=
            le_iInf fun a => sInf_le (hS a)
        _ = (⨆ a, cl (m a) ⊓ op a)ᶜ := (compl_iSup' _).symm
        _ ≤ mᶜ := compl_le_compl (le_iSup_lc m)
        _ = j := hjm.symm
  · intro h
    show jᶜᶜ = j
    apply le_antisymm
    · conv_rhs => rw [h]
      refine le_sInf fun k hk => ?_
      obtain ⟨hjk, l, hkl⟩ := hk
      calc jᶜᶜ ≤ kᶜᶜ := compl_le_compl (compl_le_compl hjk)
        _ = k := by rw [hkl.compl_eq, hkl.symm.compl_eq]
    · exact le_compl_compl

end OMA.X_mo_445478

theorem OMA.solution : type_of% @OMA.S_mo_445478.main := by
  exact OMA.X_mo_445478.main'
