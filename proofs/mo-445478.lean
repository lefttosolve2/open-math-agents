import OMAStatements.S_mo_445478

namespace OMA.Mo445478

variable {L : Type*} [Order.Frame L]

private def closedNucleus (a : L) : Nucleus L where
  toFun x := a ⊔ x
  map_inf' x y := sup_inf_left a x y
  idempotent' x := by simp
  le_apply' _ := le_sup_right

private def openNucleus (a : L) : Nucleus L where
  toFun x := a ⇨ x
  map_inf' x y := himp_inf_distrib a x y
  idempotent' x := by rw [himp_himp, inf_idem]
  le_apply' _ := le_himp

private theorem closed_open_complements (a : L) :
    IsCompl (closedNucleus a) (openNucleus a) := by
  apply IsCompl.of_eq
  · apply Nucleus.ext
    intro x
    change (a ⊔ x) ⊓ (a ⇨ x) = x
    rw [inf_comm (a ⊔ x), inf_sup_left, inf_comm (a ⇨ x) a, inf_himp]
    rw [inf_eq_right.mpr (le_himp : x ≤ a ⇨ x), sup_eq_right.mpr inf_le_right]
  · apply eq_top_iff.mpr
    intro x
    change ⊤ ≤ (closedNucleus a ⊔ openNucleus a) x
    let u := closedNucleus a ⊔ openNucleus a
    have ha : a ≤ u x := le_sup_left.trans ((show closedNucleus a ≤ u from le_sup_left) x)
    have ht : (⊤ : L) ≤ u (u x) := calc
      ⊤ = a ⇨ u x := (himp_eq_top_iff.mpr ha).symm
      _ ≤ u (u x) := (show openNucleus a ≤ u from le_sup_right) (u x)
    exact ht.trans_eq (u.idempotent x)

private theorem slice_complemented (a b : L) :
    ∃ l, IsCompl (closedNucleus b ⊓ openNucleus a) l := by
  let c := closedNucleus b
  let o := openNucleus a
  have hc := closed_open_complements b
  have ho := (closed_open_complements a).symm
  refine ⟨cᶜ ⊔ oᶜ, IsCompl.of_eq ?_ ?_⟩
  · rw [inf_sup_left]
    apply sup_eq_bot_iff.mpr
    exact ⟨disjoint_iff_inf_le.mp (disjoint_compl_right.mono_left inf_le_left) |>.antisymm bot_le,
      disjoint_iff_inf_le.mp (disjoint_compl_right.mono_left inf_le_right) |>.antisymm bot_le⟩
  · rw [sup_comm, sup_inf_left]
    have hc' : c ⊔ cᶜ = ⊤ := by rw [hc.compl_eq]; exact hc.sup_eq_top
    have ho' : o ⊔ oᶜ = ⊤ := by rw [ho.compl_eq]; exact ho.sup_eq_top
    apply eq_top_iff.mpr
    apply le_inf
    · rw [← hc']
      exact sup_le le_sup_right (le_sup_left.trans le_sup_left)
    · rw [← ho']
      exact sup_le le_sup_right (le_sup_right.trans le_sup_left)

-- Each nucleus is bounded above by any common upper bound of its complemented slices.
private theorem le_of_complemented_below {n m : Nucleus L}
    (h : ∀ p : Nucleus L, p ≤ n → (∃ q, IsCompl p q) → p ≤ m) : n ≤ m := by
  intro a
  let p := closedNucleus (n a) ⊓ openNucleus a
  have hp : p ≤ n := by
    intro x
    change (n a ⊔ x) ⊓ (a ⇨ x) ≤ n x
    rw [inf_comm (n a ⊔ x), inf_sup_left]
    apply sup_le
    · rw [inf_comm]
      calc
        n a ⊓ (a ⇨ x) ≤ n a ⊓ n (a ⇨ x) := inf_le_inf_left _ n.le_apply
        _ = n (a ⊓ (a ⇨ x)) := n.map_inf.symm
        _ ≤ n x := n.monotone inf_himp_le
    · exact inf_le_right.trans n.le_apply
  calc
    n a = p a := by change n a = (n a ⊔ a) ⊓ (a ⇨ a); simp [sup_eq_left.mpr n.le_apply]
    _ ≤ m a := (h p hp (slice_complemented a (n a))) a

end OMA.Mo445478

open OMA.Mo445478 in
theorem OMA.solution : type_of% @OMA.S_mo_445478.main := by
  intro L _ j
  let s : Set (Nucleus L) := {k | j ≤ k ∧ ∃ l, IsCompl k l}
  change Heyting.IsRegular j ↔ j = sInf s
  have hj : j ≤ sInf s := le_sInf fun _ hk => hk.1
  constructor
  · intro hr
    refine hj.antisymm (le_trans ?_ hr.eq.le)
    apply le_compl_comm.mpr
    apply le_of_complemented_below
    rintro p hp ⟨q, hq⟩
    apply le_compl_comm.mp
    have hUpper : j ≤ pᶜ := le_compl_comm.mp hp
    have hqs : q ∈ s := ⟨hUpper.trans_eq hq.compl_eq, ⟨p, hq.symm⟩⟩
    rw [hq.compl_eq]
    exact sInf_le hqs
  · intro he
    change jᶜᶜ = j
    refine le_antisymm (le_trans ?_ he.symm.le) le_compl_compl
    apply le_sInf
    rintro k ⟨hk, l, hl⟩
    calc
      jᶜᶜ ≤ kᶜᶜ := compl_anti (compl_anti hk)
      _ = k := by rw [hl.compl_eq, ← hl.eq_compl]


