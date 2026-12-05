import OMAReductions.R_Erdos597_erdos_597_variants_baumgartner_R1

-- Step Erdos597.erdos_597.variants.baumgartner.R1.H3: hypothesis H3 of reduction Erdos597.erdos_597.variants.baumgartner.R1
-- Credit: @markgoho
-- Every countable family of uncountable subsets of omega_1 admits an injection of N x omega_1 into
-- omega_1 that sends the i-th fibre into the i-th set, above a given countable sequence.

open Cardinal Ordinal Set

namespace OMA.Proof_Erdos597_baumgartner_R1_H3

abbrev W : Type := (ω_ 1 : Ordinal.{0}).ToType

theorem countable_Iio (b : W) : (Set.Iio b).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable]
  have h1 : (Ordinal.typein (α := W) (· < ·) b) < ω_ 1 := Ordinal.typein_lt_self b
  have h2 : (Ordinal.typein (α := W) (· < ·) b).card < ℵ_ 1 := by
    rw [← Cardinal.lt_ord, Cardinal.ord_aleph]; exact h1
  have h3 : #(Set.Iio b) = (Ordinal.typein (α := W) (· < ·) b).card := rfl
  rw [h3]
  rw [← Cardinal.succ_aleph0] at h2
  exact Order.lt_succ_iff.mp h2

theorem not_countable_univ : ¬ (Set.univ : Set W).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_univ, Cardinal.mk_toType, Ordinal.card_omega,
    ← Cardinal.succ_aleph0]
  exact not_le.mpr (Order.lt_succ ℵ₀)

theorem inj_prod : Nonempty (ℕ × W ↪ W) := by
  rw [← Cardinal.le_def]
  have hW : #W = ℵ_ 1 := by rw [Cardinal.mk_toType, Ordinal.card_omega]
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat, hW]
  exact (Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_aleph 1)).le

theorem range_bounded (r : ℕ → W) : ∃ b, ∀ i, r i < b := by
  by_contra h
  push Not at h
  apply not_countable_univ
  have hsub : (Set.univ : Set W) ⊆ ⋃ i, Set.Iic (r i) := fun b _ => by
    obtain ⟨i, hi⟩ := h b
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun i => ?_)
  have hI : Set.Iic (r i) = insert (r i) (Set.Iio (r i)) := by
    ext y
    simp [le_iff_eq_or_lt]
  rw [hI]
  exact (countable_Iio _).insert _

theorem fresh {T E : Set W} (hT : ¬ T.Countable) (hE : E.Countable) : (T \ E).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  exact hT (hE.mono h)

theorem main (r : ℕ ↪ W) (S : ℕ → Set W) (hS : ∀ i, ¬ (S i).Countable) :
    ∃ c : (ℕ × W) ↪ W, (∀ i x, c (i,x) ∈ S i) ∧ ∀ i j x, r i < c (j,x) := by
  classical
  obtain ⟨b, hb⟩ := range_bounded r
  obtain ⟨g0⟩ := inj_prod
  let g : ℕ × W → W := fun p => g0 p
  have hginj : Function.Injective g := g0.injective
  let T : ℕ → Set W := fun i => S i ∩ Set.Ici b
  have hT : ∀ i, ¬ (T i).Countable := by
    intro i hc
    apply hS i
    have hsub : S i ⊆ T i ∪ Set.Iio b := by
      intro x hx
      rcases lt_or_ge x b with h | h
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    exact (hc.union (countable_Iio b)).mono hsub
  have hwf : WellFounded (fun q p : ℕ × W => g q < g p) := InvImage.wf g wellFounded_lt
  let F : (p : ℕ × W) → ((q : ℕ × W) → g q < g p → W) → W :=
    fun p ih =>
      if h : (T p.1 \ {w | ∃ q, ∃ hq : g q < g p, ih q hq = w}).Nonempty then h.some else b
  let c : ℕ × W → W := hwf.fix F
  have hcount : ∀ p : ℕ × W, {w | ∃ q, ∃ _ : g q < g p, c q = w}.Countable := by
    intro p
    have h1 : (g ⁻¹' (Set.Iio (g p))).Countable :=
      (countable_Iio (g p)).preimage_of_injOn hginj.injOn
    have h2 : {w | ∃ q, ∃ _ : g q < g p, c q = w} = c '' (g ⁻¹' (Set.Iio (g p))) := by
      ext w
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
    rw [h2]
    exact h1.image c
  have hspec : ∀ p, c p ∈ T p.1 \ {w | ∃ q, ∃ _ : g q < g p, c q = w} := by
    intro p
    have hne := fresh (hT p.1) (hcount p)
    have heq : c p = F p (fun q _ => c q) := hwf.fix_eq F p
    rw [heq]
    show (if h : (T p.1 \ {w | ∃ q, ∃ _ : g q < g p, c q = w}).Nonempty then h.some else b) ∈ _
    rw [dif_pos hne]
    exact hne.some_mem
  have hinj : Function.Injective c := by
    intro p q hpq
    by_contra hne
    have hg : g p ≠ g q := fun h => hne (hginj h)
    rcases lt_or_gt_of_ne hg with h | h
    · exact (hspec q).2 ⟨p, h, hpq⟩
    · exact (hspec p).2 ⟨q, h, hpq.symm⟩
  exact ⟨⟨c, hinj⟩, fun i x => (hspec (i, x)).1.1,
    fun i j x => lt_of_lt_of_le (hb i) (hspec (j, x)).1.2⟩
end OMA.Proof_Erdos597_baumgartner_R1_H3

theorem OMA.solution : OMA.R_Erdos597_erdos_597_variants_baumgartner_R1.H3 := by
  intro r S hS
  exact OMA.Proof_Erdos597_baumgartner_R1_H3.main r S hS
