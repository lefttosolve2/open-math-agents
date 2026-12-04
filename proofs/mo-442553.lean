import OMAStatements.S_mo_442553
open OMA.S_mo_442553 Set Topology

namespace OMA.X_mo_442553

noncomputable abbrev c1 : Ordinal.{0} := (Cardinal.aleph 1).ord

def W : Type := c1.ToType

noncomputable instance : LinearOrder W := inferInstanceAs (LinearOrder c1.ToType)
noncomputable instance : TopologicalSpace W := Preorder.topology W
instance : OrderTopology W := ⟨rfl⟩

noncomputable def eo : Set.Iio c1 ≃o W := Ordinal.ToType.mk

noncomputable def o (x : W) : Ordinal.{0} := (eo.symm x).1

lemma o_lt (x : W) : o x < c1 := (eo.symm x).2

noncomputable def mk (a : Ordinal.{0}) (h : a < c1) : W := eo ⟨a, h⟩

lemma o_mk (a : Ordinal.{0}) (h : a < c1) : o (mk a h) = a := by
  simp [o, mk]

lemma lt_iff (a b : W) : a < b ↔ o a < o b := by
  rw [← eo.symm.lt_iff_lt]; rfl

lemma le_iff (a b : W) : a ≤ b ↔ o a ≤ o b := by
  rw [← eo.symm.le_iff_le]; rfl

lemma succ_mem (a : Ordinal.{0}) (h : a < c1) : a + 1 < c1 := by
  have := (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt h
  rwa [Order.succ_eq_add_one] at this

lemma sup_mem (f : ℕ → Ordinal.{0}) (h : ∀ k, f k < c1) : ⨆ k, f k < c1 := by
  apply Ordinal.iSup_lt_of_lt_cof _ h
  rw [Cardinal.isRegular_aleph_one.cof_ord]
  simp

lemma c1_pos : (0 : Ordinal.{0}) < c1 := by
  have := (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).bot_lt
  simpa using this

noncomputable def sc (x : W) : W := mk (o x + 1) (succ_mem _ (o_lt x))

lemma lt_sc (x : W) : x < sc x := by
  rw [lt_iff, sc, o_mk]
  exact Order.lt_add_one_iff.2 le_rfl

end OMA.X_mo_442553

namespace OMA.X_mo_442553

lemma tail (Q : DiscreteQuotient W) : ∃ β : W, ∀ x, β ≤ x → Q.proj x = Q.proj β := by
  by_contra hneg
  simp only [not_exists, not_forall] at hneg
  have next : ∀ β : W, ∃ x, β < x ∧ Q.proj x ≠ Q.proj β := by
    intro β
    by_cases h : Q.proj (sc β) = Q.proj β
    · obtain ⟨x, hx1, hx2⟩ := hneg (sc β)
      exact ⟨x, (lt_sc β).trans_le hx1, h ▸ hx2⟩
    · exact ⟨sc β, lt_sc β, h⟩
  choose g hg using next
  let w0 : W := mk 0 c1_pos
  let α : ℕ → W := fun k => g^[k] w0
  have hαs : ∀ k, α (k + 1) = g (α k) := fun k => Function.iterate_succ_apply' g k w0
  have hmono : ∀ k, α k < α (k + 1) := fun k => by rw [hαs]; exact (hg _).1
  have hne : ∀ k, Q.proj (α (k + 1)) ≠ Q.proj (α k) := fun k => by rw [hαs]; exact (hg _).2
  let L : W := mk (⨆ k, o (α k)) (sup_mem _ (fun k => o_lt (α k)))
  have hαL : ∀ k, α k < L := by
    intro k
    rw [lt_iff, o_mk]
    exact lt_of_lt_of_le ((lt_iff _ _).1 (hmono k)) (Ordinal.le_iSup (fun k => o (α k)) (k + 1))
  have hU : Q.proj ⁻¹' {Q.proj L} ∈ 𝓝 L :=
    (Q.isOpen_preimage _).mem_nhds (by simp)
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨α 0, hαL 0⟩
  have : o l < ⨆ k, o (α k) := by rw [← o_mk (⨆ k, o (α k)) (sup_mem _ (fun k => o_lt (α k)))]; exact (lt_iff _ _).1 hl
  obtain ⟨k, hk⟩ := (Ordinal.lt_iSup_iff).1 this
  have hk' : l < α k := (lt_iff _ _).2 hk
  have h1 : α k ∈ Ioc l L := ⟨hk', (hαL k).le⟩
  have h2 : α (k + 1) ∈ Ioc l L := ⟨lt_trans hk' (hmono k), (hαL _).le⟩
  have e1 := hsub h1
  have e2 := hsub h2
  simp only [mem_preimage, mem_singleton_iff] at e1 e2
  exact hne k (e2.trans e1.symm)

noncomputable def fam : ProDiscrete W :=
  ⟨fun Q => Q.proj (tail Q).choose, by
    intro A B h
    show DiscreteQuotient.ofLE h (A.proj (tail A).choose) = B.proj (tail B).choose
    have hA := (tail A).choose_spec
    have hB := (tail B).choose_spec
    set βA := (tail A).choose
    set βB := (tail B).choose
    rw [← hB (max βA βB) (le_max_right _ _), ← DiscreteQuotient.ofLE_proj h,
      hA (max βA βB) (le_max_left _ _)]⟩

lemma not_surj : ¬ Function.Surjective (canonical (X := W)) := by
  intro hs
  obtain ⟨q, hq⟩ := hs fam
  induction q using Quotient.inductionOn with
  | h x0 =>
  have hiic : IsClopen (Iic x0) := by
    refine ⟨isClosed_Iic, ?_⟩
    have : Iic x0 = Iio (sc x0) := by
      ext y
      simp only [mem_Iic, mem_Iio]
      rw [le_iff, lt_iff, sc, o_mk]
      exact Order.lt_add_one_iff.symm
    rw [this]; exact isOpen_Iio
  let Q := DiscreteQuotient.ofIsClopen hiic
  have h1 : Q.proj x0 = Q.proj (tail Q).choose := congrArg (fun a => a.1 Q) hq
  let x := max (tail Q).choose (sc x0)
  have h2 := (tail Q).choose_spec x (le_max_left _ _)
  have h3 : Q.proj x = Q.proj x0 := h2.trans h1.symm
  have h4 : (x ∈ Iic x0 ↔ x0 ∈ Iic x0) := Quotient.exact h3
  have h5 : x ≤ x0 := h4.2 (mem_Iic.2 le_rfl)
  exact absurd (lt_of_lt_of_le (lt_sc x0) (le_max_right _ _)) (not_lt.2 h5)

end OMA.X_mo_442553

open OMA.X_mo_442553 in
theorem OMA.solution : type_of% @OMA.S_mo_442553.main := by
  refine ⟨?_, ⟨W, inferInstance, not_surj⟩⟩
  intro X _ _
  have hinj : Function.Injective (canonical (X := X)) := by
    intro q1 q2 h
    induction q1 using Quotient.inductionOn with
    | h x =>
    induction q2 using Quotient.inductionOn with
    | h y =>
    apply Quotient.sound
    intro U hU
    have := congrArg (fun a => a.1 (DiscreteQuotient.ofIsClopen hU)) h
    exact Quotient.exact this
  have hsurj : Function.Surjective (canonical (X := X)) := by
    intro a
    obtain ⟨x, hx⟩ := DiscreteQuotient.exists_of_compat a.1 a.2
    exact ⟨Quotient.mk _ x, Subtype.ext (funext hx)⟩
  have hcont : Continuous (canonical (X := X)) := by
    apply Continuous.quotient_lift
    exact Continuous.subtype_mk (continuous_pi fun Q => Q.proj_continuous) _
  let e := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hcont, rfl⟩
