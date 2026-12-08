import OMAStatements.S_mo_492493
import Mathlib

open OMA.S_mo_492493

theorem OMA.aux_omega_mo_492493 {z w : ZFSet.{0}} (hz : z ∈ w) (hw : w ∈ naturalNumbers) :
    z ∈ naturalNumbers := by
  unfold naturalNumbers at *
  rw [Ordinal.mem_toZFSet_iff] at hw ⊢
  obtain ⟨a, ha, rfl⟩ := hw
  rw [Ordinal.mem_toZFSet_iff] at hz
  obtain ⟨b, hb, rfl⟩ := hz
  exact ⟨b, hb.trans ha, rfl⟩

theorem OMA.aux_pair_mo_492493 (a b : ZFSet.{0}) : ZFSet.pair a b ∉ naturalNumbers := by
  intro h
  unfold naturalNumbers at h
  rw [Ordinal.mem_toZFSet_iff] at h
  obtain ⟨o, -, ho⟩ := h
  have hne : o ≠ 0 := by
    rintro rfl
    rw [Ordinal.toZFSet_zero] at ho
    have : ({a} : ZFSet) ∈ ZFSet.pair a b := by simp [ZFSet.pair]
    rw [← ho] at this
    exact ZFSet.notMem_empty _ this
  have h0 : (∅ : ZFSet.{0}) ∈ o.toZFSet := by
    rw [Ordinal.mem_toZFSet_iff]
    exact ⟨0, pos_iff_ne_zero.2 hne, Ordinal.toZFSet_zero⟩
  rw [ho] at h0
  simp only [ZFSet.pair, ZFSet.mem_pair] at h0
  rcases h0 with h0 | h0
  · have : a ∈ ({a} : ZFSet) := ZFSet.mem_singleton.2 rfl
    rw [← h0] at this
    exact ZFSet.notMem_empty _ this
  · have : a ∈ ({a, b} : ZFSet) := ZFSet.mem_pair.2 (Or.inl rfl)
    rw [← h0] at this
    exact ZFSet.notMem_empty _ this

theorem OMA.solution : type_of% @OMA.S_mo_492493.main := by
  let Nice : ZFSet.{0} → Prop := fun y => {z | z ∈ y ∧ z ∉ naturalNumbers}.Finite
  let Good : Set ZFSet.{0} → Prop := fun T => (∀ y ∈ T, ∀ z ∈ y, z ∈ T) ∧ ∀ y ∈ T, Nice y
  let M : Set ZFSet.{0} := {x | ∃ T, Good T ∧ x ∈ T}
  have hsubNice : ∀ x y : ZFSet.{0}, (∀ z, z ∈ y → z ∈ x) → Nice x → Nice y := by
    intro x y hxy hx
    exact hx.subset fun z hz => ⟨hxy z hz.1, hz.2⟩
  -- adding one new set whose elements are already in T
  have hadd : ∀ (T : Set ZFSet.{0}) (x : ZFSet.{0}), Good T → (∀ z ∈ x, z ∈ T) → Nice x →
      Good (insert x T) := by
    intro T x hT hxT hx
    refine ⟨?_, ?_⟩
    · intro y hy z hz
      rcases hy with rfl | hy
      · exact Or.inr (hxT z hz)
      · exact Or.inr (hT.1 y hy z hz)
    · intro y hy
      rcases hy with rfl | hy
      · exact hx
      · exact hT.2 y hy
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨T, hT, hxT⟩ y hy
    exact ⟨T, hT, hT.1 x hxT y hy⟩
  · refine ⟨{∅}, ⟨?_, ?_⟩, rfl⟩
    · intro y hy z hz
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact absurd hz (ZFSet.notMem_empty _)
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      simp [Nice]
  · refine ⟨insert naturalNumbers {n | n ∈ naturalNumbers}, ⟨?_, ?_⟩, Or.inl rfl⟩
    · intro y hy z hz
      rcases hy with rfl | hy
      · exact Or.inr hz
      · exact Or.inr (OMA.aux_omega_mo_492493 hz hy)
    · intro y hy
      rcases hy with rfl | hy
      · simp [Nice]
      · have : {z | z ∈ y ∧ z ∉ naturalNumbers} = ∅ := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
          exact fun hz => OMA.aux_omega_mo_492493 hz hy
        show Set.Finite _
        rw [this]
        exact Set.finite_empty
  · rintro x ⟨Tx, hTx, hxT⟩ y ⟨Ty, hTy, hyT⟩
    have hU : Good (Tx ∪ Ty) := by
      refine ⟨?_, ?_⟩
      · intro w hw z hz
        rcases hw with hw | hw
        · exact Or.inl (hTx.1 w hw z hz)
        · exact Or.inr (hTy.1 w hw z hz)
      · intro w hw
        rcases hw with hw | hw
        · exact hTx.2 w hw
        · exact hTy.2 w hw
    refine ⟨insert {x, y} (Tx ∪ Ty), hadd _ _ hU ?_ ?_, Or.inl rfl⟩
    · intro z hz
      rcases ZFSet.mem_pair.1 hz with rfl | rfl
      · exact Or.inl hxT
      · exact Or.inr hyT
    · apply (Set.toFinite ({x, y} : Set ZFSet.{0})).subset
      intro z hz
      rcases ZFSet.mem_pair.1 hz.1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro x ⟨T, hT, hxT⟩
    refine ⟨insert (ZFSet.sUnion x) T, hadd _ _ hT ?_ ?_, Or.inl rfl⟩
    · intro z hz
      obtain ⟨w, hw, hzw⟩ := ZFSet.mem_sUnion.1 hz
      exact hT.1 w (hT.1 x hxT w hw) z hzw
    · have hS : {w | w ∈ x ∧ w ∉ naturalNumbers}.Finite := hT.2 x hxT
      apply (hS.biUnion fun w hw => hT.2 w (hT.1 x hxT w hw.1)).subset
      intro z hz
      obtain ⟨w, hw, hzw⟩ := ZFSet.mem_sUnion.1 hz.1
      have hwn : w ∉ naturalNumbers := fun hwn => hz.2 (OMA.aux_omega_mo_492493 hzw hwn)
      exact Set.mem_biUnion (x := w) ⟨hw, hwn⟩ ⟨hzw, hz.2⟩
  · rintro x ⟨T, hT, hxT⟩ P
    refine ⟨insert (ZFSet.sep P x) T, hadd _ _ hT ?_ ?_, Or.inl rfl⟩
    · intro z hz
      exact hT.1 x hxT z (ZFSet.mem_sep.1 hz).1
    · exact hsubNice x _ (fun z hz => (ZFSet.mem_sep.1 hz).1) (hT.2 x hxT)
  · rintro ⟨T, hT, hpT⟩
    have hN : Nice (ZFSet.prod naturalNumbers naturalNumbers) := hT.2 _ hpT
    apply Set.not_infinite.2 hN
    let g : ℕ → ZFSet.{0} := fun k => ZFSet.pair (k : Ordinal).toZFSet (k : Ordinal).toZFSet
    apply Set.infinite_of_injective_forall_mem (f := g)
    · intro k j hkj
      have := (ZFSet.pair_injective hkj).1
      have := Ordinal.toZFSet_injective this
      exact_mod_cast this
    · intro k
      refine ⟨?_, OMA.aux_pair_mo_492493 _ _⟩
      have hk : (k : Ordinal).toZFSet ∈ naturalNumbers := by
        unfold naturalNumbers
        rw [Ordinal.toZFSet_mem_toZFSet_iff]
        exact Ordinal.natCast_lt_omega0 k
      exact ZFSet.pair_mem_prod.2 ⟨hk, hk⟩
