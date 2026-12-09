import OMAStatements.S_mo_30021

open OMA.S_mo_30021
open ZFSet Cardinal

namespace OMA.P_mo_30021

universe u

def stage (a : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => (insert a (stage a n)).powerset

theorem stage_mono (a : ZFSet.{u}) : Monotone (stage a) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact ZFSet.empty_subset _
  | succ n ih =>
    intro z hz
    change z ∈ (insert a (stage a n)).powerset at hz
    change z ∈ (insert a (stage a (n+1))).powerset
    apply mem_powerset.mpr
    intro w hw
    rcases mem_insert_iff.mp (mem_powerset.mp hz hw) with he | hm
    · exact mem_insert_iff.mpr (Or.inl he)
    · exact mem_insert_of_mem _ (ih hm)

theorem stage_card (a : ZFSet.{u}) (n : ℕ) : (stage a n).card < ℵ₀ := by
  induction n with
  | zero => simpa [stage] using (Cardinal.aleph0_pos : 0 < ℵ₀)
  | succ n ih =>
    change (insert a (stage a n)).powerset.card < ℵ₀
    rw [card_powerset]
    refine power_lt_aleph0 natCast_lt_aleph0 ?_
    exact card_insert_le.trans_lt (add_lt_aleph0 ih one_lt_aleph0)

theorem card_finite (x : ZFSet.{u}) : (x : Set ZFSet).Finite ↔ x.card < ℵ₀ := by
  rw [← Cardinal.lt_aleph0_iff_set_finite]
  change Cardinal.mk x < ℵ₀ ↔ x.card < ℵ₀
  rw [cardinalMk_coe_sort, Cardinal.lift_lt_aleph0]

theorem small_mem (a z : ZFSet.{u}) (h : z ∈ ZFSet.iUnion (stage a)) :
    z.card < ℵ₀ := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  cases n with
  | zero => exact (notMem_empty _ hn).elim
  | succ n =>
    change z ∈ (insert a (stage a n)).powerset at hn
    exact (card_mono (mem_powerset.mp hn)).trans_lt
      (card_insert_le.trans_lt (add_lt_aleph0 (stage_card a n) one_lt_aleph0))

theorem bounded_stage (a : ZFSet.{u}) (s : Set ZFSet.{u}) (hs : s.Finite)
    (h : s ⊆ ⋃ n, (stage a n : Set ZFSet)) : ∃ n, s ⊆ (stage a n : Set ZFSet) := by
  classical
  have hd : Directed (· ⊆ ·) (fun n => (stage a n : Set ZFSet)) := by
    intro i j
    exact ⟨max i j, stage_mono a (le_max_left _ _), stage_mono a (le_max_right _ _)⟩
  rw [← hs.coe_toFinset] at h ⊢
  exact hd.exists_mem_subset_of_finset_subset_biUnion h

end OMA.P_mo_30021

open OMA.P_mo_30021

universe v

namespace OMA.P_mo_30021

theorem constructed : ∃ x y t : ZFSet.{v},
    x.IsTransitive ∧ satisfiesA x y ∧ ¬ y.IsTransitive ∧
    isTransitiveClosure y t ∧ ∃ z ∈ t, z.powerset ∉ t := by
  classical
  let a : ZFSet.{v} := Ordinal.omega0.toZFSet
  let y := ZFSet.iUnion (stage a)
  let t := y ∪ insert a a
  have ca : a.card = ℵ₀ := by simp [a, Ordinal.card_omega0]
  have tra : a.IsTransitive := (isOrdinal_toZFSet _).isTransitive
  have hycard : y.card ≤ ℵ₀ := by
    have hc : (y : Set ZFSet).Countable := by
      rw [show y = ZFSet.iUnion (stage a) from rfl, ZFSet.coe_iUnion]
      exact Set.countable_iUnion (fun n => ((card_finite _).mpr (stage_card a n)).countable)
    have hm := Cardinal.mk_le_aleph0_iff.mpr hc
    change Cardinal.mk y ≤ ℵ₀ at hm
    rw [cardinalMk_coe_sort] at hm
    exact Cardinal.lift_le_aleph0.mp hm
  have ha : a ∉ y := by
    intro h
    have hh := small_mem a a h
    rw [ca] at hh
    exact (lt_irrefl _ hh)
  have ha1 : ({a} : ZFSet) ∈ y := by
    apply mem_iUnion.mpr
    refine ⟨1, ?_⟩
    change ({a} : ZFSet) ∈ ZFSet.powerset (insert a ∅)
    exact mem_powerset.mpr (fun _ h => h)
  have hstep : ∀ z ∈ y, z ⊆ insert a y := by
    intro z hz w hw
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    cases n with
    | zero => exact (notMem_empty _ hn).elim
    | succ n =>
      change z ∈ (insert a (stage a n)).powerset at hn
      rcases mem_insert_iff.mp (mem_powerset.mp hn hw) with he | hm
      · exact mem_insert_iff.mpr (Or.inl he)
      · exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨n, hm⟩)
  refine ⟨∅, y, t, isTransitive_empty, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, a, ?_, ?_⟩
  · exact mem_iUnion.mpr ⟨1, mem_powerset.mpr (empty_subset _)⟩
  · intro z hz w hw
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    cases n with
    | zero => exact (notMem_empty _ hn).elim
    | succ n =>
      change z ∈ (insert a (stage a n)).powerset at hn
      exact mem_iUnion.mpr ⟨n+1, mem_powerset.mpr (fun _ hv => mem_powerset.mp hn (hw hv))⟩
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    cases n with
    | zero => exact (notMem_empty _ hn).elim
    | succ n =>
      change z ∈ (insert a (stage a n)).powerset at hn
      apply mem_iUnion.mpr
      refine ⟨n+2, mem_powerset.mpr ?_⟩
      intro w hw
      apply mem_insert_of_mem
      exact mem_powerset.mpr (fun _ hv => mem_powerset.mp hn (mem_powerset.mp hw hv))
  · intro z hz hc
    have hf := (card_finite z).mpr (hc.trans_le hycard)
    have hsub : (z : Set ZFSet) ⊆ ⋃ n, (stage a n : Set ZFSet) := by
      rw [← ZFSet.coe_iUnion]
      exact hz
    obtain ⟨n, hn⟩ := bounded_stage a _ hf hsub
    exact mem_iUnion.mpr ⟨n+1, mem_powerset.mpr (fun _ hv => mem_insert_of_mem _ (hn hv))⟩
  · exact fun h => ha (h _ ha1 (mem_singleton.mpr rfl))
  · intro z hz w hw
    rcases mem_union.mp hz with hz | hz
    · rcases mem_insert_iff.mp (hstep z hz hw) with he | hm
      · exact mem_union.mpr (Or.inr (mem_insert_iff.mpr (Or.inl he)))
      · exact mem_union.mpr (Or.inl hm)
    · rcases mem_insert_iff.mp hz with rfl | hm
      · exact mem_union.mpr (Or.inr (mem_insert_of_mem _ hw))
      · exact mem_union.mpr (Or.inr (mem_insert_of_mem _ (tra _ hm hw)))
  · intro z hz
    exact mem_union.mpr (Or.inl hz)
  · intro v hv hsub z hz
    have hav : a ∈ v := hv _ (hsub ha1) (mem_singleton.mpr rfl)
    rcases mem_union.mp hz with hm | hm
    · exact hsub hm
    · rcases mem_insert_iff.mp hm with rfl | hm
      · exact hav
      · exact hv _ hav hm
  · exact mem_union.mpr (Or.inr (mem_insert _ _))
  · have hl : a.card < a.powerset.card := by rw [card_powerset]; exact Cardinal.cantor _
    intro h
    rcases mem_union.mp h with hy | hi
    · have hh := small_mem a _ hy
      rw [ca] at hl
      exact (not_lt_of_ge hl.le) hh
    · rcases mem_insert_iff.mp hi with he | hm
      · rw [he] at hl
        exact lt_irrefl _ hl
      · exact mem_irrefl a (tra _ hm (mem_powerset.mpr (fun _ h => h)))

end OMA.P_mo_30021

theorem OMA.solution : type_of% @OMA.S_mo_30021.main := constructed
