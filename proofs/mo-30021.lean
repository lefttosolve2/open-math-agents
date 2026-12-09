import OMAStatements.S_mo_30021

open Cardinal

universe u

namespace OMA.S_mo_30021

private noncomputable def atom : ZFSet.{u} := Ordinal.omega0.toZFSet

private noncomputable def stage : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => (insert atom (stage n)).powerset

private noncomputable def pool : ZFSet.{u} := ZFSet.iUnion stage

private theorem mem_pool {z : ZFSet.{u}} : z ∈ pool ↔ ∃ n, z ∈ stage n :=
  ZFSet.mem_iUnion

private theorem stage_succ {z : ZFSet.{u}} {n : ℕ} :
    z ∈ stage (n + 1) ↔ z ⊆ insert atom (stage n) :=
  ZFSet.mem_powerset

private theorem stage_mono : Monotone (stage : ℕ → ZFSet.{u}) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact ZFSet.empty_subset _
  | succ n ih =>
    intro z hz
    apply stage_succ.2
    intro a ha
    rcases ZFSet.mem_insert_iff.mp (stage_succ.1 hz ha) with rfl | h
    · exact ZFSet.mem_insert _ _
    · exact ZFSet.mem_insert_of_mem _ (ih h)

private theorem stage_small (n : ℕ) : (stage n : ZFSet.{u}).card < ℵ₀ := by
  induction n with
  | zero => simpa [stage] using (Cardinal.natCast_lt_aleph0 (n := 0) : (0 : Cardinal.{u}) < ℵ₀)
  | succ n ih =>
    rw [stage, ZFSet.card_powerset]
    apply Cardinal.power_lt_aleph0 (by simp)
    exact ZFSet.card_insert_le.trans_lt (Cardinal.add_lt_aleph0 ih (by simp))

private theorem pool_countable : (pool : ZFSet.{u}).card ≤ ℵ₀ := by
  have hsup : (⨆ n, (stage n : ZFSet.{u}).card) ≤ ℵ₀ :=
    ciSup_le fun n => (stage_small n).le
  have hu := ZFSet.lift_card_iUnion_le_sum_card (f := (stage : ℕ → ZFSet.{u}))
  have hsum := Cardinal.sum_le_lift_mk_mul_iSup (fun n => (stage n : ZFSet.{u}).card)
  have hcount : lift.{u, 0} (#ℕ) * (⨆ n, (stage n : ZFSet.{u}).card) ≤ ℵ₀ := by
    simp only [Cardinal.mk_nat, Cardinal.lift_aleph0]
    calc
      ℵ₀ * (⨆ n, (stage n : ZFSet.{u}).card) ≤ ℵ₀ * ℵ₀ := by gcongr
      _ = ℵ₀ := Cardinal.aleph0_mul_aleph0
  simpa [pool] using hu.trans (hsum.trans hcount)

private theorem pool_small_members {z : ZFSet.{u}} (hz : z ∈ pool) : z.card < ℵ₀ := by
  obtain ⟨n, hn⟩ := mem_pool.1 hz
  cases n with
  | zero => exact False.elim (ZFSet.notMem_empty _ hn)
  | succ n =>
    exact (ZFSet.card_mono (stage_succ.1 hn)).trans_lt
      (ZFSet.card_insert_le.trans_lt (Cardinal.add_lt_aleph0 (stage_small n) (by simp)))

private theorem pool_members_bounded {z : ZFSet.{u}} (hz : z ∈ pool) :
    z ⊆ insert atom pool := by
  obtain ⟨n, hn⟩ := mem_pool.1 hz
  cases n with
  | zero => exact False.elim (ZFSet.notMem_empty _ hn)
  | succ n =>
    intro a ha
    rcases ZFSet.mem_insert_iff.mp (stage_succ.1 hn ha) with rfl | h
    · exact ZFSet.mem_insert _ _
    · exact ZFSet.mem_insert_of_mem _ (mem_pool.2 ⟨n, h⟩)

private theorem stage_downward {n : ℕ} {z t : ZFSet.{u}} (hz : z ∈ stage n)
    (ht : t ⊆ z) : t ∈ stage n := by
  cases n with
  | zero => exact False.elim (ZFSet.notMem_empty _ hz)
  | succ n => exact stage_succ.2 (ht.trans (stage_succ.1 hz))

private theorem finite_stage (s : Finset ZFSet.{u}) (h : ∀ z ∈ s, z ∈ pool) :
    ∃ n, ∀ z ∈ s, z ∈ stage n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m, hm⟩ := mem_pool.1 (h a (Finset.mem_insert_self _ _))
    obtain ⟨n, hn⟩ := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    refine ⟨max m n, fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact stage_mono (le_max_left _ _) hm
    · exact stage_mono (le_max_right _ _) (hn z hz)

private theorem small_subset_mem_pool {z : ZFSet.{u}} (hz : z ⊆ pool)
    (hc : z.card < ℵ₀) : z ∈ pool := by
  classical
  have hf : Finite (Shrink z) := Cardinal.lt_aleph0_iff_finite.1 hc
  have hfinite : (z : Set ZFSet.{u}).Finite :=
    Finite.of_equiv (Shrink z) (equivShrink z).symm
  obtain ⟨n, hn⟩ := finite_stage hfinite.toFinset (fun a ha => hz (hfinite.mem_toFinset.mp ha))
  refine mem_pool.2 ⟨n + 1, stage_succ.2 ?_⟩
  intro a ha
  exact ZFSet.mem_insert_of_mem _ (hn a (hfinite.mem_toFinset.2 ha))

private theorem atom_card : (atom : ZFSet.{u}).card = ℵ₀ := by
  simp [atom, Ordinal.card_toZFSet, Ordinal.card_omega0]

private theorem atom_transitive : (atom : ZFSet.{u}).IsTransitive :=
  (ZFSet.isOrdinal_toZFSet _).isTransitive

private theorem atom_singleton_mem : ({atom} : ZFSet.{u}) ∈ pool := by
  refine mem_pool.2 ⟨1, stage_succ.2 ?_⟩
  intro a ha
  obtain rfl := ZFSet.mem_singleton.1 ha
  exact ZFSet.mem_insert _ _

private theorem atom_not_mem : (atom : ZFSet.{u}) ∉ pool := by
  intro h
  simpa only [atom_card, lt_irrefl] using pool_small_members h

private noncomputable def closureSet : ZFSet.{u} := pool ∪ insert atom atom

private theorem closure_correct : isTransitiveClosure (pool : ZFSet.{u}) closureSet := by
  have hp : (pool : ZFSet.{u}) ⊆ closureSet := fun _ h => ZFSet.mem_union.2 (Or.inl h)
  have hi : (atom : ZFSet.{u}) ∈ closureSet :=
    ZFSet.mem_union.2 (Or.inr (ZFSet.mem_insert _ _))
  have ha : (atom : ZFSet.{u}) ⊆ closureSet :=
    fun _ h => ZFSet.mem_union.2 (Or.inr (ZFSet.mem_insert_of_mem _ h))
  refine ⟨ZFSet.isTransitive_iff_mem_trans.2 ?_, hp, ?_⟩
  · intro a b hab hb
    rcases ZFSet.mem_union.mp hb with hb | hb
    · rcases ZFSet.mem_insert_iff.mp (pool_members_bounded hb hab) with rfl | h
      · exact hi
      · exact hp h
    · rcases ZFSet.mem_insert_iff.mp hb with rfl | hb
      · exact ha hab
      · exact ha (atom_transitive.subset_of_mem hb hab)
  · intro t ht hpt a ha
    have hat : (atom : ZFSet.{u}) ∈ t :=
      ht.mem_trans (ZFSet.mem_singleton.2 rfl) (hpt atom_singleton_mem)
    rcases ZFSet.mem_union.mp ha with h | h
    · exact hpt h
    · rcases ZFSet.mem_insert_iff.mp h with rfl | h
      · exact hat
      · exact ht.mem_trans h hat

private theorem no_powerset : (atom : ZFSet.{u}).powerset ∉ closureSet := by
  intro h
  have hcard : ℵ₀ < (atom : ZFSet.{u}).powerset.card := by
    rw [ZFSet.card_powerset, atom_card]
    exact Cardinal.cantor _
  rcases ZFSet.mem_union.mp h with h | h
  · exact hcard.not_gt (pool_small_members h)
  · rcases ZFSet.mem_insert_iff.mp h with h | h
    · exact (not_lt_of_ge (le_of_eq (congrArg ZFSet.card h |>.trans atom_card))) hcard
    · have hb := ZFSet.card_mono (atom_transitive.subset_of_mem h)
      rw [atom_card] at hb
      exact (not_lt_of_ge hb) hcard

private theorem witness : type_of% @OMA.S_mo_30021.main.{u} := by
  have hempty : (∅ : ZFSet.{u}) ∈ pool :=
    mem_pool.2 ⟨1, stage_succ.2 (ZFSet.empty_subset _)⟩
  have hA : satisfiesA (∅ : ZFSet.{u}) pool := by
    refine ⟨hempty, ?_, ?_, ?_⟩
    · intro z hz t ht
      obtain ⟨n, hn⟩ := mem_pool.1 hz
      exact mem_pool.2 ⟨n, stage_downward hn ht⟩
    · intro z hz
      obtain ⟨n, hn⟩ := mem_pool.1 hz
      refine mem_pool.2 ⟨n + 1, stage_succ.2 ?_⟩
      intro t ht
      exact ZFSet.mem_insert_of_mem _ (stage_downward hn (ZFSet.mem_powerset.1 ht))
    · intro z hz hc
      exact small_subset_mem_pool hz (hc.trans_le pool_countable)
  refine ⟨∅, pool, closureSet, ZFSet.isTransitive_empty, hA, ?_, closure_correct, ?_⟩
  · intro h
    exact atom_not_mem (h.mem_trans (ZFSet.mem_singleton.2 rfl) atom_singleton_mem)
  · exact ⟨atom, ZFSet.mem_union.2 (Or.inr (ZFSet.mem_insert _ _)), no_powerset⟩

end OMA.S_mo_30021

theorem OMA.solution : type_of% @OMA.S_mo_30021.main :=
  OMA.S_mo_30021.witness
