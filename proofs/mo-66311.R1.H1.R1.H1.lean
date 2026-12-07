import OMAReductions.R_mo_66311_R1_H1_R1

/-! Fixed multisets have constant multiplicity on each cycle, including singleton cycles. -/

open scoped BigOperators
open Equiv.Perm Polynomial

namespace FixedCoefficient
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every cycle, including each one-point orbit. -/
abbrev Orbit (σ : Equiv.Perm α) := (↑σ.cycleFactorsFinset) ⊕ (↑(σ.supportᶜ))

def label (σ : Equiv.Perm α) (x : α) : Orbit σ :=
  if h : x ∈ σ.support then Sum.inl ⟨σ.cycleOf x, σ.cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
  else Sum.inr ⟨x, Finset.mem_compl.mpr h⟩

def weight (σ : Equiv.Perm α) : Orbit σ → ℕ
  | .inl c => c.val.support.card
  | .inr _ => 1

theorem label_inl (σ : Equiv.Perm α) (x : α) (c : ↑σ.cycleFactorsFinset) :
    label σ x = .inl c ↔ x ∈ c.val.support := by
  by_cases hx : x ∈ σ.support
  · simp [label, hx, Subtype.ext_iff, eq_comm, eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c.val c.prop]
  · simp only [label, dif_neg hx, Sum.inr_ne_inl, false_iff]
    intro hc
    have he := cycle_is_cycleOf hc c.prop
    exact hx <| σ.cycleOf_mem_cycleFactorsFinset_iff.mp (he ▸ c.prop)

theorem label_inr (σ : Equiv.Perm α) (x : α) (z : ↑(σ.supportᶜ)) :
    label σ x = .inr z ↔ x = z.val := by
  by_cases hx : x ∈ σ.support
  · simp only [label, dif_pos hx, Sum.inl_ne_inr, false_iff]
    rintro rfl
    exact Finset.mem_compl.mp z.prop hx
  · simp [label, hx, Subtype.ext_iff]

theorem fiber_card (σ : Equiv.Perm α) (i : Orbit σ) :
    (Finset.univ.filter (fun x => label σ x = i)).card = weight σ i := by
  cases i with
  | inl c =>
    simp_rw [label_inl]
    change (Finset.univ.filter (fun x => x ∈ c.val.support)).card = c.val.support.card
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  | inr z =>
    simp_rw [label_inr]
    have h : Finset.univ.filter (fun x => x = z.val) = {z.val} := by ext x; simp
    rw [h, Finset.card_singleton]
    rfl

theorem label_surj (σ : Equiv.Perm α) : Function.Surjective (label σ) := by
  intro i
  cases i with
  | inl c =>
    obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
    exact ⟨x,(label_inl σ x c).mpr hx⟩
  | inr z => exact ⟨z.val,(label_inr σ z.val z).mpr rfl⟩

theorem label_sameCycle (σ : Equiv.Perm α) {x y : α} (h : label σ x = label σ y) :
    σ.SameCycle x y := by
  cases he : label σ y with
  | inl c =>
    exact (isCycleOn_support_of_mem_cycleFactorsFinset c.prop).2
      ((label_inl σ x c).mp (h.trans he)) ((label_inl σ y c).mp he)
  | inr z =>
    have hxy := ((label_inr σ x z).mp (h.trans he)).trans ((label_inr σ y z).mp he).symm
    subst y
    exact SameCycle.rfl

theorem label_apply (σ : Equiv.Perm α) (x : α) : label σ (σ x) = label σ x := by
  by_cases hx : x ∈ σ.support
  · have hx' : σ x ∈ σ.support := by simpa using hx
    simp [label, hx, hx']
  · rw [notMem_support.mp hx]

theorem sum_label (σ : Equiv.Perm α) (f : Orbit σ → ℕ) :
    ∑ x, f (label σ x) = ∑ i, weight σ i * f i := by
  classical
  calc
    _ = ∑ i, ∑ x ∈ Finset.univ.filter (fun x => label σ x = i), f (label σ x) :=
      (Finset.sum_fiberwise_of_maps_to (fun x (_ : x ∈ Finset.univ) =>
        Finset.mem_univ (label σ x)) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ x ∈ Finset.univ.filter (fun x => label σ x = i), f i := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
        _ = _ := by simp [fiber_card]

def rep (σ : Equiv.Perm α) (i : Orbit σ) : α := (label_surj σ i).choose

theorem label_rep (σ : Equiv.Perm α) (i : Orbit σ) : label σ (rep σ i) = i :=
  (label_surj σ i).choose_spec

def record (σ : Equiv.Perm α) {d : ℕ} (s : Sym α d) (i : Orbit σ) : Fin (d+1) :=
  ⟨s.val.count (rep σ i), Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans_eq s.prop)⟩

theorem record_label (σ : Equiv.Perm α) {d : ℕ} (s : Sym α d) (hs : Sym.map σ s = s)
    (x : α) : (record σ s (label σ x) : ℕ) = s.val.count x :=
  OMA.R_mo_66311_R1.count_const_on_sameCycle σ s hs
    (label_sameCycle σ (label_rep σ (label σ x)).symm)

theorem weighted_card (σ : Equiv.Perm α) (d : ℕ) :
    ((Finset.univ : Finset (Sym α d)).filter (fun s => Sym.map σ s = s)).card =
    Fintype.card {u : Orbit σ → Fin (d+1) // ∑ i, weight σ i * (u i : ℕ) = d} := by
  classical
  rw [Fintype.card_subtype]
  apply Finset.card_bij (fun s _ => record σ s)
  · intro s hs
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← sum_label]
    simp_rw [record_label σ s (Finset.mem_filter.mp hs).2]
    exact (Multiset.sum_count_eq_card (fun x (_ : x ∈ s.val) => Finset.mem_univ x)).trans s.prop
  · intro s hs t ht he
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro x
    simpa only [record_label σ s (Finset.mem_filter.mp hs).2,
      record_label σ t (Finset.mem_filter.mp ht).2] using
      congrArg (fun u : Orbit σ → Fin (d+1) => (u (label σ x) : ℕ)) he
  · intro u hu
    let P : {v : α → ℕ // ∑ x, v x = d} :=
      ⟨fun x => u (label σ x), (sum_label σ (fun i => (u i : ℕ))).trans (Finset.mem_filter.mp hu).2⟩
    let s := (Sym.equivNatSumOfFintype α d).symm P
    have hc (x : α) : s.val.count x = (u (label σ x) : ℕ) := by
      exact congrArg (fun v : {v : α → ℕ // ∑ x, v x = d} => v.val x)
        ((Sym.equivNatSumOfFintype α d).apply_symm_apply P)
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · apply Subtype.ext
      apply Multiset.ext.mpr
      intro y
      obtain ⟨x, rfl⟩ := σ.surjective y
      change (s.val.map σ).count (σ x) = s.val.count (σ x)
      rw [Multiset.count_map_eq_count' σ s.val σ.injective x, hc, hc, label_apply]
    · funext i
      apply Fin.ext
      change s.val.count (rep σ i) = _
      rw [hc, label_rep]

theorem prod_orbit_weights {β : Type*} [CommMonoid β] (σ : Equiv.Perm α) (F : ℕ → β) :
    (∏ i : Orbit σ, F (weight σ i)) =
    ((σ.cycleType + Multiset.replicate (Fintype.card α - σ.support.card) 1).map F).prod := by
  classical
  rw [Fintype.prod_sum_type]
  simp only [weight, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_compl]
  congr 1
  rw [cycleType_def, Multiset.map_map]
  exact Finset.prod_coe_sort σ.cycleFactorsFinset (fun c : Equiv.Perm α => F c.support.card)

open scoped Classical

/-- A product of truncated geometric polynomials counts bounded weighted tuples. -/
theorem weightedGeometric_coeff_card {ι : Type*} [Fintype ι] (w : ι → ℕ) (d : ℕ) :
    (∏ i, ∑ j ∈ Finset.range (d + 1), (X : Polynomial ℕ) ^ (w i * j)).coeff d =
      Fintype.card {u : ι → Fin (d + 1) // ∑ i, w i * (u i : ℕ) = d} := by
  classical
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum, finsetSum_coeff, coeff_X_pow]
  rw [Fintype.card_subtype]
  simp [eq_comm, Finset.sum_boole]

/-- The nontrivial cycle lengths determine the missing unit parts of a partition. -/
theorem partition_parts {k : ℕ} (μ : Nat.Partition k) (σ : Equiv.Perm (Fin k))
    (h : σ.cycleType = μ.parts.filter (2 ≤ ·)) :
    μ.parts = σ.cycleType + Multiset.replicate (k - σ.support.card) 1 := by
  let small := μ.parts.filter (fun t => ¬ 2 ≤ t)
  have ho : small = Multiset.replicate small.card 1 := by
    refine Multiset.eq_replicate_card.mpr ?_
    intro t ht
    obtain ⟨hm, hn⟩ := Multiset.mem_filter.mp ht
    have := μ.parts_pos hm
    omega
  have split : σ.cycleType + small = μ.parts := by
    rw [h]
    exact Multiset.filter_add_not _ _
  have hs := congrArg Multiset.sum split
  rw [Multiset.sum_add, σ.sum_cycleType, ho, Multiset.sum_replicate, μ.parts_sum] at hs
  simp at hs
  rw [← split, ho]
  congr 2
  omega

end
end FixedCoefficient

theorem OMA.solution : OMA.R_mo_66311_R1_H1_R1.H1 := by
  intro k μ σ hσ d
  refine (FixedCoefficient.weighted_card σ d).trans ?_
  have hw := FixedCoefficient.weightedGeometric_coeff_card (FixedCoefficient.weight σ) d
  have card_irrel (T : Type) (F G : Fintype T) : @Fintype.card T F = @Fintype.card T G := by
    rw [Subsingleton.elim F G]
  refine (card_irrel _ _ _).trans (hw.symm.trans ?_)
  rw [FixedCoefficient.partition_parts μ σ hσ]
  apply congrArg (fun p : ℕ[X] => p.coeff d)
  simpa only [Fintype.card_fin] using
    FixedCoefficient.prod_orbit_weights σ
      (fun r => ∑ j ∈ Finset.range (d + 1), (X : ℕ[X]) ^ (r * j))
