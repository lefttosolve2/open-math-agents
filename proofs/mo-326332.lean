import OMAStatements.S_mo_326332
import Mathlib

-- Credit: @Oceanswave

/-!
# Infinite Δ-System Lemma for Meet Semilattices

We first establish the infinite Δ-system (sunflower) lemma for infinite families of finite sets
of uniformly bounded cardinality by induction on the bound `k`. Mapping each element `x` of the
meet semilattice to its finite principal ideal `Set.Iic x` is injective and sends meets to
intersections, yielding an infinite subfamily with constant pairwise meet.
-/

private lemma finset_delta_system {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (S : Set (Finset α)), S.Infinite → (∀ s ∈ S, s.card ≤ k) →
      ∃ T ⊆ S, T.Infinite ∧ ∃ R : Finset α, T.Pairwise (fun s t => s ∩ t = R) := by
  intro k
  induction k with
  | zero =>
    intro S hS hcard
    exfalso
    have hsub : S ⊆ {∅} := fun s hs =>
      Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard s hs)))
    exact hS ((Set.finite_singleton ∅).subset hsub)
  | succ k ihk =>
    intro S hS hcard
    by_cases hfreq : ∃ a : α, {s ∈ S | a ∈ s}.Infinite
    · rcases hfreq with ⟨a, ha⟩
      let S_a : Set (Finset α) := {s ∈ S | a ∈ s}
      let S' : Set (Finset α) := (fun s : Finset α => s.erase a) '' S_a
      have hinj_erase : Set.InjOn (fun s : Finset α => s.erase a) S_a := by
        intro s₁ hs₁ s₂ hs₂ hEq
        have := congrArg (insert a) hEq
        rwa [Finset.insert_erase hs₁.2, Finset.insert_erase hs₂.2] at this
      have hS'_inf : S'.Infinite := (Set.infinite_image_iff hinj_erase).mpr ha
      have hS'_card : ∀ t ∈ S', t.card ≤ k := by
        rintro t ⟨s, hs, rfl⟩
        have hcs : s.card ≤ k + 1 := hcard s hs.1
        rw [Finset.card_erase_of_mem hs.2]
        omega
      obtain ⟨T', hT'sub, hT'inf, R', hR'⟩ := ihk S' hS'_inf hS'_card
      have hnotMem : ∀ t ∈ T', a ∉ t := by
        intro t ht
        rcases hT'sub ht with ⟨s, -, rfl⟩
        exact Finset.notMem_erase a s
      have hinj_ins : Set.InjOn (insert a) T' := by
        intro t₁ ht₁ t₂ ht₂ hEq
        have := congrArg (fun u : Finset α => u.erase a) hEq
        rwa [Finset.erase_insert (hnotMem t₁ ht₁), Finset.erase_insert (hnotMem t₂ ht₂)] at this
      refine ⟨insert a '' T', ?_, (Set.infinite_image_iff hinj_ins).mpr hT'inf, insert a R', ?_⟩
      · rintro u ⟨t, ht, rfl⟩
        rcases hT'sub ht with ⟨s, hs, rfl⟩
        rw [Finset.insert_erase hs.2]
        exact hs.1
      · rintro u ⟨t₁, ht₁, rfl⟩ v ⟨t₂, ht₂, rfl⟩ huv
        have htne : t₁ ≠ t₂ := fun h => huv (by rw [h])
        have hinter : t₁ ∩ t₂ = R' := hR' ht₁ ht₂ htne
        rw [← hinter]
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        tauto
    · have hfin : ∀ a : α, {s ∈ S | a ∈ s}.Finite := fun a =>
        not_not.mp fun hinf => hfreq ⟨a, hinf⟩
      let S₀ : Set (Finset α) := S \ {∅}
      have hS₀ : S₀.Infinite := hS.sdiff (Set.finite_singleton ∅)
      have hex : ∀ B : Finset α, ∃ s ∈ S₀, Disjoint s B := by
        intro B
        let U : Set (Finset α) := ⋃ a ∈ (B : Set α), {s ∈ S | a ∈ s}
        have hU : U.Finite := B.finite_toSet.biUnion fun a _ => hfin a
        obtain ⟨s, hs⟩ := (hS₀.sdiff hU).nonempty
        refine ⟨s, hs.1, Finset.disjoint_left.mpr fun a has haB => hs.2 ?_⟩
        exact Set.mem_biUnion (Finset.mem_coe.mpr haB) ⟨hs.1.1, has⟩
      let pair : ℕ → Finset α × Finset α :=
        Nat.rec (let s := (hex ∅).choose; (s, s))
          (fun _ prev => let s := (hex prev.2).choose; (s, prev.2 ∪ s))
      have hmem : ∀ n, (pair n).1 ∈ S₀ := by
        intro n
        cases n with
        | zero => exact (hex ∅).choose_spec.1
        | succ m => exact (hex (pair m).2).choose_spec.1
      have hsub : ∀ i n, i ≤ n → (pair i).1 ⊆ (pair n).2 := by
        clear ihk
        intro i n
        induction n with
        | zero =>
          intro hi
          have h0 : i = 0 := Nat.eq_zero_of_le_zero hi
          subst h0
          exact Finset.Subset.refl _
        | succ m ihn =>
          intro hi
          rcases Nat.eq_or_lt_of_le hi with rfl | hlt
          · exact Finset.subset_union_right
          · exact (ihn (Nat.le_of_lt_succ hlt)).trans Finset.subset_union_left
      have hdisj : ∀ i j, i < j → Disjoint (pair j).1 (pair i).1 := by
        intro i j hij
        cases j with
        | zero => omega
        | succ m => exact Disjoint.mono_right (hsub i m (by omega)) (hex (pair m).2).choose_spec.2
      have hinj : Function.Injective (fun n => (pair n).1) := by
        intro i j hij
        by_contra hne
        have hd : Disjoint (pair i).1 (pair i).1 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simpa only [hij] using hdisj i j hlt
          · simpa only [hij] using (hdisj j i hgt).symm
        have hempty : (pair i).1 = ∅ := by
          have := Finset.disjoint_iff_inter_eq_empty.mp hd
          rwa [Finset.inter_self] at this
        exact (hmem i).2 (Set.mem_singleton_iff.mpr hempty)
      refine ⟨Set.range (fun n => (pair n).1), ?_, Set.infinite_range_of_injective hinj, ∅, ?_⟩
      · rintro s ⟨n, rfl⟩
        exact (hmem n).1
      · rintro u ⟨i, rfl⟩ v ⟨j, rfl⟩ huv
        have hij : i ≠ j := fun h => huv (by rw [h])
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact Finset.disjoint_iff_inter_eq_empty.mp (hdisj i j hlt).symm
        · exact Finset.disjoint_iff_inter_eq_empty.mp (hdisj j i hgt)

theorem OMA.solution : type_of% @OMA.S_mo_326332.main := by
  classical
  intro P _ F k hF hIic
  let φ : P → Finset P := fun x => if hx : x ∈ F then (hIic x hx).choose else ∅
  have hφ_set : ∀ x ∈ F, (φ x : Set P) = Set.Iic x := fun x hx => by
    simp only [φ, dif_pos hx]
    exact (hIic x hx).choose_spec.1
  have hφ_card : ∀ x ∈ F, (φ x).card ≤ k := fun x hx => by
    simp only [φ, dif_pos hx]
    exact (hIic x hx).choose_spec.2
  have hφ_inj : Set.InjOn φ F := by
    intro x hx y hy hEq
    have hI : Set.Iic x = Set.Iic y := by
      rw [← hφ_set x hx, ← hφ_set y hy, hEq]
    exact Set.Iic_inj.mp hI
  have hS_inf : (φ '' F).Infinite := (Set.infinite_image_iff hφ_inj).mpr hF
  have hS_card : ∀ s ∈ φ '' F, s.card ≤ k := by
    rintro s ⟨x, hx, rfl⟩
    exact hφ_card x hx
  obtain ⟨T', hT'sub, hT'inf, R, hR⟩ := finset_delta_system k (φ '' F) hS_inf hS_card
  let T : Set P := {x ∈ F | φ x ∈ T'}
  have hT_img : φ '' T = T' := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hs
      rcases hT'sub hs with ⟨x, hxF, rfl⟩
      exact ⟨x, ⟨hxF, hs⟩, rfl⟩
  have hT_inf : T.Infinite := fun hfin => hT'inf (hT_img ▸ hfin.image φ)
  obtain ⟨x₀, hx₀⟩ := hT_inf.nonempty
  obtain ⟨y₀, hy₀⟩ := (hT_inf.sdiff (Set.finite_singleton x₀)).nonempty
  have hxy₀ : x₀ ≠ y₀ := fun h => hy₀.2 (Set.mem_singleton_iff.mpr h.symm)
  have hR_eq : (R : Set P) = Set.Iic (x₀ ⊓ y₀) := by
    have hne : φ x₀ ≠ φ y₀ := fun h => hxy₀ (hφ_inj hx₀.1 hy₀.1.1 h)
    rw [← hR hx₀.2 hy₀.1.2 hne, Finset.coe_inter, hφ_set x₀ hx₀.1, hφ_set y₀ hy₀.1.1,
      Set.Iic_inter_Iic]
  refine ⟨T, fun _ hx => hx.1, hT_inf, x₀ ⊓ y₀, ?_⟩
  intro x hx y hy hxy
  have hne : φ x ≠ φ y := fun h => hxy (hφ_inj hx.1 hy.1 h)
  have hI : Set.Iic (x ⊓ y) = Set.Iic (x₀ ⊓ y₀) := by
    rw [← Set.Iic_inter_Iic, ← hφ_set x hx.1, ← hφ_set y hy.1, ← Finset.coe_inter,
      hR hx.2 hy.2 hne, hR_eq]
  exact Set.Iic_inj.mp hI
