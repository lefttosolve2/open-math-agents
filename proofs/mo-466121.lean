import OMAStatements.S_mo_466121
import Mathlib

open Filter Topology

namespace OMA.S_mo_466121

private lemma finite_norm_le (k M : ℕ) :
    {w : FreeGroup (Fin k) | w.norm ≤ M}.Finite := by
  have hfin_list : {l : List (Fin k × Bool) | l.length ≤ M}.Finite := by
    let g : (Σ n : Fin (M + 1), (Fin n → Fin k × Bool)) → List (Fin k × Bool) :=
      fun p => List.ofFn p.2
    refine (Set.finite_range g).subset ?_
    intro l hl
    refine ⟨⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i => l.get i⟩, ?_⟩
    simp [g]
  exact hfin_list.preimage (FreeGroup.toWord_injective.injOn)

private lemma lift_surjective_of_closure_top {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    Function.Surjective (FreeGroup.lift s) := by
  intro g
  have hmem : g ∈ (FreeGroup.lift s).range := by
    have hle : Subgroup.closure (Set.range s) ≤ (FreeGroup.lift s).range := by
      rw [Subgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨FreeGroup.of a, by simp⟩
    rw [hs] at hle
    exact hle trivial
  exact hmem

private lemma exists_min_word {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) (g : G) :
    ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g ∧ w.norm = wordNorm s g := by
  rcases lift_surjective_of_closure_top s hs g with ⟨w₀, hw₀⟩
  have hne : {n : ℕ | ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g ∧ w.norm = n}.Nonempty :=
    ⟨w₀.norm, w₀, hw₀, rfl⟩
  exact Nat.sInf_mem hne

private lemma wordNorm_le_of_lift {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    (w : FreeGroup (Fin k)) : wordNorm s (FreeGroup.lift s w) ≤ w.norm :=
  Nat.sInf_le ⟨w, rfl, rfl⟩

end OMA.S_mo_466121

theorem OMA.solution : type_of% @OMA.S_mo_466121.main := by
  classical
  intro k Γ hΓ s hs
  let F := FreeGroup (Fin k)
  have : Countable F := Function.Injective.countable FreeGroup.toWord_injective
  let χ : ℕ → (F → Bool) := fun i w => decide (FreeGroup.lift (s i) w = 1)
  have hseq : IsSeqCompact (Set.univ : Set (F → Bool)) := isCompact_univ.isSeqCompact
  rcases hseq (fun n => Set.mem_univ (χ n)) with ⟨L, _, φ, hφmono, hφtend⟩
  have hpoint : ∀ w : F, ∀ᶠ j in atTop, χ (φ j) w = L w := by
    intro w
    have hw : Tendsto (fun j => χ (φ j) w) atTop (𝓝 (L w)) :=
      (tendsto_pi_nhds.mp hφtend) w
    have hmem : {L w} ∈ 𝓝 (L w) := (isOpen_discrete {L w}).mem_nhds rfl
    filter_upwards [hw.eventually hmem] with j hj
    exact Set.mem_singleton_iff.mp hj
  let N : Subgroup F :=
    { carrier := {w : F | L w = true}
      one_mem' := by
        have h1 : ∀ᶠ j in atTop, χ (φ j) 1 = L 1 := hpoint 1
        rcases h1.exists with ⟨j, hj⟩
        change L 1 = true
        rw [← hj]
        simp [χ]
      mul_mem' := by
        intro a b ha hb
        have h1 := ((hpoint a).and (hpoint b)).and (hpoint (a * b))
        rcases h1.exists with ⟨j, ⟨hja, hjb⟩, hjab⟩
        have ha' : FreeGroup.lift (s (φ j)) a = 1 := by
          have : decide (FreeGroup.lift (s (φ j)) a = 1) = true := hja.trans ha
          exact of_decide_eq_true this
        have hb' : FreeGroup.lift (s (φ j)) b = 1 := by
          have : decide (FreeGroup.lift (s (φ j)) b = 1) = true := hjb.trans hb
          exact of_decide_eq_true this
        change L (a * b) = true
        rw [← hjab]
        simp [χ, ha', hb']
      inv_mem' := by
        intro a ha
        have h1 := (hpoint a).and (hpoint a⁻¹)
        rcases h1.exists with ⟨j, hja, hjai⟩
        have ha' : FreeGroup.lift (s (φ j)) a = 1 := by
          have : decide (FreeGroup.lift (s (φ j)) a = 1) = true := hja.trans ha
          exact of_decide_eq_true this
        change L a⁻¹ = true
        rw [← hjai]
        simp [χ, ha'] }
  have hNnormal : N.Normal := by
    constructor
    intro a ha g
    have h1 := (hpoint a).and (hpoint (g * a * g⁻¹))
    rcases h1.exists with ⟨j, hja, hjc⟩
    have ha' : FreeGroup.lift (s (φ j)) a = 1 := by
      have : decide (FreeGroup.lift (s (φ j)) a = 1) = true := hja.trans ha
      exact of_decide_eq_true this
    change L (g * a * g⁻¹) = true
    rw [← hjc]
    simp [χ, ha']
  let Δ : Type := F ⧸ N
  let t : Fin k → Δ := fun a => QuotientGroup.mk (FreeGroup.of a)
  have hlift_t : FreeGroup.lift t = QuotientGroup.mk' N := by
    apply FreeGroup.ext_hom
    intro a
    simp [t]
    rfl
  have htgen : Subgroup.closure (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    intro δ _
    rcases QuotientGroup.mk'_surjective N δ with ⟨w, rfl⟩
    rw [← hlift_t]
    have hmem : ∀ u : F, FreeGroup.lift t u ∈ Subgroup.closure (Set.range t) := by
      intro u
      induction u using FreeGroup.induction_on with
      | C1 => simp
      | of a =>
        simp only [FreeGroup.lift_apply_of]
        exact Subgroup.subset_closure ⟨a, rfl⟩
      | inv_of a _ =>
        simp only [map_inv, FreeGroup.lift_apply_of]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨a, rfl⟩)
      | mul x y hx hy =>
        rw [map_mul]
        exact Subgroup.mul_mem _ hx hy
    exact hmem w
  have hker_t : ∀ w : F, FreeGroup.lift t w = 1 ↔ L w = true := by
    intro w
    rw [hlift_t]
    exact QuotientGroup.eq_one_iff w
  have hex_J : ∀ M : ℕ, ∃ J : ℕ, ∀ j ≥ J, ∀ w : F, w.norm ≤ 2 * M →
      (FreeGroup.lift (s (φ j)) w = 1 ↔ FreeGroup.lift t w = 1) := by
    intro M
    have hfin := OMA.S_mo_466121.finite_norm_le k (2 * M)
    have hall : ∀ᶠ j in atTop, ∀ w ∈ hfin.toFinset, χ (φ j) w = L w := by
      induction hfin.toFinset using Finset.induction_on with
      | empty => exact Eventually.of_forall fun _ _ h => absurd h (Finset.notMem_empty _)
      | insert a s _ ih =>
        filter_upwards [hpoint a, ih] with j hja hjs w hw
        rcases Finset.mem_insert.mp hw with rfl | hws
        · exact hja
        · exact hjs w hws
    rcases Filter.eventually_atTop.mp hall with ⟨J, hJ⟩
    refine ⟨J, fun j hj w hw => ?_⟩
    have hmem : w ∈ hfin.toFinset := hfin.mem_toFinset.mpr hw
    have heq : χ (φ j) w = L w := hJ j hj w hmem
    rw [hker_t w, ← heq]
    simp [χ]
  choose J hJ using hex_J
  let r : ℕ → ℕ := fun j =>
    ((Finset.range (j + 1)).filter (fun M => ∀ w : F, w.norm ≤ 2 * M →
      (FreeGroup.lift (s (φ j)) w = 1 ↔ FreeGroup.lift t w = 1))).max'
      ⟨0, by
        simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and, mul_zero]
        intro w hw
        have hw1 : w = 1 := FreeGroup.norm_eq_zero.mp (Nat.eq_zero_of_le_zero hw)
        subst hw1
        simp⟩
  have hr_agree : ∀ j : ℕ, ∀ w : F, w.norm ≤ 2 * r j →
      (FreeGroup.lift (s (φ j)) w = 1 ↔ FreeGroup.lift t w = 1) := by
    intro j
    have hmem := Finset.max'_mem _ (⟨0, by
      simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and, mul_zero]
      intro w hw
      have hw1 : w = 1 := FreeGroup.norm_eq_zero.mp (Nat.eq_zero_of_le_zero hw)
      subst hw1
      simp⟩ : ((Finset.range (j + 1)).filter (fun M => ∀ w : F, w.norm ≤ 2 * M →
        (FreeGroup.lift (s (φ j)) w = 1 ↔ FreeGroup.lift t w = 1))).Nonempty)
    exact (Finset.mem_filter.mp hmem).2
  have hr_tend : Tendsto r atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨max M (J M), fun j hj => ?_⟩
    apply Finset.le_max'
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (le_trans (le_max_left _ _) hj),
      hJ M j (le_trans (le_max_right _ _) hj)⟩
  refine ⟨φ, hφmono, Δ, inferInstance, t, htgen, r, hr_tend, ?_⟩
  intro j
  let rep : Δ → F := fun δ => Classical.choose (OMA.S_mo_466121.exists_min_word t htgen δ)
  have hrep_lift : ∀ δ : Δ, FreeGroup.lift t (rep δ) = δ :=
    fun δ => (Classical.choose_spec (OMA.S_mo_466121.exists_min_word t htgen δ)).1
  have hrep_norm : ∀ δ : Δ, (rep δ).norm = OMA.S_mo_466121.wordNorm t δ :=
    fun δ => (Classical.choose_spec (OMA.S_mo_466121.exists_min_word t htgen δ)).2
  let f : Δ → Γ (φ j) := fun δ => FreeGroup.lift (s (φ j)) (rep δ)
  have hwelldef : ∀ (δ : Δ) (w : F), w.norm ≤ r j → FreeGroup.lift t w = δ →
      f δ = FreeGroup.lift (s (φ j)) w := by
    intro δ w hw hlift
    have hδr : (rep δ).norm ≤ r j := by
      rw [hrep_norm δ, ← hlift]
      exact le_trans (OMA.S_mo_466121.wordNorm_le_of_lift t w) hw
    have hnorm : (rep δ * w⁻¹).norm ≤ 2 * r j := by
      calc (rep δ * w⁻¹).norm ≤ (rep δ).norm + (w⁻¹).norm := FreeGroup.norm_mul_le _ _
        _ = (rep δ).norm + w.norm := by rw [FreeGroup.norm_inv_eq]
        _ ≤ r j + r j := Nat.add_le_add hδr hw
        _ = 2 * r j := by ring
    have h1t : FreeGroup.lift t (rep δ * w⁻¹) = 1 := by
      rw [map_mul, map_inv, hrep_lift, hlift, mul_inv_cancel]
    have h1s : FreeGroup.lift (s (φ j)) (rep δ * w⁻¹) = 1 :=
      (hr_agree j _ hnorm).mpr h1t
    rw [map_mul, map_inv, mul_inv_eq_one] at h1s
    exact h1s
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro δ hδ
    change OMA.S_mo_466121.wordNorm (s (φ j)) (f δ) ≤ r j
    exact le_trans (OMA.S_mo_466121.wordNorm_le_of_lift (s (φ j)) (rep δ))
      (by rw [hrep_norm δ]; exact hδ)
  · intro δ₁ hδ₁ δ₂ hδ₂ hfeq
    have hnorm : (rep δ₁ * (rep δ₂)⁻¹).norm ≤ 2 * r j := by
      calc (rep δ₁ * (rep δ₂)⁻¹).norm ≤ (rep δ₁).norm + ((rep δ₂)⁻¹).norm :=
            FreeGroup.norm_mul_le _ _
        _ = (rep δ₁).norm + (rep δ₂).norm := by rw [FreeGroup.norm_inv_eq]
        _ ≤ r j + r j := Nat.add_le_add (by rw [hrep_norm]; exact hδ₁) (by rw [hrep_norm]; exact hδ₂)
        _ = 2 * r j := by ring
    have h1s : FreeGroup.lift (s (φ j)) (rep δ₁ * (rep δ₂)⁻¹) = 1 := by
      rw [map_mul, map_inv, mul_inv_eq_one]
      exact hfeq
    have h1t : FreeGroup.lift t (rep δ₁ * (rep δ₂)⁻¹) = 1 :=
      (hr_agree j _ hnorm).mp h1s
    rw [map_mul, map_inv, hrep_lift, hrep_lift, mul_inv_eq_one] at h1t
    exact h1t
  · intro γ hγ
    rcases OMA.S_mo_466121.exists_min_word (s (φ j)) (hs (φ j)) γ with ⟨w, hwlift, hwnorm⟩
    have hwr : w.norm ≤ r j := by rw [hwnorm]; exact hγ
    refine ⟨FreeGroup.lift t w, ?_, ?_⟩
    · exact le_trans (OMA.S_mo_466121.wordNorm_le_of_lift t w) hwr
    · rw [hwelldef (FreeGroup.lift t w) w hwr rfl, hwlift]
  · intro δ₁ δ₂ hsum
    have hnorm : (rep δ₁ * (rep δ₂)⁻¹).norm ≤ r j := by
      calc (rep δ₁ * (rep δ₂)⁻¹).norm ≤ (rep δ₁).norm + ((rep δ₂)⁻¹).norm :=
            FreeGroup.norm_mul_le _ _
        _ = OMA.S_mo_466121.wordNorm t δ₁ + OMA.S_mo_466121.wordNorm t δ₂ := by
            rw [FreeGroup.norm_inv_eq, hrep_norm, hrep_norm]
        _ ≤ r j := hsum
    have hlift : FreeGroup.lift t (rep δ₁ * (rep δ₂)⁻¹) = δ₁ * δ₂⁻¹ := by
      rw [map_mul, map_inv, hrep_lift, hrep_lift]
    rw [hwelldef (δ₁ * δ₂⁻¹) (rep δ₁ * (rep δ₂)⁻¹) hnorm hlift, map_mul, map_inv]
