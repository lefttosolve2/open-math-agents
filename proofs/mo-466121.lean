import OMAStatements.S_mo_466121
import Mathlib

namespace MO466121

open Filter OMA.S_mo_466121

theorem subseq_aux {α : Type} [Countable α] (P : ℕ → α → Prop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ a, (∀ᶠ j in atTop, P (φ j) a) ∨ (∀ᶠ j in atTop, ¬ P (φ j) a) := by
  classical
  obtain ⟨b, φ, hφ, hb⟩ :=
    CompactSpace.tendsto_subseq (fun (i : ℕ) (a : α) => decide (P i a))
  refine ⟨φ, hφ, fun a => ?_⟩
  have h := (tendsto_pi_nhds.1 hb) a
  rw [nhds_discrete, tendsto_pure] at h
  cases hba : b a
  · right
    exact h.mono fun j hj => by simpa [hba] using hj
  · left
    exact h.mono fun j hj => by simpa [hba] using hj

theorem wordNorm_le {G : Type} [Group G] {k : ℕ} (s : Fin k → G) (w : FreeGroup (Fin k)) :
    wordNorm s (FreeGroup.lift s w) ≤ w.norm :=
  Nat.sInf_le ⟨w, rfl, rfl⟩

theorem exists_word {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    (hs : Function.Surjective (FreeGroup.lift s)) (g : G) :
    ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g ∧ w.norm = wordNorm s g := by
  obtain ⟨w, hw⟩ := hs g
  exact Nat.sInf_mem
    (s := {n | ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g ∧ w.norm = n}) ⟨_, w, hw, rfl⟩

theorem local_iso {k : ℕ} {G H : Type} [Group G] [Group H] (s : Fin k → G) (t : Fin k → H)
    (hs : Function.Surjective (FreeGroup.lift s)) (ht : Function.Surjective (FreeGroup.lift t))
    (r : ℕ)
    (hA : ∀ w : FreeGroup (Fin k), w.norm ≤ 2 * r →
      (FreeGroup.lift s w = 1 ↔ FreeGroup.lift t w = 1)) :
    ∃ f : H → G, Set.BijOn f (ball t r) (ball s r) ∧
      ∀ δ₁ δ₂ : H, wordNorm t δ₁ + wordNorm t δ₂ ≤ r → f (δ₁ * δ₂⁻¹) = f δ₁ * (f δ₂)⁻¹ := by
  have key : ∀ u v : FreeGroup (Fin k), u.norm ≤ r → v.norm ≤ r →
      (FreeGroup.lift s u = FreeGroup.lift s v ↔ FreeGroup.lift t u = FreeGroup.lift t v) := by
    intro u v hu hv
    have h := hA (u * v⁻¹) (by
      have := FreeGroup.norm_mul_le u v⁻¹
      rw [FreeGroup.norm_inv_eq] at this
      omega)
    rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_one] at h
    exact h
  choose c hc1 hc2 using exists_word t ht
  refine ⟨fun h => FreeGroup.lift s (c h), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro h hh
    exact (wordNorm_le s (c h)).trans ((hc2 h).le.trans hh)
  · intro h1 hh1 h2 hh2 he
    have := (key (c h1) (c h2) ((hc2 h1).le.trans hh1) ((hc2 h2).le.trans hh2)).1 he
    rwa [hc1, hc1] at this
  · intro g hg
    obtain ⟨w, hw1, hw2⟩ := exists_word s hs g
    have hwr : w.norm ≤ r := hw2.le.trans hg
    have hb : wordNorm t (FreeGroup.lift t w) ≤ r := (wordNorm_le t w).trans hwr
    refine ⟨FreeGroup.lift t w, hb, ?_⟩
    have := (key (c (FreeGroup.lift t w)) w ((hc2 _).le.trans hb) hwr).2 (hc1 _)
    rw [hw1] at this
    exact this
  · intro δ₁ δ₂ hδ
    have h1 : (c δ₁ * (c δ₂)⁻¹).norm ≤ r := by
      have := FreeGroup.norm_mul_le (c δ₁) (c δ₂)⁻¹
      rw [FreeGroup.norm_inv_eq, hc2, hc2] at this
      omega
    have h2 : (c (δ₁ * δ₂⁻¹)).norm ≤ r := by
      rw [hc2]
      have := wordNorm_le t (c δ₁ * (c δ₂)⁻¹)
      rw [map_mul, map_inv, hc1, hc1] at this
      omega
    have := (key (c (δ₁ * δ₂⁻¹)) (c δ₁ * (c δ₂)⁻¹) h2 h1).2
      (by rw [hc1, map_mul, map_inv, hc1, hc1])
    show FreeGroup.lift s (c (δ₁ * δ₂⁻¹)) = FreeGroup.lift s (c δ₁) * (FreeGroup.lift s (c δ₂))⁻¹
    rw [this, map_mul, map_inv]

def limSub {k : ℕ} (Γ : ℕ → Type) [∀ i, Group (Γ i)] (s : ∀ i, Fin k → Γ i) :
    Subgroup (FreeGroup (Fin k)) where
  carrier := {w | ∀ᶠ j in atTop, FreeGroup.lift (s j) w = 1}
  mul_mem' := fun ha hb => (ha.and hb).mono fun j h => by
    rw [map_mul, h.1, h.2, one_mul]
  one_mem' := Filter.Eventually.of_forall fun j => map_one _
  inv_mem' := fun ha => ha.mono fun j h => by
    rw [map_inv, h, inv_one]

theorem mem_limSub {k : ℕ} (Γ : ℕ → Type) [∀ i, Group (Γ i)] (s : ∀ i, Fin k → Γ i)
    (w : FreeGroup (Fin k)) :
    w ∈ limSub Γ s ↔ ∀ᶠ j in atTop, FreeGroup.lift (s j) w = 1 := Iff.rfl

theorem limSub_normal {k : ℕ} (Γ : ℕ → Type) [∀ i, Group (Γ i)] (s : ∀ i, Fin k → Γ i) :
    (limSub Γ s).Normal :=
  ⟨fun n hn g => by
    rw [mem_limSub] at hn ⊢
    exact hn.mono fun j h => by rw [map_mul, map_mul, h, mul_one, map_inv, mul_inv_cancel]⟩

end MO466121

theorem OMA.solution : type_of% @OMA.S_mo_466121.main := by
  intro k Γ _ s hs
  classical
  have hsurj : ∀ i, Function.Surjective (FreeGroup.lift (s i)) := fun i =>
    FreeGroup.lift_surjective_iff_closure_range_eq_top.2 (hs i)
  obtain ⟨φ, hφ, hsub⟩ :=
    MO466121.subseq_aux (fun i (w : FreeGroup (Fin k)) => FreeGroup.lift (s i) w = 1)
  let N : Subgroup (FreeGroup (Fin k)) := MO466121.limSub (fun j => Γ (φ j)) (fun j => s (φ j))
  haveI : N.Normal := MO466121.limSub_normal _ _
  have hN : ∀ w, ∀ᶠ j in Filter.atTop, (FreeGroup.lift (s (φ j)) w = 1 ↔ w ∈ N) := by
    intro w
    rcases hsub w with h | h
    · exact h.mono fun j hj => ⟨fun _ => h, fun _ => hj⟩
    · have hn : w ∉ N := fun hw => by
        obtain ⟨j, hj1, hj2⟩ := (h.and hw).exists
        exact hj1 hj2
      exact h.mono fun j hj => ⟨fun h' => (hj h').elim, fun h' => (hn h').elim⟩
  let t : Fin k → FreeGroup (Fin k) ⧸ N := fun i => QuotientGroup.mk (FreeGroup.of i)
  have ht : ∀ w, FreeGroup.lift t w = QuotientGroup.mk w := by
    intro w
    have : FreeGroup.lift t = QuotientGroup.mk' N := by
      ext i
      simp [t]
    rw [this]
    rfl
  have htsurj : Function.Surjective (FreeGroup.lift t) := by
    intro x
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨w, ht w⟩
  have hball : ∀ R : ℕ, ∀ᶠ j in Filter.atTop, ∀ w : FreeGroup (Fin k), w.norm ≤ R →
      (FreeGroup.lift (s (φ j)) w = 1 ↔ FreeGroup.lift t w = 1) := by
    intro R
    have hfin : {w : FreeGroup (Fin k) | w.norm ≤ R}.Finite :=
      (List.finite_length_le (Fin k × Bool) R).preimage FreeGroup.toWord_injective.injOn
    refine ((Filter.eventually_all_finite hfin).2 fun w _ => hN w).mono fun j hj w hw => ?_
    rw [ht, QuotientGroup.eq_one_iff]
    exact hj w hw
  refine ⟨φ, hφ, FreeGroup (Fin k) ⧸ N, inferInstance, t,
    FreeGroup.lift_surjective_iff_closure_range_eq_top.1 htsurj, ?_⟩
  unfold OMA.S_mo_466121.ConvergesTo
  refine ⟨fun j => Nat.findGreatest (fun m => ∀ w : FreeGroup (Fin k), w.norm ≤ 2 * m →
      (FreeGroup.lift (s (φ j)) w = 1 ↔ FreeGroup.lift t w = 1)) j, ?_, fun j => ?_⟩
  · refine Filter.tendsto_atTop.2 fun b => ?_
    exact ((hball (2 * b)).and (Filter.eventually_ge_atTop b)).mono fun j hj =>
      Nat.le_findGreatest hj.2 hj.1
  · apply MO466121.local_iso (s (φ j)) t (hsurj _) htsurj
    refine Nat.findGreatest_spec (P := fun m => ∀ w : FreeGroup (Fin k), w.norm ≤ 2 * m →
      (FreeGroup.lift (s (φ j)) w = 1 ↔ FreeGroup.lift t w = 1)) (Nat.zero_le j) ?_
    intro w hw
    have : w = 1 := FreeGroup.norm_eq_zero.1 (by omega)
    subst this
    simp
