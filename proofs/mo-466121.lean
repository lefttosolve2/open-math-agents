import OMAStatements.S_mo_466121
import Mathlib

namespace OMA.MO466121
open OMA.S_mo_466121 Filter Topology

lemma finite_norm_le (k n : ℕ) : {w : FreeGroup (Fin k) | w.norm ≤ n}.Finite := by
  have h := (List.finite_length_le (Fin k × Bool) n).preimage
    (FreeGroup.toWord_injective (α := Fin k)).injOn
  exact h.subset (fun w hw => hw)

/-- Subsequence along which membership of every word stabilises. -/
lemma extract (k : ℕ) (N : ℕ → Set (FreeGroup (Fin k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : Set (FreeGroup (Fin k)),
      ∀ w, ∀ᶠ j in atTop, (w ∈ N (φ j) ↔ w ∈ L) := by
  classical
  let x : ℕ → (FreeGroup (Fin k) → Bool) := fun i w => decide (w ∈ N i)
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq x
  refine ⟨φ, hφ, {w | a w = true}, fun w => ?_⟩
  have h1 := (tendsto_pi_nhds.mp ha) w
  rw [nhds_discrete, tendsto_pure] at h1
  filter_upwards [h1] with j hj
  simp only [← hj, Function.comp, x, decide_eq_true_eq]

section general
variable {G : Type} [Group G] {k : ℕ} (s : Fin k → G)

lemma wn_le (w : FreeGroup (Fin k)) : wordNorm s (FreeGroup.lift s w) ≤ w.norm :=
  Nat.sInf_le ⟨w, rfl, rfl⟩

lemma wn_exists (g : G) (h : ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g) :
    ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g ∧ w.norm = wordNorm s g := by
  have hne : {n | ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g ∧ w.norm = n}.Nonempty := by
    obtain ⟨w, hw⟩ := h
    exact ⟨w.norm, w, hw, rfl⟩
  exact Nat.sInf_mem hne

end general

/-- The generators of the quotient of the free group. -/
def tq {k : ℕ} (N : Subgroup (FreeGroup (Fin k))) [N.Normal] : Fin k → FreeGroup (Fin k) ⧸ N :=
  fun i => QuotientGroup.mk (FreeGroup.of i)

lemma lift_tq {k : ℕ} (N : Subgroup (FreeGroup (Fin k))) [N.Normal] (w : FreeGroup (Fin k)) :
    FreeGroup.lift (tq N) w = QuotientGroup.mk w := by
  have h : FreeGroup.lift (tq N) = QuotientGroup.mk' N := by
    ext i
    simp [tq]
  rw [h]
  rfl

lemma core {k : ℕ} {G : Type} [Group G] (s : Fin k → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) (N : Subgroup (FreeGroup (Fin k))) [N.Normal]
    (r : ℕ) (hP : ∀ w : FreeGroup (Fin k), w.norm ≤ 2 * r →
      (w ∈ (FreeGroup.lift s).ker ↔ w ∈ N)) :
    ∃ f : (FreeGroup (Fin k) ⧸ N) → G, Set.BijOn f (ball (tq N) r) (ball s r) ∧
      ∀ δ₁ δ₂ : FreeGroup (Fin k) ⧸ N, wordNorm (tq N) δ₁ + wordNorm (tq N) δ₂ ≤ r →
        f (δ₁ * δ₂⁻¹) = f δ₁ * (f δ₂)⁻¹ := by
  classical
  have hsurj : Function.Surjective (FreeGroup.lift s) :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hs
  have hrep : ∀ δ : FreeGroup (Fin k) ⧸ N, ∃ w : FreeGroup (Fin k),
      FreeGroup.lift (tq N) w = δ ∧ w.norm = wordNorm (tq N) δ := by
    intro δ
    apply wn_exists
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective δ
    exact ⟨w, by rw [lift_tq, hw]⟩
  choose rep hrep1 hrep2 using hrep
  have hrep1' : ∀ δ, (QuotientGroup.mk (rep δ) : FreeGroup (Fin k) ⧸ N) = δ := by
    intro δ; rw [← lift_tq]; exact hrep1 δ
  let f : (FreeGroup (Fin k) ⧸ N) → G := fun δ => FreeGroup.lift s (rep δ)
  -- any short word representing δ computes f δ
  have ha : ∀ (δ : FreeGroup (Fin k) ⧸ N) (w : FreeGroup (Fin k)), wordNorm (tq N) δ ≤ r →
      w.norm ≤ r → (QuotientGroup.mk w : FreeGroup (Fin k) ⧸ N) = δ → FreeGroup.lift s w = f δ := by
    intro δ w hδ hw hwδ
    have h1 : (rep δ)⁻¹ * w ∈ N := by
      rw [← QuotientGroup.eq, hrep1', hwδ]
    have h2 : ((rep δ)⁻¹ * w).norm ≤ 2 * r := by
      have := FreeGroup.norm_mul_le (rep δ)⁻¹ w
      rw [FreeGroup.norm_inv_eq, hrep2] at this
      omega
    have h3 := (hP _ h2).mpr h1
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h3
    exact h3.symm
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro δ hδ
    have h1 : wordNorm s (f δ) ≤ (rep δ).norm := wn_le s (rep δ)
    rw [hrep2] at h1
    exact le_trans h1 hδ
  · intro δ hδ δ' hδ' hff
    have h1 : (rep δ)⁻¹ * rep δ' ∈ (FreeGroup.lift s).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      exact hff
    have h2 : ((rep δ)⁻¹ * rep δ').norm ≤ 2 * r := by
      have := FreeGroup.norm_mul_le (rep δ)⁻¹ (rep δ')
      rw [FreeGroup.norm_inv_eq, hrep2, hrep2] at this
      have h3 : wordNorm (tq N) δ ≤ r := hδ
      have h4 : wordNorm (tq N) δ' ≤ r := hδ'
      omega
    have h3 := (hP _ h2).mp h1
    rw [← QuotientGroup.eq, hrep1', hrep1'] at h3
    exact h3
  · intro γ hγ
    obtain ⟨w, hw1, hw2⟩ := wn_exists s γ (hsurj γ)
    have hγ' : wordNorm s γ ≤ r := hγ
    have hwr : w.norm ≤ r := by omega
    have hδ : wordNorm (tq N) (QuotientGroup.mk w : FreeGroup (Fin k) ⧸ N) ≤ r := by
      have := wn_le (tq N) w
      rw [lift_tq] at this
      omega
    refine ⟨QuotientGroup.mk w, hδ, ?_⟩
    rw [← ha _ w hδ hwr rfl, hw1]
  · intro δ₁ δ₂ h
    have hw : (rep δ₁ * (rep δ₂)⁻¹).norm ≤ r := by
      have := FreeGroup.norm_mul_le (rep δ₁) (rep δ₂)⁻¹
      rw [FreeGroup.norm_inv_eq, hrep2, hrep2] at this
      omega
    have hmk : (QuotientGroup.mk (rep δ₁ * (rep δ₂)⁻¹) : FreeGroup (Fin k) ⧸ N) = δ₁ * δ₂⁻¹ := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hrep1', hrep1']
    have hδ : wordNorm (tq N) (δ₁ * δ₂⁻¹) ≤ r := by
      have := wn_le (tq N) (rep δ₁ * (rep δ₂)⁻¹)
      rw [lift_tq, hmk] at this
      omega
    rw [← ha _ _ hδ hw hmk, map_mul, map_inv]

end OMA.MO466121

open OMA.S_mo_466121 OMA.MO466121 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_466121.main := by
  classical
  intro k Γ _ s hs
  obtain ⟨φ, hφ, L, hL⟩ := extract k (fun i => ((FreeGroup.lift (s i)).ker : Set (FreeGroup (Fin k))))
  let N : Subgroup (FreeGroup (Fin k)) :=
    { carrier := {w | ∀ᶠ j in atTop, w ∈ (FreeGroup.lift (s (φ j))).ker}
      one_mem' := Eventually.of_forall (fun j => one_mem _)
      mul_mem' := fun ha hb => (ha.and hb).mono (fun j h => mul_mem h.1 h.2)
      inv_mem' := fun ha => ha.mono (fun j h => inv_mem h) }
  have hNmem : ∀ w, w ∈ N ↔ ∀ᶠ j in atTop, w ∈ (FreeGroup.lift (s (φ j))).ker := fun w => Iff.rfl
  have hNn : N.Normal := ⟨fun w hw g => by
    rw [hNmem] at hw ⊢
    exact hw.mono (fun j h => (inferInstance : ((FreeGroup.lift (s (φ j))).ker).Normal).conj_mem w h g)⟩
  have hkey : ∀ w, ∀ᶠ j in atTop, (w ∈ (FreeGroup.lift (s (φ j))).ker ↔ w ∈ N) := by
    intro w
    have h1 := hL w
    by_cases hw : w ∈ L
    · have h2 : ∀ᶠ j in atTop, w ∈ (FreeGroup.lift (s (φ j))).ker :=
        h1.mono (fun j h => h.mpr hw)
      exact h2.mono (fun j h => ⟨fun _ => (hNmem w).mpr h2, fun _ => h⟩)
    · have h2 : ∀ᶠ j in atTop, w ∉ (FreeGroup.lift (s (φ j))).ker :=
        h1.mono (fun j h hk => hw (h.mp hk))
      have h3 : w ∉ N := by
        intro hN
        obtain ⟨j, hj1, hj2⟩ := (((hNmem w).mp hN).and h2).exists
        exact hj2 hj1
      exact h2.mono (fun j h => ⟨fun hk => absurd hk h, fun hn => absurd hn h3⟩)
  let P : ℕ → ℕ → Prop := fun j r => ∀ w : FreeGroup (Fin k), w.norm ≤ 2 * r →
    (w ∈ (FreeGroup.lift (s (φ j))).ker ↔ w ∈ N)
  let r : ℕ → ℕ := fun j => Nat.findGreatest (P j) j
  have hP0 : ∀ j, P j 0 := by
    intro j w hw
    have hw1 : w = 1 := FreeGroup.norm_eq_zero.mp (by omega)
    rw [hw1]
    exact ⟨fun _ => one_mem _, fun _ => one_mem _⟩
  have hPr : ∀ j, P j (r j) := fun j => Nat.findGreatest_spec (Nat.zero_le j) (hP0 j)
  have hr : Tendsto r atTop atTop := by
    rw [tendsto_atTop]
    intro R
    have h1 : ∀ᶠ j in atTop, ∀ w ∈ {w : FreeGroup (Fin k) | w.norm ≤ 2 * R},
        (w ∈ (FreeGroup.lift (s (φ j))).ker ↔ w ∈ N) :=
      (eventually_all_finite (finite_norm_le k (2 * R))).mpr (fun w _ => hkey w)
    filter_upwards [h1, eventually_ge_atTop R] with j hj hjR
    exact Nat.le_findGreatest hjR (fun w hw => hj w hw)
  refine ⟨φ, hφ, FreeGroup (Fin k) ⧸ N, inferInstance, tq N, ?_, r, hr, fun j => ?_⟩
  · rw [← FreeGroup.lift_surjective_iff_closure_range_eq_top]
    intro δ
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective δ
    exact ⟨w, by rw [lift_tq, hw]⟩
  · exact core (s (φ j)) (hs (φ j)) N (r j) (hPr j)
