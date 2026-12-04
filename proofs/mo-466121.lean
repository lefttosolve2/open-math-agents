import OMAStatements.S_mo_466121
import Mathlib

namespace OMA.X_mo_466121

open OMA.S_mo_466121 Set Filter Topology

abbrev Words (k : ℕ) := FreeGroup (Fin k)

lemma finite_short_words (k r : ℕ) : {w : Words k | w.norm ≤ r}.Finite := by
  exact (List.finite_length_le (Fin k × Bool) r).preimage (FreeGroup.toWord_injective.injOn)

lemma select_stable {P : ℕ → ℕ → Prop} (h : ∀ r, ∀ᶠ i in atTop, P r i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r, P r (φ r) := by
  classical
  choose N hN using fun r => eventually_atTop.mp (h r)
  let b : ℕ → ℕ := Nat.rec (N 0) (fun n last => max (last + 1) (N (n + 1)))
  refine ⟨b, strictMono_nat_of_lt_succ (fun n => ?_), fun n => hN n (b n) ?_⟩
  · exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  · cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _

lemma diagonal_relations {k : ℕ} {Γ : ℕ → Type} [∀ i, Group (Γ i)] (s : ∀ i, Fin k → Γ i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ N : Subgroup (Words k), N.Normal ∧ ∀ r (w : Words k), w.norm ≤ 2 * r →
        (FreeGroup.lift (s (φ r)) w = 1 ↔ w ∈ N) := by
  classical
  letI : Countable (Words k) := (FreeGroup.toWord_injective (α := Fin k)).countable
  letI : TopologicalSpace (Fin 2) := ⊥
  letI : DiscreteTopology (Fin 2) := ⟨rfl⟩
  let code (i : ℕ) (w : Words k) : Fin 2 := if FreeGroup.lift (s i) w = 1 then 1 else 0
  obtain ⟨c, ψ, hψ, hc⟩ := CompactSpace.tendsto_subseq code
  have hcode (w : Words k) :
      ∀ᶠ i in atTop, code (ψ i) w = c w := by
    have ht := (continuous_apply w).continuousAt.tendsto.comp hc
    exact ht.eventually ((isOpen_discrete {c w}).mem_nhds (mem_singleton _))
  have hiff (w : Words k) :
      ∀ᶠ i in atTop, (FreeGroup.lift (s (ψ i)) w = 1 ↔ c w = 1) := by
    filter_upwards [hcode w] with i hi
    rw [← hi]
    unfold code
    split_ifs <;> simp_all
  let N : Subgroup (Words k) := {
    carrier := {w | ∀ᶠ i in atTop, FreeGroup.lift (s (ψ i)) w = 1}
    one_mem' := Eventually.of_forall (fun i => map_one _)
    mul_mem' := fun hw hv => by
      filter_upwards [hw, hv] with i hi hj
      simp [hi, hj]
    inv_mem' := fun hw => by
      filter_upwards [hw] with i hi
      simp [hi]
  }
  have hnormal : N.Normal := by
    constructor
    intro w hw v
    change (∀ᶠ i in atTop, FreeGroup.lift (s (ψ i)) w = 1) at hw
    change ∀ᶠ i in atTop, FreeGroup.lift (s (ψ i)) (v * w * v⁻¹) = 1
    filter_upwards [hw] with i hi
    simp [hi]
  have hmem (w : Words k) : w ∈ N ↔ c w = 1 := by
    constructor
    · intro hw
      change (∀ᶠ i in atTop, FreeGroup.lift (s (ψ i)) w = 1) at hw
      obtain ⟨i, hw', hc'⟩ := (hw.and (hiff w)).exists
      exact hc'.mp hw'
    · intro hw
      change ∀ᶠ i in atTop, FreeGroup.lift (s (ψ i)) w = 1
      exact (hiff w).mono (fun i hi => hi.mpr hw)
  have hall (r : ℕ) : ∀ᶠ i in atTop, ∀ w : Words k, w.norm ≤ 2 * r →
      (FreeGroup.lift (s (ψ i)) w = 1 ↔ w ∈ N) := by
    apply (finite_short_words k (2 * r)).eventually_all.mpr
    intro w _
    simpa only [hmem] using hiff w
  obtain ⟨θ, hθ, hstable⟩ := select_stable hall
  exact ⟨ψ ∘ θ, hψ.comp hθ, N, hnormal, hstable⟩

lemma wordNorm_le_of_word {G : Type} [Group G] {k : ℕ} (s : Fin k → G) (w : Words k) :
    wordNorm s (FreeGroup.lift s w) ≤ w.norm := by
  exact Nat.sInf_le ⟨w, rfl, rfl⟩

lemma wordNorm_attained {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    (hs : Function.Surjective (FreeGroup.lift s)) (g : G) :
    ∃ w : Words k, FreeGroup.lift s w = g ∧ w.norm = wordNorm s g := by
  obtain ⟨w, hw⟩ := hs g
  have h : {n | ∃ w : Words k, FreeGroup.lift s w = g ∧ w.norm = n}.Nonempty := ⟨w.norm, w, hw, rfl⟩
  exact Nat.sInf_mem h

lemma lifts_agree {G : Type} [Group G] {k r : ℕ} {N : Subgroup (Words k)} [N.Normal]
    (s : Fin k → G) (h : ∀ w : Words k, w.norm ≤ 2 * r → (FreeGroup.lift s w = 1 ↔ w ∈ N))
    {u v : Words k} (hu : u.norm ≤ r) (hv : v.norm ≤ r) :
    (FreeGroup.lift s u = FreeGroup.lift s v ↔ (u : Words k ⧸ N) = (v : Words k ⧸ N)) := by
  have huv : (u * v⁻¹).norm ≤ 2 * r := by
    have hle := FreeGroup.norm_mul_le u v⁻¹
    rw [FreeGroup.norm_inv_eq] at hle
    omega
  simpa only [map_mul, map_inv, mul_inv_eq_one, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    ← QuotientGroup.eq_one_iff] using h (u * v⁻¹) huv

lemma local_isomorphism {G : Type} [Group G] {k r : ℕ} (s : Fin k → G)
    (hs : Function.Surjective (FreeGroup.lift s))
    (N : Subgroup (Words k)) [N.Normal]
    (hr : ∀ w : Words k, w.norm ≤ 2 * r → (FreeGroup.lift s w = 1 ↔ w ∈ N)) :
    let t : Fin k → Words k ⧸ N := fun j => (FreeGroup.of j : Words k)
    ∃ f : (Words k ⧸ N) → G, Set.BijOn f (ball t r) (ball s r) ∧
      ∀ x y : Words k ⧸ N, wordNorm t x + wordNorm t y ≤ r → f (x * y⁻¹) = f x * (f y)⁻¹ := by
  classical
  let t : Fin k → Words k ⧸ N := fun j => (FreeGroup.of j : Words k)
  change ∃ f : (Words k ⧸ N) → G, Set.BijOn f (ball t r) (ball s r) ∧
    ∀ x y : Words k ⧸ N, wordNorm t x + wordNorm t y ≤ r → f (x * y⁻¹) = f x * (f y)⁻¹
  have ht : FreeGroup.lift t = QuotientGroup.mk' N := by
    ext i
    simp [t]
  have hsurj : Function.Surjective (FreeGroup.lift t) := ht ▸ QuotientGroup.mk'_surjective N
  choose rep hrep hnorm using wordNorm_attained t hsurj
  have hq (x : Words k ⧸ N) : (rep x : Words k ⧸ N) = x := by simpa only [ht, QuotientGroup.mk'_apply] using hrep x
  let f (x : Words k ⧸ N) := FreeGroup.lift s (rep x)
  have hshort (x : Words k ⧸ N) (hx : x ∈ ball t r) : (rep x).norm ≤ r :=
    (hnorm x).trans_le hx
  have hqnorm (w : Words k) : wordNorm t (w : Words k ⧸ N) ≤ w.norm := by
    simpa only [ht, QuotientGroup.mk'_apply] using wordNorm_le_of_word t w
  have hcompat {x : Words k ⧸ N} {w : Words k}
      (hx : x ∈ ball t r) (hw : w.norm ≤ r) (he : (w : Words k ⧸ N) = x) :
      f x = FreeGroup.lift s w :=
    (lifts_agree s hr (hshort x hx) hw).mpr ((hq x).trans he.symm)
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact (wordNorm_le_of_word s (rep x)).trans (hshort x hx)
  · intro x hx y hy hxy
    have hxy' := (lifts_agree s hr (hshort x hx) (hshort y hy)).mp hxy
    simpa only [hq] using hxy'
  · intro y hy
    obtain ⟨w, hw, hlen⟩ := wordNorm_attained s hs y
    have hwr : w.norm ≤ r := hlen.trans_le hy
    have hxr : (w : Words k ⧸ N) ∈ ball t r := (hqnorm w).trans hwr
    exact ⟨w, hxr, (hcompat hxr hwr rfl).trans hw⟩
  · intro x y hxy
    have hlen : (rep x * (rep y)⁻¹).norm ≤ r := by
      exact (FreeGroup.norm_mul_le _ _).trans (by rwa [FreeGroup.norm_inv_eq, hnorm, hnorm])
    have he : ((rep x * (rep y)⁻¹ : Words k) : Words k ⧸ N) = x * y⁻¹ := by
      simp [hq]
    have hxr : x * y⁻¹ ∈ ball t r := by
      rw [← he]
      exact (hqnorm _).trans hlen
    rw [hcompat hxr hlen he, map_mul, map_inv]

end OMA.X_mo_466121

open OMA.S_mo_466121 OMA.X_mo_466121 Filter

theorem OMA.solution : type_of% @OMA.S_mo_466121.main := by
  intro k Γ inst s hs
  obtain ⟨φ, hφ, N, hN, hmatch⟩ := diagonal_relations s
  letI : N.Normal := hN
  let t : Fin k → Words k ⧸ N := fun j => (FreeGroup.of j : Words k)
  refine ⟨φ, hφ, Words k ⧸ N, inferInstance, t, ?_, ?_⟩
  · apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mp
    have ht : FreeGroup.lift t = QuotientGroup.mk' N := by
      ext i
      simp [t]
    rw [ht]
    exact QuotientGroup.mk'_surjective N
  · refine ⟨id, tendsto_id, ?_⟩
    intro r
    exact local_isomorphism (s (φ r)) (FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr (hs (φ r))) N
      (hmatch r)
