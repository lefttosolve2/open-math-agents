import OMAStatements.S_mo_354071
import Mathlib

open OMA.S_mo_354071
open scoped Manifold ContDiff

private theorem sep (p : ℕ) [Fact p.Prime] : ∃ c : Equiv.Perm (Fin 3) → ℚ_[p],
    ∀ σ τ, ‖c σ - c τ‖ ≤ 1 → σ = τ := by
  obtain ⟨k, hk⟩ := Countable.exists_injective_nat (Equiv.Perm (Fin 3))
  refine ⟨fun σ => ((p : ℚ_[p]) ^ (k σ + 1))⁻¹, fun σ τ hle => ?_⟩
  by_contra hne
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn : ∀ m : ℕ, ‖((p : ℚ_[p]) ^ m)⁻¹‖ = (p : ℝ) ^ m := fun m => by simp [inv_pow]
  have hd : ‖((p : ℚ_[p]) ^ (k σ + 1))⁻¹‖ ≠ ‖-((p : ℚ_[p]) ^ (k τ + 1))⁻¹‖ := by
    rw [norm_neg, hn, hn]
    intro h
    have h2 := pow_right_injective₀ (zero_lt_one.trans hp) hp.ne' h
    exact hne (hk (by omega))
  have h1 : ‖((p : ℚ_[p]) ^ (k σ + 1))⁻¹ - ((p : ℚ_[p]) ^ (k τ + 1))⁻¹‖ ≤ 1 := hle
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hd] at h1
  have h3 := (le_max_left _ _).trans h1
  rw [hn] at h3
  exact absurd h3 (not_le.mpr (one_lt_pow₀ hp (Nat.succ_ne_zero _)))

private theorem key (p : ℕ) [Fact p.Prime] : ¬ EmbeddingClaim ℚ_[p] 1 := by
  intro H
  obtain ⟨c, hc⟩ := sep p
  letI : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  haveI : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  haveI : CompactSpace (Multiplicative ℤ_[p]) := inferInstanceAs (CompactSpace ℤ_[p])
  haveI : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
  let e : Multiplicative ℤ_[p] × Equiv.Perm (Fin 3) → ℚ_[p] :=
    fun g => (g.1.toAdd : ℚ_[p]) + c g.2
  have he : ∀ g, e g = (g.1.toAdd : ℚ_[p]) + c g.2 := fun _ => rfl
  have hcv : Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) := continuous_subtype_val
  have hZ : IsOpen {x : ℚ_[p] | ‖x‖ ≤ 1} := by
    have := IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) (one_ne_zero (α := ℝ))
    simpa [Metric.closedBall, dist_zero_right] using this
  have hco : IsOpenMap (fun x : ℤ_[p] => (x : ℚ_[p])) := hZ.isOpenMap_subtype_val
  have h : Topology.IsOpenEmbedding e := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact (hcv.comp (continuous_toAdd.comp continuous_fst)).add
        ((continuous_of_discreteTopology (f := c)).comp continuous_snd)
    · intro a b hab
      rw [he, he] at hab
      have h2 : a.2 = b.2 := by
        apply hc
        have : c a.2 - c b.2 = ((b.1.toAdd - a.1.toAdd : ℤ_[p]) : ℚ_[p]) := by
          rw [PadicInt.coe_sub]
          linear_combination hab
        rw [this]
        exact (b.1.toAdd - a.1.toAdd : ℤ_[p]).2
      rw [h2] at hab
      have h1 := add_right_cancel hab
      exact Prod.ext (Multiplicative.toAdd.injective (PadicInt.ext h1)) h2
    · intro U hU
      rw [isOpen_iff_forall_mem_open]
      rintro _ ⟨g, hg, rfl⟩
      refine ⟨(fun x : ℤ_[p] => (x : ℚ_[p]) + c g.2) ''
        ((fun x : ℤ_[p] => (Multiplicative.ofAdd x, g.2)) ⁻¹' U), ?_, ?_, g.1.toAdd, hg, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, hx, rfl⟩
      · exact ((Homeomorph.addRight (c g.2)).isOpenMap.comp hco) _
          (hU.preimage (continuous_ofAdd.prodMk continuous_const))
  letI := h.singletonChartedSpace
  have hm : IsManifold 𝓘(ℚ_[p], ℚ_[p]) ω (Multiplicative ℤ_[p] × Equiv.Perm (Fin 3)) :=
    h.isManifold_singleton
  have hs : ∀ x a, (chartAt ℚ_[p] x).symm (e a) = a := fun x a =>
    (chartAt ℚ_[p] x).left_inv (show a ∈ (chartAt ℚ_[p] x).source from trivial)
  have hU : ∀ y : Multiplicative ℤ_[p] × Equiv.Perm (Fin 3),
      e '' {g | g.2 = y.2} ∈ nhds (e y) := fun y =>
    (h.isOpenMap _ ((isOpen_discrete {y.2}).preimage continuous_snd)).mem_nhds ⟨y, rfl, rfl⟩
  haveI : LieGroup 𝓘(ℚ_[p], ℚ_[p]) ω (Multiplicative ℤ_[p] × Equiv.Perm (Fin 3)) :=
    { hm with
      contMDiff_mul := by
        intro x
        rw [contMDiffAt_iff]
        refine ⟨continuous_mul.continuousAt, ContDiffAt.contDiffWithinAt ?_⟩
        show ContDiffAt ℚ_[p] ω _ (e x.1, e x.2)
        have hA : ContDiffAt ℚ_[p] ω (fun q : ℚ_[p] × ℚ_[p] =>
            q.1 + q.2 + (e (x.1 * x.2) - e x.1 - e x.2)) (e x.1, e x.2) :=
          ((contDiff_fst.add contDiff_snd).add contDiff_const).contDiffAt
        refine hA.congr_of_eventuallyEq ?_
        filter_upwards [prod_mem_nhds (hU x.1) (hU x.2)]
        rintro ⟨u, v⟩ ⟨hu, hv⟩
        obtain ⟨a, ha, rfl⟩ : u ∈ e '' {g | g.2 = x.1.2} := hu
        obtain ⟨b, hb, rfl⟩ : v ∈ e '' {g | g.2 = x.2.2} := hv
        change e ((chartAt ℚ_[p] x.1).symm (e a) * (chartAt ℚ_[p] x.2).symm (e b))
          = e a + e b + (e (x.1 * x.2) - e x.1 - e x.2)
        rw [hs, hs]
        have ha' : a.2 = x.1.2 := ha
        have hb' : b.2 = x.2.2 := hb
        simp only [he, Prod.fst_mul, Prod.snd_mul, toAdd_mul, PadicInt.coe_add, ha', hb']
        ring
      contMDiff_inv := by
        intro x
        rw [contMDiffAt_iff]
        refine ⟨continuous_inv.continuousAt, ContDiffAt.contDiffWithinAt ?_⟩
        show ContDiffAt ℚ_[p] ω _ (e x)
        have hA : ContDiffAt ℚ_[p] ω (fun q : ℚ_[p] => -q + (e x⁻¹ + e x)) (e x) :=
          (contDiff_neg.add contDiff_const).contDiffAt
        refine hA.congr_of_eventuallyEq ?_
        filter_upwards [hU x]
        rintro _ ⟨a, ha, rfl⟩
        change e ((chartAt ℚ_[p] x).symm (e a))⁻¹ = -e a + (e x⁻¹ + e x)
        rw [hs]
        have ha' : a.2 = x.2 := ha
        simp only [he, Prod.fst_inv, Prod.snd_inv, toAdd_inv, PadicInt.coe_neg, ha']
        ring }
  have hst : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 1 2
      ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  have nc : ∀ (M : Type) [Monoid M] (f : Multiplicative ℤ_[p] × Equiv.Perm (Fin 3) →* M),
      Function.Injective f → (∀ a b : M, a * b = b * a) → False := by
    intro M _ f hf hM
    have h1 := hf (show f ((1, Equiv.swap 0 1) * (1, Equiv.swap 1 2))
        = f ((1, Equiv.swap 1 2) * (1, Equiv.swap 0 1)) by
      rw [map_mul, map_mul]
      exact hM _ _)
    exact hst (congrArg Prod.snd h1)
  rcases H ℚ_[p] (Module.finrank_self _) (Multiplicative ℤ_[p] × Equiv.Perm (Fin 3)) with
    ⟨f, hf, -⟩ | ⟨f, hf⟩
  · exact nc _ f hf.injective (fun a b => mul_comm a b)
  · refine nc _ f hf.injective (fun a b => Units.ext ?_)
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    simp [Matrix.mul_apply, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_354071.main := by
  refine ⟨fun H => ?_, fun p _ => key p⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact key 2 (H ℚ_[2] 1)
