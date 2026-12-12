import OMAStatements.S_mo_88900
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_88900_pf

open OMA.S_mo_88900 Cardinal

/-- The finite graph whose vertices and edges are the Boolean words of length `k`,
every edge being a loop. -/
abbrev Gr (k : ℕ) : OrientedGraph where
  V := Fin k → Bool
  E := Fin k → Bool
  src := fun e => e
  tgt := fun e => e

/-- Restriction maps. -/
def res (i j : ℕ) (h : i ≤ j) : (Gr j).Hom (Gr i) where
  toV f x := f (Fin.castLE h x)
  toE f x := f (Fin.castLE h x)
  map_src _ := rfl
  map_tgt _ := rfl

def Sys : InverseSystem where
  obj := Gr
  map := res
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl

theorem hfinV (k : ℕ) : Finite (Sys.obj k).V := by
  change Finite (Fin k → Bool); infer_instance

theorem hfinE (k : ℕ) : Finite (Sys.obj k).E := by
  change Finite (Fin k → Bool); infer_instance

theorem hloc (k : ℕ) : (Sys.obj k).IsLocallyFinite := fun _ => by
  have := hfinE k
  exact ⟨inferInstance, inferInstance⟩

theorem hX : Sys.projLimit.IsLocallyFinite := by
  intro v
  constructor
  · have : Subsingleton {e : Sys.projLimit.E // Sys.projLimit.src e = v} := by
      constructor
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      apply Subtype.ext
      apply Subtype.ext
      have := congrArg Subtype.val (ha.trans hb.symm)
      exact this
    exact Finite.of_subsingleton
  · have : Subsingleton {e : Sys.projLimit.E // Sys.projLimit.tgt e = v} := by
      constructor
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      apply Subtype.ext
      apply Subtype.ext
      have := congrArg Subtype.val (ha.trans hb.symm)
      exact this
    exact Finite.of_subsingleton

theorem emb : Function.Injective
    (fun f : ℕ → Bool => (⟨fun k x => f x.val, fun _ _ _ => rfl⟩ : Sys.projLimit.E)) := by
  intro f g h
  funext n
  have := congrArg (fun e : Sys.projLimit.E => e.1 (n + 1) ⟨n, Nat.lt_succ_self n⟩) h
  exact this

theorem card_E : aleph0 < #Sys.projLimit.E := by
  have h1 : #(ℕ → Bool) ≤ #Sys.projLimit.E := Cardinal.mk_le_of_injective emb
  have h2 : aleph0 < #(ℕ → Bool) := by
    rw [Cardinal.mk_pi, Cardinal.prod_const]
    simp only [Cardinal.mk_fintype, Fintype.card_bool, Cardinal.mk_nat, Cardinal.lift_id,
      Cardinal.lift_aleph0, Nat.cast_ofNat]
    exact Cardinal.cantor _ |>.trans_le' (by simp)
  exact h2.trans_le h1

theorem cobC_zero : coboundaryC Sys.projLimit hX = 0 := by
  ext f e
  exact sub_self _

theorem cob_zero : coboundary Sys.projLimit = 0 := by
  ext f e
  exact sub_self _

theorem rank_dl_le (G : ℕ → Type) [∀ k, AddCommMonoid (G k)] [∀ k, Module ℂ (G k)]
    [∀ k, Module.Free ℂ (G k)] [∀ k, Module.Finite ℂ (G k)] (f : ∀ i j, i ≤ j → G i →ₗ[ℂ] G j) :
    Module.rank ℂ (Module.DirectLimit G f) ≤ aleph0 := by
  let Φ : (DirectSum ℕ G) →ₗ[ℂ] Module.DirectLimit G f :=
    DirectSum.toModule ℂ ℕ _ (fun i => Module.DirectLimit.of ℂ ℕ G f i)
  have hs : Function.Surjective Φ := by
    intro z
    obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of z
    exact ⟨DirectSum.lof ℂ ℕ G i x, DirectSum.toModule_lof ℂ _ _⟩
  refine (LinearMap.rank_le_of_surjective Φ hs).trans ?_
  rw [rank_directSum]
  refine (Cardinal.sum_le_sum _ (fun _ => aleph0) fun k => (Module.rank_lt_aleph0 ℂ (G k)).le).trans ?_
  simp

theorem part1 : IsEmpty (Hc1 Sys.projLimit hX ≃ₗ[ℂ]
        Module.DirectLimit (fun k => Hc1 (Sys.obj k) (hloc k))
          (fun i j hij =>
            letI := hfinV j
            letI := hfinE j
            pullbackHc1 (hloc j) (hloc i) (Sys.map i j hij))) := by
  constructor
  intro L
  have : ∀ k, Module.Finite ℂ (Hc1 (Sys.obj k) (hloc k)) := fun k => by
    have := hfinE k
    infer_instance
  have : ∀ k, Module.Free ℂ (Hc1 (Sys.obj k) (hloc k)) := fun k =>
    Module.Free.of_divisionRing ℂ _
  have h1 : Module.rank ℂ (Hc1 Sys.projLimit hX) ≤ aleph0 :=
    L.rank_eq.trans_le (rank_dl_le _ _)
  have hb : LinearMap.range (coboundaryC Sys.projLimit hX) = ⊥ := by
    rw [cobC_zero]; exact LinearMap.range_zero
  rw [(Submodule.quotEquivOfEqBot _ hb).rank_eq, rank_finsupp_self'] at h1
  exact absurd card_E (not_lt.mpr h1)

theorem part2 : IsEmpty (H1 Sys.projLimit ≃ₗ[ℂ]
        Module.DirectLimit (fun k => H1 (Sys.obj k))
          (fun i j hij => pullbackH1 (Sys.map i j hij))) := by
  constructor
  intro L
  have : ∀ k, Module.Finite ℂ (H1 (Sys.obj k)) := fun k => by
    have := hfinE k
    infer_instance
  have : ∀ k, Module.Free ℂ (H1 (Sys.obj k)) := fun k =>
    Module.Free.of_divisionRing ℂ _
  have h1 : Module.rank ℂ (H1 Sys.projLimit) ≤ aleph0 :=
    L.rank_eq.trans_le (rank_dl_le _ _)
  have hb : LinearMap.range (coboundary Sys.projLimit) = ⊥ := by
    rw [cob_zero]; exact LinearMap.range_zero
  rw [(Submodule.quotEquivOfEqBot _ hb).rank_eq] at h1
  have h2 : Module.rank ℂ (Sys.projLimit.E →₀ ℂ) ≤ Module.rank ℂ (Sys.projLimit.E → ℂ) :=
    LinearMap.rank_le_of_injective (Finsupp.lcoeFun) DFunLike.coe_injective
  rw [rank_finsupp_self'] at h2
  exact absurd card_E (not_lt.mpr (h2.trans h1))

end OMA.S_mo_88900_pf

theorem OMA.solution : type_of% @OMA.S_mo_88900.main :=
  ⟨OMA.S_mo_88900_pf.Sys, OMA.S_mo_88900_pf.hfinV, OMA.S_mo_88900_pf.hfinE,
    OMA.S_mo_88900_pf.hloc, OMA.S_mo_88900_pf.hX, OMA.S_mo_88900_pf.part1,
    OMA.S_mo_88900_pf.part2⟩
