import OMAStatements.S_mo_85040
import Mathlib

/-!
# Pointwise closure of integer power maps

Proves `OMA.S_mo_85040.main`:
1. In the product topology on `G → G`, a continuous map `f` lies in the closure of the integer
   power maps `{x ↦ x ^ n | n : ℤ}` if and only if for every finite subset `S : Finset G`, the
   restriction `f|_S` lies in the closure of `{x ↦ x ^ n | n : ℤ}` in `S → G`:
   - `(→)` follows from continuity of the restriction map `(G → G) → (S → G)`.
   - `(←)` follows from the definition of the product filter `nhds_pi`: any neighborhood `U` of
     `f` contains a basic open `I.pi t` supported on a finite set `I`, and testing the hypothesis
     at `S = I.toFinset` yields an integer power map in `I.pi t ⊆ U`.
2. Since `PowerClosure G` carries the subtype topology induced from `G → G` and `G → G` carries
   the product topology, `Continuous k ↔ Continuous (Subtype.val ∘ k) ↔ ∀ x, Continuous (k · x)`.
-/

open OMA.S_mo_85040

namespace OMA.P_mo_85040

private lemma mem_closure_power_iff_finset {G : Type*} [Group G] [TopologicalSpace G]
    (f : G → G) :
    f ∈ closure (Set.range fun n : ℤ => fun x : G => x ^ n) ↔
      ∀ S : Finset G, (fun x : S => f x) ∈
        closure (Set.range fun n : ℤ => fun x : S => (x : G) ^ n) := by
  constructor
  · intro hf S
    rw [mem_closure_iff_nhds]
    intro U hU
    have hcont : Continuous (fun (g : G → G) (x : S) => g x.1) :=
      continuous_pi fun x => continuous_apply x.1
    have hpre : (fun (g : G → G) (x : S) => g x.1) ⁻¹' U ∈ nhds f :=
      hcont.continuousAt.preimage_mem_nhds hU
    rcases mem_closure_iff_nhds.mp hf _ hpre with ⟨g, hgU, n, rfl⟩
    exact ⟨fun x : S => (x : G) ^ n, hgU, ⟨n, rfl⟩⟩
  · intro hS
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_pi] at hU
    rcases Filter.mem_pi.mp hU with ⟨I, hI, t, ht, hIU⟩
    let S : Finset G := hI.toFinset
    let V : Set (S → G) := Set.iInter fun x : S => (fun h : S → G => h x) ⁻¹' t x.1
    have hV : V ∈ nhds (fun x : S => f x.1) :=
      Filter.iInter_mem.mpr fun x =>
        (continuous_apply x).continuousAt.preimage_mem_nhds (ht x.1)
    rcases mem_closure_iff_nhds.mp (hS S) V hV with ⟨h, hhV, n, hhn⟩
    refine ⟨fun x : G => x ^ n, hIU ?_, ⟨n, rfl⟩⟩
    intro x hxI
    have hxS : x ∈ S := hI.mem_toFinset.mpr hxI
    have hxV := Set.mem_iInter.mp hhV ⟨x, hxS⟩
    simpa [← hhn] using hxV

end OMA.P_mo_85040

open OMA.S_mo_85040 OMA.P_mo_85040 in
theorem OMA.solution : type_of% @OMA.S_mo_85040.main := by
  constructor
  · intro G _ _ _ f
    exact and_congr_right fun _ => mem_closure_power_iff_finset f
  · intro G _ _ _ Y _ k
    exact continuous_induced_rng.trans continuous_pi_iff
