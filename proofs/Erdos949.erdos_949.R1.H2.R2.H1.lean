import OMAReductions.R_Erdos949_erdos_949_R1_H2_R2
import Mathlib

-- Step Erdos949.erdos_949.R1.H2.R2.H1
-- Credit: @thehalvo

/-
Use Baire category in the closure of the continuous maps from Cantor space to
the reals with finite range. To put all pair sums in an open dense set, move
the whole finite range by a small constant. To separate inputs differing in
one bit, translate just the points with that bit set, avoiding finitely many
forbidden distances. Both requirements give open dense sets of maps, so we
can impose countably many of them simultaneously while staying close enough
to a constant map to keep all sums in the prescribed interval.
-/

open Set Cardinal
open scoped Pointwise

namespace Erdos949Category

abbrev Bits := ℕ → Bool
abbrev Maps := C(Bits, ℝ)
def finiteMaps : Set Maps := {f | (range f).Finite}
abbrev Space := ↥(closure finiteMaps)

def sumsIn (U : Set ℝ) : Set Maps := {f | ∀ x y, f x + f y ∈ U}
def separates (i : ℕ) : Set Maps := {f | ∀ x y, x i = y i ∨ f x ≠ f y}

/-- Compactness of the two input copies turns each pointwise condition into
an open condition on the whole map. -/
lemma open_forall_pairs (p : Maps → Bits → Bits → Prop)
    (hp : IsOpen {z : Maps × (Bits × Bits) | p z.1 z.2.1 z.2.2}) :
    IsOpen {f : Maps | ∀ x y, p f x y} := by
  let V := {z : Maps × (Bits × Bits) | p z.1 z.2.1 z.2.2}
  have heq : {f : Maps | ∀ x y, p f x y} = (Prod.fst '' Vᶜ)ᶜ := by
    ext f
    constructor
    · rintro hf ⟨⟨g, x, y⟩, h, rfl⟩
      exact h (hf x y)
    · intro hf x y
      by_contra hn
      exact hf ⟨(f, x, y), hn, rfl⟩
  rw [heq]
  exact (isClosedMap_fst_of_compactSpace _ hp.isClosed_compl).isOpen_compl

lemma open_sumsIn {U : Set ℝ} (ho : IsOpen U) : IsOpen (sumsIn U) := by
  apply open_forall_pairs (fun f x y => f x + f y ∈ U)
  exact ho.preimage (f := fun z : Maps × (Bits × Bits) => z.1 z.2.1 + z.1 z.2.2) (by fun_prop)

lemma open_separates (i : ℕ) : IsOpen (separates i) := by
  apply open_forall_pairs (fun f x y => x i = y i ∨ f x ≠ f y)
  have he := (isOpen_discrete {b : Bool × Bool | b.1 = b.2}).preimage
    (f := fun z : Maps × (Bits × Bits) => (z.2.1 i, z.2.2 i)) (by fun_prop)
  have hd : IsClosed {z : Maps × (Bits × Bits) | z.1 z.2.1 = z.1 z.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact he.union hd.isOpen_compl

/-- Perturb each map with finite range along a continuous real parameter.
Dense choices of good parameters suffice, since the parameter zero fixes the map. -/
lemma dense_by_perturbation (A : Set Maps)
    (h : ∀ f ∈ finiteMaps, ∃ g : ℝ → Maps, Continuous g ∧ g 0 = f ∧
      Dense {c | g c ∈ finiteMaps ∧ g c ∈ A}) :
    Dense ((Subtype.val : Space → Maps) ⁻¹' A) := by
  rw [Subtype.dense_iff]
  refine closure_minimal ?_ isClosed_closure
  intro f hf
  obtain ⟨g, hg, h0, hd⟩ := h f hf
  rw [← h0]
  refine map_mem_closure hg (hd 0) ?_
  intro c hc
  exact ⟨⟨g c, subset_closure hc.1⟩, hc.2, rfl⟩

lemma dense_sumsIn {U : Set ℝ} (ho : IsOpen U) (hd : Dense U) :
    Dense ((Subtype.val : Space → Maps) ⁻¹' sumsIn U) := by
  apply dense_by_perturbation
  intro f hf
  change (range f).Finite at hf
  let : Finite (range f) := hf.to_subtype
  let V (p : range f × range f) := (fun c : ℝ => p.1.val + p.2.val + c) ⁻¹' U
  have hV : Dense (⋂ p, V p) := by
    apply dense_iInter_of_isOpen
    · intro p
      exact ho.preimage (by fun_prop)
    · intro p
      exact hd.preimage (isOpenMap_add_left _)
  refine ⟨fun c => f + (c / 2) • (1 : Maps), by fun_prop, by simp, hV.mono ?_⟩
  intro c hc
  have happ (x : Bits) : (f + (c / 2) • (1 : Maps)) x = f x + c / 2 := by
    simp
  constructor
  · apply (hf.image (fun a => a + c / 2)).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, mem_range_self _, (happ x).symm⟩
  · intro x y
    rw [happ, happ, show f x + c / 2 + (f y + c / 2) = f x + f y + c by ring]
    exact mem_iInter.mp hc (⟨f x, mem_range_self x⟩, ⟨f y, mem_range_self y⟩)

lemma dense_separates (i : ℕ) :
    Dense ((Subtype.val : Space → Maps) ⁻¹' separates i) := by
  apply dense_by_perturbation
  intro f hf
  change (range f).Finite at hf
  let b : Maps := ⟨fun x => if x i then 1 else 0,
    (continuous_of_discreteTopology (f := fun t : Bool => if t then (1 : ℝ) else 0)).comp
      (continuous_apply i)⟩
  have hd : Dense (range f - range f)ᶜ := (hf.sub hf).countable.dense_compl ℝ
  refine ⟨fun c => f + c • b, by fun_prop, by simp, hd.mono ?_⟩
  intro c hc
  have happ (x : Bits) : (f + c • b) x = f x + (if x i then c else 0) := by
    cases h : x i <;> simp [b, h]
  constructor
  · apply (hf.union (hf.image (fun a => a + c))).subset
    rintro _ ⟨x, rfl⟩
    rw [happ]
    cases x i
    · exact Or.inl (by simp)
    · exact Or.inr ⟨f x, mem_range_self _, rfl⟩
  · intro x y
    by_cases he : x i = y i
    · exact Or.inl he
    right
    intro hxy
    rw [happ, happ] at hxy
    apply hc
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at he hxy
    · exact mem_sub.mpr ⟨f x, mem_range_self _, f y, mem_range_self _, by linarith⟩
    · exact mem_sub.mpr ⟨f y, mem_range_self _, f x, mem_range_self _, by linarith⟩

end Erdos949Category

open Erdos949Category

theorem OMA.solution : OMA.R_Erdos949_erdos_949_R1_H2_R2.H1 := by
  intro u v huv M hm
  obtain ⟨S, ho, hd, hs, hsub⟩ := mem_residual_iff.mp (show Mᶜ ∈ residual ℝ from hm)
  have hsum : (⋂ U ∈ S, (Subtype.val : Space → Maps) ⁻¹' sumsIn U) ∈ residual Space := by
    refine (countable_bInter_mem hs).mpr ?_
    intro U hU
    exact residual_of_dense_open ((open_sumsIn (ho U hU)).preimage continuous_subtype_val)
      (dense_sumsIn (ho U hU) (hd U hU))
  have hsep : (⋂ i, (Subtype.val : Space → Maps) ⁻¹' separates i) ∈ residual Space := by
    refine countable_iInter_mem.mpr fun i => ?_
    exact residual_of_dense_open ((open_separates i).preimage continuous_subtype_val)
      (dense_separates i)
  have hv : ((Subtype.val : Space → Maps) ⁻¹' sumsIn (Ioo u v)).Nonempty := by
    let g := ContinuousMap.const Bits ((u + v) / 4)
    have hg : g ∈ finiteMaps := by
      change (range (fun _ : Bits => (u + v) / 4)).Finite
      rw [range_const]
      exact finite_singleton _
    refine ⟨⟨g, subset_closure hg⟩, ?_⟩
    intro x y
    change (u + v) / 4 + (u + v) / 4 ∈ Ioo u v
    constructor <;> linarith
  let : CompleteSpace Space := isClosed_closure.completeSpace_coe
  obtain ⟨f, ⟨hf, hi⟩, hv'⟩ := (dense_of_mem_residual (Filter.inter_mem hsum hsep)).exists_mem_open
    ((open_sumsIn isOpen_Ioo).preimage continuous_subtype_val) hv
  have hinj : Function.Injective (f.val : Bits → ℝ) := by
    intro x y h
    funext i
    exact (mem_iInter.mp hi i x y).resolve_right (fun hn => hn h)
  refine ⟨range f.val, ?_, add_subset_iff.mpr ?_⟩
  · have hcard : #(range f.val) = #Bits := by simpa using mk_range_eq_of_injective hinj
    rw [hcard, Bits, ← power_def, mk_bool, mk_nat, two_power_aleph0]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    refine ⟨hv' x y, hsub (mem_sInter.mpr ?_)⟩
    exact fun U hU => mem_iInter₂.mp hf U hU x y
