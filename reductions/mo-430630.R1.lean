import OMAStatements.S_mo_430630

/-!
# Bardyla's question and torsion in a paratopological group

On a closed positive-word locus `x * f x = 1`, the continuous map `f` agrees
with inversion. An interior point suffices: fixed translations transport
continuity of inversion from that point to the whole group. Consequently,
unless the given topology already makes inversion continuous, torsion is
meagre, and a periodic group is meagre in itself. The two residual questions
allow a different topology, as in Bardyla's question.
-/

namespace OMA.R_mo_430630_R1

open Set Filter Topology

/-- Periodic groups which are meagre in the given semigroup topology. -/
def H1 : Prop := ∀ (G : Type) [Group G], (∀ x : G, ∃ n : ℕ, x^(n+1) = 1) →
  ∀ t : TopologicalSpace G, @T2Space G t → @ContinuousMul G t _ → ¬ @DiscreteTopology G t →
  @IsMeagre G t Set.univ → ∃ u : TopologicalSpace G,
    @T2Space G u ∧ @IsTopologicalGroup G u _ ∧ ¬ @DiscreteTopology G u

/-- Groups with an infinite-order element whose torsion set is meagre. -/
def H2 : Prop := ∀ (G : Type) [Group G], (∃ x : G, ∀ n : ℕ, x^(n+1) ≠ 1) →
  ∀ t : TopologicalSpace G, @T2Space G t → @ContinuousMul G t _ → ¬ @DiscreteTopology G t →
  @IsMeagre G t {x : G | ∃ n : ℕ, x^(n+1) = 1} → ∃ u : TopologicalSpace G,
    @T2Space G u ∧ @IsTopologicalGroup G u _ ∧ ¬ @DiscreteTopology G u

/-- Inversion continuous at one point is continuous everywhere when multiplication is continuous. -/
theorem inversion_from_one_point {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {a : G} (at_a : ContinuousAt (fun x : G => x⁻¹) a) : ContinuousInv G := by
  constructor
  apply continuous_iff_continuousAt.mpr
  intro b
  have move : ContinuousAt (fun x : G => a*(b⁻¹*x)) b :=
    (continuous_const.mul (continuous_const.mul continuous_id)).continuousAt
  have at_move : ContinuousAt (fun x : G => x⁻¹) (a*(b⁻¹*b)) := by simpa using at_a
  have inverted : ContinuousAt (fun x : G => (a*(b⁻¹*x))⁻¹) b :=
    ContinuousAt.comp (f := fun x : G => a*(b⁻¹*x)) at_move move
  have transported : ContinuousAt (fun x : G => ((a*(b⁻¹*x))⁻¹*a)*b⁻¹) b :=
    (inverted.mul continuousAt_const).mul continuousAt_const
  simpa [mul_assoc] using transported

/-- For a countable family of continuous maps, the points where one gives the inverse
form a meagre set unless inversion is continuous globally. -/
theorem inversion_or_meagre_loci {G : Type} [Group G] [TopologicalSpace G]
    [T2Space G] [ContinuousMul G] (f : ℕ → G → G) (cont : ∀ n, Continuous (f n)) :
    ContinuousInv G ∨ IsMeagre {x : G | ∃ n : ℕ, x*f n x = 1} := by
  classical
  by_cases yes : ContinuousInv G
  · exact Or.inl yes
  right
  let F (n : ℕ) : Set G := {x : G | x*f n x = 1}
  have small (n : ℕ) : IsMeagre (F n) := by
    have closed : IsClosed (F n) := isClosed_eq (continuous_id.mul (cont n)) continuous_const
    apply IsNowhereDense.isMeagre
    apply closed.isNowhereDense_iff.mpr
    by_contra nonempty
    obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr nonempty
    apply yes
    apply inversion_from_one_point (a:=a)
    apply (cont n).continuousAt.congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds ha] with x hx
    have eq : x*f n x = 1 := (interior_subset (s := F n)) hx
    calc
      x⁻¹ = x⁻¹*(x*f n x) := by rw [eq,mul_one]
      _ = f n x := inv_mul_cancel_left _ _
  simpa only [F, Set.iUnion_ofPred] using isMeagre_iUnion small

theorem inversion_or_meagre_torsion {G : Type} [Group G] [TopologicalSpace G]
    [T2Space G] [ContinuousMul G] :
    ContinuousInv G ∨ IsMeagre {x : G | ∃ n : ℕ, x^(n+1) = 1} := by
  simpa only [pow_succ'] using inversion_or_meagre_loci (fun n (x : G) => x^n)
    (fun n => continuous_id.pow n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_430630.main := by
  classical
  intro periodic_case infinite_order_case G _ premise
  obtain ⟨t,space,mult,nondiscrete⟩ := premise
  letI : TopologicalSpace G := t
  letI : T2Space G := space
  letI : ContinuousMul G := mult
  rcases inversion_or_meagre_torsion (G:=G) with inv | meagre
  · letI : ContinuousInv G := inv
    exact ⟨t,space,{},nondiscrete⟩
  by_cases periodic : ∀ x : G, ∃ n : ℕ, x^(n+1) = 1
  · have full : {x : G | ∃ n : ℕ, x^(n+1) = 1} = Set.univ := Set.eq_univ_of_forall periodic
    exact periodic_case G periodic t space mult nondiscrete (full ▸ meagre)
  · push Not at periodic
    exact infinite_order_case G periodic t space mult nondiscrete meagre

end OMA.R_mo_430630_R1
