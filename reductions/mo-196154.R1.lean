import OMAStatements.S_mo_196154
import Mathlib

/-!
# Finite coset actions for relative torsion

Construct a tower of finite groups with compatible generating tuples and
subgroups of unbounded index. In each finite coset action, only a bounded
search for a positive return to the base coset is needed. The bound can depend
on the coherent tuple being tested and must work at every level. Its factorial
then gives a single exponent that works in the inverse limit.

The finite construction and the inverse-limit realization with dense generation
are separate hypotheses. The relative torsion requirement enters the finite
construction and plays no role in the general realization theorem.
-/

namespace OMA.R_mo_196154_R1

/-- Find a finite group tower with unbounded coset indices and pointwise bounded
return periods for all coherent tuples. -/
def H1 : Prop :=
  ∃ (F : ℕ → Type) (groups : ∀ i, Group (F i)) (_ : ∀ i, Finite (F i)),
    letI := groups
    ∃ (bond : ∀ i, F (i + 1) →* F i) (d : ℕ) (s : ∀ i, Fin d → F i)
      (K : ∀ i, Subgroup (F i)),
      (∀ i, Function.Surjective (bond i)) ∧
      (∀ i j, bond i (s (i + 1) j) = s i j) ∧
      (∀ i, Subgroup.closure (Set.range (s i)) = ⊤) ∧
      (∀ i, K (i + 1) ≤ (K i).comap (bond i)) ∧
      (∀ i, i < (K i).index) ∧
      ∀ x : (∀ i, F i), (∀ i, bond i (x (i + 1)) = x i) →
        ∃ B : ℕ, ∀ i, ∃ k : ℕ, 0 < k ∧ k ≤ B ∧
          ((1 : F i) : F i ⧸ K i) = (↑(x i ^ k) : F i ⧸ K i)

/-- Realize a tower of finite groups with compatible generating tuples by a
compact totally disconnected group with surjective continuous projections and
a finite dense generating set. -/
def H2 : Prop :=
  ∀ (F : ℕ → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (bond : ∀ i, F (i + 1) →* F i) (d : ℕ) (s : ∀ i, Fin d → F i),
    (∀ i, Function.Surjective (bond i)) →
    (∀ i j, bond i (s (i + 1) j) = s i j) →
    (∀ i, Subgroup.closure (Set.range (s i)) = ⊤) →
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G),
      (∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) ∧
      ∃ π : ∀ i, G →* F i,
        (∀ i, Function.Surjective (π i)) ∧
        (∀ i g, bond i (π (i + 1) g) = π i g) ∧
        (letI : ∀ i, TopologicalSpace (F i) := fun _ => ⊥
         ∀ i, Continuous (π i))

private theorem base_coset_eq {G : Type} [Group G] (K : Subgroup G) (x : G) :
    ((1 : G) : G ⧸ K) = (↑x : G ⧸ K) ↔ x ∈ K := by
  rw [QuotientGroup.eq, inv_one, one_mul]

private theorem uniform_exponent {F : ℕ → Type} [∀ i, Group (F i)]
    (K : ∀ i, Subgroup (F i)) (x : ∀ i, F i) {B : ℕ}
    (hB : ∀ i, ∃ k : ℕ, 0 < k ∧ k ≤ B ∧
      ((1 : F i) : F i ⧸ K i) = (↑(x i ^ k) : F i ⧸ K i)) :
    ∀ i, x i ^ B.factorial ∈ K i := by
  intro i
  obtain ⟨k, hk, hle, hcoset⟩ := hB i
  have hmem := (base_coset_eq _ _).mp hcoset
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hk hle
  rw [hq, pow_mul]
  exact pow_mem hmem q

theorem main : H1 → H2 → type_of% @OMA.S_mo_196154.main := by
  intro h1 h2
  obtain ⟨F, groups, finite, hF⟩ := h1
  let _ := groups
  let _ := finite
  obtain ⟨bond, d, s, K, hsurj, hcompat, hgenerate, _, hgrowth, hperiod⟩ := hF
  obtain ⟨G, grp, top, htop, comp, t2, td, hgen, π, hπsurj, hπcompat, hπcont⟩ :=
    h2 F bond d s hsurj hcompat hgenerate
  let L : Subgroup G := ⨅ i, (K i).comap (π i)
  refine ⟨G, grp, top, htop, comp, t2, td, hgen, L, ?_, ?_, ?_⟩
  · let _ : ∀ i, TopologicalSpace (F i) := fun _ => ⊥
    let _ (i : ℕ) : DiscreteTopology (F i) := ⟨rfl⟩
    rw [show L = ⨅ i, (K i).comap (π i) from rfl, Subgroup.coe_iInf]
    exact isClosed_iInter fun i => (isClosed_discrete (K i : Set (F i))).preimage (hπcont i)
  · intro hfin
    let _ := hfin
    have hle : ((K L.index).comap (π L.index)).index ≤ L.index :=
      Subgroup.index_antitone (iInf_le (fun i => (K i).comap (π i)) L.index)
    rw [(K L.index).index_comap_of_surjective (hπsurj L.index)] at hle
    exact (not_lt_of_ge hle) (hgrowth L.index)
  · intro g
    obtain ⟨B, hB⟩ := hperiod (fun i => π i g) (fun i => hπcompat i g)
    refine ⟨B.factorial, Nat.factorial_pos B, Subgroup.mem_iInf.mpr fun i => ?_⟩
    change π i (g ^ B.factorial) ∈ K i
    rw [map_pow]
    exact uniform_exponent K (fun i => π i g) hB i

end OMA.R_mo_196154_R1
