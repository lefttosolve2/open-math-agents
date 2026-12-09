import FullEdgeRayEndpoints
open Fig8 TriLower.LatticeTable TriLower.JunctionRay
namespace TriLower.FullMatch

/-- Equal upright/inverted pairs that share an entire geometric side. -/
noncomputable def touchingPairs {n : ℕ} (T : Fin n → Tile) : Finset (Fin n × Fin n) := by
  classical
  exact (pairs T).filter fun e => ∃ r s : Fin 3, r≠s ∧ corner (T e.1) r=corner (T e.2) s

theorem mem_touchingPairs {n : ℕ} {T : Fin n → Tile} {e : Fin n × Fin n} :
    e ∈ touchingPairs T ↔ e ∈ pairs T ∧ ∃ r s : Fin 3, r≠s ∧ corner (T e.1) r=corner (T e.2) s := by
  classical
  exact Finset.mem_filter

theorem touchingPairs_subset {n : ℕ} (T : Fin n → Tile) : touchingPairs T ⊆ pairs T :=
  fun _ h => (mem_touchingPairs.mp h).1

/-- All equal rays in an actual dissection can be injected into the product of
the opposite-width pairs and a two-element endpoint type. -/
theorem touching_ray_embedding {n : ℕ} {T : Fin n → Tile} {α : Type*}
    (u v : α → Fin n) (r s : α → Fin 3)
    (different : ∀ z, r z≠s z)
    (positive : ∀ z, 0<(T (u z)).d) (opposite : ∀ z,(T (u z)).d = -(T (v z)).d)
    (hit : ∀ z,corner (T (u z)) (r z)=corner (T (v z)) (s z))
    (det : ∀ z z',u z=u z' → v z=v z' → r z=r z' → s z=s z' → z=z') :
    Nonempty (α ↪ (↥(touchingPairs T) × Bool)) := by
  let f (z : α) : ↥(touchingPairs T) × Bool :=
    (⟨(u z,v z),mem_touchingPairs.mpr ⟨mem_pairs.mpr ⟨positive z,opposite z⟩,r z,s z,different z,hit z⟩⟩,decide (r z < s z))
  refine ⟨⟨f,?_⟩⟩
  intro z z' eq
  have h : (u z,v z)=(u z',v z') := congrArg (fun q : ↥(touchingPairs T) × Bool => q.1.val) eq
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change u z=u z' at hu; change v z=v z' at hv
  have d : decide (r z<s z)=decide (r z'<s z') := congrArg Prod.snd eq
  have h' := hit z'
  rw [←hu,←hv] at h'
  obtain ⟨hr,hs⟩ := same_ray_of_order (positive z) (opposite z) (different z) (different z')
    (hit z) h' (by simpa using d)
  exact det z z' hu hv hr hs

end TriLower.FullMatch
