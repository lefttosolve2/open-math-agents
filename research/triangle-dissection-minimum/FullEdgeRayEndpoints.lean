import JunctionRayFibres
import FullWidthMatching

open Fig8 TriLower.LatticeTable TriLower.JunctionRay
namespace TriLower.FullMatch

/-- For a given upright/inverted equal-width pair, the two common endpoints of a
full edge have opposite label order. One bit suffices to encode the outgoing equal ray. -/
theorem same_ray_of_order {u v : Tile} (up : 0<u.d) (equal : u.d = -v.d)
    {r s r' s' : Fin 3} (dif : r≠s) (dif' : r'≠s')
    (hit : corner u r=corner v s) (hit' : corner u r'=corner v s')
    (order : (r<s) ↔ (r'<s')) : r=r' ∧ s=s' := by
  have support (i : Fin 3) : (i=r ∨ i=s) ↔ (i=r' ∨ i=s') := by
    have h := congrArg (fun p => bary p i) hit
    have h' := congrArg (fun p => bary p i) hit'
    simp only [corner_height] at h h'
    by_cases a : i=r <;> by_cases b : i=s <;> by_cases c : i=r' <;> by_cases d : i=s' <;>
      simp_all
  have R := (support r).mp (Or.inl rfl)
  have S := (support s).mp (Or.inr rfl)
  rcases R with h|h <;> rcases S with g|g
  · exact (dif (h.trans g.symm)).elim
  · exact ⟨h,g⟩
  · by_cases lt : r<s
    · exact (lt_asymm lt (by simpa [←h,←g] using order.mp lt)).elim
    · have gt : s<r := lt_of_le_of_ne (le_of_not_gt lt) dif.symm
      exact (lt (order.mpr (by simpa [←h,←g] using gt))).elim
  · exact (dif (h.trans g.symm)).elim

/-- All equal rays in an actual dissection can be injected into the product of
the opposite-width pairs and a two-element endpoint type. -/
theorem ray_embedding {n : ℕ} {T : Fin n → Tile} {α : Type*}
    (u v : α → Fin n) (r s : α → Fin 3)
    (different : ∀ z, r z≠s z)
    (positive : ∀ z, 0<(T (u z)).d) (opposite : ∀ z,(T (u z)).d = -(T (v z)).d)
    (hit : ∀ z,corner (T (u z)) (r z)=corner (T (v z)) (s z))
    (det : ∀ z z',u z=u z' → v z=v z' → r z=r z' → s z=s z' → z=z') :
    Nonempty (α ↪ (↥(pairs T) × Bool)) := by
  let f (z : α) : ↥(pairs T) × Bool :=
    (⟨(u z,v z),mem_pairs.mpr ⟨positive z,opposite z⟩⟩,decide (r z < s z))
  refine ⟨⟨f,?_⟩⟩
  intro z z' eq
  have h : (u z,v z)=(u z',v z') := congrArg (fun q : ↥(pairs T) × Bool => q.1.val) eq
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
#print axioms TriLower.FullMatch.ray_embedding
