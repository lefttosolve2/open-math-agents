import PerfectSixfoldVertexCount
import PairedQuarterGrid
import SignedLatticeWidth

open Fig8 TriLower.LatticeTable

namespace TriLower.TwoUnmatched

/-- In the equality case each endpoint is matched once. The two remaining tiles
are upright, and their lengths add to the outer side. -/
theorem matching_complement {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    (saturated : 2*(FullMatch.touchingPairs T).card+2=n) :
    ∃ a b : Fin n, a≠b ∧ 0<(T a).d ∧ 0<(T b).d ∧ (T a).d+(T b).d=D ∧
      Nonempty (FullPairing T a b ↥(FullMatch.touchingPairs T)) := by
  classical
  have total := C.signed_sum
  let F := FullMatch.touchingPairs T
  have info (z : Fin n × Fin n) (hz : z∈F) :
      0<(T z.1).d ∧ (T z.1).d = -(T z.2).d :=
    FullMatch.mem_pairs.mp (FullMatch.mem_touchingPairs.mp hz).1
  have distinct : Function.Injective (fun i => (T i).d) := by
    intro i j eq
    by_contra ne
    exact C.unique i j ne eq
  have fst_inj : Set.InjOn Prod.fst (F : Set (Fin n × Fin n)) := by
    intro x hx y hy e
    apply Prod.ext e
    apply distinct
    change (T x.2).d=(T y.2).d
    have l := info _ hx
    have r := info _ hy
    have same := congrArg (fun i => (T i).d) e
    change (T x.1).d=(T y.1).d at same
    omega
  have snd_inj : Set.InjOn Prod.snd (F : Set (Fin n × Fin n)) := by
    intro x hx y hy e
    apply Prod.ext _ e
    apply distinct
    change (T x.1).d=(T y.1).d
    have l := info _ hx
    have r := info _ hy
    have same := congrArg (fun i => (T i).d) e
    change (T x.2).d=(T y.2).d at same
    omega
  let U := F.image Prod.fst
  let V := F.image Prod.snd
  have dis : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hj
    have p := info _ hz
    have q := info _ hw
    have same := congrArg (fun i => (T i).d) e
    change (T w.2).d=(T z.1).d at same
    omega
  let R := Finset.univ \ (U ∪ V)
  have cardR : R.card=2 := by
    have hu : U.card=F.card := Finset.card_image_of_injOn fst_inj
    have hv : V.card=F.card := Finset.card_image_of_injOn snd_inj
    have sz := Finset.card_union_of_disjoint dis
    dsimp [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    change 2*F.card+2=n at saturated
    omega
  obtain ⟨a,b,ne,hR⟩ := Finset.card_eq_two.mp cardR
  have outside (z : ↥F) : z.val.1≠a ∧ z.val.1≠b := by
    have zu : z.val.1∈U := Finset.mem_image.mpr ⟨z.val,z.property,rfl⟩
    have nr : z.val.1∉R := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ zu)
    rw [hR] at nr
    simpa [not_or] using nr
  have cancelled : (∑ i∈U,(T i).d)+(∑ i∈V,(T i).d)=0 := by
    dsimp [U,V]
    rw [Finset.sum_image fst_inj,Finset.sum_image snd_inj,←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro z hz
    have eq := (info _ hz).2
    omega
  have rem := Finset.sum_sdiff (f:=fun i => (T i).d) (Finset.subset_univ (U∪V))
  rw [Finset.sum_union dis,cancelled,add_zero,total] at rem
  change ∑ i ∈ R,(T i).d = D at rem
  rw [hR,Finset.sum_pair ne] at rem
  have upper (i : Fin n) : (T i).d ≤ D := by
    obtain ⟨x,y,w⟩ := C.bounded i
    by_cases pos : 0≤(T i).d
    · simp only [min_eq_left pos,max_eq_right pos,add_zero] at x y w
      omega
    · omega
  have ua := upper a
  have ub := upper b
  have na := C.nonzero a
  have nb := C.nonzero b
  refine ⟨a,b,ne,by omega,by omega,rem,?_⟩
  have existsPartner (z : ↥F) : ∃ g, T z.val.2 = partner g (T z.val.1) := by
    obtain ⟨r,s,rs,hit⟩ := (FullMatch.mem_touchingPairs.mp z.property).2
    exact partner_of_hit rs (info _ z.property).2 hit
  choose axes partners using existsPartner
  refine ⟨⟨fun z=>z.val.1,fun z=>z.val.2,axes,fun z=>(info _ z.property).1,partners,
    fun x y eq => Subtype.ext (fst_inj x.property y.property eq),outside,?_⟩⟩
  intro i
  by_cases h : i∈R
  · rw [hR,Finset.mem_insert,Finset.mem_singleton] at h
    tauto
  · have uv : i ∈ U∪V := by
      by_contra hn
      exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
    right; right
    rcases Finset.mem_union.mp uv with hu|hv
    · obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hu
      exact ⟨⟨z,hz⟩,Or.inl eq.symm⟩
    · obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp hv
      exact ⟨⟨z,hz⟩,Or.inr eq.symm⟩

end TriLower.TwoUnmatched
