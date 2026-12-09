import FanRayArrival
import TouchingPairRays

open Fig8 Finset TriLower.LatticeTable TriLower.DissectionEdges TriLower.JunctionValence
namespace TriLower.JunctionRay

noncomputable def junctionPoints {n D : ℕ} {T : Fin n → Tile} (_ : CertifiedTable D T) : Finset Point := by
  classical
  exact (univ.image (fun u : Fin n × Fin 3 => corner (T u.1) u.2)).filter (fun p =>
    InteriorPoint D p ∧ ∃ i, OnOpenSide (T i) p.1 p.2)

theorem mem_junctionPoints {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) (p : Point) :
    p ∈ junctionPoints C ↔ InteriorPoint D p ∧ (∃ i, atVertex (T i) p.1 p.2) ∧
      (∃ i, OnOpenSide (T i) p.1 p.2) := by
  classical
  simp only [junctionPoints,mem_filter,mem_image,mem_univ,true_and,Prod.exists]
  simp only [at_corner_iff]
  tauto

private theorem equal_injection {n : ℕ} {T : Fin n → Tile} {ι : Type*}
    (src : ι → Point) (ray : ∀ i, FanRay T (src i))
    (inj : Function.Injective (fun i => (src i,(ray i).labels)))
    (matchWidth : ∀ i, (T (ray i).up).d = -(T (ray i).down).d) :
    Nonempty (ι ↪ (↥(FullMatch.touchingPairs T) × Bool)) := by
  apply FullMatch.touching_ray_embedding (fun i => (ray i).up) (fun i => (ray i).down)
    (fun i => (ray i).r) (fun i => (ray i).s) (fun i => (ray i).diff)
    (fun i => (ray i).positive) matchWidth (fun i => (ray i).up_corner.trans (ray i).down_corner.symm)
  intro i j u _ r s
  apply inj
  refine Prod.ext ?_ (Prod.ext r s)
  calc
    src i = corner (T (ray i).up) (ray i).r := (ray i).up_corner.symm
    _ = corner (T (ray j).up) (ray j).r := congrArg₂ (fun x v => corner (T x) v) u r
    _ = src j := (ray j).up_corner

private theorem unequal_injection {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) {ι : Type*}
    (src : ι → Point) (ray : ∀ i, FanRay T (src i))
    (inj : Function.Injective (fun i => (src i,(ray i).labels)))
    (inward : ∀ i, (ray i).inward D) (different : ∀ i, (T (ray i).up).d ≠ -(T (ray i).down).d) :
    Nonempty (ι ↪ (↥(junctionPoints C) × Bool)) := by
  classical
  choose q idx interior atCorner motion trace using fun i => (ray i).arrives C (inward i) (different i)
  choose d positive travel using motion
  let tr (i : ι) := (trace i).some
  have isJ (i : ι) : q i ∈ junctionPoints C :=
    (mem_junctionPoints C _).mpr ⟨interior i,atCorner i,⟨idx i,(tr i).onOpenSide⟩⟩
  let code (i : ι) : ↥(junctionPoints C) × Bool := (⟨q i,isJ i⟩,decide ((tr i).start<(tr i).finish))
  refine ⟨⟨code,?_⟩⟩
  intro i j eq
  have same : q i=q j := congrArg (fun z : ↥(junctionPoints C) × Bool => z.1.val) eq
  have order : ((tr i).start < (tr i).finish) ↔ ((tr j).start < (tr j).finish) := by
    simpa [code] using congrArg Prod.snd eq
  let S := univ.filter (fun v => OnOpenSide (T v) (q i).1 (q i).2)
  have count : S.card=1 := (interior_junction_valence C _ _ (interior i).1 (interior i).2.1
    (interior i).2.2 (atCorner i) ⟨idx i,(tr i).onOpenSide⟩).2
  have mi : idx i ∈ S := mem_filter.mpr ⟨mem_univ _,(tr i).onOpenSide⟩
  have mj : idx j ∈ S := mem_filter.mpr ⟨mem_univ _,same ▸ (tr j).onOpenSide⟩
  obtain ⟨v,he⟩ := card_eq_one.mp count
  rw [he,mem_singleton] at mi mj
  have owners : idx i=idx j := mi.trans mj.symm
  have identify {p p' a b : Point} {r r' : Fin 3} {t t' : Tile}
      (v : Trace p a r t) (w : Trace p' b r' t') (y : a=b) (m : t=t')
      (o : (v.start<v.finish) ↔ (w.start<w.finish)) : p=p' ∧ r=r' := by
    subst b; subst t'
    exact same_source v w o
  obtain ⟨source,downCoord⟩ := identify (tr i) (tr j) same (congrArg T owners) order
  have increase := (increasing_label (ray i).diff (positive i) (travel i) (ray i).s).mpr rfl
  have transported : bary (src j) (ray i).s < bary (q j) (ray i).s :=
    lt_of_eq_of_lt ((congrArg (fun w => bary w (ray i).s) source).symm)
      (lt_of_lt_of_eq increase (congrArg (fun w => bary w (ray i).s) same))
  have upCoord := (increasing_label (ray j).diff (positive j) (travel j) (ray i).s).mp transported
  exact inj (Prod.ext source (Prod.ext downCoord upCoord))

/-- Each ray either uses one end of an equal-width pair or one end of a side
through an interior junction. Each of the two endpoints has unit capacity. -/
theorem all_rays_touching_count {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) {ι : Type*} [Fintype ι]
    (src : ι → Point) (ray : ∀ i, FanRay T (src i))
    (inj : Function.Injective (fun i => (src i,(ray i).labels))) (inward : ∀ i,(ray i).inward D) :
    Fintype.card ι ≤ 2*(FullMatch.touchingPairs T).card + 2*(junctionPoints C).card := by
  classical
  let A (i : ι) := (T (ray i).up).d = -(T (ray i).down).d
  obtain ⟨e⟩ := equal_injection (fun i : {v // A v} => src i) (fun i => ray i)
    (fun x y h => Subtype.ext (inj h)) (fun i => i.property)
  obtain ⟨f⟩ := unequal_injection C (fun i : {v // ¬A v} => src i) (fun i => ray i)
    (fun x y h => Subtype.ext (inj h)) (fun i => inward i) (fun i => i.property)
  have ec := Fintype.card_le_of_injective e e.injective
  have fc := Fintype.card_le_of_injective f f.injective
  have split := Fintype.card_congr (Equiv.sumCompl A)
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_sum] at ec fc split
  omega

theorem all_rays_count {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) {ι : Type*} [Fintype ι]
    (src : ι → Point) (ray : ∀ i, FanRay T (src i))
    (inj : Function.Injective (fun i => (src i,(ray i).labels))) (inward : ∀ i,(ray i).inward D) :
    Fintype.card ι ≤ 2*(FullMatch.pairs T).card + 2*(junctionPoints C).card := by
  have bound := all_rays_touching_count C src ray inj inward
  have subset := Finset.card_le_card (FullMatch.touchingPairs_subset T)
  omega

end TriLower.JunctionRay
#print axioms TriLower.JunctionRay.all_rays_count
