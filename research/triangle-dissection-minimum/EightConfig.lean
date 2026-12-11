import SevenComplete
import EightGap
import EightGapCover

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

structure EightBoundaryConfig (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin 8) (T : Fin 8 → Set Plane) where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  sealed : t i+t j=1
  gapIK : t i+t k<1
  gapJK : t j+t k<1
  p : Fin 8
  q : Fin 8
  p_out : p ∉ range f
  q_out : q ∉ range f
  pq : p ≠ q
  U : UpTriangle b (T p)
  V : UpTriangle b (T q)
  p_contact : FaceContact b (T p) j
  q_contact : FaceContact b (T q) i
  p_coords : U.a j=0 ∧ U.a k=t i ∧ U.a i=t k ∧ U.g=1-t i-t k
  q_coords : V.a i=0 ∧ V.a k=t j ∧ V.a j=t k ∧ V.g=1-t j-t k
  exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z ∈ range f ∨ z=p ∨ z=q

open Classical in
private theorem five_exhaust (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin 8 → Set Plane)
    (f : Fin 3 ↪ Fin 8) (fc : ∀ i, Nonempty (UpTriangle b (T (f i))))
    (hc : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card ≤ 5)
    {e d : Fin 8} (en : e ∉ range f) (dn : d ∉ range f) (ed : e ≠ d)
    (eu : Nonempty (UpTriangle b (T e))) (du : Nonempty (UpTriangle b (T d))) :
    ∀ z, Nonempty (UpTriangle b (T z)) → z ∈ range f ∨ z=e ∨ z=d := by
  classical
  let F := Finset.univ.image f
  let G := Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))
  have en' : e ∉ F := by simpa [F] using en
  have dn' : d ∉ F := by simpa [F] using dn
  have card : (insert d (insert e F)).card = 5 := by
    simp [Finset.card_insert_of_notMem,Ne.symm ed,en',dn',F,Finset.card_image_of_injective _ f.injective]
  have sub : insert d (insert e F) ⊆ G := by
    intro z hz
    simp only [Finset.mem_insert] at hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    rcases hz with rfl|rfl|h
    · exact du
    · exact eu
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact fc i
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [card]; exact hc)
  intro z hz
  have h : z ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
  rw [←eq] at h
  simp only [Finset.mem_insert] at h
  rcases h with rfl|rfl|h
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (by simpa [F] using h)

theorem eight_boundary_config (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin 8) (T : Fin 8 → Set Plane) (side : Fin 8 → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L) :
    Nonempty (EightBoundaryConfig b t f T) := by
  classical
  have count := upright_counts b t f T side shape cov dis per corn unique hL sides
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 8)))
    (p := fun i => Nonempty (UpTriangle b (T i)))
  simp only [Finset.card_univ,Fintype.card_fin] at total
  have card : (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card ≤ 5 := by omega
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have h0 (i) := (corn i).1
  have sub (z) : T z ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ z
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  have fc (i) : Nonempty (UpTriangle b (T (f i))) := by
    rw [(corn i).2.2]; exact ⟨UpTriangle.corner b i _ (h0 i)⟩
  have rise {z : Fin 8} {n : Fin 3} (hz : FaceContact b (T z) n) := upright_of_contact b hL sides (shape z) (sub z) hz
  have sep (z : {z : Fin 8 // z ∉ range f}) {n m : Fin 3} (nm : n≠m) (h : FaceContact b (T z.val) n) :
      ¬ FaceTouch b (T z.val) m := contact_excludes_other_face b hL sides (shape _) (sub _)
        (fun i H => z.property ⟨i,(unique i _ H).symm⟩) nm h
  have touch {D : Set Plane} {i : Fin 3} (h : FaceContact b D i) : FaceTouch b D i := by
    obtain ⟨x,hx,_,_,xz,_,_⟩ := h
    exact ⟨x,hx,xz⟩
  have apart {e d : {z : Fin 8 // z ∉ range f}} {n m : Fin 3} (nm : n ≠ m)
      (hc : FaceContact b (T e.val) n) (hd : FaceContact b (T d.val) m) : e.val ≠ d.val := by
    intro h
    have eq : e=d := Subtype.ext h
    exact sep e nm hc (eq ▸ touch hd)
  have obtain_owner {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (g : t j + t k < 1) :=
    gap_owner b t f T h0 small pair res ij ik jk g
  have hasSealed : ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ t i+t j=1 := by
    by_cases ab : t 0+t 1=1
    · exact ⟨0,1,2,by decide,by decide,by decide,ab⟩
    by_cases bc : t 1+t 2=1
    · exact ⟨1,2,0,by decide,by decide,by decide,bc⟩
    by_cases ca : t 2+t 0=1
    · exact ⟨2,0,1,by decide,by decide,by decide,ca⟩
    obtain ⟨a,ha⟩ := obtain_owner (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
      (lt_of_le_of_ne (pair _ _ (by decide)) bc)
    obtain ⟨d,hd⟩ := obtain_owner (i:=1) (j:=2) (k:=0) (by decide) (by decide) (by decide)
      (lt_of_le_of_ne (pair _ _ (by decide)) ca)
    obtain ⟨c,hc⟩ := obtain_owner (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)
      (lt_of_le_of_ne (pair _ _ (by decide)) ab)
    have ad := apart (by decide : (0:Fin 3) ≠ 1) ha hd
    have ac := apart (by decide : (0:Fin 3) ≠ 2) ha hc
    have dc := apart (by decide : (1:Fin 3) ≠ 2) hd hc
    have g := five_exhaust b T f fc card a.property d.property ad (rise ha) (rise hd) c.val (rise hc)
    exact False.elim (g.elim c.property (fun h => h.elim ac.symm dc.symm))
  obtain ⟨i,j,k,ij,ik,jk,sat⟩ := hasSealed
  have gik : t i+t k<1 := by
    apply lt_of_le_of_ne (pair _ _ ik)
    intro h
    exact inj.ne jk (by linarith)
  have gjk : t j+t k<1 := by
    apply lt_of_le_of_ne (pair _ _ jk)
    intro h
    exact inj.ne ik (by linarith)
  obtain ⟨p,hp⟩ := obtain_owner (Ne.symm ij) jk ik gik
  obtain ⟨q,hq⟩ := obtain_owner ij ik jk gjk
  have pq := apart (Ne.symm ij) hp hq
  obtain ⟨U⟩ := rise hp
  obtain ⟨V⟩ := rise hq
  have ex := five_exhaust b T f fc card p.property q.property pq ⟨U⟩ ⟨V⟩
  have up {z : {z : Fin 8 // z ∉ range f}} (h : Nonempty (UpTriangle b (T z.val))) : z=p ∨ z=q := by
    rcases ex z.val h with a|a|a
    · exact (z.property a).elim
    · exact Or.inl (Subtype.ext a)
    · exact Or.inr (Subtype.ext a)
  have unP (z : {z : Fin 8 // z ∉ range f}) (ne : z≠p) (hz : FaceContact b (T z.val) j) : False := by
    have eq := (up (rise hz)).resolve_left ne
    exact sep q ij hq (touch (eq ▸ hz))
  have unQ (z : {z : Fin 8 // z ∉ range f}) (ne : z≠q) (hz : FaceContact b (T z.val) i) : False := by
    have eq := (up (rise hz)).resolve_right ne
    exact sep p (Ne.symm ij) hp (touch (eq ▸ hz))
  have pends := unique_gap_owner_ends b t f T p h0 small pair res (equilateral_closed (shape _))
    (Ne.symm ij) jk ik gik unP
  have qends := unique_gap_owner_ends b t f T q h0 small pair res (equilateral_closed (shape _))
    ij ik jk gjk unQ
  have disc (z : {z : Fin 8 // z ∉ range f}) (n : Fin 3) :
      Disjoint (interior (T z.val)) (interior (homothety (b n) (t n) '' convexHull ℝ (range b))) := by
    rw [←(corn n).2.2]
    exact dis _ _ fun e => z.property ⟨n,e.symm⟩
  have pc := gap_owner_dimensions b t h0 U (sub _) ij.symm jk ik pends.1 pends.2 (disc p)
  have qc := gap_owner_dimensions b t h0 V (sub _) ij ik jk qends.1 qends.2 (disc q)
  exact ⟨⟨i,j,k,ij,ik,jk,sat,gik,gjk,p.val,q.val,p.property,q.property,pq,U,V,hp,hq,pc,qc,ex⟩⟩

end TriLower
