import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-!
# Three independent switches suffice at a vertex of degree ten

First exclude 105 edges by counting incidences between degree classes.
In a counterexample every pair of degree-ten vertices has the same
neighborhood. We remove the common neighborhood and the whole twin class.
The remaining triangle-free graph loses exactly 80 edges. Its ten labelled
maximal independent sets recover all the remaining incidence information.

Failure of every switch of size at most three bounds the residual degrees
and the number of neighbors of degree five at every vertex. The possible
twin-class sizes reduce to one, two and three. The proof below excludes
each of these by counting incidences and comparing independent sets.

Credit: @Tina-Sprant, following the weighted-cut formulation by @Heavenyygq.
-/

open Finset SimpleGraph
open scoped Classical

namespace Cap105

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered incidences. An edge inside a single class contributes twice. -/
private noncomputable def arcs (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  ∑ u ∈ S, (G.neighborFinset u ∩ T).card

private theorem reverse_arcs (G : SimpleGraph V) (S T : Finset V) :
    arcs G S T = arcs G T S := by
  have row (u : V) (A : Finset V) :
      (G.neighborFinset u ∩ A).card = ∑ v ∈ A, if G.Adj u v then 1 else (0 : ℕ) := by
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp [and_comm]
  unfold arcs
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  rw [G.adj_comm]

private theorem add_target (G : SimpleGraph V) (S : Finset V) {T U : Finset V}
    (dis : Disjoint T U) :
    arcs G S (T ∪ U) = arcs G S T + arcs G S U := by
  rw [reverse_arcs G S (T ∪ U), reverse_arcs G S T, reverse_arcs G S U]
  exact Finset.sum_union dis

private theorem count_class (G : SimpleGraph V) (S T : Finset V) (d : ℕ)
    (deg : ∀ u ∈ S, G.degree u = d)
    (incl : ∀ u ∈ S, G.neighborFinset u ⊆ T) :
    arcs G S T = d*S.card := by
  calc
    arcs G S T = ∑ _u ∈ S, d := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [inter_eq_left.mpr (incl u hu),G.card_neighborFinset_eq_degree,deg u hu]
    _ = _ := by simp [Nat.mul_comm]

/-- Mantel's bound in a specified class. Split off a largest neighborhood.
Every remaining vertex contributes at most the size of that neighborhood. -/
private theorem inside_maximum (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (T : Finset V) (ht : T.Nonempty) :
    ∃ d r : ℕ, r+d = T.card ∧ arcs G T T ≤ 2*(r*d) ∧
      ∀ u ∈ T, (G.neighborFinset u ∩ T).card ≤ d := by
  obtain ⟨a,_,best⟩ := T.exists_max_image (fun u => (G.neighborFinset u ∩ T).card) ht
  let S := G.neighborFinset a ∩ T
  let R := T \ S
  have sub : S ⊆ T := inter_subset_right
  have part : R ∪ S = T := sdiff_union_of_subset sub
  have dis : Disjoint R S := sdiff_disjoint
  have num : R.card + S.card = T.card := by rw [← card_union_of_disjoint dis,part]
  have sep : arcs G S S = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have au := (G.mem_neighborFinset a u).mp (mem_inter.mp hu).1
    have av := (G.mem_neighborFinset a v).mp (mem_inter.mp (mem_inter.mp hv).2).1
    have uv := (G.mem_neighborFinset u v).mp (mem_inter.mp hv).1
    exact tri {a,u,v} (is3Clique_triple_iff.2 ⟨au,av,uv⟩)
  have extBound : arcs G R T ≤ R.card * S.card := by
    calc
      arcs G R T ≤ ∑ _u ∈ R, S.card := Finset.sum_le_sum fun u hu =>
        best u (mem_sdiff.mp hu).1
      _ = _ := by simp
  have sp (U : Finset V) : arcs G U T = arcs G U R + arcs G U S := by
    exact (congrArg (arcs G U) part.symm).trans (add_target G U dis)
  have main := sp T
  rw [reverse_arcs G T R, reverse_arcs G T S] at main
  have right := sp S
  rw [sep, reverse_arcs G S R] at right
  have left := sp R
  exact ⟨S.card,R.card,num,by omega,best⟩

private theorem inside_bound (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (T : Finset V) : 2*arcs G T T ≤ T.card^2 := by
  rcases T.eq_empty_or_nonempty with rfl | ht
  · simp [arcs]
  obtain ⟨d,r,num,cnt,_⟩ := inside_maximum G tri T ht
  have am := four_mul_le_sq_add r d
  rw [mul_assoc,num] at am
  omega

private theorem inside_ten (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (T : Finset V) (n : T.card = 10) (e : arcs G T T = 50) :
    ∀ u ∈ T, (G.neighborFinset u ∩ T).card = 5 := by
  obtain ⟨d,r,num,cnt,best⟩ := inside_maximum G tri T (card_pos.mp (by omega))
  have five : d = 5 := by
    have upper : d ≤ 10 := by omega
    interval_cases d <;> omega
  subst d
  apply (Finset.sum_eq_sum_iff_of_le best).mp
  exact e.trans (by simp [n])

omit [Fintype V] in
private theorem common_vertex (G : SimpleGraph V)
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    {u v : V} (ne : u ≠ v) (h : ¬G.Adj u v) :
    ∃ w, G.Adj u w ∧ G.Adj v w := by
  have hm : Maximal (fun K : SimpleGraph V => K.CliqueFree (2+1)) G :=
    ⟨maximal.1, fun K hK hle => (maximal.2 K hle hK).le⟩
  obtain ⟨s,hu,hv,hcu,hcv⟩ := exists_of_maximal_cliqueFree_not_adj hm ne h
  have hs : s.card = 1 := by
    have h := hcu.card_eq
    rw [card_insert_of_notMem hu] at h
    omega
  obtain ⟨w,rfl⟩ := card_eq_one.mp hs
  have nu : u ≠ w := by simpa using hu
  have nv : v ≠ w := by simpa using hv
  exact ⟨w,hcu.isClique (by simp) (by simp) nu,hcv.isClique (by simp) (by simp) nv⟩

/- The three degree classes X, Y and Z have degrees 10, 9 and 8.
No edge from X can end outside Z. -/
private structure Layers (G : SimpleGraph (Fin 24)) (X Y Z : Finset (Fin 24)) : Prop where
  maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G
  dx : ∀ u ∈ X, G.degree u = 10
  dy : ∀ u ∈ Y, G.degree u = 9
  dz : ∀ u ∈ Z, G.degree u = 8
  xz : ∀ u ∈ X, G.neighborFinset u ⊆ Z
  yz : ∀ u ∈ Y, G.neighborFinset u ⊆ Y ∪ Z
  dis : Disjoint Y Z
  sep : Disjoint X (Y ∪ Z)
  cover : X ∪ (Y ∪ Z) = univ

variable {G : SimpleGraph (Fin 24)} {X Y Z : Finset (Fin 24)} {u v : Fin 24}

private noncomputable abbrev nb (G : SimpleGraph (Fin 24)) (u : Fin 24) (A : Finset (Fin 24)) :=
  G.neighborFinset u ∩ A

private theorem nb_mem {A : Finset (Fin 24)} :
    v ∈ nb G u A ↔ G.Adj u v ∧ v ∈ A := by
  simp [nb]

private theorem nb_bound (A : Finset (Fin 24)) (uv : G.Adj u v) (tri : G.CliqueFree 3) :
    (nb G u A).card + (nb G v A).card ≤ A.card := by
  have dis : Disjoint (nb G u A) (nb G v A) := by
    rw [Finset.disjoint_left]
    intro w h k
    exact tri {u,v,w} (is3Clique_triple_iff.mpr ⟨uv,(nb_mem.mp h).1,(nb_mem.mp k).1⟩)
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

private theorem Layers.row (c : Layers G X Y Z) (u : Fin 24) :
    (nb G u X).card + ((nb G u Y).card + (nb G u Z).card) = G.degree u := by
  have h := add_target G {u} c.sep
  rw [add_target G {u} c.dis,c.cover] at h
  simpa [arcs,nb] using h.symm

private theorem Layers.quiet (c : Layers G X Y Z) (hu : u ∈ Z)
    (q : (nb G u Z).card = 0) : X ⊆ G.neighborFinset u := by
  intro v hv
  apply (G.mem_neighborFinset _ _).mpr
  by_contra h
  have ne : u ≠ v := by
    intro eq
    have hz := c.dz _ hu
    rw [eq,c.dx _ hv] at hz
    omega
  obtain ⟨w,uw,vw⟩ := common_vertex G c.maximal ne h
  have hp : 0 < (nb G u Z).card :=
    card_pos.mpr ⟨w,nb_mem.mpr ⟨uw,c.xz v hv ((G.mem_neighborFinset _ _).mpr vw)⟩⟩
  omega

private theorem Layers.quiet_count (c : Layers G X Y Z) (hu : u ∈ Z)
    (q : (nb G u Z).card = 0) : X.card + (nb G u Y).card = 8 := by
  have h := c.row u
  have zeroX : nb G u X = X := inter_eq_right.mpr (c.quiet hu q)
  rw [zeroX,q,c.dz u hu] at h
  omega

private theorem Layers.quiet_common (c : Layers G X Y Z) (hu : u ∈ Z)
    (q : (nb G u Z).card = 0) (hv : v ∈ Y) (h : ¬G.Adj u v) :
    ∃ w ∈ nb G u Y, G.Adj v w := by
  have ne : u ≠ v := fun e => Finset.disjoint_left.mp c.dis hv (e ▸ hu)
  obtain ⟨w,uw,vw⟩ := common_vertex G c.maximal ne h
  rcases mem_union.mp (c.yz v hv ((G.mem_neighborFinset _ _).mpr vw)) with wy | wz
  · exact ⟨w,nb_mem.mpr ⟨uw,wy⟩,vw⟩
  · have hp : 0 < (nb G u Z).card := card_pos.mpr ⟨w,nb_mem.mpr ⟨uw,wz⟩⟩
    omega

private theorem no_low_edges (h : arcs G Z Z = 0) (hu : u ∈ Z) :
    (nb G u Z).card = 0 := by
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h u hu

/-- At equality in the ten-point Mantel bound, an edge of Y has
two complementary five-point neighborhoods in Y. -/
private theorem case_four (c : Layers G X Y Z) (nx : X.card = 4)
    (ny : Y.card = 10) (nz : Z.card = 10) (yy : arcs G Y Y = 50)
    (zz : arcs G Z Z = 0) : False := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
  have q := no_low_edges zz ha
  have four : (nb G a Y).card = 4 := by have := c.quiet_count ha q; omega
  have five := inside_ten G c.maximal.1 Y ny yy
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (nb G a Y).card by omega)
  obtain ⟨au,uy⟩ := nb_mem.mp hu
  have miss : ¬Y ⊆ nb G a Y ∪ nb G u Y := by
    intro h
    have small := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
    have f : (nb G u Y).card = 5 := five u uy
    omega
  obtain ⟨v,vy,hv⟩ := Finset.not_subset.mp miss
  have av : ¬G.Adj a v := fun h => hv (mem_union.mpr (.inl (nb_mem.mpr ⟨h,vy⟩)))
  obtain ⟨w,hw,vw⟩ := c.quiet_common ha q vy av
  obtain ⟨aw,wy⟩ := nb_mem.mp hw
  have split : Disjoint (nb G v Y) (nb G w Y) := by
    rw [Finset.disjoint_left]
    intro z h k
    exact c.maximal.1 {v,w,z} (is3Clique_triple_iff.mpr ⟨vw,(nb_mem.mp h).1,(nb_mem.mp k).1⟩)
  have cover : nb G v Y ∪ nb G w Y = Y := by
    apply Finset.eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint split]
    have fv : (nb G v Y).card = 5 := five v vy
    have fw : (nb G w Y).card = 5 := five w wy
    omega
  rcases mem_union.mp (cover.symm ▸ uy : u ∈ nb G v Y ∪ nb G w Y) with h | h
  · exact hv (mem_union.mpr (.inr (nb_mem.mpr ⟨(nb_mem.mp h).1.symm,vy⟩)))
  · exact c.maximal.1 {a,w,u} (is3Clique_triple_iff.mpr ⟨aw,au,(nb_mem.mp h).1⟩)

private theorem case_six (c : Layers G X Y Z) (nx : X.card = 6)
    (nz : Z.card = 12) (zz : arcs G Z Z = 0) : False := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  have sub : Z ⊆ G.neighborFinset a := by
    intro v hv
    exact (G.mem_neighborFinset a v).mpr
      (((G.mem_neighborFinset v a).mp (c.quiet hv (no_low_edges zz hv) ha)).symm)
  have count := Finset.card_le_card sub
  rw [G.card_neighborFinset_eq_degree,c.dx a ha] at count
  omega

private theorem Layers.hub (c : Layers G X Y Z) (nx : X.card = 7)
    (hu : u ∈ Z) (q : (nb G u Z).card = 0) :
    ∃ w ∈ Y, G.Adj u w ∧ Y.erase w ⊆ G.neighborFinset w := by
  have one : (nb G u Y).card = 1 := by have := c.quiet_count hu q; omega
  obtain ⟨w,hw⟩ := card_eq_one.mp one
  obtain ⟨uw,wy⟩ := nb_mem.mp (show w ∈ nb G u Y by rw [hw]; simp)
  refine ⟨w,wy,uw,?_⟩
  intro v hv
  obtain ⟨ne,vy⟩ := mem_erase.mp hv
  have uv : ¬G.Adj u v := by
    intro h
    have vm : v ∈ nb G u Y := nb_mem.mpr ⟨h,vy⟩
    exact ne (mem_singleton.mp (hw ▸ vm))
  obtain ⟨a,ha,va⟩ := c.quiet_common hu q vy uv
  obtain rfl := mem_singleton.mp (hw ▸ ha : a ∈ ({w} : Finset (Fin 24)))
  exact (G.mem_neighborFinset _ _).mpr va.symm

/-- Isolated vertices of G[Z] must share a unique center in Y. -/
private theorem case_seven (c : Layers G X Y Z) (nx : X.card = 7)
    (ny : Y.card = 4) (nz : Z.card = 13) (zz : arcs G Z Z ≤ 6) : False := by
  let Q := Z.filter (fun u => (nb G u Z).card = 0)
  have sub : Q ⊆ Z := filter_subset _ _
  have many : 7 ≤ Q.card := by
    have part := card_sdiff_add_card_eq_card sub
    have few : (Z \ Q).card ≤ arcs G Z Z := by
      calc
        (Z \ Q).card = ∑ _u ∈ Z \ Q, (1 : ℕ) := by simp
        _ ≤ arcs G (Z \ Q) Z := by
          apply Finset.sum_le_sum
          intro v hv
          obtain ⟨vz,vq⟩ := mem_sdiff.mp hv
          have ne : (nb G v Z).card ≠ 0 := fun h => vq (mem_filter.mpr ⟨vz,h⟩)
          exact Nat.pos_of_ne_zero ne
        _ ≤ arcs G Z Z := Finset.sum_le_sum_of_subset sdiff_subset
    omega
  have center (v : Fin 24) (vy : v ∈ Y) (h : Y.erase v ⊆ G.neighborFinset v) :
      3 ≤ (nb G v Y).card := by
    have sub' : Y.erase v ⊆ nb G v Y := subset_inter h (erase_subset _ _)
    have := card_le_card sub'
    rw [card_erase_of_mem vy,ny] at this
    exact this
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨v,vy,_,hub⟩ := c.hub nx (sub ha) (mem_filter.mp ha).2
  have v3 := center v vy hub
  have all : Q ⊆ G.neighborFinset v := by
    intro b hb
    obtain ⟨w,wy,bw,hub'⟩ := c.hub nx (sub hb) (mem_filter.mp hb).2
    have eq : v = w := by
      by_contra ne
      have vw := (G.mem_neighborFinset v w).mp (hub (mem_erase.mpr ⟨Ne.symm ne,wy⟩))
      have w3 := center w wy hub'
      have := nb_bound Y vw c.maximal.1
      omega
    exact (G.mem_neighborFinset _ _).mpr (eq.symm ▸ bw.symm)
  have cnt : Q.card ≤ (nb G v Z).card := card_le_card (subset_inter all sub)
  have := c.row v
  have := c.dy v vy
  omega


/-- A graph on fourteen vertices with no isolates and at most eight
edges has two adjacent leaves. Here their neighborhoods in X would overlap. -/
private theorem case_eight (c : Layers G X Y Z) (nx : X.card = 8)
    (ny : Y.card = 2) (nz : Z.card = 14) (zz : arcs G Z Z ≤ 16) : False := by
  have pos (u : Fin 24) (hu : u ∈ Z) : 0 < (nb G u Z).card := by
    by_contra! h
    have q : (nb G u Z).card = 0 := by omega
    have empty : (nb G u Y).card = 0 := by have := c.quiet_count hu q; omega
    obtain ⟨v,vy⟩ := card_pos.mp (show 0 < Y.card by omega)
    have no (w : Fin 24) (hw : w ∈ nb G u Y) : False :=
      (Nat.ne_of_gt (Finset.card_pos.mpr ⟨w,hw⟩)) empty
    have uv : ¬G.Adj u v := fun a => no v (nb_mem.mpr ⟨a,vy⟩)
    obtain ⟨w,hw,_⟩ := c.quiet_common hu q vy uv
    exact no w hw
  let L := Z.filter (fun u => (nb G u Z).card = 1)
  let R := Z \ L
  have sub : L ⊆ Z := filter_subset _ _
  have part : R ∪ L = Z := sdiff_union_of_subset sub
  have dis : Disjoint R L := sdiff_disjoint
  have cnt : R.card + L.card = Z.card := card_sdiff_add_card_eq_card sub
  have leaf (u : Fin 24) (hu : u ∈ L) : 5 ≤ (nb G u X).card := by
    obtain ⟨uz,one⟩ := mem_filter.mp hu
    have row := c.row u
    have d := c.dz u uz
    have small : (nb G u Y).card ≤ Y.card := card_le_card inter_subset_right
    omega
  have independent : arcs G L L = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨uv,vl⟩ := nb_mem.mp hv
    have := nb_bound X uv c.maximal.1
    have := leaf u hu
    have := leaf v vl
    omega
  have lcount : arcs G L Z = L.card := by
    calc
      arcs G L Z = ∑ _u ∈ L, (1 : ℕ) :=
        Finset.sum_congr rfl (fun _ h => (mem_filter.mp h).2)
      _ = _ := by simp
  have rcount : 2 * R.card ≤ arcs G R Z := by
    calc
      2*R.card = ∑ _u ∈ R, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ arcs G R Z := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨uz,ul⟩ := mem_sdiff.mp hu
        have ne : (nb G u Z).card ≠ 1 := fun e => ul (mem_filter.mpr ⟨uz,e⟩)
        have := pos u uz
        change 2 ≤ (nb G u Z).card
        omega
  have sp (U : Finset (Fin 24)) : arcs G U Z = arcs G U R + arcs G U L := by
    exact (congrArg (arcs G U) part.symm).trans (add_target G U dis)
  have sZ := sp Z
  rw [reverse_arcs G Z R,reverse_arcs G Z L] at sZ
  have sL := sp L
  rw [reverse_arcs G L R] at sL
  have sR := sp R
  omega

/-- With no degree-nine vertex, a leaf in Z forces its neighbor to
have six neighbors in Z, although one of its neighbors in X forbids this. -/
private theorem case_nine (c : Layers G X Y Z) (nx : X.card = 9)
    (ny : Y.card = 0) (nz : Z.card = 15) (zz : arcs G Z Z = 30) : False := by
  have row (u : Fin 24) (hu : u ∈ Z) : (nb G u X).card + (nb G u Z).card = 8 := by
    have := c.dz u hu
    have := c.row u
    have small : (nb G u Y).card ≤ Y.card := card_le_card inter_subset_right
    omega
  have two (u : Fin 24) (hu : u ∈ Z) : 2 ≤ (nb G u Z).card := by
    by_contra! small
    have pos : (nb G u Z).card ≠ 0 := by
      intro q
      have := c.quiet_count hu q
      omega
    have one : (nb G u Z).card = 1 := by omega
    obtain ⟨v,unique⟩ := card_eq_one.mp one
    obtain ⟨uv,vz⟩ := nb_mem.mp (show v ∈ nb G u Z by rw [unique]; simp)
    have split : X ⊆ nb G u X ∪ nb G v X := by
      intro a ax
      by_cases ua : G.Adj u a
      · exact mem_union.mpr (.inl (nb_mem.mpr ⟨ua,ax⟩))
      have ne : u ≠ a := by
        intro e
        have := c.dz u hu
        rw [e,c.dx a ax] at this
        omega
      obtain ⟨w,uw,aw⟩ := common_vertex G c.maximal ne ua
      have hw : w ∈ nb G u Z := nb_mem.mpr ⟨uw,c.xz a ax ((G.mem_neighborFinset _ _).mpr aw)⟩
      have eq : w = v := mem_singleton.mp (unique ▸ hw)
      exact mem_union.mpr (.inr (nb_mem.mpr ⟨eq ▸ aw.symm,ax⟩))
    have lower := (card_le_card split).trans (Finset.card_union_le _ _)
    have upper := nb_bound X uv c.maximal.1
    have := row u hu
    have := row v vz
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (nb G v X).card by omega)
    obtain ⟨va,ax⟩ := nb_mem.mp ha
    have d : (nb G a Z).card = 10 := by
      unfold nb
      rw [inter_eq_left.mpr (c.xz a ax),G.card_neighborFinset_eq_degree,c.dx a ax]
    have := nb_bound Z va c.maximal.1
    omega
  have regular (u : Fin 24) (hu : u ∈ Z) : (nb G u Z).card = 2 := by
    have total : (∑ _v ∈ Z, (2 : ℕ)) = ∑ v ∈ Z, (nb G v Z).card := by
      change _ = arcs G Z Z
      rw [zz]
      simp [nz]
    exact ((Finset.sum_eq_sum_iff_of_le two).mp total u hu).symm
  obtain ⟨a,az⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
  have da := regular a az
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (nb G a Z).card by omega)
  obtain ⟨ab,bz⟩ := nb_mem.mp hb
  have := regular b bz
  have := row a az
  have := row b bz
  have := nb_bound X ab c.maximal.1
  omega

private theorem classify (c : Layers G X Y Z) (hz : 10 ≤ Z.card)
    (vertices : X.card + (Y.card + Z.card) = 24)
    (degrees : 10*X.card + (9*Y.card + 8*Z.card) = 2*105)
    (medium : arcs G Y Y + arcs G Y Z = 9*Y.card)
    (low : 10*X.card + arcs G Y Z + arcs G Z Z = 8*Z.card) : False := by
  have man := inside_bound G c.maximal.1 Y
  have range : X.card = 4 ∨ X.card = 5 ∨ X.card = 6 ∨ X.card = 7 ∨
      X.card = 8 ∨ X.card = 9 := by omega
  rcases range with h | h | h | h | h | h
  · have ny : Y.card = 10 := by omega
    rw [ny] at man
    exact case_four c h ny (by omega) (by omega) (by omega)
  · have ny : Y.card = 8 := by omega
    rw [ny] at man
    omega
  · have ny : Y.card = 6 := by omega
    rw [ny] at man
    exact case_six c h (by omega) (by omega)
  · have ny : Y.card = 4 := by omega
    rw [ny] at man
    exact case_seven c h ny (by omega) (by omega)
  · have ny : Y.card = 2 := by omega
    rw [ny] at man
    exact case_eight c h ny (by omega) (by omega)
  · have ny : Y.card = 0 := by omega
    exact case_nine c h ny (by omega) (by omega)

theorem impossible (G : SimpleGraph (Fin 24))
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G)
    (lo : ∀ v, 8 ≤ G.degree v) (hi : ∀ v, G.degree v ≤ 10)
    (edges : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 18)
    (ten : ∃ v, G.degree v = 10)
    (size : G.edgeFinset.card = 105) : False := by
  classical
  let X := univ.filter (fun u => G.degree u = 10)
  let Y := univ.filter (fun u => G.degree u = 9)
  let Z := univ.filter (fun u => G.degree u = 8)
  have dx (u : Fin 24) (h : u ∈ X) : G.degree u = 10 := (mem_filter.mp h).2
  have dy (u : Fin 24) (h : u ∈ Y) : G.degree u = 9 := (mem_filter.mp h).2
  have dz (u : Fin 24) (h : u ∈ Z) : G.degree u = 8 := (mem_filter.mp h).2
  have xz (u : Fin 24) (h : u ∈ X) : G.neighborFinset u ⊆ Z := by
    intro v hv
    have e := edges u v ((G.mem_neighborFinset u v).mp hv)
    exact mem_filter.mpr ⟨mem_univ v,by have := dx u h; have := lo v; omega⟩
  have yz (u : Fin 24) (h : u ∈ Y) : G.neighborFinset u ⊆ Y ∪ Z := by
    intro v hv
    have e := edges u v ((G.mem_neighborFinset u v).mp hv)
    have := dy u h
    have := lo v
    simp only [Y,Z,mem_union,mem_filter,mem_univ,true_and]
    omega
  have dis : Disjoint Y Z := by
    rw [Finset.disjoint_left]
    intro v hy hz
    have := dy v hy
    have := dz v hz
    omega
  have sep : Disjoint X (Y ∪ Z) := by
    rw [Finset.disjoint_left]
    intro v hx hv
    have := dx v hx
    rcases mem_union.mp hv with h | h
    · have := dy v h
      omega
    · have := dz v h
      omega
  have cover : X ∪ (Y ∪ Z) = univ := by
    ext v
    simp only [X,Y,Z,mem_union,mem_filter,mem_univ,true_and,iff_true]
    have := lo v
    have := hi v
    omega
  have vertices := congrArg Finset.card cover
  rw [card_union_of_disjoint sep,card_union_of_disjoint dis] at vertices
  have num : (univ : Finset (Fin 24)).card = 24 := by simp
  rw [num] at vertices
  have dxs : (∑ v ∈ X, G.degree v) = 10*X.card := by
    rw [Finset.sum_congr rfl dx]
    simp [Nat.mul_comm]
  have dys : (∑ v ∈ Y, G.degree v) = 9*Y.card := by
    rw [Finset.sum_congr rfl dy]
    simp [Nat.mul_comm]
  have dzs : (∑ v ∈ Z, G.degree v) = 8*Z.card := by
    rw [Finset.sum_congr rfl dz]
    simp [Nat.mul_comm]
  have degrees := G.sum_degrees_eq_twice_card_edges
  rw [← cover, Finset.sum_union sep, Finset.sum_union dis, dxs, dys, dzs] at degrees
  have medium := count_class G Y (Y ∪ Z) 9 dy yz
  rw [add_target G Y dis] at medium
  have low := count_class G Z (X ∪ (Y ∪ Z)) 8 dz (by rw [cover]; exact fun _ _ => subset_univ _)
  rw [add_target G Z sep,add_target G Z dis,reverse_arcs G Z X,reverse_arcs G Z Y,
    count_class G X Z 10 dx xz,← Nat.add_assoc] at low
  obtain ⟨a,ha⟩ := ten
  have ax : a ∈ X := mem_filter.mpr ⟨mem_univ a,ha⟩
  have hz := Finset.card_le_card (xz a ax)
  rw [G.card_neighborFinset_eq_degree,ha] at hz
  rw [size] at degrees
  exact classify (X := X) (Y := Y) (Z := Z) (G := G)
    ⟨maximal,dx,dy,dz,xz,yz,dis,sep,cover⟩ hz vertices degrees medium low

end Cap105

open Finset SimpleGraph
open scoped Classical

namespace TwinCut

def Gain (G : SimpleGraph (Fin 24)) : Prop :=
  ∃ a b : Fin 24, G.degree a = 10 ∧ G.Adj a b ∧ ∃ F : Finset (Fin 24),
    F.card ≤ 3 ∧ (∀ u ∈ F, ∀ v ∈ F, ¬ G.Adj u v) ∧
    Disjoint F (G.neighborFinset a) ∧ Disjoint F (G.neighborFinset b) ∧
    G.edgeFinset.card + 2 * (∑ v ∈ F, (G.neighborFinset v ∩ G.neighborFinset a).card) <
      102 + (∑ v ∈ F, G.degree v)

private structure Data (G : SimpleGraph (Fin 24)) : Prop where
  maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G
  lo : ∀ v, 8 ≤ G.degree v
  hi : ∀ v, G.degree v ≤ 10
  edges : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 18
  minE : 102 ≤ G.edgeFinset.card
  maxE : G.edgeFinset.card ≤ 104
  bad : ¬ Gain G

variable {G : SimpleGraph (Fin 24)} {a b r s x y : Fin 24}

private theorem common (D : Data G) (ne : x ≠ y) (hn : ¬ G.Adj x y) :
    ∃ w, G.Adj x w ∧ G.Adj y w := by
  have hmax : Maximal (fun K : SimpleGraph (Fin 24) => K.CliqueFree (2+1)) G :=
    ⟨D.maximal.1, fun K hK hle => (D.maximal.2 K hle hK).le⟩
  obtain ⟨t,hx,hy,cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj hmax ne hn
  have ht := cx.card_eq
  rw [Finset.card_insert_of_notMem hx] at ht
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
  have nx : x ≠ w := by rintro rfl; exact hx hw
  have ny : y ≠ w := by rintro rfl; exact hy hw
  exact ⟨w, cx.isClique (mem_insert_self x t) (mem_insert_of_mem hw) nx,
    cy.isClique (mem_insert_self y t) (mem_insert_of_mem hw) ny⟩

private theorem separate (D : Data G) (h : G.Adj x y) : Disjoint ((G.neighborFinset x)) ((G.neighborFinset y)) := by
  apply Finset.disjoint_left.mpr
  intro v hx hy
  exact D.maximal.1 {x,y,v} (is3Clique_triple_iff.mpr
    ⟨h,(G.mem_neighborFinset x v).mp hx,(G.mem_neighborFinset y v).mp hy⟩)

private theorem volume {A B S : Finset (Fin 24)}
    (sub : A ⊆ S) (sub' : B ⊆ S) (h : Disjoint A B) : A.card + B.card ≤ S.card := by
  rw [← card_union_of_disjoint h]
  exact card_le_card (union_subset sub sub')

private theorem adjacent_masks (D : Data G) (h : G.Adj x y) (S : Finset (Fin 24)) :
    ((G.neighborFinset x) ∩ S).card + ((G.neighborFinset y) ∩ S).card ≤ S.card :=
  volume inter_subset_right inter_subset_right
    ((separate D h).mono inter_subset_left inter_subset_left)

private theorem countN (ha : G.degree a = 10) : ((G.neighborFinset a)).card = 10 :=
  (G.card_neighborFinset_eq_degree a).trans ha

private theorem low (D : Data G) (ha : G.degree a = 10) (hx : x ∈ (G.neighborFinset a)) : G.degree x = 8 := by
  have he := D.edges _ _ ((G.mem_neighborFinset a x).mp hx)
  have hl := D.lo x
  omega

private theorem far (D : Data G) (ha : G.degree a = 10) (hb : G.degree b = 10) :
    b ∉ (G.neighborFinset a) := by
  intro h
  have h' := low D ha h
  omega

/-- Single flips bound the size of each mask, including a full mask. -/
private theorem single (D : Data G) (ha : G.degree a = 10) (hx : x ∉ (G.neighborFinset a)) :
    102 + G.degree x ≤ G.edgeFinset.card + 2 * ((G.neighborFinset x) ∩ (G.neighborFinset a)).card := by
  by_contra! h
  have miss : ¬ (G.neighborFinset a) ⊆ (G.neighborFinset x) ∩ (G.neighborFinset a) := by
    intro hs
    have e := card_le_card hs
    rw [countN ha] at e
    have hh := D.hi x
    have hm := D.minE
    omega
  obtain ⟨v,hv,hvx⟩ := Finset.not_subset.mp miss
  have hnv : x ∉ (G.neighborFinset v) := by
    intro hv'
    exact hvx (mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr
      ((G.mem_neighborFinset v x).mp hv').symm,hv⟩)
  apply D.bad
  refine ⟨a,v,ha,(G.mem_neighborFinset a v).mp hv,{x},by simp,?_,?_,?_,?_⟩
  · simp
  · exact Finset.disjoint_singleton_left.mpr hx
  · exact Finset.disjoint_singleton_left.mpr hnv
  · simpa using h

/-- Two distinct nonadjacent vertices cannot both gain two edges by flipping.
The degree bound ensures that their masks together miss a neighbor. -/
private theorem two (D : Data G) (ha : G.degree a = 10) (hx : x ∉ (G.neighborFinset a)) (hy : y ∉ (G.neighborFinset a))
    (gx : 2 * ((G.neighborFinset x) ∩ (G.neighborFinset a)).card + 2 ≤ G.degree x)
    (gy : 2 * ((G.neighborFinset y) ∩ (G.neighborFinset a)).card + 2 ≤ G.degree y) (hn : ¬G.Adj x y) : x = y := by
  by_contra ne
  have miss : ¬ (G.neighborFinset a) ⊆ ((G.neighborFinset x) ∩ (G.neighborFinset a)) ∪ ((G.neighborFinset y) ∩ (G.neighborFinset a)) := by
    intro hs
    have e := (card_le_card hs).trans (card_union_le _ _)
    rw [countN ha] at e
    have xx := D.hi x
    have yy := D.hi y
    omega
  obtain ⟨v,hv,hout⟩ := Finset.not_subset.mp miss
  have fx : x ∉ (G.neighborFinset v) := by
    intro h
    exact hout (mem_union.mpr (.inl (mem_inter.mpr
      ⟨(G.mem_neighborFinset x v).mpr ((G.mem_neighborFinset v x).mp h).symm,hv⟩)))
  have fy : y ∉ (G.neighborFinset v) := by
    intro h
    exact hout (mem_union.mpr (.inr (mem_inter.mpr
      ⟨(G.mem_neighborFinset y v).mpr ((G.mem_neighborFinset v y).mp h).symm,hv⟩)))
  apply D.bad
  refine ⟨a,v,ha,(G.mem_neighborFinset a v).mp hv,{x,y},?_,?_,?_,?_,?_⟩
  · simp [ne]
  · have rev : ¬ G.Adj y x := fun h => hn h.symm
    simp [hn,rev]
  · simp [Finset.disjoint_insert_left, hx,hy]
  · simp [Finset.disjoint_insert_left, fx,fy]
  · rw [sum_pair ne,sum_pair ne]
    have hm := D.maxE
    omega

private theorem union_size (ha : G.degree a = 10) (hb : G.degree b = 10) :
    ((G.neighborFinset a) ∪ (G.neighborFinset b)).card + ((G.neighborFinset a) ∩ (G.neighborFinset b)).card = 20 := by
  rw [card_union_add_card_inter,countN ha,countN hb]

/-- The overlap cannot exceed six. With seven common neighbors any two
vertices on the opposite exclusive side would allow a profitable flip. -/
private theorem overlap (D : Data G) (ha : G.degree a = 10) (hb : G.degree b = 10)
    (ne : (G.neighborFinset a) ≠ (G.neighborFinset b)) :
    4 ≤ ((G.neighborFinset a) ∩ (G.neighborFinset b)).card ∧ ((G.neighborFinset a) ∩ (G.neighborFinset b)).card ≤ 6 ∧
    (((G.neighborFinset a) ∩ (G.neighborFinset b)).card = 4 → G.edgeFinset.card = 104) := by
  have l := single D hb (far D hb ha)
  have m := D.maxE
  have mask (q : Fin 24) (hq : q ∈ (G.neighborFinset b)) :
      ((G.neighborFinset q) ∩ (G.neighborFinset a)).card + ((G.neighborFinset a) ∩ (G.neighborFinset b)).card ≤ 10 := by
    have h := adjacent_masks D ((G.mem_neighborFinset b q).mp hq).symm ((G.neighborFinset a))
    rw [countN ha,inter_comm ((G.neighborFinset b))] at h
    exact h
  have nsub : ¬ (G.neighborFinset b) ⊆ (G.neighborFinset a) := by
    intro sub
    exact ne (eq_of_subset_of_card_le sub (by rw [countN ha,countN hb])).symm
  obtain ⟨q,hq,qa⟩ := Finset.not_subset.mp nsub
  have e := single D ha qa
  have eq := mask q hq
  have dq := D.lo q
  have h7 : ((G.neighborFinset a) ∩ (G.neighborFinset b)).card ≠ 7 := by
    intro h7
    have size : 1 < ((G.neighborFinset b) \ (G.neighborFinset a)).card := by
      rw [card_sdiff, countN hb]
      omega
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp size
    obtain ⟨ub,ua⟩ := mem_sdiff.mp hu
    obtain ⟨vb,va⟩ := mem_sdiff.mp hv
    have eu := mask u ub
    have ev := mask v vb
    have du := D.lo u
    have dv := D.lo v
    apply uv
    apply two D ha ua va (by omega) (by omega)
    intro h
    exact Finset.disjoint_left.mp (separate D ((G.mem_neighborFinset b u).mp ub))
      vb ((G.mem_neighborFinset u v).mpr h)
  omega

/-- A neighbor on the exclusive side of b rules out at least three
possible neighbors of r on the exclusive side of a. -/
private theorem side_bound (D : Data G) (ha : G.degree a = 10) (b r : Fin 24)
    (extra : ((G.neighborFinset r) ∩ ((G.neighborFinset a) ∩ (G.neighborFinset b))).card < ((G.neighborFinset r) ∩ (G.neighborFinset b)).card) :
    ((G.neighborFinset r) ∩ (G.neighborFinset a)).card + ((G.neighborFinset a) ∩ (G.neighborFinset b)).card + 3 ≤ 10 + ((G.neighborFinset r) ∩ ((G.neighborFinset a) ∩ (G.neighborFinset b))).card := by
  have nsub : ¬ (G.neighborFinset r) ∩ (G.neighborFinset b) ⊆ (G.neighborFinset a) := by
    intro h
    apply Nat.not_le.mpr extra
    apply card_le_card
    intro q hq
    obtain ⟨qr,qb⟩ := mem_inter.mp hq
    exact mem_inter.mpr ⟨qr,mem_inter.mpr ⟨h hq,qb⟩⟩
  obtain ⟨q,hq,qa⟩ := Finset.not_subset.mp nsub
  obtain ⟨qr,qb⟩ := mem_inter.mp hq
  have dr := separate D ((G.mem_neighborFinset r q).mp qr).symm
  have db := separate D ((G.mem_neighborFinset b q).mp qb).symm
  have dis : Disjoint ((G.neighborFinset q) ∩ (G.neighborFinset a)) (((G.neighborFinset r) ∩ (G.neighborFinset a)) ∪ ((G.neighborFinset a) ∩ (G.neighborFinset b))) := by
    rw [Finset.disjoint_union_right]
    exact ⟨dr.mono inter_subset_left inter_subset_left,
      db.mono inter_subset_left inter_subset_right⟩
  have v := volume (S := (G.neighborFinset a)) inter_subset_right
    (union_subset inter_subset_right inter_subset_left) dis
  rw [countN ha] at v
  have u := card_union_add_card_inter ((G.neighborFinset r) ∩ (G.neighborFinset a)) ((G.neighborFinset a) ∩ (G.neighborFinset b))
  rw [inter_assoc, ← inter_assoc ((G.neighborFinset a)),inter_self] at u
  have m := D.maxE
  have s := single D ha qa
  have lo := D.lo q
  omega

/-- The neighbors of a common neighbor of r, a and b take up eight of
the vertices outside the three neighborhoods. -/
private theorem residual_bound (D : Data G) (ha : G.degree a = 10) (hb : G.degree b = 10)
    (r : Fin 24) (pos : 0 < ((G.neighborFinset r) ∩ ((G.neighborFinset a) ∩ (G.neighborFinset b))).card) :
    G.degree r + ((G.neighborFinset r) ∩ ((G.neighborFinset a) ∩ (G.neighborFinset b))).card + 4 ≤
      ((G.neighborFinset a) ∩ (G.neighborFinset b)).card + ((G.neighborFinset r) ∩ (G.neighborFinset a)).card + ((G.neighborFinset r) ∩ (G.neighborFinset b)).card := by
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨zr,zab⟩ := mem_inter.mp hz
  obtain ⟨za,zb⟩ := mem_inter.mp zab
  have dis : Disjoint ((G.neighborFinset z)) ((G.neighborFinset r) ∪ ((G.neighborFinset a) ∪ (G.neighborFinset b))) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨separate D ((G.mem_neighborFinset r z).mp zr).symm,
      separate D ((G.mem_neighborFinset a z).mp za).symm,
      separate D ((G.mem_neighborFinset b z).mp zb).symm⟩
  have v := volume (subset_univ _) (subset_univ _) dis
  rw [card_univ,Fintype.card_fin,G.card_neighborFinset_eq_degree,low D ha za] at v
  have u := card_union_add_card_inter ((G.neighborFinset r)) ((G.neighborFinset a) ∪ (G.neighborFinset b))
  rw [G.card_neighborFinset_eq_degree, inter_union_distrib_left] at u
  have p := card_union_add_card_inter ((G.neighborFinset r) ∩ (G.neighborFinset a)) ((G.neighborFinset r) ∩ (G.neighborFinset b))
  have e : ((G.neighborFinset r) ∩ (G.neighborFinset a)) ∩ ((G.neighborFinset r) ∩ (G.neighborFinset b)) = (G.neighborFinset r) ∩ ((G.neighborFinset a) ∩ (G.neighborFinset b)) := by
    ext i
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
  rw [e] at p
  have n := union_size ha hb
  omega

private theorem masks (D : Data G) (ha : G.degree a = 10) (hb : G.degree b = 10)
    (c5 : 5 ≤ ((G.neighborFinset a) ∩ (G.neighborFinset b)).card) (c6 : ((G.neighborFinset a) ∩ (G.neighborFinset b)).card ≤ 6)
    (ra : r ∉ (G.neighborFinset a)) (rb : r ∉ (G.neighborFinset b)) :
    3 ≤ ((G.neighborFinset r) ∩ ((G.neighborFinset a) ∩ (G.neighborFinset b))).card ∧
    (((G.neighborFinset a) ∩ (G.neighborFinset b)).card = 6 → ((G.neighborFinset r) ∩ ((G.neighborFinset a) ∩ (G.neighborFinset b))).card = 3 →
      (((G.neighborFinset r) ∩ (G.neighborFinset a)).card ≤ 3 ∧ 6 ≤ ((G.neighborFinset r) ∩ (G.neighborFinset b)).card) ∨
      (((G.neighborFinset r) ∩ (G.neighborFinset b)).card ≤ 3 ∧ 6 ≤ ((G.neighborFinset r) ∩ (G.neighborFinset a)).card)) := by
  have p := single D ha ra
  have q := single D hb rb
  have d := D.lo r
  have m := D.maxE
  have t := side_bound D ha b r
  have u := side_bound D hb a r
  rw [inter_comm ((G.neighborFinset b)) ((G.neighborFinset a))] at u
  have v := residual_bound D ha hb r
  omega

private def Side (G : SimpleGraph (Fin 24)) (a b r : Fin 24) : Prop :=
  r ∉ (G.neighborFinset a) ∧ ((G.neighborFinset r) ∩ (G.neighborFinset a)).card ≤ 3 ∧ 6 ≤ ((G.neighborFinset r) ∩ (G.neighborFinset b)).card

private theorem same_side (D : Data G) (ha : G.degree a = 10) (hb : G.degree b = 10)
    (hr : Side G a b r) (hs : Side G a b s) : r = s := by
  obtain ⟨ra,pr,qr⟩ := hr
  obtain ⟨sa,ps,qs⟩ := hs
  have dr := D.lo r
  have ds := D.lo s
  apply two D ha ra sa (by omega) (by omega)
  intro h
  have le := adjacent_masks D h ((G.neighborFinset b))
  rw [countN hb] at le
  omega

/-- An edge outside both neighborhoods forces overlap six and places its
first endpoint in one of two classes, each containing at most one vertex. -/
private theorem endpoint (D : Data G) (ha : G.degree a = 10) (hb : G.degree b = 10)
    (c5 : 5 ≤ ((G.neighborFinset a) ∩ (G.neighborFinset b)).card) (c6 : ((G.neighborFinset a) ∩ (G.neighborFinset b)).card ≤ 6)
    (hr : r ∉ (G.neighborFinset a) ∪ (G.neighborFinset b)) (hs : s ∉ (G.neighborFinset a) ∪ (G.neighborFinset b)) (h : G.Adj r s) :
    ((G.neighborFinset a) ∩ (G.neighborFinset b)).card = 6 ∧ (Side G a b r ∨ Side G b a r) := by
  have ra : r ∉ (G.neighborFinset a) := fun p => hr (mem_union.mpr (.inl p))
  have rb : r ∉ (G.neighborFinset b) := fun p => hr (mem_union.mpr (.inr p))
  have sa : s ∉ (G.neighborFinset a) := fun p => hs (mem_union.mpr (.inl p))
  have sb : s ∉ (G.neighborFinset b) := fun p => hs (mem_union.mpr (.inr p))
  obtain ⟨kr,shape⟩ := masks D ha hb c5 c6 ra rb
  have ks := (masks D ha hb c5 c6 sa sb).1
  have le := adjacent_masks D h ((G.neighborFinset a) ∩ (G.neighborFinset b))
  have six : ((G.neighborFinset a) ∩ (G.neighborFinset b)).card = 6 := by omega
  refine ⟨six,?_⟩
  rcases shape six (by omega) with left | right
  · exact .inl ⟨ra,left⟩
  · exact .inr ⟨rb,right⟩

/-- Pick a common neighbor z. Every vertex outside both neighborhoods
missed by z has a neighbor there that sees z, by maximality. At overlap
six there are two missed vertices, yielding three distinct endpoints. -/
private theorem four (D : Data G) (ha : G.degree a = 10) (hb : G.degree b = 10)
    (ne : (G.neighborFinset a) ≠ (G.neighborFinset b)) : ((G.neighborFinset a) ∩ (G.neighborFinset b)).card = 4 := by
  obtain ⟨c4,c6,_⟩ := overlap D ha hb ne
  by_contra not4
  have c5 : 5 ≤ ((G.neighborFinset a) ∩ (G.neighborFinset b)).card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((G.neighborFinset a) ∩ (G.neighborFinset b)).card by omega)
  obtain ⟨za,zb⟩ := mem_inter.mp hz
  have dis : Disjoint ((G.neighborFinset z)) ((G.neighborFinset a) ∪ (G.neighborFinset b)) := by
    rw [Finset.disjoint_union_right]
    exact ⟨separate D ((G.mem_neighborFinset a z).mp za).symm,
      separate D ((G.mem_neighborFinset b z).mp zb).symm⟩
  let T := univ \ ((G.neighborFinset z) ∪ ((G.neighborFinset a) ∪ (G.neighborFinset b)))
  have size : T.card + 4 = ((G.neighborFinset a) ∩ (G.neighborFinset b)).card := by
    dsimp only [T]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint dis, G.card_neighborFinset_eq_degree,low D ha za]
    have eq := union_size ha hb
    omega
  have out (u : Fin 24) (hu : u ∈ T) : u ∉ (G.neighborFinset a) ∪ (G.neighborFinset b) :=
    fun h => (mem_sdiff.mp hu).2 (mem_union.mpr (.inr h))
  have miss (u : Fin 24) (hu : u ∈ T) : u ∉ (G.neighborFinset z) :=
    fun h => (mem_sdiff.mp hu).2 (mem_union.mpr (.inl h))
  have link (u : Fin 24) (hu : u ∈ T) :
      ∃ w, w ∈ (G.neighborFinset z) ∧ w ∉ (G.neighborFinset a) ∪ (G.neighborFinset b) ∧ G.Adj u w := by
    have zu : z ≠ u := by
      intro e
      exact out u hu (mem_union.mpr (.inl (e ▸ za)))
    have nzu : ¬ G.Adj z u := fun h => miss u hu ((G.mem_neighborFinset z u).mpr h)
    obtain ⟨w,zw,uw⟩ := common D zu nzu
    have wz := (G.mem_neighborFinset z w).mpr zw
    exact ⟨w,wz,Finset.disjoint_left.mp dis wz,uw⟩
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨v,_,hv,uv⟩ := link u hu
  have six := (endpoint D ha hb c5 c6 (out u hu) hv uv).1
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨w,wz,hw,xw⟩ := link x hx
  obtain ⟨t,_,ht,yt⟩ := link y hy
  have yw : y ≠ w := fun e => miss y hy (e.symm ▸ wz)
  have sx := (endpoint D ha hb c5 c6 (out x hx) hw xw).2
  have sy := (endpoint D ha hb c5 c6 (out y hy) ht yt).2
  have sw := (endpoint D ha hb c5 c6 hw (out x hx) xw.symm).2
  rcases sx with sx | sx <;> rcases sy with sy | sy
  · exact xy (same_side D ha hb sx sy)
  · rcases sw with sw | sw
    · exact xw.ne (same_side D ha hb sx sw)
    · exact yw (same_side D hb ha sy sw)
  · rcases sw with sw | sw
    · exact yw (same_side D ha hb sy sw)
    · exact xw.ne (same_side D hb ha sx sw)
  · exact xy (same_side D hb ha sx sy)

/-- Relative to one anchor, at most one other ten-valent vertex can have
a different neighborhood. -/
private theorem unique_other (D : Data G) (ha : G.degree a = 10)
    (hx : G.degree x = 10) (hy : G.degree y = 10)
    (nx : (G.neighborFinset x) ≠ (G.neighborFinset a)) (ny : (G.neighborFinset y) ≠ (G.neighborFinset a)) : x = y := by
  have cx := four D hx ha nx
  have cy := four D hy ha ny
  apply two D ha (far D ha hx) (far D ha hy) (by omega) (by omega)
  exact fun h => far D hx hy ((G.mem_neighborFinset x y).mpr h)

private theorem all_same (D : Data G) (ha : G.degree a = 10) (hb : G.degree b = 10) :
    (G.neighborFinset a) = (G.neighborFinset b) := by
  by_contra ne
  have c := four D ha hb ne
  have m := (overlap D ha hb ne).2.2 c
  have n := union_size ha hb
  have both (u : Fin 24) (d : G.degree u = 10) : u = a ∨ u = b := by
    by_cases e : (G.neighborFinset u) = (G.neighborFinset a)
    · exact .inl (unique_other D hb d ha (e ▸ ne) ne)
    · exact .inr (unique_other D ha d hb e (Ne.symm ne))
  have charge (u : Fin 24) :
      G.degree u + (if u ∈ (G.neighborFinset a) ∪ (G.neighborFinset b) then 1 else 0) ≤
        9 + (if u = a then 1 else 0) + (if u = b then 1 else 0) := by
    by_cases hu : u ∈ (G.neighborFinset a) ∪ (G.neighborFinset b)
    · have d : G.degree u = 8 := by
        rcases mem_union.mp hu with h | h
        · exact low D ha h
        · exact low D hb h
      rw [d,if_pos hu]
      omega
    · rw [if_neg hu]
      have hi := D.hi u
      by_cases d : G.degree u = 10
      · rcases both u d with h | h
        · rw [if_pos h]; omega
        · rw [if_pos h]; omega
      · omega
  have tot := Finset.sum_le_sum (s := univ) (fun u _ => charge u)
  have cover : (∑ u, if u ∈ (G.neighborFinset a) ∪ (G.neighborFinset b) then 1 else (0 : ℕ)) = ((G.neighborFinset a) ∪ (G.neighborFinset b)).card := by
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp
  simp only [Finset.sum_add_distrib,G.sum_degrees_eq_twice_card_edges,cover] at tot
  simp at tot
  omega

theorem twins (G : SimpleGraph (Fin 24))
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G)
    (lo : ∀ v, 8 ≤ G.degree v) (hi : ∀ v, G.degree v ≤ 10)
    (edges : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 18)
    (minE : 102 ≤ G.edgeFinset.card) (maxE : G.edgeFinset.card ≤ 104)
    (bad : ¬ Gain G) :
    ∀ a b : Fin 24, G.degree a = 10 → G.degree b = 10 →
      (G.neighborFinset a) = (G.neighborFinset b) := by
  intro a b ha hb
  exact all_same ⟨maximal,lo,hi,edges,minE,maxE,bad⟩ ha hb

end TwinCut

open Finset SimpleGraph
open scoped Classical

namespace TwinResidual

variable (G : SimpleGraph (Fin 24)) (a : Fin 24)

noncomputable def X : Finset (Fin 24) := univ.filter fun v => G.degree v = 10

abbrev V := ↥((G.neighborFinset a ∪ X G)ᶜ : Finset (Fin 24))
abbrev C := ↥(G.neighborFinset a)

noncomputable def H : SimpleGraph (V G a) :=
  G.induce (↑((G.neighborFinset a ∪ X G)ᶜ : Finset (Fin 24)) : Set (Fin 24))

noncomputable def L (b : C G a) : Finset (V G a) :=
  univ.filter fun v => G.Adj b.val v.val

noncomputable def M (v : V G a) : Finset (C G a) :=
  univ.filter fun b => v ∈ L G a b

@[simp] theorem mem_L (b : C G a) (v : V G a) : v ∈ L G a b ↔ G.Adj b.val v.val := by
  simp [L]

@[simp] theorem mem_M (v : V G a) (b : C G a) : b ∈ M G a v ↔ v ∈ L G a b := by
  simp only [M, mem_filter, mem_univ, true_and]

theorem H_adj (u v : V G a) : (H G a).Adj u v ↔ G.Adj u.val v.val := Iff.rfl

@[simp] theorem mem_X (u : Fin 24) : u ∈ X G ↔ G.degree u = 10 := by
  simp [X]

theorem not_mem_I (v : V G a) : v.val ∉ G.neighborFinset a :=
  fun h => mem_compl.mp v.property (mem_union.mpr (.inl h))

theorem not_mem_X (v : V G a) : v.val ∉ X G :=
  fun h => mem_compl.mp v.property (mem_union.mpr (.inr h))

theorem degree_le_nine (hi : ∀ v, G.degree v ≤ 10) (v : V G a) : G.degree v.val ≤ 9 := by
  have hn : G.degree v.val ≠ 10 := mt (mem_X G _).mpr (not_mem_X G a v)
  have := hi v.val
  omega

theorem I_disjoint_X
    (ha : G.degree a = 10)
    (twins : ∀ u v : Fin 24, G.degree u = 10 → G.degree v = 10 →
      G.neighborFinset u = G.neighborFinset v) :
    Disjoint (G.neighborFinset a) (X G) := by
  apply Finset.disjoint_left.mpr
  intro x hx ht
  rw [twins a x ha ((mem_X G _).mp ht)] at hx
  exact ((G.mem_neighborFinset _ _).mp hx).ne rfl

theorem V_card
    (ha : G.degree a = 10)
    (twins : ∀ u v : Fin 24, G.degree u = 10 → G.degree v = 10 →
      G.neighborFinset u = G.neighborFinset v) :
    Fintype.card (V G a) + (X G).card = 14 := by
  have sum := Finset.card_add_card_compl (G.neighborFinset a ∪ X G)
  rw [card_union_of_disjoint (I_disjoint_X G a ha twins), G.card_neighborFinset_eq_degree,
    ha, Fintype.card_fin] at sum
  have coe : Fintype.card (V G a) = ((G.neighborFinset a ∪ X G)ᶜ : Finset (Fin 24)).card :=
    Fintype.card_coe _
  omega

theorem C_card (ha : G.degree a = 10) : Fintype.card (C G a) = 10 := by
  exact (Fintype.card_coe (G.neighborFinset a)).trans
    ((G.card_neighborFinset_eq_degree a).trans ha)

theorem H_free (tri : G.CliqueFree 3) : (H G a).CliqueFree 3 :=
  (G.cliqueFree_induce_iff _ 3).mpr tri.cliqueFreeOn

private theorem common_neighbor
    (hm : G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G)
    (x y : Fin 24) (ne : x ≠ y) (hn : ¬ G.Adj x y) :
    ∃ w, G.Adj x w ∧ G.Adj y w := by
  have hmax : Maximal (fun K : SimpleGraph (Fin 24) => K.CliqueFree (2+1)) G :=
    ⟨hm.1, fun K hK hle => (hm.2 K hle hK).le⟩
  obtain ⟨s,hx,hy,cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj hmax ne hn
  have hs := cx.card_eq
  rw [Finset.card_insert_of_notMem hx] at hs
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have nx : x ≠ w := by rintro rfl; exact hx hw
  have ny : y ≠ w := by rintro rfl; exact hy hw
  exact ⟨w, cx.isClique (mem_insert_self x s) (mem_insert_of_mem hw) nx,
    cy.isClique (mem_insert_self y s) (mem_insert_of_mem hw) ny⟩

private theorem neighbor_not_X
    (ha : G.degree a = 10)
    (twins : ∀ u v : Fin 24, G.degree u = 10 → G.degree v = 10 →
      G.neighborFinset u = G.neighborFinset v)
    (v : V G a) {x : Fin 24} (hx : G.Adj v.val x) : x ∉ X G := by
  intro ht
  have hv := (G.mem_neighborFinset x v.val).mpr hx.symm
  rw [twins x a ((mem_X G _).mp ht) ha] at hv
  exact not_mem_I G a v hv

theorem common_or_label
    (hm : G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G)
    (ha : G.degree a = 10)
    (twins : ∀ u v : Fin 24, G.degree u = 10 → G.degree v = 10 →
      G.neighborFinset u = G.neighborFinset v)
    (u v : V G a) (ne : u ≠ v) (hn : ¬ (H G a).Adj u v) :
    (∃ w, (H G a).Adj u w ∧ (H G a).Adj v w) ∨
      (∃ b, u ∈ L G a b ∧ v ∈ L G a b) := by
  obtain ⟨w,hu,hv⟩ := common_neighbor G hm u.val v.val (fun h => ne (Subtype.ext h)) hn
  by_cases hw : w ∈ G.neighborFinset a
  · exact .inr ⟨⟨w,hw⟩, (mem_L G a _ _).mpr hu.symm, (mem_L G a _ _).mpr hv.symm⟩
  · have hnX := neighbor_not_X G a ha twins u hu
    exact .inl ⟨⟨w,mem_compl.mpr (fun h => (mem_union.mp h).elim hw hnX)⟩,hu,hv⟩

theorem M_card (v : V G a) :
    (M G a v).card = (G.neighborFinset v.val ∩ G.neighborFinset a).card := by
  apply Finset.card_bij (fun b _ => b.val)
  · intro b hb
    have h := (mem_L G a b v).mp ((mem_M G a v b).mp hb)
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,b.property⟩
  · intro b _ c _ heq
    exact Subtype.ext heq
  · intro x hx
    obtain ⟨hv,ha⟩ := mem_inter.mp hx
    refine ⟨⟨x,ha⟩, (mem_M G a _ _).mpr ((mem_L G a _ _).mpr ?_), rfl⟩
    exact ((G.mem_neighborFinset _ _).mp hv).symm

theorem degree_add_M
    (ha : G.degree a = 10)
    (twins : ∀ u v : Fin 24, G.degree u = 10 → G.degree v = 10 →
      G.neighborFinset u = G.neighborFinset v)
    (v : V G a) :
    (H G a).degree v + (M G a v).card = G.degree v.val := by
  have hcard : ((H G a).neighborFinset v).card =
      (G.neighborFinset v.val \ G.neighborFinset a).card := by
    apply Finset.card_bij (fun u _ => u.val)
    · intro u hu
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (((H G a).mem_neighborFinset _ _).mp hu),not_mem_I G a u⟩
    · intro u _ w _ heq
      exact Subtype.ext heq
    · intro x hx
      obtain ⟨hv,hi⟩ := mem_sdiff.mp hx
      have adj := (G.mem_neighborFinset _ _).mp hv
      have nx := neighbor_not_X G a ha twins v adj
      exact ⟨⟨x,mem_compl.mpr (fun h => (mem_union.mp h).elim hi nx)⟩,
        ((H G a).mem_neighborFinset _ _).mpr adj,rfl⟩
  rw [← (H G a).card_neighborFinset_eq_degree, hcard, M_card,
    Finset.card_sdiff_add_card_inter, G.card_neighborFinset_eq_degree]

private theorem outside_neighbor (tri : G.CliqueFree 3) (b : C G a)
    {x : Fin 24} (hx : G.Adj b.val x) : x ∈ (G.neighborFinset a)ᶜ := by
  apply mem_compl.mpr
  intro ha
  exact tri {a,b.val,x} (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset _ _).mp b.property,
    (G.mem_neighborFinset _ _).mp ha,hx⟩)

theorem L_card
    (tri : G.CliqueFree 3) (lo : ∀ v, 8 ≤ G.degree v)
    (edge : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 18)
    (ha : G.degree a = 10)
    (twins : ∀ u v : Fin 24, G.degree u = 10 → G.degree v = 10 →
      G.neighborFinset u = G.neighborFinset v)
    (b : C G a) : (L G a b).card + (X G).card = 8 := by
  have hd := edge a b.val ((G.mem_neighborFinset _ _).mp b.property)
  have h8 := lo b.val
  have dh : G.degree b.val = 8 := by omega
  have sub : X G ⊆ G.neighborFinset b.val := by
    intro x hx
    apply (G.mem_neighborFinset _ _).mpr
    apply Adj.symm
    apply (G.mem_neighborFinset _ _).mp
    rw [twins x a ((mem_X G x).mp hx) ha]
    exact b.property
  have diff : (L G a b).card = (G.neighborFinset b.val \ X G).card := by
    apply Finset.card_bij (fun v _ => v.val)
    · intro v hv
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ((mem_L G a _ _).mp hv),
        not_mem_X G a v⟩
    · intro v _ u _ heq
      exact Subtype.ext heq
    · intro x hx
      obtain ⟨hbx,nx⟩ := mem_sdiff.mp hx
      have hb := (G.mem_neighborFinset _ _).mp hbx
      have hi := mem_compl.mp (outside_neighbor G a tri b hb)
      exact ⟨⟨x,mem_compl.mpr (fun h => (mem_union.mp h).elim hi nx)⟩,
        (mem_L G a _ _).mpr hb,rfl⟩
  rw [diff, Finset.card_sdiff_add_card_eq_card sub, G.card_neighborFinset_eq_degree, dh]

theorem L_indep (tri : G.CliqueFree 3) (b : C G a) :
    ∀ u ∈ L G a b, ∀ v ∈ L G a b, ¬ (H G a).Adj u v := by
  intro u hu v hv huv
  exact tri {b.val,u.val,v.val} (is3Clique_triple_iff.mpr
    ⟨(mem_L G a _ _).mp hu, (mem_L G a _ _).mp hv, huv⟩)

theorem L_dominates
    (hm : G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G)
    (ha : G.degree a = 10)
    (twins : ∀ u v : Fin 24, G.degree u = 10 → G.degree v = 10 →
      G.neighborFinset u = G.neighborFinset v)
    (b : C G a) : ∀ u, u ∉ L G a b → ∃ v ∈ L G a b, (H G a).Adj u v := by
  intro u hu
  have hne : b.val ≠ u.val := fun e => not_mem_I G a u (e ▸ b.property)
  obtain ⟨x,hb,hx⟩ := common_neighbor G hm b.val u.val hne (mt (mem_L G a b u).mpr hu)
  have hi := mem_compl.mp (outside_neighbor G a hm.1 b hb)
  have nx := neighbor_not_X G a ha twins u hx
  exact ⟨⟨x,mem_compl.mpr (fun h => (mem_union.mp h).elim hi nx)⟩,
    (mem_L G a _ _).mpr hb,hx⟩

theorem L_spec
    (hm : G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G)
    (lo : ∀ v, 8 ≤ G.degree v)
    (edge : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 18)
    (ha : G.degree a = 10)
    (twins : ∀ u v : Fin 24, G.degree u = 10 → G.degree v = 10 →
      G.neighborFinset u = G.neighborFinset v)
    (b : C G a) :
    (L G a b).card + (X G).card = 8 ∧
      (∀ u ∈ L G a b, ∀ v ∈ L G a b, ¬ (H G a).Adj u v) ∧
      (∀ u, u ∉ L G a b → ∃ v ∈ L G a b, (H G a).Adj u v) :=
  ⟨L_card G a hm.1 lo edge ha twins b, L_indep G a hm.1 b, L_dominates G a hm ha twins b⟩

theorem L_maximal
    (hm : G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G)
    (ha : G.degree a = 10)
    (twins : ∀ u v : Fin 24, G.degree u = 10 → G.degree v = 10 →
      G.neighborFinset u = G.neighborFinset v)
    (b : C G a) : Maximal (H G a).IsIndepSet ↑(L G a b) := by
  refine ⟨?_, ?_⟩
  · exact fun u hu v hv _ => L_indep G a hm.1 b u hu v hv
  · intro t hi incl u hu
    by_contra hn
    obtain ⟨v,hv,adj⟩ := L_dominates G a hm ha twins b u hn
    exact hi hu (incl hv) adj.ne adj

theorem M_nonempty
    (hm : G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G)
    (ha : G.degree a = 10) (v : V G a) : (M G a v).Nonempty := by
  have ne : a ≠ v.val := fun e => not_mem_X G a v (e ▸ (mem_X G _).mpr ha)
  have hn : ¬ G.Adj a v.val := mt (G.mem_neighborFinset _ _).mpr (not_mem_I G a v)
  obtain ⟨b,hab,hvb⟩ := common_neighbor G hm a v.val ne hn
  exact ⟨⟨b,(G.mem_neighborFinset _ _).mpr hab⟩,
    (mem_M G a _ _).mpr ((mem_L G a _ _).mpr hvb.symm)⟩

theorem adj_disjoint (tri : G.CliqueFree 3) {u v : V G a} (huv : (H G a).Adj u v) :
    Disjoint (M G a u) (M G a v) := by
  exact Finset.disjoint_left.mpr fun b hu hv =>
    L_indep G a tri b u ((mem_M G a u b).mp hu) v ((mem_M G a v b).mp hv) huv

theorem M_missing
    (hm : G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G)
    (ha : G.degree a = 10)
    (twins : ∀ u v : Fin 24, G.degree u = 10 → G.degree v = 10 →
      G.neighborFinset u = G.neighborFinset v)
    (u : V G a) (b : C G a) :
    b ∉ M G a u ↔ ∃ v, (H G a).Adj u v ∧ b ∈ M G a v := by
  constructor
  · intro hb
    obtain ⟨v,hv,adj⟩ := L_dominates G a hm ha twins b u (mt (mem_M G a _ _).mpr hb)
    exact ⟨v,adj,(mem_M G a _ _).mpr hv⟩
  · rintro ⟨v,adj,hv⟩ hu
    exact Finset.disjoint_left.mp (adj_disjoint G a hm.1 adj) hu hv

theorem sum_M
    (tri : G.CliqueFree 3) (lo : ∀ v, 8 ≤ G.degree v)
    (edge : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 18)
    (ha : G.degree a = 10)
    (twins : ∀ u v : Fin 24, G.degree u = 10 → G.degree v = 10 →
      G.neighborFinset u = G.neighborFinset v) :
    (∑ v : V G a, (M G a v).card) + 10 * (X G).card = 80 := by
  have tally : (∑ v : V G a, (M G a v).card) = ∑ b : C G a, (L G a b).card := by
    simp only [M, Finset.card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp [L]
  have total := Finset.sum_congr (s₁ := (univ : Finset (C G a))) rfl
    (fun b _ => L_card G a tri lo edge ha twins b)
  rw [sum_add_distrib, sum_const, sum_const, card_univ, C_card G a ha] at total
  rw [tally]
  simpa only [smul_eq_mul] using total

theorem H_edges
    (tri : G.CliqueFree 3) (lo : ∀ v, 8 ≤ G.degree v)
    (edge : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 18)
    (ha : G.degree a = 10)
    (twins : ∀ u v : Fin 24, G.degree u = 10 → G.degree v = 10 →
      G.neighborFinset u = G.neighborFinset v) :
    (H G a).edgeFinset.card + 80 = G.edgeFinset.card := by
  have tI : (∑ b ∈ G.neighborFinset a, G.degree b) = 80 := by
    have hb : ∀ b ∈ G.neighborFinset a, G.degree b = 8 := by
      intro b h
      have h1 := edge a b ((G.mem_neighborFinset _ _).mp h)
      have h2 := lo b
      omega
    rw [Finset.sum_const_nat hb,G.card_neighborFinset_eq_degree,ha]
  have tX : (∑ x ∈ X G, G.degree x) = (X G).card * 10 :=
    Finset.sum_const_nat (fun x hx => (mem_X G x).mp hx)
  have tV : (∑ v : V G a, G.degree v.val) =
      ∑ v ∈ (G.neighborFinset a ∪ X G)ᶜ, G.degree v :=
    Finset.sum_coe_sort _ (fun x => G.degree x)
  have total := Finset.sum_compl_add_sum (G.neighborFinset a ∪ X G) (fun x => G.degree x)
  rw [← tV, sum_union (I_disjoint_X G a ha twins), tI, tX,
    G.sum_degrees_eq_twice_card_edges] at total
  have split : (∑ v : V G a, G.degree v.val) =
      (∑ v : V G a, ((H G a).degree v + (M G a v).card)) :=
    sum_congr rfl (fun v _ => (degree_add_M G a ha twins v).symm)
  rw [sum_add_distrib,(H G a).sum_degrees_eq_twice_card_edges] at split
  have labels := sum_M G a tri lo edge ha twins
  omega

end TwinResidual

open Finset SimpleGraph
open scoped Classical

namespace Residual
variable {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]

noncomputable def mask (L : B → Finset W) (v : W) : Finset B :=
  univ.filter fun b => v ∈ L b

noncomputable def wt (L : B → Finset W) (v : W) : ℕ := (mask L v).card

noncomputable def deg (H : SimpleGraph W) (L : B → Finset W) (v : W) : ℕ :=
  H.degree v + wt L v

structure Bad (H : SimpleGraph W) (L : B → Finset W) (t : ℕ) : Prop where
  pos : 1 ≤ t
  size : Fintype.card W + t = 14
  labels : Fintype.card B = 10
  tri : H.CliqueFree 3
  lo : 22 ≤ H.edgeFinset.card
  hi : H.edgeFinset.card ≤ 24
  card : ∀ b, (L b).card + t = 8
  ind : ∀ b, ∀ u ∈ L b, ∀ v ∈ L b, ¬ H.Adj u v
  dom : ∀ b, ∀ u, u ∉ L b → ∃ v ∈ L b, H.Adj u v
  nonempty : ∀ v, 0 < wt L v
  low : ∀ v, 8 ≤ deg H L v
  high : ∀ v, deg H L v ≤ 9
  sat : ∀ u v, u ≠ v → ¬ H.Adj u v →
    (∃ w, H.Adj u w ∧ H.Adj v w) ∨ (∃ b, u ∈ L b ∧ v ∈ L b)
  fail : ∀ b, ∀ F : Finset W, F.card ≤ 3 → Disjoint F (L b) →
    (∀ u ∈ F, ∀ v ∈ F, ¬ H.Adj u v) →
    22 + (∑ v ∈ F, H.degree v) ≤ H.edgeFinset.card + ∑ v ∈ F, wt L v

@[simp] theorem mem_mask (L : B → Finset W) (v : W) (b : B) : b ∈ mask L v ↔ v ∈ L b := by
  simp [mask]

end Residual

namespace Residual
open Finset SimpleGraph
open scoped Classical
variable {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
variable {H : SimpleGraph W} {L : B → Finset W} {t : ℕ}

theorem Bad.totalWt (h : Bad H L t) : (∑ v, wt L v) + 10*t = 80 := by
  have tally : (∑ v, wt L v) = ∑ b, (L b).card := by
    simp only [wt, mask, Finset.card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp
  have total := Finset.sum_congr (s₁ := (univ : Finset B)) rfl (fun b _ => h.card b)
  rw [sum_add_distrib, sum_const, sum_const, card_univ, h.labels] at total
  rw [tally]
  simpa only [smul_eq_mul] using total

theorem Bad.single (h : Bad H L t) (v : W) : 22 + H.degree v ≤ H.edgeFinset.card + wt L v := by
  have lt : (mask L v).card < (univ : Finset B).card := by
    have hi := h.high v
    unfold deg wt at hi
    rw [card_univ,h.labels]
    omega
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have avoid : Disjoint ({v} : Finset W) (L b) := by simpa using hb
  simpa using h.fail b {v} (by simp) avoid (by simp)

theorem Bad.adj_disj (h : Bad H L t) {u v : W} (huv : H.Adj u v) :
    Disjoint (mask L u) (mask L v) := by
  refine Finset.disjoint_left.mpr fun b h1 h2 => ?_
  exact h.ind b u ((mem_mask _ _ _).mp h1) v ((mem_mask _ _ _).mp h2) huv

theorem Bad.adj_iff (h : Bad H L t) (minw : ∀ v, 4 ≤ wt L v) (u v : W) :
    H.Adj u v ↔ Disjoint (mask L u) (mask L v) := by
  refine ⟨fun a => h.adj_disj a, fun d => ?_⟩
  have ne : u ≠ v := by
    rintro rfl
    have em := disjoint_self.mp d
    have p := h.nonempty u
    simp [wt,em] at p
  by_contra no
  rcases h.sat u v ne no with ⟨w,uw,vw⟩ | ⟨b,ub,vb⟩
  · have dis := Finset.disjoint_union_left.mpr ⟨h.adj_disj uw,h.adj_disj vw⟩
    have cnt := Finset.card_le_univ ((mask L u ∪ mask L v) ∪ mask L w)
    rw [card_union_of_disjoint dis,card_union_of_disjoint d,h.labels] at cnt
    change wt L u + wt L v + wt L w ≤ 10 at cnt
    have := minw u
    have := minw v
    have := minw w
    omega
  · exact Finset.disjoint_left.mp d ((mem_mask L u b).mpr ub) ((mem_mask L v b).mpr vb)

theorem Bad.maxw (h : Bad H L t) (minw : ∀ v, 4 ≤ wt L v) (v : W) :
    wt L v ≤ 6 := by
  have lt : (mask L v).card < (univ : Finset B).card := by
    have hi := h.high v
    unfold deg wt at hi
    rw [card_univ,h.labels]
    omega
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  obtain ⟨w,_,vw⟩ := h.dom b v (mt (mem_mask _ _ _).mpr hb)
  have cnt := Finset.card_le_univ (mask L v ∪ mask L w)
  rw [card_union_of_disjoint (h.adj_disj vw),h.labels] at cnt
  change wt L v + wt L w ≤ 10 at cnt
  have := minw w
  omega

end Residual

open Finset SimpleGraph
open scoped Classical

namespace ResidualSix

variable {W : Type} [Fintype W] [DecidableEq W]

private theorem pack {S T U : Finset W} (hs : S ⊆ U) (ht : T ⊆ U)
    (hd : Disjoint S T) : S.card + T.card ≤ U.card := by
  rw [← Finset.card_union_of_disjoint hd]
  exact card_le_card (Finset.union_subset hs ht)

/-- Count directed incidences from S into T. -/
private noncomputable def arcs (H : SimpleGraph W) (S T : Finset W) : ℕ :=
  ∑ u ∈ S, (H.neighborFinset u ∩ T).card

private theorem reverse_arcs (H : SimpleGraph W) (S T : Finset W) :
    arcs H S T = arcs H T S := by
  have row (u : W) (A : Finset W) :
      (H.neighborFinset u ∩ A).card = ∑ v ∈ A, if H.Adj u v then 1 else (0 : ℕ) := by
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp [and_comm]
  unfold arcs
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  rw [H.adj_comm]

private theorem zero_arcs (H : SimpleGraph W) (B : Finset W)
    (bi : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v) : arcs H B B = 0 := by
  apply Finset.sum_eq_zero
  intro u hu
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  exact bi u hu v (mem_inter.mp hv).2 ((H.mem_neighborFinset _ _).mp (mem_inter.mp hv).1)

private theorem partition_degree (H : SimpleGraph W) (B : Finset W) (u : W) :
    (H.neighborFinset u ∩ Bᶜ).card + (H.neighborFinset u ∩ B).card = H.degree u := by
  rw [← Finset.sdiff_eq_inter_compl, Finset.card_sdiff_add_card_inter,
    H.card_neighborFinset_eq_degree]

private theorem outside_count (H : SimpleGraph W) (B : Finset W)
    (bi : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v) :
    arcs H Bᶜ Bᶜ + 2 * (∑ v ∈ B, H.degree v) = 2 * H.edgeFinset.card := by
  have part (S : Finset W) : arcs H S Bᶜ + arcs H S B = ∑ v ∈ S, H.degree v := by
    unfold arcs
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun u _ => partition_degree H B u)
  have p := part B
  have q := part Bᶜ
  rw [zero_arcs H B bi, reverse_arcs H B Bᶜ] at p
  have total := H.sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_add_sum_compl B (fun u => H.degree u)] at total
  omega

private theorem independent_arcs (H : SimpleGraph W) {A R : Finset W}
    (sub : A ⊆ R) (ind : ∀ u ∈ A, ∀ v ∈ A, ¬ H.Adj u v) :
    2 * arcs H A R ≤ arcs H R R := by
  let D := R \ A
  have part (T : Finset W) : arcs H R T = arcs H D T + arcs H A T := by
    unfold arcs
    rw [← Finset.sum_union (show Disjoint D A from sdiff_disjoint),
      show D ∪ A = R from sdiff_union_of_subset sub]
  have d := part D
  have a := part A
  have r := part R
  rw [reverse_arcs H R D, reverse_arcs H A D] at d
  rw [reverse_arcs H R A, zero_arcs H A ind] at a
  omega

private theorem independent_neighbors (H : SimpleGraph W) (tri : H.CliqueFree 3) (u : W) :
    ∀ x ∈ H.neighborFinset u, ∀ y ∈ H.neighborFinset u, ¬ H.Adj x y := by
  intro x hx y hy adj
  exact tri {u,x,y} (is3Clique_triple_iff.mpr
    ⟨(H.mem_neighborFinset _ _).mp hx,(H.mem_neighborFinset _ _).mp hy,adj⟩)

private theorem neighbors_disjoint (H : SimpleGraph W) (tri : H.CliqueFree 3)
    {u v : W} (adj : H.Adj u v) :
    Disjoint (H.neighborFinset u) (H.neighborFinset v) := by
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  exact tri {u,v,w} (is3Clique_triple_iff.mpr
    ⟨adj,(H.mem_neighborFinset _ _).mp hw,(H.mem_neighborFinset _ _).mp hw'⟩)

/-- Every nonempty complement graph has a vertex incident with two of its edges. -/
private theorem fork (H : SimpleGraph W) (tri : H.CliqueFree 3)
    (lo : ∀ v, 4 ≤ H.degree v) (B : Finset W) (hb : B.card = 5)
    (pos : 0 < arcs H Bᶜ Bᶜ) :
    ∃ x ∈ Bᶜ, 2 ≤ (H.neighborFinset x ∩ Bᶜ).card := by
  by_contra! small
  have zero : arcs H Bᶜ Bᶜ = 0 := by
    apply sum_eq_zero
    intro u hu
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨adj,hv⟩ := mem_inter.mp hv
    have dis := neighbors_disjoint H tri ((H.mem_neighborFinset _ _).mp adj)
    have cap := pack (show H.neighborFinset u ∩ B ⊆ B from inter_subset_right)
      (show H.neighborFinset v ∩ B ⊆ B from inter_subset_right)
      (dis.mono inter_subset_left inter_subset_left)
    have pu := partition_degree H B u
    have pv := partition_degree H B v
    have du := lo u
    have dv := lo v
    have su := small u hu
    have sv := small v hv
    omega
  omega

/-- A five-vertex independent set cannot leave just one or two edges on its
six remaining vertices. Use a second independent set through a branching vertex. -/
theorem six (H : SimpleGraph W) (hn : Fintype.card W = 11) (tri : H.CliqueFree 3)
    (lo : ∀ v, 4 ≤ H.degree v)
    (cover : ∀ v, ∃ A : Finset W, v ∈ A ∧ A.card = 5 ∧ ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y)
    (B : Finset W) (hb : B.card = 5) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y) :
    ¬ (H.edgeFinset.card = (∑ v ∈ B, H.degree v) + 1 ∨
       H.edgeFinset.card = (∑ v ∈ B, H.degree v) + 2) := by
  intro small
  have count := outside_count H B bi
  obtain ⟨x,hx,deg⟩ := fork H tri lo B hb (by omega)
  obtain ⟨A,hxa,ha,ai⟩ := cover x
  have meet : ∃ b ∈ A, b ∈ B := by
    by_contra! separate
    have sub : A ⊆ Bᶜ := fun u hu => mem_compl.mpr (separate u hu)
    have dis : Disjoint A (H.neighborFinset x ∩ Bᶜ) := by
      apply Finset.disjoint_left.mpr
      intro u hu h
      exact ai x hxa u hu ((H.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
    have size := pack sub inter_subset_right dis
    rw [card_compl, hn, hb] at size
    omega
  obtain ⟨b,hba,hbb⟩ := meet
  have avoid : H.neighborFinset b ⊆ (A ∪ B)ᶜ := by
    intro u hu
    apply mem_compl.mpr
    have adj := (H.mem_neighborFinset _ _).mp hu
    intro h
    exact (mem_union.mp h).elim (fun p => ai b hba u p adj) (fun p => bi b hbb u p adj)
  have off := card_le_card avoid
  rw [H.card_neighborFinset_eq_degree,card_compl,hn] at off
  have lb := lo b
  have add := Finset.card_sdiff_add_card A B
  have kpos : 0 < (A \ B).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hxa,mem_compl.mp hx⟩⟩
  have cases : (A \ B).card = 1 ∨ (A \ B).card = 2 := by omega
  have upper : 2 * arcs H (A \ B) Bᶜ ≤ arcs H Bᶜ Bᶜ := by
    apply independent_arcs
    · exact fun u hu => mem_compl.mpr (mem_sdiff.mp hu).2
    · exact fun u hu v hv => ai u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1
  have lower : (A \ B).card * (4 - (A \ B).card) ≤ arcs H (A \ B) Bᶜ := by
    calc
      _ = ∑ _u ∈ A \ B, (4 - (A \ B).card) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro u hu
        have sub : H.neighborFinset u ∩ B ⊆ B \ A := by
          intro v hv
          exact mem_sdiff.mpr ⟨(mem_inter.mp hv).2,fun hva =>
            ai u (mem_sdiff.mp hu).1 v hva ((H.mem_neighborFinset _ _).mp (mem_inter.mp hv).1)⟩
        have cap := card_le_card sub
        have dual : (B \ A).card = (A \ B).card := by
          rw [card_sdiff,card_sdiff,ha,hb,inter_comm A B]
        have d := lo u
        have p := partition_degree H B u
        omega
  rcases cases with hk | hk <;> rw [hk] at lower <;> omega

end ResidualSix

open Finset SimpleGraph
open scoped Classical
namespace Residual

variable {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]

private theorem row_reverse (H : SimpleGraph W) (S T : Finset W) :
    (∑ u ∈ S, (H.neighborFinset u ∩ T).card) =
    (∑ v ∈ T, (H.neighborFinset v ∩ S).card) := by
  have row (u : W) (A : Finset W) :
      (H.neighborFinset u ∩ A).card = ∑ v ∈ A, if H.Adj u v then 1 else (0 : ℕ) := by
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp [and_comm]
  simp_rw [row]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  simp only [H.adj_comm u v]

theorem short_range (H : SimpleGraph W) (L : B → Finset W) (t : ℕ) (h : Bad H L t)
    (five : 5 * (univ.filter fun u => H.degree u = 5).card + 22 * Fintype.card W ≤
      H.edgeFinset.card * Fintype.card W) : t ≤ 3 := by
  have bound (v : W) : H.degree v ≤ 4 + if H.degree v = 5 then 1 else 0 := by
    have deg := h.high v
    unfold Residual.deg at deg
    have single := h.single v
    have hi := h.hi
    split <;> omega
  have all := sum_le_sum (s := univ) fun v _ => bound v
  rw [H.sum_degrees_eq_twice_card_edges,sum_add_distrib,sum_const,card_univ,
    smul_eq_mul,← card_filter] at all
  have upper := Nat.mul_le_mul_right (Fintype.card W) h.hi
  have n := h.size
  have left := h.lo
  by_contra no
  have tight : H.edgeFinset.card = 22 := by omega
  rw [tight] at five
  omega

set_option maxHeartbeats 1800000 in
theorem one_removed (H : SimpleGraph W) (L : B → Finset W) (h : Bad H L 1)
    (five : 5 * (univ.filter fun u => H.degree u = 5).card + 22 * Fintype.card W ≤
      H.edgeFinset.card * Fintype.card W) : False := by
  have n : Fintype.card W = 13 := by have := h.size; omega
  have mass : (∑ v, wt L v) = 70 := by have := h.totalWt; omega
  have budget := sum_le_sum (s := univ) fun v _ => h.high v
  unfold deg at budget
  rw [sum_add_distrib,H.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,n,
    smul_eq_mul] at budget
  have upper : H.edgeFinset.card ≤ 23 := by omega
  have minimum (v : W) : 4 ≤ wt L v := by
    have := h.single v
    have dl := h.low v
    unfold deg at dl
    omega
  have maxdeg (v : W) : H.degree v ≤ 5 := by
    have := minimum v
    have dh := h.high v
    unfold deg at dh
    omega
  let A := univ.filter fun u => wt L u = 4
  let C := univ.filter fun u => wt L u = 6
  have tally : C.card = A.card + 5 := by
    have point (u : W) : wt L u + (if wt L u = 4 then 1 else 0) =
        5 + (if wt L u = 6 then 1 else 0) := by
      have := h.maxw minimum u
      have := minimum u
      split <;> split <;> omega
    have eq := sum_congr (s₁ := univ) rfl fun u _ => point u
    rw [sum_add_distrib,sum_add_distrib,mass,← card_filter,← card_filter,sum_const,card_univ,
      n, smul_eq_mul] at eq
    change 70 + A.card = 13 * 5 + C.card at eq
    omega
  have few : A.card ≤ 3 := by
    have point (v : W) : H.degree v + wt L v + (if wt L v = 4 then 1 else 0) ≤
        9 + (if H.degree v = 5 then 1 else 0) := by
      have dh := h.high v
      unfold deg at dh
      split <;> split <;> omega
    have eq := sum_le_sum (s := univ) fun u _ => point u
    simp only [sum_add_distrib, H.sum_degrees_eq_twice_card_edges, mass, sum_const,card_univ,n,
      smul_eq_mul, ← Finset.card_filter] at eq
    rw [n] at five
    have := h.lo
    unfold A
    omega
  have inside (u : W) (hu : u ∈ C) : 2 ≤ (H.neighborFinset u ∩ A).card := by
    have wu : wt L u = 6 := (mem_filter.mp hu).2
    have sub : H.neighborFinset u ⊆ A := by
      intro v hv
      have dis := h.adj_disj ((H.mem_neighborFinset _ _).mp hv)
      have vol := Finset.card_le_univ (mask L u ∪ mask L v)
      rw [card_union_of_disjoint dis,h.labels] at vol
      change wt L u + wt L v ≤ 10 at vol
      have := minimum v
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    rw [inter_eq_left.mpr sub,H.card_neighborFinset_eq_degree]
    have dl := h.low u
    unfold deg at dl
    omega
  have count : (∑ _u ∈ C, (2 : ℕ)) ≤ ∑ _v ∈ A, (5 : ℕ) := by
    refine (sum_le_sum inside).trans ?_
    rw [row_reverse H C A]
    refine sum_le_sum fun v _ => ?_
    exact (card_le_card inter_subset_left).trans ((H.card_neighborFinset_eq_degree v).le.trans (maxdeg v))
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul] at count
  omega

end Residual

namespace Residual
open Finset SimpleGraph
open scoped Classical

variable {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
variable {H : SimpleGraph W} {L : B → Finset W} {t : ℕ}

noncomputable def fives (H : SimpleGraph W) : Finset W :=
  univ.filter fun v => H.degree v = 5

theorem mem_fives (H : SimpleGraph W) (u : W) : u ∈ fives H ↔ H.degree u = 5 := by
  simp [fives]

theorem Bad.degree_cap (h : Bad H L t) (u : W) : H.degree u ≤ 5 := by
  have s := h.single u
  have d := h.high u
  unfold deg at d
  have e := h.hi
  omega

/-- The neighbors of u are independent and miss every label of u. Each
neighbor of degree five would gain at least one edge by flipping. -/
theorem Bad.sparse_fives (h : Bad H L t) (u : W) :
    22 + (H.neighborFinset u ∩ fives H).card ≤ H.edgeFinset.card := by
  by_contra! more
  have lo := h.lo
  have hi := h.hi
  obtain ⟨F,sub,size⟩ := Finset.exists_subset_card_eq
    (show H.edgeFinset.card - 21 ≤ (H.neighborFinset u ∩ fives H).card by omega)
  have adj (v : W) (hv : v ∈ F) : H.Adj u v :=
    (H.mem_neighborFinset _ _).mp (mem_inter.mp (sub hv)).1
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (mask L u).card from h.nonempty u)
  have avoid : Disjoint F (L b) :=
    Finset.disjoint_left.mpr fun v hv hvb => h.ind b u ((mem_mask _ _ _).mp hb) v hvb (adj v hv)
  have independent : ∀ x ∈ F, ∀ y ∈ F, ¬ H.Adj x y := by
    intro x hx y hy xy
    exact h.tri {u,x,y} (is3Clique_triple_iff.mpr ⟨adj x hx,adj y hy,xy⟩)
  have gain (v : W) (hv : v ∈ F) : wt L v + 1 ≤ H.degree v := by
    have d := h.high v
    unfold deg at d
    have eq := (mem_fives H _).mp (mem_inter.mp (sub hv)).2
    omega
  have g := Finset.sum_le_sum gain
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_one] at g
  have reverse := h.fail b F (by omega) avoid independent
  omega

/-- Count incidences into a set containing every neighbor of the chosen
degree-five vertices. -/
theorem Bad.five_flow (h : Bad H L t) (A T : Finset W)
    (sub : A ⊆ fives H) (land : ∀ v ∈ A, H.neighborFinset v ⊆ T) :
    5 * A.card + 22 * T.card ≤ H.edgeFinset.card * T.card := by
  have row (v : W) : (H.neighborFinset v ∩ A).card = ∑ u ∈ A, if H.Adj v u then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp [and_comm]
  have total : (∑ v ∈ T, (H.neighborFinset v ∩ A).card) = 5 * A.card := by
    simp_rw [row]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _u ∈ A, (5 : ℕ) := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [← Finset.card_filter,← (mem_fives H u).mp (sub hu),← H.card_neighborFinset_eq_degree]
        congr 1
        ext v
        rw [mem_filter,H.mem_neighborFinset,H.adj_comm]
        exact ⟨And.right, fun a => ⟨land u hu ((H.mem_neighborFinset _ _).mpr a),a⟩⟩
      _ = _ := by simp [Nat.mul_comm]
  have cap (u : W) : 22 + (H.neighborFinset u ∩ A).card ≤ H.edgeFinset.card :=
    (Nat.add_le_add_left (card_le_card (inter_subset_inter (Subset.refl _) sub)) 22).trans
      (h.sparse_fives u)
  have all := Finset.sum_le_sum (s := T) (fun u _ => cap u)
  rw [sum_add_distrib,total,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at all
  rw [Nat.mul_comm 22, Nat.mul_comm H.edgeFinset.card, Nat.add_comm]
  exact all

theorem Bad.count_fives (h : Bad H L t) :
    5 * (fives H).card + 22 * Fintype.card W ≤ H.edgeFinset.card * Fintype.card W := by
  simpa only [card_univ] using h.five_flow (fives H) univ (Subset.refl _) (fun _ _ => subset_univ _)

private theorem five_sum (H : SimpleGraph W) (A : Finset W) :
    (∑ v ∈ A, (4 + if v ∈ fives H then 1 else 0)) =
    4 * A.card + (A ∩ fives H).card := by
  have eq : A.filter (fun v => v ∈ fives H) = A ∩ fives H := by ext; simp
  rw [sum_add_distrib,sum_const,smul_eq_mul,← Finset.card_filter,eq,Nat.mul_comm]

/-- On eleven vertices the ceiling of four, with one additional incidence
for each degree-five vertex, has to be attained everywhere. -/
private theorem tight_three (h : Bad H L 3) :
    (∀ v, H.degree v = 4 + if v ∈ fives H then 1 else 0) ∧
    44 + (fives H).card = 2 * H.edgeFinset.card := by
  have n : Fintype.card W = 11 := by have := h.size; omega
  have cap := h.count_fives
  rw [n] at cap
  have hi := h.hi
  have ceil (v : W) : H.degree v ≤ 4 + if v ∈ fives H then 1 else 0 := by
    have d := h.degree_cap v
    by_cases e : H.degree v = 5
    · rw [if_pos ((mem_fives H v).mpr e)]
      omega
    · rw [if_neg (mt (mem_fives H v).mp e)]
      omega
  have all := Finset.sum_le_sum (s := univ) (fun v _ => ceil v)
  rw [H.sum_degrees_eq_twice_card_edges,five_sum,univ_inter,card_univ,n] at all
  have exactSum : 44 + (fives H).card = 2 * H.edgeFinset.card := by omega
  refine ⟨?_,exactSum⟩
  intro v
  apply le_antisymm (ceil v)
  by_contra! strict
  have less := Finset.sum_lt_sum (s := univ) (fun w _ => ceil w)
    ⟨v,mem_univ _,strict⟩
  rw [H.sum_degrees_eq_twice_card_edges,five_sum,univ_inter,card_univ,n] at less
  omega

private theorem five_labels (h : Bad H L t) :
    3 * (fives H).card ≤ ∑ b, (L b ∩ fives H).card := by
  have row (b : B) : (L b ∩ fives H).card = ∑ v ∈ fives H, if v ∈ L b then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp [and_comm]
  simp_rw [row]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _v ∈ fives H, (3 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v hv
      have d := h.low v
      unfold deg wt mask at d
      rw [(mem_fives H _).mp hv,Finset.card_filter] at d
      omega

/-- Some label contains exactly e(H) - 22 vertices of degree five. The
lower bound comes from the labels on the degree-five vertices, and the
upper bound counts their neighbors in the six remaining positions. -/
private theorem packed_label (h : Bad H L 3) :
    ∃ b, 22 + (L b ∩ fives H).card = H.edgeFinset.card := by
  have n : Fintype.card W = 11 := by have := h.size; omega
  have hi := h.hi
  have haveLabel : ∃ b, H.edgeFinset.card ≤ 22 + (L b ∩ fives H).card := by
    by_contra! few
    have bound (b : B) : 23 + (L b ∩ fives H).card ≤ H.edgeFinset.card := by
      have p := few b
      omega
    have s := Finset.sum_le_sum (s := univ) (fun b _ => bound b)
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_univ,h.labels] at s
    have lower := five_labels h
    have eq := (tight_three h).2
    omega
  obtain ⟨b,hb⟩ := haveLabel
  have rest : ∀ v ∈ L b ∩ fives H, H.neighborFinset v ⊆ (L b)ᶜ := by
    intro v hv u hu
    exact mem_compl.mpr (fun q =>
      h.ind b v (mem_inter.mp hv).1 u q ((H.mem_neighborFinset v u).mp hu))
  have e := h.five_flow (L b ∩ fives H) (L b)ᶜ inter_subset_right rest
  have count : ((L b)ᶜ).card = 6 := by
    rw [card_compl,n]
    have := h.card b
    omega
  rw [count] at e
  exact ⟨b,by omega⟩

theorem three (H : SimpleGraph W) (L : B → Finset W) (h : Bad H L 3) : False := by
  obtain ⟨b,hb⟩ := packed_label h
  have n : Fintype.card W = 11 := by have := h.size; omega
  have eq := (tight_three h).1
  have lo (v : W) : 4 ≤ H.degree v := by rw [eq v]; omega
  have size (c : B) : (L c).card = 5 := by have := h.card c; omega
  have cover (v : W) : ∃ A : Finset W, v ∈ A ∧ A.card = 5 ∧
      ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y := by
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (mask L v).card from h.nonempty v)
    exact ⟨L c,(mem_mask L v c).mp hc,size c,h.ind c⟩
  apply ResidualSix.six H n h.tri lo cover (L b) (size b) (h.ind b)
  right
  have mass := Finset.sum_congr (s₁ := L b) rfl (fun v _ => eq v)
  rw [five_sum,size] at mass
  omega

end Residual

open Finset SimpleGraph
open scoped Classical

namespace Residual

variable {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
  {H : SimpleGraph W} {L : B → Finset W} {u v w : W}

namespace TwoCase

private noncomputable def lowSet (H : SimpleGraph W) (L : B → Finset W) :=
  univ.filter fun v => deg H L v = 8

private noncomputable def level (L : B → Finset W) (i : ℕ) :=
  univ.filter fun v => wt L v = i

omit [DecidableEq B] in
private theorem atLevel {i : ℕ} : v ∈ level L i ↔ wt L v = i := by
  simp [level]

omit [DecidableEq B] in
private theorem atLow : v ∈ lowSet H L ↔ H.degree v + wt L v = 8 := by
  unfold lowSet
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

private structure Frame (H : SimpleGraph W) (L : B → Finset W) : Prop where
  data : Bad H L 2
  size : Fintype.card W = 12
  lows : (lowSet H L).card + 2*H.edgeFinset.card = 48
  minw : ∀ v, 4 ≤ wt L v
  maxw : ∀ v, wt L v ≤ 6
  balance : (level L 4).card = (level L 6).card

private theorem prepare (h : Bad H L 2) : Frame H L := by
  have n : Fintype.card W = 12 := by have := h.size; omega
  have allWt : (∑ v, wt L v) = 60 := by have := h.totalWt; omega
  have lows : (lowSet H L).card + 2*H.edgeFinset.card = 48 := by
    have point (u : W) : (if deg H L u = 8 then 1 else 0) + deg H L u = 9 := by
      have := h.low u
      have := h.high u
      split <;> omega
    have s := Finset.sum_congr (s₁ := (univ : Finset W)) rfl (fun u _ => point u)
    rw [Finset.sum_add_distrib,← card_filter] at s
    have volume : (∑ v, deg H L v) = 2*H.edgeFinset.card + 60 := by
      unfold deg
      rw [Finset.sum_add_distrib,H.sum_degrees_eq_twice_card_edges,allWt]
    rw [volume,Finset.sum_const,card_univ,n] at s
    change (lowSet H L).card + (2*H.edgeFinset.card + 60) = 108 at s
    omega
  have minw (u : W) : 4 ≤ wt L u := by
    have lo := h.low u
    have hi := h.high u
    unfold deg at lo hi
    have := h.hi
    have := h.single u
    by_cases low : H.degree u + wt L u = 8
    · have pos : 0 < (lowSet H L).card := card_pos.mpr ⟨u,atLow.mpr low⟩
      omega
    · omega
  have maxw := h.maxw minw
  refine ⟨h,n,lows,minw,maxw,?_⟩
  have point (u : W) : wt L u + (if wt L u = 4 then 1 else 0) =
      5 + (if wt L u = 6 then 1 else 0) := by
    have := minw u
    have := maxw u
    split_ifs <;> omega
  have s := Finset.sum_congr (s₁ := (univ : Finset W)) rfl (fun u _ => point u)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,allWt,← card_filter,← card_filter,
      Finset.sum_const,card_univ,n] at s
  change 60 + (level L 4).card = 60 + (level L 6).card at s
  omega

omit [DecidableEq B] in
private theorem Frame.bounds (c : Frame H L) (u : W) :
    8 ≤ H.degree u + wt L u ∧ H.degree u + wt L u ≤ 9 :=
  ⟨c.data.low u,c.data.high u⟩

private theorem Frame.full (c : Frame H L) (uv : H.Adj u v)
    (tot : wt L u + wt L v = 10) : mask L u = (mask L v)ᶜ := by
  apply eq_of_subset_of_card_le (Finset.subset_compl_iff_disjoint_right.mpr (c.data.adj_disj uv))
  rw [Finset.card_compl,c.data.labels]
  unfold wt at tot
  omega

private theorem Frame.twins (c : Frame H L) (eq : mask L u = mask L v) :
    H.neighborFinset u = H.neighborFinset v := by
  ext z
  rw [H.mem_neighborFinset,H.mem_neighborFinset,c.data.adj_iff c.minw,
    c.data.adj_iff c.minw,eq]

private theorem Frame.twin_degree (c : Frame H L) (eq : mask L u = mask L v) :
    H.degree u = H.degree v := by
  rw [← H.card_neighborFinset_eq_degree,← H.card_neighborFinset_eq_degree,c.twins eq]

private theorem Frame.adj_size (c : Frame H L) (uv : H.Adj u v) :
    wt L u + wt L v ≤ 10 := by
  unfold wt
  rw [← card_union_of_disjoint (c.data.adj_disj uv),← c.data.labels]
  exact card_le_univ _

/-- When every mask has size five, endpoints have complementary masks.
A label class has size six. A vertex of degree four therefore shares a
neighbor with every other vertex in its class, forcing a degree of six. -/
private theorem all_five (c : Frame H L) (five : ∀ v, wt L v = 5) : False := by
  have range (v : W) : 3 ≤ H.degree v ∧ H.degree v ≤ 4 := by
    have := c.bounds v
    rw [five] at this
    omega
  have large : ∃ u, 4 ≤ H.degree u := by
    by_contra! no
    have small : (∑ v, H.degree v) ≤ ∑ _v : W, (3 : ℕ) :=
      Finset.sum_le_sum fun v _ => by have := no v; omega
    rw [H.sum_degrees_eq_twice_card_edges,Finset.sum_const,card_univ,c.size] at small
    have := c.data.lo
    change 2 * H.edgeFinset.card ≤ 36 at small
    omega
  obtain ⟨a,da⟩ := large
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (mask L a).card from c.data.nonempty a)
  have ab := (mem_mask L a b).mp hb
  have nb : (L b).card = 6 := by have := c.data.card b; omega
  have sub (x : W) (hx : x ∈ L b) : H.neighborFinset x ⊆ (L b)ᶜ := by
    intro v hv
    exact mem_compl.mpr (fun h => c.data.ind b x hx v h ((H.mem_neighborFinset x v).mp hv))
  have same (x : W) (hx : x ∈ L b) : H.neighborFinset x = H.neighborFinset a := by
    have hit : ¬Disjoint (H.neighborFinset x) (H.neighborFinset a) := by
      intro dis
      have num := card_le_card (union_subset (sub x hx) (sub a ab))
      rw [card_union_of_disjoint dis,H.card_neighborFinset_eq_degree,H.card_neighborFinset_eq_degree,
        card_compl,c.size,nb] at num
      have := range x
      omega
    obtain ⟨w,hxw,haw⟩ := Finset.not_disjoint_iff.mp hit
    apply c.twins
    rw [c.full ((H.mem_neighborFinset _ _).mp hxw) (by rw [five,five]),
      c.full ((H.mem_neighborFinset _ _).mp haw) (by rw [five,five])]
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (H.neighborFinset a).card by
    rw [H.card_neighborFinset_eq_degree]; omega)
  have inc : L b ⊆ H.neighborFinset w := by
    intro v hv
    have hit : w ∈ H.neighborFinset v := by rw [same v hv]; exact hw
    exact (H.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hit).symm
  have cnt := card_le_card inc
  rw [H.card_neighborFinset_eq_degree] at cnt
  have := range w
  omega

omit [DecidableEq B] in
private theorem Frame.six_size (c : Frame H L) (su : wt L u = 6) :
    2 ≤ (H.neighborFinset u).card ∧ (H.neighborFinset u).card ≤ 3 := by
  rw [H.card_neighborFinset_eq_degree]
  have := c.bounds u
  omega

private theorem Frame.six_neighbor (c : Frame H L) (su : wt L u = 6)
    (hv : v ∈ H.neighborFinset u) : wt L v = 4 ∧ mask L v = (mask L u)ᶜ := by
  have uv := (H.mem_neighborFinset _ _).mp hv
  have := c.adj_size uv
  have := c.minw v
  exact ⟨by omega,c.full uv.symm (by omega)⟩

omit [DecidableEq B] in
private theorem Frame.no_triangle (c : Frame H L) (uv : H.Adj u v)
    (uw : H.Adj u w) : ¬ H.Adj v w :=
  fun vw => c.data.tri {u,v,w} (is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩)

/-- Every neighbor of a six-point mask is a copy of its complement.
If the copies had degree five, switching all of them would suffice. -/
private theorem Frame.six_low (c : Frame H L) (su : wt L u = 6)
    (hv : v ∈ H.neighborFinset u) : H.degree v = 4 := by
  obtain ⟨sv,mv⟩ := c.six_neighbor su hv
  obtain ⟨lo,hi⟩ := c.six_size su
  have bd := c.bounds v
  by_contra no
  have dv : H.degree v = 5 := by omega
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (mask L u).card from c.data.nonempty u)
  have dis : Disjoint (H.neighborFinset u) (L b) := by
    rw [Finset.disjoint_left]
    intro w hw bw
    exact c.data.ind b u ((mem_mask _ _ _).mp hb) w bw ((H.mem_neighborFinset _ _).mp hw)
  have ind (x : W) (hx : x ∈ H.neighborFinset u) (y : W) (hy : y ∈ H.neighborFinset u) :
      ¬H.Adj x y :=
    c.no_triangle ((H.mem_neighborFinset _ _).mp hx) ((H.mem_neighborFinset _ _).mp hy)
  have gain := c.data.fail b (H.neighborFinset u) hi dis ind
  have sumD : (∑ w ∈ H.neighborFinset u, H.degree w) = (H.neighborFinset u).card * 5 := by
    calc
      _ = ∑ _w ∈ H.neighborFinset u, (5 : ℕ) := by
        apply Finset.sum_congr rfl
        intro w hw
        exact (c.twin_degree ((c.six_neighbor su hw).2.trans mv.symm)).trans dv
      _ = _ := by simp
  have sumW : (∑ w ∈ H.neighborFinset u, wt L w) = (H.neighborFinset u).card * 4 := by
    calc
      _ = ∑ _w ∈ H.neighborFinset u, (4 : ℕ) :=
        Finset.sum_congr rfl (fun _ hw => (c.six_neighbor su hw).1)
      _ = _ := by simp
  rw [sumD,sumW] at gain
  have := c.data.hi
  have := c.lows
  rw [H.card_neighborFinset_eq_degree] at lo gain
  have du : H.degree u = 2 := by omega
  have pos : 0 < (lowSet H L).card := card_pos.mpr ⟨u,atLow.mpr (by omega)⟩
  omega

private theorem Frame.low_subset (c : Frame H L) (su : wt L u = 6) :
    H.neighborFinset u ⊆ lowSet H L := by
  intro v hv
  exact atLow.mpr (by rw [c.six_low su hv,(c.six_neighbor su hv).1])

/-- Each six-point mask accounts for at least three vertices of original
degree eight, either its three neighbors or itself and two neighbors. -/
private theorem Frame.pack (c : Frame H L) (su : wt L u = 6) :
    ∃ S : Finset W, S ⊆ insert u (H.neighborFinset u) ∧ S ⊆ lowSet H L ∧ 3 ≤ S.card := by
  by_cases big : 3 ≤ (H.neighborFinset u).card
  · exact ⟨_,subset_insert _ _,c.low_subset su,big⟩
  have := c.six_size su
  have du : H.degree u = 2 := by rw [← H.card_neighborFinset_eq_degree]; omega
  refine ⟨_,Finset.Subset.refl _,insert_subset (atLow.mpr (by omega)) (c.low_subset su),?_⟩
  rw [card_insert_of_notMem (by simp)]
  omega

private theorem Frame.unique_six (c : Frame H L) (su : wt L u = 6)
    (sv : wt L v = 6) : mask L u = mask L v := by
  by_contra ne
  obtain ⟨A,au,al,ac⟩ := c.pack su
  obtain ⟨D,dv,dl,dc⟩ := c.pack sv
  have dis : Disjoint A D := by
    rw [Finset.disjoint_left]
    intro w aw dw
    rcases mem_insert.mp (au aw) with eq | uw <;> rcases mem_insert.mp (dv dw) with e | vw
    · exact ne (congrArg (mask L) (eq.symm.trans e))
    · have := (c.six_neighbor sv vw).1
      rw [eq] at this
      omega
    · have := (c.six_neighbor su uw).1
      rw [e] at this
      omega
    · have same := c.full ((H.mem_neighborFinset _ _).mp uw)
        (by rw [su,(c.six_neighbor su uw).1])
      exact ne (same.trans (c.full ((H.mem_neighborFinset _ _).mp vw)
        (by rw [sv,(c.six_neighbor sv vw).1])).symm)
  have num := card_le_card (union_subset al dl)
  rw [card_union_of_disjoint dis] at num
  have := c.lows
  have := c.data.lo
  omega

private theorem Frame.six_sub (c : Frame H L) (su : wt L u = 6)
    (hv : v ∈ H.neighborFinset u) : level L 6 ⊆ H.neighborFinset v := by
  intro w hw
  have eq := c.twins (c.unique_six (atLevel.mp hw) su)
  exact (H.mem_neighborFinset _ _).mpr
    (((H.mem_neighborFinset _ _).mp (show v ∈ H.neighborFinset w by rw [eq]; exact hv)).symm)

private theorem Frame.four_sub (c : Frame H L) (su : wt L u = 6) :
    H.neighborFinset u ⊆ level L 4 := fun _ hv => atLevel.mpr (c.six_neighbor su hv).1

private theorem Frame.separate (c : Frame H L) (su : wt L u = 6) :
    Disjoint (level L 6) (H.neighborFinset u) := by
  rw [Finset.disjoint_left]
  intro v h6 hv
  have := atLevel.mp h6
  have := (c.six_neighbor su hv).1
  omega

/-- The number of six-point masks matches the size of their common
neighborhood, or the former is four and the latter is three. -/
private theorem Frame.alternatives (c : Frame H L) (su : wt L u = 6) :
    H.neighborFinset u = level L 4 ∨
      ((H.neighborFinset u).card = 3 ∧ (level L 6).card = 4) := by
  have p := c.six_size su
  have bal := c.balance
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (H.neighborFinset u).card by omega)
  have up := card_le_card (c.six_sub su hv)
  rw [H.card_neighborFinset_eq_degree,c.six_low su hv] at up
  by_cases small : (level L 4).card ≤ (H.neighborFinset u).card
  · exact .inl (eq_of_subset_of_card_le (c.four_sub su) small)
  right
  by_cases two : (H.neighborFinset u).card = 2
  · have incl : level L 6 ⊆ lowSet H L := by
      intro w hw
      have sw := atLevel.mp hw
      apply atLow.mpr
      rw [c.twin_degree (c.unique_six sw su),← H.card_neighborFinset_eq_degree,two,sw]
    have cnt := card_le_card (union_subset incl (c.low_subset su))
    rw [card_union_of_disjoint (c.separate su)] at cnt
    have := c.lows
    have := c.data.lo
    omega
  · omega

/-- If all four-point masks are complementary to u, a vertex with such
a mask still needs another neighbor y. A missing label at y forces a
five-point complement, whose neighborhood cannot fit in the space left. -/
private theorem matched (c : Frame H L) (su : wt L u = 6)
    (match4 : H.neighborFinset u = level L 4) : False := by
  have num := c.six_size su
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (H.neighborFinset u).card by omega)
  have uv := (H.mem_neighborFinset _ _).mp hv
  have sv := (c.six_neighbor su hv).1
  have dv := c.six_low su hv
  have size6 : (level L 6).card = (H.neighborFinset u).card := by rw [match4,c.balance]
  obtain ⟨y,hy,ny⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (level L 6).card < (H.neighborFinset v).card by
      rw [H.card_neighborFinset_eq_degree,dv]; omega)
  have vy := (H.mem_neighborFinset _ _).mp hy
  have sy : wt L y = 5 := by
    have no4 : wt L y ≠ 4 := by
      intro s
      have m : y ∈ H.neighborFinset u := by rw [match4]; exact atLevel.mpr s
      exact c.no_triangle uv ((H.mem_neighborFinset _ _).mp m) vy
    have no6 : wt L y ≠ 6 := fun s => ny (atLevel.mpr s)
    have := c.minw y
    have := c.maxw y
    omega
  have missing : (mask L v ∪ mask L y).card < (univ : Finset B).card := by
    rw [card_union_of_disjoint (c.data.adj_disj vy),card_univ,c.data.labels]
    change wt L v + wt L y < 10
    omega
  obtain ⟨b,_,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card missing
  have by' : y ∉ L b := fun h => miss (mem_union.mpr (.inr ((mem_mask _ _ _).mpr h)))
  obtain ⟨w,bw,yw⟩ := c.data.dom b y by'
  have sw : wt L w = 5 := by
    have no4 : wt L w ≠ 4 := by
      intro s
      have m : w ∈ H.neighborFinset u := by rw [match4]; exact atLevel.mpr s
      have same := (c.six_neighbor su m).2.trans (c.six_neighbor su hv).2.symm
      have mb : b ∈ mask L w := (mem_mask _ _ _).mpr bw
      rw [same] at mb
      exact miss (mem_union.mpr (.inl mb))
    have := c.minw w
    have := c.adj_size yw
    omega
  have comp := c.full yw (by omega)
  have sub : H.neighborFinset w ⊆ H.neighborFinset v := by
    intro x hx
    have sx : mask L x ⊆ mask L y := by
      rw [comp]
      exact Finset.subset_compl_iff_disjoint_left.mpr
        (c.data.adj_disj ((H.mem_neighborFinset _ _).mp hx))
    exact (H.mem_neighborFinset _ _).mpr
      ((c.data.adj_iff c.minw v x).mpr ((c.data.adj_disj vy).mono_right sx))
  have dis : Disjoint (level L 6) (H.neighborFinset w) := by
    rw [Finset.disjoint_left]
    intro x hx kx
    have := atLevel.mp hx
    have := c.adj_size ((H.mem_neighborFinset _ _).mp kx)
    omega
  have cnt := card_le_card (union_subset (c.six_sub su hv) sub)
  rw [card_union_of_disjoint dis,H.card_neighborFinset_eq_degree,
    H.card_neighborFinset_eq_degree] at cnt
  have := c.bounds w
  omega

/-- If one four-point mask is left over, the other seven vertices of
weights four and six form a whole component. The five remaining vertices
would include a vertex adjacent to all four others, forcing leaves. -/
private theorem unmatched (c : Frame H L) (su : wt L u = 6)
    (p : (H.neighborFinset u).card = 3) (s : (level L 6).card = 4) : False := by
  let A := level L 6 ∪ H.neighborFinset u
  have sizeA : A.card = 7 := by
    unfold A
    rw [card_union_of_disjoint (c.separate su),p,s]
  have closed (a : W) (ha : a ∈ A) : H.neighborFinset a ⊆ A := by
    rcases mem_union.mp ha with h6 | h4
    · rw [c.twins (c.unique_six (atLevel.mp h6) su)]
      exact subset_union_right
    · have eq : level L 6 = H.neighborFinset a := by
        apply eq_of_subset_of_card_le (c.six_sub su h4)
        rw [H.card_neighborFinset_eq_degree,c.six_low su h4,s]
      rw [← eq]
      exact subset_union_left
  have outside (a : W) (ha : a ∉ A) : H.neighborFinset a ⊆ Aᶜ := by
    intro y hy
    apply mem_compl.mpr
    intro yA
    exact ha (closed y yA ((H.mem_neighborFinset _ _).mpr
      ((H.mem_neighborFinset _ _).mp hy).symm))
  obtain ⟨x,hx,nx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (H.neighborFinset u).card < (level L 4).card by rw [c.balance]; omega)
  have sx := atLevel.mp hx
  have xA : x ∉ A := by
    intro h
    rcases mem_union.mp h with h6 | h4
    · have := atLevel.mp h6
      omega
    · exact nx h4
  have dx : 4 ≤ H.degree x := by have := c.bounds x; omega
  have whole : H.neighborFinset x = Aᶜ.erase x := by
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_erase.mpr
        ⟨((H.mem_neighborFinset _ _).mp hy).ne.symm,outside x xA hy⟩
    · rw [card_erase_of_mem (mem_compl.mpr xA),card_compl,c.size,sizeA,H.card_neighborFinset_eq_degree]
      omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (H.neighborFinset x).card by
    rw [H.card_neighborFinset_eq_degree]; omega)
  have xy := (H.mem_neighborFinset _ _).mp hy
  have yA := mem_compl.mp (outside x xA hy)
  have sub : H.neighborFinset y ⊆ {x} := by
    intro z hz
    apply mem_singleton.mpr
    by_contra ne
    have xz : z ∈ H.neighborFinset x := by
      rw [whole]
      exact mem_erase.mpr ⟨ne,outside y yA hz⟩
    exact c.no_triangle xy ((H.mem_neighborFinset _ _).mp xz) ((H.mem_neighborFinset _ _).mp hz)
  have cnt := card_le_card sub
  rw [card_singleton,H.card_neighborFinset_eq_degree] at cnt
  have := c.bounds y
  have := c.maxw y
  omega

end TwoCase

open TwoCase in
theorem two (H : SimpleGraph W) (L : B → Finset W) (h : Bad H L 2) : False := by
  have c := prepare h
  by_cases six : ∃ u, wt L u = 6
  · obtain ⟨u,su⟩ := six
    rcases c.alternatives su with cover | ⟨p,s⟩
    · exact matched c su cover
    · exact unmatched c su p s
  · have empty : (level L 6).card = 0 := by
      by_contra ne
      obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
      exact six ⟨u,atLevel.mp hu⟩
    have no4 := c.balance.trans empty
    apply all_five c
    intro v
    have n4 : wt L v ≠ 4 := by
      intro h4
      have pos : 0 < (level L 4).card := card_pos.mpr ⟨v,atLevel.mpr h4⟩
      omega
    have n6 : wt L v ≠ 6 := fun h6 => six ⟨v,h6⟩
    have := c.minw v
    have := c.maxw v
    omega

end Residual

namespace Residual
variable {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]

theorem no_residue (H : SimpleGraph W) (L : B → Finset W) (t : ℕ) (h : Bad H L t) : False := by
  have hi := short_range H L t h h.count_fives
  have lo := h.pos
  rcases (show t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl|rfl|rfl
  · exact one_removed H L h h.count_fives
  · exact two H L h
  · exact three H L h
end Residual

open TwinResidual

private theorem profit (e m x y : ℕ) (total : e + 80 = m)
    (inequality : ¬ 22 + x ≤ e + y) : m + 2*y < 102 + (x+y) := by omega

set_option maxHeartbeats 2600000 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1.H3 := by
  intro G hm lo hi edge ten low top
  by_contra bad
  have high : G.edgeFinset.card ≤ 104 := by
    have ne : G.edgeFinset.card ≠ 105 := Cap105.impossible G hm lo hi edge ten
    omega
  have twins := TwinCut.twins G hm lo hi edge low high bad
  obtain ⟨a,ha⟩ := ten
  have total := H_edges G a hm.1 lo edge ha twins
  have Xpos : 1 ≤ (X G).card := card_pos.mpr ⟨a,(mem_X G a).mpr ha⟩
  have left : 22 ≤ (H G a).edgeFinset.card := by omega
  have right : (H G a).edgeFinset.card ≤ 24 := by omega
  have rows := L_spec G a hm lo edge ha twins
  apply Residual.no_residue (H G a) (L G a) (X G).card
  refine ⟨Xpos,V_card G a ha twins,C_card G a ha,H_free G a hm.1,left,right,
    fun b => (rows b).1,fun b => (rows b).2.1,fun b => (rows b).2.2,
    fun v => card_pos.mpr (M_nonempty G a hm ha v),?_,?_,
    common_or_label G a hm ha twins,?_⟩
  · intro u
    change 8 ≤ (H G a).degree u + (M G a u).card
    rw [degree_add_M G a ha twins]
    exact lo _
  · intro u
    change (H G a).degree u + (M G a u).card ≤ 9
    rw [degree_add_M G a ha twins]
    exact degree_le_nine G a hi u
  · intro b F small avoids independent
    change 22 + (∑ v ∈ F, (H G a).degree v) ≤
      (H G a).edgeFinset.card + ∑ v ∈ F, (M G a v).card
    by_contra better
    let embed : V G a ↪ Fin 24 := ⟨Subtype.val, Subtype.val_injective⟩
    let S := F.map embed
    have use : ∀ u ∈ S, ∃ v ∈ F, v.val = u := fun _ hu => mem_map.mp hu
    have clean : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
      intro u hu v hv
      obtain ⟨w,hw,rfl⟩ := use u hu
      obtain ⟨z,hz,rfl⟩ := use v hv
      exact independent w hw z hz
    have outside : Disjoint S (G.neighborFinset a) := by
      apply Finset.disjoint_left.mpr
      intro u hu
      obtain ⟨v,_,rfl⟩ := use u hu
      exact not_mem_I G a v
    have avoidsB : Disjoint S (G.neighborFinset b.val) := by
      apply Finset.disjoint_left.mpr
      intro u hu hb
      obtain ⟨v,hv,rfl⟩ := use u hu
      exact Finset.disjoint_left.mp avoids hv ((mem_L G a b v).mpr ((G.mem_neighborFinset _ _).mp hb))
    apply bad
    refine ⟨a,b.val,ha,(G.mem_neighborFinset _ _).mp b.property,S,?_,clean,outside,avoidsB,?_⟩
    · simpa only [S, Finset.card_map] using small
    · have meet : (∑ v ∈ S, (G.neighborFinset v ∩ G.neighborFinset a).card) =
          ∑ v ∈ F, (M G a v).card := by
        unfold S
        rw [sum_map]
        exact sum_congr rfl (fun v _ => (M_card G a v).symm)
      have ds : (∑ v ∈ S, G.degree v) =
          (∑ v ∈ F, (H G a).degree v) + ∑ v ∈ F, (M G a v).card := by
        unfold S
        rw [sum_map, ← sum_add_distrib]
        exact sum_congr rfl (fun v _ => (degree_add_M G a ha twins v).symm)
      rw [meet,ds]
      exact profit _ _ _ _ total better
