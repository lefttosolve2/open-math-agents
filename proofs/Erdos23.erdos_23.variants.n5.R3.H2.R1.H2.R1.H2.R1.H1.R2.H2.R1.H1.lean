import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Credit: @Tina-Sprant

open Finset SimpleGraph
open scoped Classical

namespace DegreeCap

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
private theorem inside_bound (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (T : Finset V) : 2*arcs G T T ≤ T.card^2 := by
  rcases T.eq_empty_or_nonempty with rfl | ht
  · simp [arcs]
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
  have am := four_mul_le_sq_add R.card S.card
  rw [mul_assoc,num] at am
  have left := sp R
  omega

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

/-- With nine or more degree-ten vertices, each degree-eight vertex
misses at least one. Their common neighbor has degree eight. -/
private theorem low_incidence (G : SimpleGraph V)
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    (X Z : Finset V) (ten : ∀ u ∈ X, G.degree u = 10)
    (eight : ∀ u ∈ Z, G.degree u = 8)
    (xz : ∀ u ∈ X, G.neighborFinset u ⊆ Z)
    (many : 9 ≤ X.card) : Z.card ≤ arcs G Z Z := by
  calc
    Z.card = ∑ _u ∈ Z, (1 : ℕ) := by simp
    _ ≤ arcs G Z Z := by
      apply Finset.sum_le_sum
      intro u hu
      have miss : ¬ X ⊆ G.neighborFinset u := by
        intro sub
        have cnt := Finset.card_le_card sub
        rw [G.card_neighborFinset_eq_degree,eight u hu] at cnt
        omega
      obtain ⟨v,hv,non⟩ := Finset.not_subset.mp miss
      have ne : u ≠ v := by
        intro eq
        have du := eight u hu
        rw [eq,ten v hv] at du
        omega
      obtain ⟨w,uw,vw⟩ := common_vertex G maximal ne (fun a => non ((G.mem_neighborFinset u v).mpr a))
      exact Finset.card_pos.mpr ⟨w,mem_inter.mpr
        ⟨(G.mem_neighborFinset u w).mpr uw,xz v hv ((G.mem_neighborFinset v w).mpr vw)⟩⟩

private theorem cap_numbers (x y z m yy yz zz : ℕ) (hx : 1 ≤ x) (hz : 10 ≤ z)
    (vertices : x+y+z = 24) (degrees : 10*x+9*y+8*z = 2*m)
    (medium : yy+yz = 9*y) (low : 10*x+yz+zz = 8*z)
    (mantel : 2*yy ≤ y^2) (saturation : 9 ≤ x → z ≤ zz) : m ≤ 105 := by
  by_contra! big
  have casesY : y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6 ∨ y = 8 := by omega
  rcases casesY with rfl | rfl | rfl | rfl | rfl <;> simp at mantel <;> omega

theorem cap (G : SimpleGraph (Fin 24))
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), G ≤ K → K.CliqueFree 3 → K = G)
    (lo : ∀ v, 8 ≤ G.degree v) (hi : ∀ v, G.degree v ≤ 10)
    (edges : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 18)
    (ten : ∃ v, G.degree v = 10) : G.edgeFinset.card ≤ 105 := by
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
  exact cap_numbers X.card Y.card Z.card G.edgeFinset.card (arcs G Y Y) (arcs G Y Z)
    (arcs G Z Z) (Finset.card_pos.mpr ⟨a,ax⟩) hz (by omega) (by omega)
    medium low (inside_bound G maximal.1 Y) (low_incidence G maximal X Z dx dz xz)

end DegreeCap


theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := DegreeCap.cap
