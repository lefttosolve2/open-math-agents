import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R2

/-!
# Short odd cycles in the Erdős–Simonovits two-quadrilateral problem

Write m for the number of edges, Q for the number of quadrilaterals, P for the
number of pentagons and e for the unrestricted quadrilateral extremal number.
Every copy count refers to subgraphs, so a pentagon has ten labellings.

* H1 gives a pentagon bound at equality in the deletion bound m ≤ e + Q.
  Two incident edges that lie in no triangle extend to a pentagon in the
  quadrilateral-free extremizer obtained by deleting edges.
* H2 gives the stronger inequality m + ⌊(n+1)/4⌋ ≤ e + Q for every bipartite graph.
  A matching can be placed inside the larger color class after the deletions.
* H3 gives (2n+2)m ≤ n(2e+1) + (2n+2)Q for every graph with no triangles or pentagons.
  The same matching argument applies inside each vertex neighborhood.
* H4 concerns the remaining nonbipartite graphs containing a triangle or pentagon
  and satisfying the pentagon bound.

The one-edge boundary and the extremal deletion graph come from the parent reduction
and @sinavaziri's note 1614384.
-/
-- Credit: @rongou
-- uses note #1614384

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H3_R1

open SimpleGraph Finset Filter
open OMA.R_Erdos60_erdos_60_variants_two_copies_R2 (cycleCount edgeCount)

variable {V : Type*}

private theorem other_edges {F : SimpleGraph V} {u v a b c d : V}
    (hab : (F ⊔ edge u v).Adj a b) (hbc : (F ⊔ edge u v).Adj b c)
    (hcd : (F ⊔ edge u v).Adj c d) (hda : (F ⊔ edge u v).Adj d a)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (_cd : c≠d)
    (lost : ¬F.Adj a b) : ∃ i j,F.Adj u i ∧ F.Adj i j ∧ F.Adj j v := by
  have pair := ((edge_adj ..).mp (hab.resolve_left lost)).1
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have p := hbc.resolve_right (by simp [edge_adj,Ne.symm ab,Ne.symm ac,Ne.symm bc])
    have q := hcd.resolve_right (by simp [edge_adj,Ne.symm ac,Ne.symm bc])
    have r := hda.resolve_right (by simp [edge_adj,Ne.symm ad,Ne.symm bd])
    exact ⟨_,_,r.symm,q.symm,p.symm⟩
  · have p := hbc.resolve_right (by simp [edge_adj,Ne.symm ab,Ne.symm ac,Ne.symm bc])
    have q := hcd.resolve_right (by simp [edge_adj,Ne.symm ac,Ne.symm bc])
    have r := hda.resolve_right (by simp [edge_adj,Ne.symm ad,Ne.symm bd])
    exact ⟨_,_,p,q,r⟩

theorem closing_path (F : SimpleGraph V) (u v : V) (hf : (cycleGraph 4).Free F)
    (added : cycleGraph 4 ⊑ (F ⊔ edge u v)) : ∃ i j,F.Adj u i ∧ F.Adj i j ∧ F.Adj j v := by
  obtain ⟨f⟩ := added
  by_contra no
  have step (i : Fin 4) : (F ⊔ edge u v).Adj (f i) (f (i+1)) :=
    f.toHom.map_rel' ((by decide : ∀ r : Fin 4,(cycleGraph 4).Adj r (r+1)) i)
  have stay (i : Fin 4) : F.Adj (f i) (f (i+1)) := by
    by_contra bad
    apply no
    apply other_edges (step i) (step (i+1)) (step (i+1+1)) (c:=f (i+1+1)) (d:=f (i+1+1+1))
    · suffices i+1+1+1+1=i by simpa only [this] using step (i+1+1+1)
      fin_cases i <;> decide
    all_goals first | exact bad | apply f.injective.ne; fin_cases i <;> decide
  apply hf
  refine ⟨⟨⟨f,?_⟩,f.injective⟩⟩
  intro i j hj
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hj (by decide)
    | exact stay 0 | exact stay 1 | exact stay 2 | exact stay 3
    | exact (stay 0).symm | exact (stay 1).symm | exact (stay 2).symm | exact (stay 3).symm

/-- A two-edge path on triangle-free edges extends over any closing three-edge path. -/
theorem five_of_wedge (F : SimpleGraph V) (u v w : V) (uw : u≠w)
    (uv : F.Adj u v ∧ ¬∃z,F.Adj u z ∧ F.Adj v z) (vw : F.Adj v w ∧ ¬∃z,F.Adj v z ∧ F.Adj w z)
    (back : ∃ i j,F.Adj u i ∧ F.Adj i j ∧ F.Adj j w) :
    ∃ f : (cycleGraph 5).Copy F, f 0=u ∧ f 1=v ∧ f 2=w := by
  obtain ⟨a,b,ua,ab,bw⟩ := back
  obtain ⟨h₁,t₁⟩ := uv; obtain ⟨h₂,t₂⟩ := vw
  have no : ¬F.Adj u w := fun h => t₁ ⟨w,h,h₂⟩
  have av : a≠v := by rintro rfl; exact t₂ ⟨b,ab,bw.symm⟩
  have bv : b≠v := by rintro rfl; exact t₁ ⟨a,ua,ab.symm⟩
  have aw : a≠w := by rintro rfl; exact no ua
  have bu : b≠u := by rintro rfl; exact no bw
  let path : Fin 5 → V := ![u,v,w,b,a]
  have inj : Function.Injective path := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [path,uw,Ne.symm uw,h₁.ne,h₁.ne.symm,h₂.ne,h₂.ne.symm,
      ua.ne,ua.ne.symm,ab.ne,ab.ne.symm,bw.ne,bw.ne.symm,av,av.symm,bv,bv.symm,aw,aw.symm,bu,bu.symm]
  have hom (i j : Fin 5) (h : (cycleGraph 5).Adj i j) : F.Adj (path i) (path j) := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | exact h₁ | exact h₁.symm | exact h₂ | exact h₂.symm | exact ua | exact ua.symm
      | exact ab | exact ab.symm | exact bw | exact bw.symm
  exact ⟨⟨⟨path,fun {i j} h => hom i j h⟩,inj⟩,rfl,rfl,rfl⟩

/-- Add a matching within an independent set whose distinct vertices have no three-edge path between them. -/
theorem pack_independent [Fintype V] (F : SimpleGraph V) (hf : (cycleGraph 4).Free F)
    (A : Finset V) (ind : ∀ x ∈ A,∀ y ∈ A,¬F.Adj x y)
    (avoid : ∀ x ∈ A,∀ y ∈ A,x≠y → ¬∃i j,F.Adj x i ∧ F.Adj i j ∧ F.Adj j y) :
    ∃ J : SimpleGraph V, (cycleGraph 4).Free J ∧
      (∀ {x y}, J.Adj x y → F.Adj x y ∨ (x∈A ∧ y∈A)) ∧
      F.edgeSet.ncard + A.card/2 ≤ J.edgeSet.ncard := by
  classical
  by_cases small : A.card ≤ 1
  · refine ⟨F,hf,fun h => Or.inl h,?_⟩
    omega
  obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp (by omega : 1<A.card)
  let R := (A.erase x).erase y
  have y₁ : y∈A.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  have sz : R.card+2=A.card := by
    dsimp [R]
    rw [card_erase_of_mem y₁,card_erase_of_mem hx]
    omega
  have sub : R ⊆ A := (erase_subset ..).trans (erase_subset ..)
  have less : R.card<A.card := by omega
  obtain ⟨J,hJ,edges,count⟩ := pack_independent F hf R
    (fun a ha b hb => ind a (sub ha) b (sub hb))
    (fun a ha b hb => avoid a (sub ha) b (sub hb))
  have x₀ : x∉R := by simp [R]
  have y₀ : y∉R := by simp [R]
  have miss : ¬J.Adj x y := by
    intro h
    rcases edges h with h | h
    · exact ind x hx y hy h
    · exact x₀ h.1
  have free : (cycleGraph 4).Free (J ⊔ edge x y) := by
    intro bad
    obtain ⟨i,j,xi,ij,jy⟩ := closing_path J x y hJ bad
    have former {a b : V} (fresh : a∉R) (h : J.Adj a b) : F.Adj a b :=
      (edges h).resolve_right (fun z => fresh z.1)
    have first := former x₀ xi
    have last := (former y₀ jy.symm).symm
    rcases edges ij with h | h
    · exact avoid x hx y hy xy ⟨i,j,first,h,last⟩
    · exact ind x hx i (sub h.1) first
  refine ⟨J ⊔ edge x y,free,?_,?_⟩
  · intro a b h
    rcases h with h | h
    · exact (edges h).imp_right fun z => ⟨sub z.1,sub z.2⟩
    · rcases ((edge_adj ..).mp h).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr ⟨hx,hy⟩
      · exact Or.inr ⟨hy,hx⟩
  · have inc := J.card_edgeFinset_sup_edge miss xy
    rw [←edgeCount _,←edgeCount _] at inc
    omega
termination_by A.card

/-- A star certifies the linear lower bound needed to apply H3 for all orders at least three. -/
theorem star_lower {n : ℕ} (hn : 0<n) : n-1 ≤ extremalNumber n (cycleGraph 4) := by
  let r : Fin n := ⟨0,hn⟩
  have free : (cycleGraph 4).Free (starGraph r) := by
    rintro ⟨f⟩
    have e₁ := (starGraph_adj.mp (f.toHom.map_rel' (by decide : (cycleGraph 4).Adj 0 1))).2
    have e₂ := (starGraph_adj.mp (f.toHom.map_rel' (by decide : (cycleGraph 4).Adj 2 3))).2
    have no {i j : Fin 4} (ne : i≠j) (x : f i=r) (y : f j=r) : False :=
      ne (f.injective (x.trans y.symm))
    rcases e₁ with h | h <;> rcases e₂ with k | k <;> exact no (by decide) h k
  have d := (starGraph r).degree_le_card_edgeFinset r
  rw [degree_starGraph_center,Fintype.card_fin] at d
  exact d.trans (by simpa using card_edgeFinset_le_extremalNumber (G:=starGraph r) free)

/-- At equality in the elementary deletion bound, many triangle-free edges force pentagons.
The set counts each edge in both directions and the subtraction is in the naturals. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.edgeFinset.card = extremalNumber n (cycleGraph 4) + G.copyCount (cycleGraph 4) →
    let w := {p : Fin n × Fin n | G.Adj p.1 p.2 ∧
      ¬ ∃ z, G.Adj p.1 z ∧ G.Adj p.2 z}.ncard - 2*G.copyCount (cycleGraph 4)
    w^2 ≤ n * (w + 10 * G.copyCount (cycleGraph 5))

/-- A matching inside the larger color class gives a linear quadrilateral surplus. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsBipartite →
    G.edgeFinset.card + (n+1)/4 ≤ extremalNumber n (cycleGraph 4) + G.copyCount (cycleGraph 4)

/-- In graphs with no triangles or pentagons, every neighborhood can accommodate a matching
after the quadrilaterals have been removed. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 3 → (cycleGraph 5).Free G →
    (2*n+2)*G.edgeFinset.card ≤ n*(2*extremalNumber n (cycleGraph 4)+1) +
      (2*n+2)*G.copyCount (cycleGraph 4)

/-- The remaining graphs have an odd cycle of length three or five and satisfy the
pentagon bound. -/
def H4 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∀ q : ℕ, q.isPowerOfTwo → n ≠ q^2+q+1) →
    (∀ q : ℕ, q.isPowerOfTwo → n ≠ q^2+q+2) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.edgeFinset.card = extremalNumber n (cycleGraph 4) + 1 → ¬G.IsBipartite →
    (G.CliqueFree 3 → cycleGraph 5 ⊑ G) →
    (let w := {p : Fin n × Fin n | G.Adj p.1 p.2 ∧
      ¬ ∃ z, G.Adj p.1 z ∧ G.Adj p.2 z}.ncard - 2
     w^2 ≤ n * (w + 10 * G.copyCount (cycleGraph 5))) →
    G.copyCount (cycleGraph 4) ≠ 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos60_erdos_60_variants_two_copies_R2.H3 := by
  intro pentagons bipartite shortOdd rest
  filter_upwards [rest, eventually_ge_atTop 3] with n atOrder hn
  intro order₁ order₂ G _ edges count
  rw [cycleCount] at count
  by_cases color : G.IsBipartite
  · have bound := bipartite n G color
    omega
  · have hasOdd : G.CliqueFree 3 → cycleGraph 5 ⊑ G := by
      intro triangle
      by_contra free
      have gap := shortOdd n G triangle free
      rw [edges,count,mul_one] at gap
      have lower := star_lower (n:=n) (by omega)
      have large : n < 2*extremalNumber n (cycleGraph 4) := by omega
      nlinarith only [gap,large]
    have bound := pentagons n G (by simpa only [count] using edges)
    simp only [count,mul_one] at bound
    exact atOrder order₁ order₂ G edges color hasOdd bound count

end OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H3_R1
