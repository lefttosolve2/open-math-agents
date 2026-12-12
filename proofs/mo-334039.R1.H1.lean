import OMAReductions.R_mo_334039_R1

-- Step mo-334039.R1.H1
-- Credit: @dywsy21

/-!
A certificate for the small triangulations.

* Over the binary field, the vertex-edge and edge-face incidence matrices
  form an exact sequence at the edges. We use Euler and connectivity of
  links to prove the rank bounds. In particular a circuit separates its
  incident faces, even though no geometric realization is given.
* Four-connectivity now makes every triangle facial. A vertex of degree
  four can be removed and one diagonal restored, keeping the two-face
  and link conditions, unless we have the octahedron. If all degrees are
  at least five, the size bound forces twelve vertices of degree five,
  and two pentagonal rings give the icosahedron.
* In reverse, a step subdivides an edge and joins the new vertex to the
  two common neighbors. The finite table contains both base cases and
  is checked for closure under all such steps up to the size bound.
  It also supplies a map for every edge except one, where we verify
  the rooted diamond in both directions.

The table is witness data. All completeness and validity claims used
in the proof are checked below. The walk and diamond adjacency arguments
adapt the corresponding elementary lemmas in @Deldor14's reduction R1.
-/

namespace SmallMaps
open OMA.S_mo_334039 SimpleGraph Finset Module

abbrev K := ZMod 2

lemma twice (x : K) : x + x = 0 := (by decide : ∀ x : K, x + x = 0) x

lemma twiceFun {I : Type} (x : I → K) : x + x = 0 := funext fun i => twice (x i)

lemma plus_zero_iff (x y : K) : x + y = 0 ↔ x = y :=
  (by decide : ∀ a b : K, a + b = 0 ↔ a = b) x y

variable {V : Type} {G : SimpleGraph V} {t : V → V → V → Prop}

/-- We use constancy of binary functions as the connectivity condition.
The relation t lists the faces in all six orders. -/
structure Mesh (G : SimpleGraph V) (t : V → V → V → Prop) : Prop where
  edge : ∀ {x y z}, t x y z → G.Adj x y
  cyc : ∀ {x y z}, t x y z → t y z x
  flip : ∀ {x y z}, t x y z → t y x z
  two : ∀ {x y}, G.Adj x y → ∃ a b, a ≠ b ∧ ∀ z, t x y z ↔ z = a ∨ z = b
  live : ∀ x, ∃ y, G.Adj x y
  linked : ∀ (x : V) (f : V → K), (∀ y z, t x y z → f y = f z) →
    ∀ {y z}, G.Adj x y → G.Adj x z → f y = f z
  joined : ∀ f : V → K, (∀ x y, G.Adj x y → f x = f y) → ∀ x y, f x = f y
  euler : Nat.card G.Dart + 12 = 6 * Nat.card V

def bar {x y : V} (h : G.Adj x y) : G.edgeSet := ⟨s(x,y),h⟩

lemma bar_eq {x y a b : V} {h : G.Adj x y} {k : G.Adj a b} :
    bar h = bar k ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) :=
  Subtype.ext_iff.trans Sym2.eq_iff

lemma bar_rev {x y : V} (h : G.Adj x y) : bar h.symm = bar h :=
  bar_eq.mpr (.inr ⟨rfl,rfl⟩)

section Chains
variable {I J : Type}

def pt [DecidableEq I] (i : I) : I → K := Pi.single i 1

lemma pt_apply [DecidableEq I] (i j : I) : pt i j = if j = i then 1 else 0 :=
  Pi.single_apply _ _ _

def matrix [Fintype I] (r : I → J → K) : (I → K) →ₗ[K] J → K where
  toFun f := ∑ i, f i • r i
  map_add' x y := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply, smul_sum, RingHom.id_apply, smul_assoc]

lemma matrix_pt [Fintype I] [DecidableEq I] (r : I → J → K) (i : I) :
    matrix r (pt i) = r i := by
  change ∑ j, pt i j • r j = _
  simp [pt_apply, ite_smul]

lemma matrix_apply [Fintype I] (r : I → J → K) (u : I → K) (j : J) :
    matrix r u j = ∑ i, u i * r i j := by
  change (∑ i, u i • r i) j = _
  simp [Finset.sum_apply]

lemma rank_bound [Fintype I] [Fintype J] (L : (I → K) →ₗ[K] J → K)
    (i : I) (h : ∀ f, L f = 0 → f i = 0 → f = 0) :
    Fintype.card I ≤ finrank K L.range + 1 := by
  let e : L.ker →ₗ[K] K := (LinearMap.proj i).comp L.ker.subtype
  have inj : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h
    · rw [map_sub, LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property, sub_self]
    · exact sub_eq_zero.mpr hxy
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_self] at le
  have eq := L.finrank_range_add_finrank_ker
  rw [finrank_pi] at eq
  omega

end Chains

lemma Mesh.bar_distinct (M : Mesh G t) {x y z : V} (h : t x y z) : bar (M.edge h) ≠ bar (M.edge (M.cyc h)) := by
  have h1 := (M.edge h).ne
  have h2 := (M.edge (M.cyc (M.cyc h))).ne
  rw [Ne,bar_eq]
  grind

variable [DecidableEq V]

def ends (e : G.edgeSet) : V → K :=
  Sym2.lift ⟨fun x y => pt x + pt y, fun _ _ => add_comm ..⟩ e.val

lemma ends_bar {x y : V} (h : G.Adj x y) : ends (bar h) = pt x + pt y := rfl

abbrev Sheet (t : V → V → V → Prop) :=
  {s : Finset V // ∃ x y z, t x y z ∧ s = {x,y,z}}

def tri {x y z : V} (h : t x y z) : Sheet t := ⟨{x,y,z},x,y,z,h,rfl⟩

def onSheet (e : G.edgeSet) (s : Sheet t) : Prop := e.val.toFinset ⊆ s.val

instance (e : G.edgeSet) (s : Sheet t) : Decidable (onSheet e s) :=
  inferInstanceAs (Decidable (e.val.toFinset ⊆ s.val))

def border (G : SimpleGraph V) (s : Sheet t) (e : G.edgeSet) : K :=
  if onSheet e s then 1 else 0

lemma on_bar {x y : V} (h : G.Adj x y) (s : Sheet t) :
    onSheet (bar h) s ↔ x ∈ s.val ∧ y ∈ s.val := by
  simp only [onSheet,bar,Finset.subset_iff,Sym2.mem_toFinset,Sym2.mem_iff]
  grind

lemma tri_cyc {x y z : V} (h : t x y z) (h' : t y z x) : tri h = tri h' := by
  apply Subtype.ext
  ext v
  simp only [tri,mem_insert,mem_singleton]
  tauto

lemma tri_flip {x y z : V} (h : t x y z) (h' : t y x z) : tri h = tri h' := by
  apply Subtype.ext
  ext v
  simp only [tri,mem_insert,mem_singleton]
  tauto

namespace Mesh

lemma tri_inj (M : Mesh G t) {x y z w : V} (h : t x y z) (k : t x y w) (eq : tri h = tri k) : z = w := by
  have hz : z ∈ (tri k).val := eq ▸ (show z ∈ (tri h).val by simp [tri])
  have hzx := (M.edge (M.cyc (M.cyc h))).ne
  have hzy := (M.edge (M.cyc h)).ne.symm
  simpa [tri,hzx,hzy] using hz

lemma on_iff (M : Mesh G t) {x y : V} (h : G.Adj x y) (s : Sheet t) :
    onSheet (bar h) s ↔ ∃ z, ∃ k : t x y z, s = tri k := by
  rw [on_bar]
  constructor
  · obtain ⟨s,a,b,c,k,rfl⟩ := s
    have h4 := h.ne
    simp only [mem_insert, mem_singleton]
    rintro ⟨rfl|rfl|rfl,rfl|rfl|rfl⟩
    all_goals first
      | contradiction
      | (refine ⟨_,k,rfl⟩)
      | (refine ⟨_, M.flip k, ?_⟩; apply Subtype.ext; ext; simp [tri]; tauto)
      | (refine ⟨_, M.cyc k, ?_⟩; apply Subtype.ext; ext; simp [tri]; tauto)
      | (refine ⟨_, M.cyc (M.cyc k), ?_⟩; apply Subtype.ext; ext; simp [tri]; tauto)
      | (refine ⟨_, M.flip (M.cyc k), ?_⟩; apply Subtype.ext; ext; simp [tri]; tauto)
      | (refine ⟨_, M.flip (M.cyc (M.cyc k)), ?_⟩; apply Subtype.ext; ext; simp [tri]; tauto)
  · rintro ⟨z,k,rfl⟩
    simp [tri]

lemma on_tri (M : Mesh G t) {x y z : V} (h : t x y z) (e : G.edgeSet) :
    onSheet e (tri h) ↔ e = bar (M.edge h) ∨ e = bar (M.edge (M.cyc h)) ∨
      e = bar (M.edge (M.cyc (M.cyc h))) := by
  obtain ⟨⟨u,v⟩,he⟩ := e
  change G.Adj u v at he
  change onSheet (bar he) (tri h) ↔ bar he = bar (M.edge h) ∨ bar he = bar (M.edge (M.cyc h)) ∨
    bar he = bar (M.edge (M.cyc (M.cyc h)))
  rw [on_bar he,bar_eq,bar_eq,bar_eq]
  have h1 := he.ne
  simp only [tri,mem_insert,mem_singleton]
  grind

lemma border_tri (M : Mesh G t) {x y z : V} (h : t x y z) :
    border G (tri h) = pt (bar (M.edge h)) + pt (bar (M.edge (M.cyc h))) +
      pt (bar (M.edge (M.cyc (M.cyc h)))) := by
  funext e
  have h1 := M.bar_distinct h
  have h2 := M.bar_distinct (M.cyc h)
  have h3 := M.bar_distinct (M.cyc (M.cyc h))
  simp only [border, M.on_tri, Pi.add_apply, pt_apply]
  split_ifs <;> try simp
  all_goals grind

variable [Fintype (Sheet t)]

lemma pair_filter (M : Mesh G t) {x y a b : V} (h : G.Adj x y)
    (ha : t x y a) (hb : t x y b) (ne : a ≠ b) :
    univ.filter (onSheet (bar h) (t := t)) = {tri ha,tri hb} := by
  obtain ⟨u,v,_,z⟩ := M.two h
  have ha' := (z _).mp ha
  have hb' := (z _).mp hb
  ext s
  simp only [mem_filter,mem_univ,true_and, M.on_iff,mem_insert,mem_singleton]
  constructor
  · rintro ⟨w,k,rfl⟩
    have : w = a ∨ w = b := by have := (z _).mp k; grind
    rcases this with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact ⟨a,ha,rfl⟩
    · exact ⟨b,hb,rfl⟩

lemma count [Fintype V] [DecidableRel G.Adj] (M : Mesh G t) : 3 * Fintype.card (Sheet t) = 2 * Fintype.card G.edgeSet := by
  have row (s : Sheet t) : (univ.filter (fun e : G.edgeSet => onSheet e s)).card = 3 := by
    obtain ⟨s,x,y,z,h,rfl⟩ := s
    let a := bar (M.edge h)
    let b := bar (M.edge (M.cyc h))
    let c := bar (M.edge (M.cyc (M.cyc h)))
    have eq : univ.filter (fun e : G.edgeSet => onSheet e (tri h)) = {a,b,c} := by
      ext e
      simp only [mem_filter, mem_univ, true_and, M.on_tri, mem_insert, mem_singleton,a,b,c]
    change (univ.filter (fun e : G.edgeSet => onSheet e (tri h))).card = 3
    rw [eq]
    have ab : a ≠ b := M.bar_distinct h
    have bc : b ≠ c := M.bar_distinct (M.cyc h)
    have ac : a ≠ c := (M.bar_distinct (M.cyc (M.cyc h))).symm
    simp [ab,bc,ac]
  have col (e : G.edgeSet) : (univ.filter (onSheet e (t := t))).card = 2 := by
    obtain ⟨⟨x,y⟩,h⟩ := e
    change G.Adj x y at h
    obtain ⟨a,b,ne,k⟩ := M.two h
    have ha := (k a).mpr (.inl rfl)
    have hb := (k b).mpr (.inr rfl)
    change (univ.filter (onSheet (bar h) (t := t))).card = 2
    rw [M.pair_filter h ha hb ne]
    simp [show tri ha ≠ tri hb from fun eq => ne (M.tri_inj ha hb eq)]
  calc
    3 * Fintype.card (Sheet t) =
      ∑ s : Sheet t, (univ.filter (fun e : G.edgeSet => onSheet e s)).card := by
        simp [row,mul_comm]
    _ = ∑ e : G.edgeSet, (univ.filter (onSheet e (t := t))).card := by
      simp only [card_filter]; rw [sum_comm]
    _ = _ := by simp [col,mul_comm]

end Mesh
end SmallMaps

namespace SmallMaps
open OMA.S_mo_334039 SimpleGraph Finset Module

namespace Mesh
variable {V : Type} {G : SimpleGraph V} {t : V → V → V → Prop} [DecidableEq V]

lemma constancy (M : Mesh G t) (f : Sheet t → K) (p : V → Prop)
    (h : ∀ {x y z w}, p x → (a : t x y z) → (b : t x y w) → f (tri a) = f (tri b)) :
    ∃ g : V → K, ∀ {x y z}, p x → (a : t x y z) → g x = f (tri a) := by
  classical
  have assign (x y : V) : ∃ i : K, p x → ∀ {z} (a : t x y z), i = f (tri a) := by
    by_cases e : ∃ z, t x y z
    · obtain ⟨z,k⟩ := e
      exact ⟨f (tri k),fun hx _ b => h hx k b⟩
    · exact ⟨0,fun _ _ k => (e ⟨_,k⟩).elim⟩
  choose u hu using assign
  choose v hv using M.live
  refine ⟨fun x => u x (v x),?_⟩
  intro x y z hx a
  have H (i j : V) (b : t x i j) : u x i = u x j := by
    have c := M.cyc (M.flip b)
    rw [hu x i hx b, hu x j hx c, tri_flip b (M.flip b), tri_cyc (M.flip b) c]
  exact (M.linked x (u x) H (hv x) (M.edge a)).trans (hu x y hx a)

lemma matrix_edge [Fintype (Sheet t)] (M : Mesh G t) (f : Sheet t → K) {x y a b : V} (h : G.Adj x y)
    (ha : t x y a) (hb : t x y b) (ne : a ≠ b) :
    matrix (border G) f (bar h) = f (tri ha) + f (tri hb) := by
  rw [matrix_apply]
  simp only [border,mul_ite,mul_one,mul_zero,← sum_filter]
  rw [M.pair_filter h ha hb ne, sum_pair (show tri ha ≠ tri hb from fun e => ne (M.tri_inj ha hb e))]

variable [Fintype V] [DecidableRel G.Adj]

lemma rank_border [Fintype (Sheet t)] (M : Mesh G t) (s : Sheet t) :
    Fintype.card (Sheet t) ≤ finrank K (matrix (border G (t := t))).range + 1 := by
  apply rank_bound _ s
  intro f hf hs
  have eq {x y a b : V} (_hx : True) (ha : t x y a) (hb : t x y b) :
      f (tri ha) = f (tri hb) := by
    by_cases ne : a = b
    · subst b; rfl
    apply (plus_zero_iff ..).mp
    rw [← M.matrix_edge f (M.edge ha) ha hb ne, hf]; rfl
  obtain ⟨g,hg⟩ := M.constancy f (fun _ => True) eq
  have same (x y : V) (k : G.Adj x y) : g x = g y := by
    obtain ⟨a,b,_,e⟩ := M.two k
    have z := (e a).mpr (.inl rfl)
    rw [hg trivial z,hg trivial (M.flip z),tri_flip z (M.flip z)]
  funext r
  obtain ⟨s,x,y,z,a,rfl⟩ := s
  obtain ⟨r,i,j,l,b,rfl⟩ := r
  exact (hg trivial b).symm.trans ((M.joined g same i x).trans ((hg trivial a).trans hs))

/-- The image contains all differences of point masses. -/
lemma rank_ends (M : Mesh G t) (x : V) :
    Fintype.card V ≤ finrank K (matrix (ends (G := G))).range + 1 := by
  classical
  let L := matrix (ends (G := G))
  let U := matrix (fun y : V => pt y + pt x)
  have rk : Fintype.card V ≤ finrank K U.range + 1 := by
    apply rank_bound U x
    intro f _hf hx
    funext y
    by_cases eq : y = x
    · subst y; exact hx
    have e := congrFun _hf y
    simp [U,matrix_apply,pt_apply,eq] at e
    exact e
  have R (y : V) : pt y + pt x ∈ L.range := by
    let p (z : V) := pt z + pt x ∈ L.range
    have step (a b : V) (e : G.Adj a b) (ha : p a) : p b := by
      have edge : pt a + pt b ∈ L.range := ⟨pt (bar e),matrix_pt ends (bar e)⟩
      have q := L.range.add_mem edge ha
      rw [add_add_add_comm, twiceFun, zero_add] at q
      exact q
    let g (z : V) : K := if p z then 1 else 0
    have same (a b : V) (e : G.Adj a b) : g a = g b := by
      simp only [g, show p a ↔ p b from ⟨step a b e,step b a e.symm⟩]
    have px : p x := by unfold p; rw [twiceFun]; exact L.range.zero_mem
    have h := M.joined g same y x
    change p y
    by_contra hy
    simp [g,px,hy] at h
  have le : U.range ≤ L.range := by
    rintro _ ⟨f,rfl⟩
    exact L.range.sum_mem fun y _ => L.range.smul_mem (f y) (R y)
  exact rk.trans (Nat.add_le_add_right (Submodule.finrank_mono le) 1)

/-- At most one dimension is lost at each end of the complex.
Euler makes the resulting lower bounds add to the number of edges. -/
lemma exactness [Fintype (Sheet t)] (M : Mesh G t) (s : Sheet t) (x : V) :
    (matrix (border G (t := t))).range = (matrix (ends (G := G))).ker := by
  have cycle (r : Sheet t) : matrix (ends (G := G)) (border G r) = 0 := by
    obtain ⟨r,i,j,k,h,rfl⟩ := r
    change matrix ends (border G (tri h)) = 0
    rw [M.border_tri h,map_add,map_add,matrix_pt,matrix_pt,matrix_pt,ends_bar,ends_bar,ends_bar]
    calc
      _ = (pt i + pt i) + (pt j + pt j) + (pt k + pt k) := by abel
      _ = 0 := by simp [twiceFun]
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨f,rfl⟩
    apply LinearMap.mem_ker.mpr
    change matrix ends (∑ r, f r • border G r) = 0
    simp only [map_sum,map_smul,cycle,smul_zero,sum_const_zero]
  · have er := M.euler
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,G.dart_card_eq_twice_card_edges,
      ← SimpleGraph.card_edgeSet] at er
    have a := (matrix (ends (G := G))).finrank_range_add_finrank_ker
    rw [finrank_pi] at a
    have b := M.rank_ends x
    have c := M.rank_border s
    have d := M.count
    omega

/-- A binary cycle separates its two incident faces along each marked edge.
For applications we only retain the colors of vertices off the cycle. -/
lemma separate [Fintype (Sheet t)] (M : Mesh G t) (w : G.edgeSet → K) (hw : matrix ends w = 0)
    (p : V → Prop) (off : ∀ x y (e : G.Adj x y), p x → w (bar e) = 0)
    {u v : V} (e : G.Adj u v) :
    ∃ g : V → K, (∀ x y, G.Adj x y → p x → p y → g x = g y) ∧
    ∀ {a b}, t u v a → t u v b → a ≠ b → p a → p b → g a + g b = w (bar e) := by
  obtain ⟨a,b,_,k⟩ := M.two e
  have mem : w ∈ (matrix (border G (t := t))).range := by
    rw [M.exactness (tri ((k a).mpr (.inl rfl))) u]
    exact LinearMap.mem_ker.mpr hw
  obtain ⟨f,rfl⟩ := mem
  have eq {x y i j : V} (hx : p x) (hi : t x y i) (hj : t x y j) :
      f (tri hi) = f (tri hj) := by
    by_cases ne : i = j
    · subst j; rfl
    rw [← plus_zero_iff, ← M.matrix_edge f (M.edge hi) hi hj ne, off _ _ _ hx]
  obtain ⟨g,hg⟩ := M.constancy f p eq
  refine ⟨g,?_,?_⟩
  · intro x y h hx hy
    obtain ⟨i,j,_,q⟩ := M.two h
    have z := (q i).mpr (.inl rfl)
    rw [hg hx z,hg hy (M.flip z),tri_flip z (M.flip z)]
  · intro i j hi hj ne pi pj
    rw [M.matrix_edge f e hi hj ne, hg pi (M.cyc (M.cyc hi)), hg pj (M.cyc (M.cyc hj)),
      ← tri_cyc (M.cyc hi) (M.cyc (M.cyc hi)), ← tri_cyc hi (M.cyc hi),
      ← tri_cyc (M.cyc hj) (M.cyc (M.cyc hj)), ← tri_cyc hj (M.cyc hj)]

end Mesh
end SmallMaps

namespace SmallMaps
open OMA.S_mo_334039 SimpleGraph Finset

def triangle {V : Type} (G : SimpleGraph V) (x y z : V) : Prop :=
  G.Adj x y ∧ G.Adj x z ∧ G.Adj y z

/-- From this point on, the graph alone will determine the faces. -/
structure Core {V : Type} (G : SimpleGraph V) : Prop extends Mesh G (triangle G) where
  apart : ∀ {x y a b}, G.Adj x y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b →
    ¬G.Adj a b

section
variable {V : Type} {G : SimpleGraph V}

lemma propagate (f : V → K) (h : ∀ x y, G.Adj x y → f x = f y) {x y : V}
    (r : G.Reachable x y) : f x = f y := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | cons e _ ih => exact (h _ _ e).trans ih

lemma Mesh.cover {t : V → V → V → Prop} (M : Mesh G t) {x y a b z : V}
    (ha : t x y a) (hb : t x y b) (ne : a ≠ b) (hz : t x y z) : z = a ∨ z = b := by
  obtain ⟨i,j,_,e⟩ := M.two (M.edge ha)
  have := (e _).mp ha
  have := (e _).mp hb
  have := (e _).mp hz
  grind

lemma Mesh.in_link {t : V → V → V → Prop} (M : Mesh G t) {x : V} (P : V → Prop)
    (step : ∀ y z, t x y z → P y → P z) {y z : V}
    (hy : G.Adj x y) (hz : G.Adj x z) (py : P y) : P z := by
  classical
  let f (a : V) : K := if P a then 1 else 0
  have same (a b : V) (h : t x a b) : f a = f b := by
    have eq : P a ↔ P b := ⟨step a b h,step b a (M.cyc (M.flip h))⟩
    simp only [f,eq]
  by_contra no
  have eq := M.linked x f same hy hz
  simp [f,py,no] at eq

end

section Rotation
variable {n : ℕ} {G : SimpleGraph (Fin n)} (r : SphereTriangulation G)
variable {x y z : Fin n}

lemma start (d : G.Dart) : (faceNext r.rotate d).fst = d.snd :=
  ((r.vertex_orbits d.symm (r.rotate d.symm)).mpr ⟨1,rfl⟩).symm

def tip (h : G.Adj x y) := (faceNext r.rotate ⟨(x,y),h⟩).snd

def oriented (x y z : Fin n) := ∃ h : G.Adj x y, tip r h = z

def facial (x y z : Fin n) := oriented r x y z ∨ oriented r y x z

lemma spin (h : oriented r x y z) : oriented r y z x := by
  obtain ⟨h,rfl⟩ := h
  let d : G.Dart := ⟨(x,y),h⟩
  let F := faceNext r.rotate
  have a : (F d).fst = y := start r d
  have b : G.Adj y (tip r h) := (congrArg (fun i => G.Adj i (tip r h)) a).mp (F d).adj
  have eq : (⟨(y,tip r h),b⟩ : G.Dart) = F d := Dart.ext _ _ (Prod.ext a.symm rfl)
  refine ⟨b,?_⟩
  unfold tip
  change (F (⟨(y,tip r h),b⟩ : G.Dart)).snd = x
  rw [eq]
  exact (start r (F (F d))).symm.trans
    (congrArg (fun u : G.Dart => u.fst) (show F (F (F d)) = d from (r.triangular d).1))

lemma orbit (P : Fin n → Prop) (step : ∀ i j, oriented r i x j → P i → P j)
    (a : G.Adj x y) (b : G.Adj x z) (py : P y) : P z := by
  let d : G.Dart := ⟨(x,y),a⟩
  let e : G.Dart := ⟨(x,z),b⟩
  obtain ⟨k,eq⟩ := (r.vertex_orbits d e).mp rfl
  have aux (j : ℕ) : P (((r.rotate : G.Dart → G.Dart)^[j]) d).snd := by
    induction j with
    | zero => exact py
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      let w := ((r.rotate : G.Dart → G.Dart)^[j]) d
      have fst : w.fst = x := ((r.vertex_orbits d w).mpr ⟨j,rfl⟩).symm
      have h : oriented r w.snd w.fst (r.rotate w).snd := ⟨w.adj.symm,rfl⟩
      exact step _ _ (fst ▸ h) ih
  have := aux k
  rw [eq] at this
  exact this

lemma fresh (r : SphereTriangulation G) (sz : 5 ≤ n) (x a b c : Fin n) :
    ∃ y, G.Adj x y ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c := by
  let s := ({a,b,c} : Finset (Fin n)).erase x
  have small : s.card < 4 := by
    have h : s.card ≤ ({a,b,c} : Finset (Fin n)).card := card_erase_le
    have j := card_insert_le a ({b,c} : Finset (Fin n))
    have i := card_insert_le b ({c} : Finset (Fin n))
    rw [card_singleton] at i
    omega
  have hx : x ∉ s := by simp [s]
  have lt : (insert x s).card < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin,card_insert_of_notMem hx]
    omega
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card lt
  rw [mem_insert,not_or] at hw
  let _ : Nontrivial ↥({y : Fin n | y ∉ s} : Set (Fin n)) :=
    ⟨⟨⟨w,hw.2⟩,⟨x,hx⟩,fun e => hw.1 (congrArg Subtype.val e)⟩⟩
  obtain ⟨⟨y,hy⟩,adj⟩ := (r.four_connected s small).preconnected.exists_adj_of_nontrivial ⟨x,hx⟩
  change G.Adj x y at adj
  exact ⟨y,adj,by simpa [s,adj.ne.symm] using hy⟩

lemma different (sz : 5 ≤ n) (h : G.Adj x y) : tip r h ≠ tip r h.symm := by
  intro eq
  let u := tip r h
  have a : oriented r y x u := ⟨h.symm,eq.symm⟩
  have b : oriented r u x y := spin r (spin r (show oriented r x y u from ⟨h,rfl⟩))
  obtain ⟨w,e,wy,wu,_⟩ := fresh r sz x y u u
  have closed (i j : Fin n) (k : oriented r i x j) (hi : i = y ∨ i = u) : j = y ∨ j = u := by
    obtain ⟨k,rfl⟩ := k
    rcases hi with rfl|rfl
    · exact .inr a.choose_spec
    · exact .inl b.choose_spec
  exact (orbit r _ closed h e (.inl rfl)).elim wy wu

lemma survive (r : SphereTriangulation G) (s : Finset (Fin n)) (hs : s.card < 4)
    (f : Fin n → K) (h : ∀ i j, G.Adj i j → i ∉ s → j ∉ s → f i = f j)
    {a b : Fin n} (ha : a ∉ s) (hb : b ∉ s) : f a = f b :=
  propagate (G := G.induce {i | i ∉ s}) (fun i => f i.val)
    (fun i j e => h _ _ e i.property j.property)
    ((r.four_connected s hs).preconnected ⟨a,ha⟩ ⟨b,hb⟩)

lemma ofRotation (sz : 5 ≤ n) : Mesh G (facial r) where
  edge := by
    rintro x y z (⟨h,_⟩|⟨h,_⟩)
    · exact h
    · exact h.symm
  cyc := by
    rintro x y z (h|h)
    · exact .inl (spin r h)
    · exact .inr (spin r (spin r h))
  flip := fun h => h.symm
  two := by
    intro x y h
    refine ⟨_,_,different r sz h,?_⟩
    intro a
    constructor
    · rintro (⟨_,rfl⟩|⟨_,rfl⟩)
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl|rfl)
      · exact .inl ⟨h,rfl⟩
      · exact .inr ⟨h.symm,rfl⟩
  live := by
    intro x
    obtain ⟨y,h,_⟩ := fresh r sz x x x x
    exact ⟨y,h⟩
  linked := by
    intro x f H y z hy hz
    exact orbit r (fun i => f y = f i) (fun i j e q => q.trans (H i j (.inr e))) hy hz rfl
  joined := fun f h _ _ => survive r ∅ (by simp) f (fun i j e _ _ => h i j e) (by simp) (by simp)
  euler := by simpa using r.euler

/-- For a nonfacial triangle, the two faces incident to one edge give
different labels to vertices that must still be joined after deleting the triangle. -/
lemma all_faces (sz : 5 ≤ n) : facial r = triangle G := by
  classical
  have M := ofRotation r sz
  funext a b c
  apply propext
  constructor
  · intro h
    exact ⟨M.edge h,(M.edge (M.cyc (M.cyc h))).symm,M.edge (M.cyc h)⟩
  rintro ⟨ab,ac,bc⟩
  by_contra missing
  let w := pt (bar ab) + pt (bar bc) + pt (bar ac)
  have hw : matrix ends w = 0 := by
    unfold w
    rw [map_add,map_add,matrix_pt,matrix_pt,matrix_pt,ends_bar,ends_bar,ends_bar]
    calc
      _ = (pt a + pt a) + (pt b + pt b) + (pt c + pt c) := by abel
      _ = 0 := by simp [twiceFun]
  let s : Finset (Fin n) := {a,b,c}
  have small : s.card < 4 := by
    have i := card_insert_le a ({b,c} : Finset (Fin n))
    have j := card_insert_le b ({c} : Finset (Fin n))
    rw [card_singleton] at j
    unfold s; omega
  have off (x y : Fin n) (e : G.Adj x y) (h : x ∉ s) : w (bar e) = 0 := by
    simp only [s,mem_insert,mem_singleton] at h
    simp only [w,Pi.add_apply,pt_apply,bar_eq]
    split_ifs <;> first | rfl | grind
  obtain ⟨g,hg,sep⟩ := M.separate w hw (fun i => i ∉ s) off ab
  obtain ⟨i,j,ne,k⟩ := M.two ab
  have outside (x : Fin n) (h : facial r a b x) : x ∉ s := by
    have xa := (M.edge (M.cyc (M.cyc h))).ne
    have xb := (M.edge (M.cyc h)).ne.symm
    simp [s,xa,xb,show x ≠ c from fun eq => missing (eq ▸ h)]
  have hi := (k i).mpr (.inl rfl)
  have hj := (k j).mpr (.inr rfl)
  have r0 := sep hi hj ne (outside i hi) (outside j hj)
  rw [survive r s small g hg (outside i hi) (outside j hj), twice] at r0
  have aa := ab.ne
  have cc := ac.ne
  have bb := bc.ne
  simp [w,pt_apply,bar_eq,aa,bb,cc] at r0

lemma ofSphere (r : SphereTriangulation G) (sz : 5 ≤ n) : Core G := by
  have M := ofRotation r sz
  rw [all_faces r sz] at M
  refine ⟨M,?_⟩
  intro x y a b xy xa ya xb yb ab
  obtain ⟨w,xw,wy,wa,wb⟩ := fresh r sz x y a b
  have closed (i j : Fin n) (e : triangle G x i j) (hi : i = y ∨ i = a ∨ i = b) :
      j = y ∨ j = a ∨ j = b := by
    rcases hi with rfl|rfl|rfl
    · exact .inr (M.cover ⟨xy,xa,ya⟩ ⟨xy,xb,yb⟩ ab.ne e)
    · exact (M.cover ⟨xa,xy,ya.symm⟩ ⟨xa,xb,ab⟩ yb.ne e).imp_right Or.inr
    · exact (M.cover ⟨xb,xy,yb.symm⟩ ⟨xb,xa,ab.symm⟩ ya.ne e).imp_right Or.inl
  exact (M.in_link _ closed xy xw (.inl rfl)).elim wy (fun p => p.elim wa wb)

end Rotation
end SmallMaps

namespace SmallMaps
open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} {v a b c d : V}

structure Wheel (G : SimpleGraph V) (v a b c d : V) : Prop where
  va : G.Adj v a
  vb : G.Adj v b
  vc : G.Adj v c
  vd : G.Adj v d
  ab : G.Adj a b
  cb : G.Adj c b
  ad : G.Adj a d
  cd : G.Adj c d
  ac : ¬ G.Adj a c
  bd : ¬ G.Adj b d
  ane : a ≠ c
  bne : b ≠ d
  full : ∀ {z}, G.Adj v z → z = a ∨ z = b ∨ z = c ∨ z = d

/-- The diagonal a-c may be restored after deleting v exactly when
the only surviving common neighbors of a and c are b and d. -/
def Safe (G : SimpleGraph V) (v a b c d : V) : Prop :=
  ∀ u, G.Adj a u → G.Adj c u → u = v ∨ u = b ∨ u = d

namespace Core

lemma other (C : Core G) (h : G.Adj v a) (b₁ : G.Adj v b) (b₂ : G.Adj a b) :
    ∃ c, G.Adj v c ∧ G.Adj a c ∧ b ≠ c ∧ ¬ G.Adj b c := by
  obtain ⟨x,y,ne,H⟩ := C.two h
  have X := (H x).mpr (.inl rfl)
  have Y := (H y).mpr (.inr rfl)
  by_cases eq : b = x
  · subst x
    exact ⟨y,Y.2.1,Y.2.2,ne,C.apart h b₁ b₂ Y.2.1 Y.2.2⟩
  exact ⟨x,X.2.1,X.2.2,eq,C.apart h b₁ b₂ X.2.1 X.2.2⟩

lemma force (C : Core G) (h : G.Adj v a) (b₁ : G.Adj v b) (b₂ : G.Adj a b)
    (c₁ : G.Adj v c) (c₂ : G.Adj a c) (ne : b ≠ c)
    (d₁ : G.Adj v d) (d₂ : G.Adj a d) : d = b ∨ d = c :=
  C.toMesh.cover ⟨h,b₁,b₂⟩ ⟨h,c₁,c₂⟩ ne ⟨h,d₁,d₂⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma degree_or_wheel [DecidableEq V] (C : Core G) (v : V) : 5 ≤ G.degree v ∨ ∃ a b c d, Wheel G v a b c d := by
  obtain ⟨a,va⟩ := C.live v
  obtain ⟨b,d,bne,H⟩ := C.two va
  obtain ⟨_,vb,ab⟩ := (H b).mpr (.inl rfl)
  obtain ⟨_,vd,ad⟩ := (H d).mpr (.inr rfl)
  have bd := C.apart va vb ab vd ad
  obtain ⟨c,vc,bc,ane,ac⟩ := C.other vb va ab.symm
  have cdne : c ≠ d := fun e => bd (e ▸ bc)
  by_cases big : 5 ≤ G.degree v
  · exact .inl big
  have S : ({a,b,c,d} : Finset V) = G.neighborFinset v := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,va,vb,vc,vd]
    · rw [card_neighborFinset_eq_degree]
      simp [ab.ne,ane,ad.ne,bc.ne,bne,cdne]
      omega
  have all {z : V} (e : G.Adj v z) : z = a ∨ z = b ∨ z = c ∨ z = d := by
    have hz := (G.mem_neighborFinset v z).mpr e
    rwa [← S,mem_insert,mem_insert,mem_insert,mem_singleton] at hz
  obtain ⟨w,vw,dw,nw,_⟩ := C.other vd va ad.symm
  have wc : w = c := (all vw).resolve_left nw.symm |>.resolve_left
    (fun h => bd (h ▸ dw.symm)) |>.resolve_right dw.ne.symm
  exact .inr ⟨a,b,c,d,va,vb,vc,vd,ab,bc.symm,ad,wc ▸ dw.symm,ac,bd,ane,bne,all⟩

lemma degree_sum (C : Core G) : (∑ x, G.degree x) + 12 = 6 * Fintype.card V := by
  have h := C.euler
  rwa [Nat.card_eq_fintype_card,G.dart_card_eq_sum_degrees,Nat.card_eq_fintype_card] at h

lemma regular_or_wheel [DecidableEq V] (C : Core G) (small : Fintype.card V ≤ 12) :
    (Fintype.card V = 12 ∧ ∀ x, G.degree x = 5) ∨ ∃ v a b c d, Wheel G v a b c d := by
  by_cases ex : ∃ v a b c d, Wheel G v a b c d
  · exact Or.inr ex
  have low (x : V) (_ : x ∈ (univ : Finset V)) : 5 ≤ G.degree x :=
    (C.degree_or_wheel x).resolve_right (fun e => ex ⟨x,e⟩)
  have le := sum_le_sum low
  have eq := C.degree_sum
  simp only [sum_const,card_univ,smul_eq_mul] at le
  refine .inl ⟨by omega,fun x => ?_⟩
  have lo := low x (mem_univ _)
  by_contra ne
  have lt := sum_lt_sum low ⟨x,mem_univ _,lt_of_le_of_ne lo (Ne.symm ne)⟩
  simp only [sum_const,card_univ,smul_eq_mul] at lt
  omega

end Core
namespace Wheel

lemma turn (W : Wheel G v a b c d) : Wheel G v b c d a where
  va := W.vb
  vb := W.vc
  vc := W.vd
  vd := W.va
  ab := W.cb.symm
  cb := W.cd.symm
  ad := W.ab.symm
  cd := W.ad.symm
  ac := W.bd
  bd := fun h => W.ac h.symm
  ane := W.bne
  bne := W.ane.symm
  full := by
    intro z e
    have := W.full e
    tauto

lemma four (W : Wheel G v a b c d) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : G.degree v = 4 := by
  have eq : G.neighborFinset v = {a,b,c,d} := by
    ext x
    rw [mem_neighborFinset,mem_insert,mem_insert,mem_insert,mem_singleton]
    refine ⟨W.full,?_⟩
    rintro (rfl|rfl|rfl|rfl)
    · exact W.va
    · exact W.vb
    · exact W.vc
    · exact W.vd
  rw [← card_neighborFinset_eq_degree,eq]
  simp [W.ab.ne,W.ane,W.ad.ne,W.cb.ne.symm,W.bne,W.cd.ne]

/-- If both diagonals have an extra common neighbor, the two witnesses
coincide. Otherwise the length-four cycle v-a-u-c would separate b and d,
although they are joined by a length-two path off this cycle. -/
lemma meeting (W : Wheel G v a b c d) [Fintype V] (C : Core G) {u w : V} (au : G.Adj a u) (cu : G.Adj c u)
    (uv : u ≠ v) (ub : u ≠ b) (ud : u ≠ d) (bw : G.Adj b w) (dw : G.Adj d w)
    (wv : w ≠ v) (wa : w ≠ a) (wc : w ≠ c) : u = w := by
  classical
  by_contra ne
  let q := pt (bar W.va) + pt (bar au) + pt (bar cu) + pt (bar W.vc)
  have cycle : matrix ends q = 0 := by
    unfold q
    simp only [map_add,matrix_pt,ends_bar]
    calc
      _ = (pt v + pt v) + (pt a + pt a) + (pt u + pt u) + (pt c + pt c) := by abel
      _ = 0 := by simp [twiceFun]
  let p (x : V) := x ≠ v ∧ x ≠ a ∧ x ≠ u ∧ x ≠ c
  have off (x y : V) (e : G.Adj x y) (h : p x) : q (bar e) = 0 := by
    obtain ⟨hv,ha,hu,hc⟩ := h
    simp [q,pt_apply,bar_eq,hv,ha,hu,hc]
  obtain ⟨g,hg,cut⟩ := C.toMesh.separate q cycle p off W.va
  have pb : p b := ⟨W.vb.ne.symm,W.ab.ne.symm,ub.symm,W.cb.ne.symm⟩
  have pd : p d := ⟨W.vd.ne.symm,W.ad.ne.symm,ud.symm,W.cd.ne.symm⟩
  have pw : p w := ⟨wv,wa,Ne.symm ne,wc⟩
  have h := cut ⟨W.va,W.vb,W.ab⟩ ⟨W.va,W.vd,W.ad⟩ W.bne pb pd
  rw [hg b w bw pb pw,hg d w dw pd pw,twice] at h
  simp [q,pt_apply,bar_eq,W.va.ne,uv.symm,W.vc.ne,W.ane] at h

lemma smooth_or_octa (W : Wheel G v a b c d) [Fintype V] (C : Core G) :
    Safe G v a b c d ∨ Safe G v b c d a ∨
    ∃ u, u ≠ v ∧ G.Adj a u ∧ G.Adj b u ∧ G.Adj c u ∧ G.Adj d u := by
  by_cases ac : Safe G v a b c d
  · exact Or.inl ac
  by_cases bd : Safe G v b c d a
  · exact Or.inr (Or.inl bd)
  unfold Safe at ac bd
  push Not at ac bd
  obtain ⟨u,au,cu,uv,ub,ud⟩ := ac
  obtain ⟨w,bw,dw,wv,wc,wa⟩ := bd
  have eq := W.meeting C au cu uv ub ud bw dw wv wa wc
  subst w
  exact .inr (.inr ⟨u,uv,au,bw,cu,dw⟩)

end Wheel
end SmallMaps

namespace SmallMaps
open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} {v a b c d : V}

abbrev Rest (v : V) := {x : V // x ≠ v}
def diagon (a c x y : V) := (x = a ∧ y = c) ∨ (x = c ∧ y = a)
def plus (G : SimpleGraph V) (a c x y : V) := G.Adj x y ∨ diagon a c x y

lemma rev {x y : V} (h : plus G a c x y) : plus G a c y x := by
  rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl h.symm
  · exact .inr (.inr ⟨rfl,rfl⟩)
  · exact .inr (.inl ⟨rfl,rfl⟩)

def close (G : SimpleGraph V) (v : V) {a c : V} (ne : a ≠ c) : SimpleGraph (Rest v) where
  Adj x y := plus G a c x.val y.val
  symm := ⟨fun _ _ h => rev h⟩
  loopless := ⟨by
    intro x
    have hx : ¬ G.Adj x.val x.val := G.irrefl
    unfold plus diagon
    grind⟩

namespace Wheel

lemma common (W : Wheel G v a b c d) (S : Safe G v a b c d) {x : V} (hx : x ≠ v) (h : plus G a c a x)
    (k : plus G a c c x) : x = b ∨ x = d := by
  have xx : ¬ plus G a c x x := show ¬ (close G v W.ane).Adj ⟨x,hx⟩ ⟨x,hx⟩ from (close G v W.ane).irrefl
  have xa : x ≠ a := fun e => xx (e ▸ h)
  have xc : x ≠ c := fun e => xx (e ▸ k)
  exact (S x (h.resolve_right (by unfold diagon; grind))
    (k.resolve_right (by unfold diagon; grind))).resolve_left hx

lemma across (W : Wheel G v a b c d) {x : V} (hx : G.Adj v x) : x = a ∨ plus G a c x a := by
  rcases W.full hx with e|e|e|e
  · exact .inl e
  · exact .inr (.inl (e ▸ W.ab.symm))
  · exact .inr (.inr (.inr ⟨e,rfl⟩))
  · exact .inr (.inl (e ▸ W.ad.symm))

lemma across' (W : Wheel G v a b c d) {x : V} (hx : G.Adj v x) : x = c ∨ plus G a c x c := by
  rcases W.full hx with e|e|e|e
  · exact .inr (.inr (.inl ⟨e,rfl⟩))
  · exact .inr (.inl (e ▸ W.cb.symm))
  · exact .inl e
  · exact .inr (.inl (e ▸ W.cd.symm))

lemma new_common (W : Wheel G v a b c d) {x y : V} (e : G.Adj x y) (vx : G.Adj v x) (vy : G.Adj v y) :
    ∃ z, z ≠ v ∧ plus G a c x z ∧ plus G a c y z ∧ ¬(G.Adj x z ∧ G.Adj y z) := by
  have alt : (x = a ∨ y = a) ∨ (x = c ∨ y = c) := by
    have E := W.full vx
    have F := W.full vy
    have xy := e.ne
    have bd := W.bd
    have db : ¬ G.Adj d b := fun t => W.bd t.symm
    grind
  have ca : ¬G.Adj c a := fun t => W.ac t.symm
  have ac := W.ac
  have diff := W.ane
  rcases alt with h|h
  · have xc : x ≠ c := by grind
    have yc : y ≠ c := by grind
    exact ⟨c,W.vc.ne.symm,(W.across' vx).resolve_left xc,
      (W.across' vy).resolve_left yc,by grind⟩
  · have xa : x ≠ a := by grind
    have ya : y ≠ a := by grind
    exact ⟨a,W.va.ne.symm,(W.across vx).resolve_left xa,
      (W.across vy).resolve_left ya,by grind⟩

lemma gained (W : Wheel G v a b c d) (S : Safe G v a b c d) {x y z : V} (hx : x ≠ v) (hy : y ≠ v)
    (e : G.Adj x y) (xz : plus G a c x z) (yz : plus G a c y z)
    (h : ¬(G.Adj x z ∧ G.Adj y z)) : G.Adj v x ∧ G.Adj v y := by
  have base {i j k : V} (hj : j ≠ v) (ij : G.Adj i j) (ik : diagon a c i k)
      (jk : plus G a c j k) : G.Adj v i ∧ G.Adj v j := by
    have get (t : j = b ∨ j = d) : G.Adj v j :=
      t.elim (fun e => e ▸ W.vb) (fun e => e ▸ W.vd)
    rcases ik with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨W.va,get (W.common S hj (.inl ij) (rev jk))⟩
    · exact ⟨W.vc,get (W.common S hj (rev jk) (.inl ij))⟩
  rcases xz with ox|nx
  · exact (base hx e.symm (yz.resolve_left fun t => h ⟨ox,t⟩) (.inl ox)).symm
  · exact base hy e nx yz

lemma gain_unique (W : Wheel G v a b c d) {x y i j : V} (e : G.Adj x y)
    (xi : plus G a c x i) (yi : plus G a c y i) (ni : ¬(G.Adj x i ∧ G.Adj y i))
    (xj : plus G a c x j) (yj : plus G a c y j) (nj : ¬(G.Adj x j ∧ G.Adj y j)) : i = j := by
  have ac := W.ac
  have ca : ¬G.Adj c a := fun t => W.ac t.symm
  have ne := W.ane
  unfold plus diagon at xi yi xj yj
  grind

/-- Along a rim edge, v is replaced by one new common neighbor.
Off the rim neither common neighbor changes. -/
lemma old_pair (W : Wheel G v a b c d) (S : Safe G v a b c d) (C : Core G) {x y : V} (hx : x ≠ v) (hy : y ≠ v)
    (e : G.Adj x y) :
    ∃ i j, i ≠ j ∧ i ≠ v ∧ j ≠ v ∧ ∀ z, z ≠ v →
      (plus G a c x z ∧ plus G a c y z ↔ z = i ∨ z = j) := by
  by_cases rim : G.Adj v x ∧ G.Adj v y
  · obtain ⟨i,ix,iy,vi,_⟩ := C.other e rim.1.symm rim.2.symm
    obtain ⟨j,jv,xj,yj,nj⟩ := W.new_common e rim.1 rim.2
    have ij : i ≠ j := by rintro rfl; exact nj ⟨ix,iy⟩
    refine ⟨i,j,ij,vi.symm,jv,?_⟩
    intro z hz
    constructor
    · rintro ⟨xz,yz⟩
      by_cases old : G.Adj x z ∧ G.Adj y z
      · exact .inl ((C.force e rim.1.symm rim.2.symm ix iy vi old.1 old.2).resolve_left hz)
      · exact .inr (W.gain_unique e xz yz old xj yj nj)
    · rintro (rfl|rfl)
      · exact ⟨.inl ix,.inl iy⟩
      · exact ⟨xj,yj⟩
  · obtain ⟨i,j,ij,q⟩ := C.two e
    obtain ⟨_,xi,yi⟩ := (q i).mpr (.inl rfl)
    obtain ⟨_,xj,yj⟩ := (q j).mpr (.inr rfl)
    have iv : i ≠ v := by rintro rfl; exact rim ⟨xi.symm,yi.symm⟩
    have jv : j ≠ v := by rintro rfl; exact rim ⟨xj.symm,yj.symm⟩
    refine ⟨i,j,ij,iv,jv,?_⟩
    intro z _
    constructor
    · rintro ⟨xz,yz⟩
      have old : G.Adj x z ∧ G.Adj y z := by
        by_contra no; exact rim (W.gained S hx hy e xz yz no)
      exact (q z).mp ⟨e,old⟩
    · rintro (rfl|rfl)
      · exact ⟨.inl xi,.inl yi⟩
      · exact ⟨.inl xj,.inl yj⟩

lemma two_new (W : Wheel G v a b c d) (S : Safe G v a b c d) (C : Core G) {x y : Rest v}
    (e : (close G v W.ane).Adj x y) :
    ∃ i j, i ≠ j ∧ ∀ z, triangle (close G v W.ane) x y z ↔ z = i ∨ z = j := by
  have raw : ∃ i j, i ≠ j ∧ i ≠ v ∧ j ≠ v ∧ ∀ z, z ≠ v →
      (plus G a c x.val z ∧ plus G a c y.val z ↔ z = i ∨ z = j) := by
    rcases show plus G a c x.val y.val from e with old|diag
    · exact W.old_pair S C x.property y.property old
    have ac (z : V) (hz : z ≠ v) :
        plus G a c a z ∧ plus G a c c z ↔ z = b ∨ z = d := by
      constructor
      · exact fun h => W.common S hz h.1 h.2
      · rintro (rfl|rfl)
        · exact ⟨.inl W.ab,.inl W.cb⟩
        · exact ⟨.inl W.ad,.inl W.cd⟩
    refine ⟨b,d,W.bne,W.vb.ne.symm,W.vd.ne.symm,?_⟩
    intro z hz
    rcases diag with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]; exact ac z hz
    · rw [l,r,and_comm]; exact ac z hz
  obtain ⟨i,j,ne,iv,jv,q⟩ := raw
  refine ⟨⟨i,iv⟩,⟨j,jv⟩,fun eq => ne (congrArg Subtype.val eq),?_⟩
  intro z
  rw [triangle,and_iff_right e,Subtype.ext_iff,Subtype.ext_iff]
  exact q z.val z.property

lemma no_four (W : Wheel G v a b c d) (S : Safe G v a b c d) (C : Core G) {x y i j : Rest v}
    (xy : (close G v W.ane).Adj x y) (xi : (close G v W.ane).Adj x i)
    (yi : (close G v W.ane).Adj y i) (xj : (close G v W.ane).Adj x j)
    (yj : (close G v W.ane).Adj y j) : ¬ (close G v W.ane).Adj i j := by
  intro ij
  have old {u w k l : Rest v} (uw : plus G a c u.val w.val)
      (uk : plus G a c u.val k.val) (wk : plus G a c w.val k.val)
      (ul : plus G a c u.val l.val) (wl : plus G a c w.val l.val)
      (kl : plus G a c k.val l.val) : G.Adj u.val w.val := by
    apply uw.resolve_right
    intro diag
    have both (z : Rest v) (uz : plus G a c u.val z.val) (wz : plus G a c w.val z.val) :
        z.val = b ∨ z.val = d := by
      rcases diag with ⟨p,q⟩|⟨p,q⟩
      · exact W.common S z.property (p ▸ uz) (q ▸ wz)
      · exact W.common S z.property (q ▸ wz) (p ▸ uz)
    have aa := both k uk wk
    have bb := both l ul wl
    have kk : ¬G.Adj k.val k.val := G.irrefl
    have bd := W.bd
    have db : ¬G.Adj d b := fun h => W.bd h.symm
    have p := W.ab.ne
    have r := W.ad.ne
    unfold plus diagon at kl
    grind
  exact C.apart (old (u:=x) (w:=y) (k:=i) (l:=j) xy xi yi xj yj ij)
    (old (u:=x) (w:=i) (k:=y) (l:=j) xi xy yi.symm xj ij yj)
    (old (u:=y) (w:=i) (k:=x) (l:=j) yi xy.symm xi.symm yj ij xj)
    (old (u:=x) (w:=j) (k:=y) (l:=i) xj xy yj.symm xi ij.symm yi)
    (old (u:=y) (w:=j) (k:=x) (l:=i) yj xy.symm xj.symm yi ij.symm xi)
    (old (u:=i) (w:=j) (k:=x) (l:=y) ij xi.symm xj.symm yi.symm yj.symm xy)

end Wheel
end SmallMaps

namespace SmallMaps
open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} {v a b c d : V}

section Count

lemma sum_split [Fintype V] [DecidableEq V] (v : V) (f : V → ℕ) :
    ∑ x, f x = f v + ∑ x : Rest v, f x.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x = v) f]
  let _ : Fintype {x // x = v} := Subtype.fintype (fun x => x = v)
  have eq : ∑ x : {x // x = v}, f x.val = f v := by
    rw [← Finset.sum_subtype ({v} : Finset V) (fun x => mem_singleton),sum_singleton]
  exact congrArg (fun k => k + ∑ x : Rest v, f x.val) eq

lemma rest_card [Fintype V] [DecidableEq V] (v : V) : Fintype.card (Rest v) + 1 = Fintype.card V := by
  simpa [add_comm] using (sum_split v (fun _ => 1)).symm

def arc (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℕ :=
  if G.Adj x y then 1 else 0

lemma sum_arc [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    ∑ y, arc G x y = G.degree x := by
  have h : univ.filter (G.Adj x) = G.neighborFinset x := by ext y; simp
  rw [← card_neighborFinset_eq_degree,← h,card_filter]
  rfl

lemma darts [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card G.Dart = ∑ x, ∑ y, arc G x y := by
  simp only [Nat.card_eq_fintype_card,dart_card_eq_sum_degrees,sum_arc]

lemma arc_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : arc G x y = arc G y x := by
  by_cases h : G.Adj x y
  · simp [arc,h,h.symm]
  · simp [arc,h,show ¬ G.Adj y x from fun e => h e.symm]

lemma take_out [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Nat.card G.Dart = G.degree v + G.degree v + ∑ x : Rest v, ∑ y : Rest v, arc G x.val y.val := by
  have col : ∑ x : Rest v, arc G x.val v = G.degree v := by
    have h := sum_split v (arc G v)
    rw [sum_arc,show arc G v v = 0 from by simp [arc],zero_add] at h
    rw [h]
    exact sum_congr rfl fun x _ => arc_symm G x.val v
  rw [darts,sum_split v,sum_arc,add_assoc]
  congr 1
  rw [← col,← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_split v (arc G x.val)

lemma Wheel.euler_new [Fintype V] [DecidableEq V] (W : Wheel G v a b c d) (C : Core G) :
    Nat.card (close G v W.ane).Dart + 12 = 6 * Nat.card (Rest v) := by
  classical
  let A : Rest v := ⟨a,W.va.ne.symm⟩
  let D : Rest v := ⟨c,W.vc.ne.symm⟩
  let H := close G v W.ane
  have rel (x y : Rest v) :
      arc H x y = arc G x.val y.val + (if x = A then (if y = D then 1 else 0) else 0) +
        (if x = D then (if y = A then 1 else 0) else 0) := by
    have ad := W.ane
    have ac := W.ac
    have ca : ¬G.Adj c a := fun h => W.ac h.symm
    have eq : H.Adj x y ↔ G.Adj x.val y.val ∨ (x.val = a ∧ y.val = c) ∨
        (x.val = c ∧ y.val = a) := Iff.rfl
    simp only [arc,eq,Subtype.ext_iff,A,D]
    split_ifs <;> first | rfl | grind
  have sums : Nat.card H.Dart = (∑ x : Rest v, ∑ y : Rest v, arc G x.val y.val) + 1 + 1 := by
    rw [darts]
    simp only [rel,sum_add_distrib]
    have term (i j : Rest v) :
        (∑ x : Rest v, ∑ y : Rest v, if x = i then (if y = j then 1 else 0) else 0) = (1 : ℕ) := by
      rw [sum_comm]
      simp
    rw [term,term]
  have er := C.euler
  rw [take_out G v,W.four,Nat.card_eq_fintype_card] at er
  change Nat.card H.Dart + 12 = _
  rw [sums,Nat.card_eq_fintype_card]
  have sz := rest_card v
  omega

end Count

namespace Wheel

/-- Choose a substitute for the deleted vertex in the link at x.
The substitute is the opposite endpoint for either end of the diagonal. -/
lemma substitute (W : Wheel G v a b c d) (x : Rest v) :
    ∃ i : Rest v, (G.Adj v x.val → plus G a c x.val i.val) ∧
      (∀ y : Rest v, G.Adj v y.val → y = i ∨ plus G a c y.val i.val) ∧
      ∀ y : Rest v, diagon a c x.val y.val → i = y ∧ G.Adj v x.val := by
  by_cases h : x.val = a
  · refine ⟨⟨c,W.vc.ne.symm⟩,fun _ => .inr (.inl ⟨h,rfl⟩),
      fun y hy => (W.across' hy).imp_left (fun e => Subtype.ext e),?_⟩
    intro y diag
    have ne := W.ane
    exact ⟨Subtype.ext (by change c = y.val; unfold diagon at diag; grind), h ▸ W.va⟩
  · refine ⟨⟨a,W.va.ne.symm⟩,fun e => (W.across e).resolve_left h,
      fun y hy => (W.across hy).imp_left (fun e => Subtype.ext e),?_⟩
    intro y diag
    obtain ⟨p,q⟩ := diag.resolve_left (fun r => h r.1)
    exact ⟨Subtype.ext q.symm,p ▸ W.vc⟩

lemma live_new (W : Wheel G v a b c d) (C : Core G) (x : Rest v) : ∃ y, (close G v W.ane).Adj x y := by
  obtain ⟨y,e⟩ := C.live x.val
  by_cases h : y = v
  · obtain ⟨i,hi,_⟩ := W.substitute x
    exact ⟨i,hi (h ▸ e.symm)⟩
  · exact ⟨⟨y,h⟩,Or.inl e⟩

lemma joined_new (W : Wheel G v a b c d) (C : Core G) (f : Rest v → K)
    (h : ∀ x y, (close G v W.ane).Adj x y → f x = f y) (x y : Rest v) : f x = f y := by
  classical
  let i : Rest v := ⟨a,W.va.ne.symm⟩
  let g (z : V) := if hz : z ≠ v then f ⟨z,hz⟩ else f i
  have step (z : V) (e : G.Adj v z) : g v = g z := by
    simp only [g, dif_neg (not_not.mpr rfl),dif_pos e.ne.symm]
    rcases W.across e with k|k
    · exact congrArg f (Subtype.ext k.symm)
    · exact h i ⟨z,e.ne.symm⟩ (rev k)
  have same (u w : V) (e : G.Adj u w) : g u = g w := by
    by_cases p : u = v
    · subst u; exact step _ e
    by_cases q : w = v
    · subst w; exact (step _ e.symm).symm
    simp only [g,dif_pos p,dif_pos q]
    exact h ⟨u,p⟩ ⟨w,q⟩ (.inl e)
  simpa [g,x.property,y.property] using C.joined g same x.val y.val

lemma linked_new (W : Wheel G v a b c d) (C : Core G) (x : Rest v) (f : Rest v → K)
    (h : ∀ y z, triangle (close G v W.ane) x y z → f y = f z) {y z : Rest v}
    (xy : (close G v W.ane).Adj x y) (xz : (close G v W.ane).Adj x z) : f y = f z := by
  classical
  obtain ⟨i,hi,near,upd⟩ := W.substitute x
  let g (u : V) := if hu : u ≠ v then f ⟨u,hu⟩ else f i
  have step (u : V) (xv : G.Adj x.val v) (xu : G.Adj x.val u) (vu : G.Adj v u) : g v = g u := by
    simp only [g,dif_neg (not_not.mpr rfl),dif_pos vu.ne.symm]
    rcases near ⟨u,vu.ne.symm⟩ vu with e|e
    · exact congrArg f e.symm
    · exact h i ⟨u,vu.ne.symm⟩ ⟨hi xv.symm,.inl xu,rev e⟩
  have same (u w : V) (e : triangle G x.val u w) : g u = g w := by
    obtain ⟨xu,xw,uw⟩ := e
    by_cases p : u = v
    · subst u; exact step _ xu xw uw
    by_cases q : w = v
    · subst w; exact (step _ xw xu uw.symm).symm
    simp only [g,dif_pos p,dif_pos q]
    exact h ⟨u,p⟩ ⟨w,q⟩ ⟨.inl xu,.inl xw,.inl uw⟩
  have lift (w : Rest v) (e : (close G v W.ane).Adj x w) :
      ∃ u, G.Adj x.val u ∧ g u = f w := by
    rcases show plus G a c x.val w.val from e with old|diag
    · exact ⟨w.val,old,by simp [g,w.property]⟩
    · obtain ⟨p,q⟩ := upd w diag
      exact ⟨v,q.symm,by simp [g,p]⟩
  obtain ⟨s,xs,sy⟩ := lift y xy
  obtain ⟨t,xt,tz⟩ := lift z xz
  exact sy.symm.trans ((C.linked x.val g same xs xt).trans tz)

lemma reduced (W : Wheel G v a b c d) [Fintype V] (C : Core G) (S : Safe G v a b c d) : Core (close G v W.ane) := by
  classical
  exact {
    edge := fun t => t.1
    cyc := fun t => ⟨t.2.2,t.1.symm,t.2.1.symm⟩
    flip := fun t => ⟨t.1.symm,t.2.2,t.2.1⟩
    two := W.two_new S C
    live := W.live_new C
    linked := W.linked_new C
    joined := W.joined_new C
    euler := W.euler_new C
    apart := W.no_four S C }

end Wheel
end SmallMaps

namespace SmallMaps
open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} {v a b c d e : V}

lemma five_inj (u : Fin 5 → V) (a : ∀ i, G.Adj (u i) (u (i+1)))
    (b : ∀ i, u i ≠ u (i+1+1)) : Function.Injective u := by
  intro i j eq
  have cases : ∀ i j : Fin 5, i = j ∨ j = i+1 ∨ i = j+1 ∨ j = i+1+1 ∨ i = j+1+1 := by decide
  rcases cases i j with h|h|h|h|h
  · exact h
  · subst j; exact ((a i).ne eq).elim
  · subst i; exact ((a j).ne eq.symm).elim
  · subst j; exact (b i eq).elim
  · subst i; exact (b j eq.symm).elim

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

namespace Core

lemma no_quad (C : Core G) (deg : G.degree v = 5)
    (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c) (vd : G.Adj v d)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (ac : a ≠ c) (bd : b ≠ d) :
    ¬ G.Adj a d := by
  intro ad
  have step (i j : V) (h : triangle G v i j) (hi : i = a ∨ i = b ∨ i = c ∨ i = d) :
      j = a ∨ j = b ∨ j = c ∨ j = d := by
    rcases hi with rfl|rfl|rfl|rfl
    · have := C.force va vb ab vd ad bd h.2.1 h.2.2
      tauto
    · have := C.force vb va ab.symm vc bc ac h.2.1 h.2.2
      tauto
    · have := C.force vc vb bc.symm vd cd bd h.2.1 h.2.2
      tauto
    · have := C.force vd va ad.symm vc cd.symm ac h.2.1 h.2.2
      tauto
  have W : Wheel G v a b c d := ⟨va,vb,vc,vd,ab,bc.symm,ad,cd,
    C.apart vb va ab.symm vc bc,C.apart va vb ab vd ad,ac,bd,
    fun h => C.toMesh.in_link _ step va h (.inl rfl)⟩
  have := W.four
  omega

/-- The two continuations of a three-vertex arc in a link of order
five are distinct and adjacent. -/
lemma finish_five (C : Core G) (deg : G.degree v = 5)
    (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c) (vd : G.Adj v d) (ve : G.Adj v e)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (ae : G.Adj a e)
    (ac : a ≠ c) (bd : b ≠ d) (be : b ≠ e) : d ≠ e ∧ G.Adj d e := by
  have ad := C.no_quad deg va vb vc vd ab bc cd ac bd
  have nac := C.apart vb va ab.symm vc bc
  have nbd := C.apart vc vb bc.symm vd cd
  have adn : a ≠ d := fun eq => nac (eq ▸ cd.symm)
  have cen : c ≠ e := fun eq => nac (eq ▸ ae)
  have de : d ≠ e := fun eq => ad (eq ▸ ae)
  have S : ({a,b,c,d,e} : Finset V) = G.neighborFinset v := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,va,vb,vc,vd,ve]
    · rw [card_neighborFinset_eq_degree,deg]
      simp [ab.ne,ac,adn,ae.ne,bc.ne,bd,be,cd.ne,cen,de]
  obtain ⟨z,vz,dz,cz,_⟩ := C.other vd vc cd.symm
  have hz := (G.mem_neighborFinset v z).mpr vz
  simp only [← S,mem_insert,mem_singleton] at hz
  have ze : z = e := by
    have zd := dz.ne.symm
    have az := dz.symm
    grind
  exact ⟨de,ze ▸ dz⟩

lemma first_ring (C : Core G) (deg : G.degree v = 5) :
    ∃ u : Fin 5 → V, (∀ i, G.Adj v (u i)) ∧ (∀ i, G.Adj (u i) (u (i+1))) := by
  obtain ⟨b,vb⟩ := C.live v
  obtain ⟨a,c,ac,h⟩ := C.two vb
  obtain ⟨_,va,ba⟩ := (h a).mpr (.inl rfl)
  obtain ⟨_,vc,bc⟩ := (h c).mpr (.inr rfl)
  obtain ⟨d,vd,cd,bd,_⟩ := C.other vc vb bc.symm
  obtain ⟨e,ve,ae,be,_⟩ := C.other va vb ba.symm
  obtain ⟨_,de⟩ := C.finish_five deg va vb vc vd ve ba.symm bc cd ae ac bd be
  refine ⟨![a,b,c,d,e],?_,?_⟩
  · intro i; fin_cases i
    · exact va
    · exact vb
    · exact vc
    · exact vd
    · exact ve
  · intro i; fin_cases i
    · exact ba.symm
    · exact bc
    · exact cd
    · exact de
    · exact ae.symm

end Core

lemma full_five {x : V} (deg : G.degree x = 5) (u : Fin 5 → V) (inj : Function.Injective u)
    (h : ∀ i, G.Adj x (u i)) : ∀ y, G.Adj x y → ∃ i, y = u i := by
  have eq : univ.image u = G.neighborFinset x := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => (G.mem_neighborFinset _ _).mpr (h i)
    · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,
        card_neighborFinset_eq_degree,deg]
  intro y e
  have h := (G.mem_neighborFinset _ _).mpr e
  rw [← eq,mem_image] at h
  obtain ⟨i,_,rfl⟩ := h
  exact ⟨i,rfl⟩

/-- In a five-regular mesh, the first two rings about a vertex are
pentagons. Each edge of the first has its opposite apex in the second. -/
structure Layers (G : SimpleGraph V) (x w : V) (u z : Fin 5 → V) : Prop where
  top : ∀ i, G.Adj x (u i)
  bottom : ∀ i, G.Adj w (z i)
  outer : ∀ i, G.Adj (u i) (u (i+1))
  inner : ∀ i, G.Adj (z i) (z (i+1))
  same : ∀ i, G.Adj (u i) (z i)
  shift : ∀ i, G.Adj (u (i+1)) (z i)
  xw : x ≠ w
  disjoint : ∀ i, x ≠ z i ∧ ¬ G.Adj x (z i)
  miss : ∀ i, w ≠ u i
  fu : Function.Injective u
  fz : Function.Injective z

lemma Core.layers (C : Core G) (card : Fintype.card V = 12) (degree : ∀ v, G.degree v = 5)
    (x : V) : ∃ w u z, Layers G x w u z := by
  obtain ⟨u,xu,uu⟩ := C.first_ring (degree x)
  have skip (i : Fin 5) : u i ≠ u (i+1+1) := by
    intro eq
    have h := C.apart (xu (i+1+1+1)) (xu (i+1+1)) (uu (i+1+1)).symm
      (xu (i+1+1+1+1)) (uu (i+1+1+1))
    have e := uu (i+1+1+1+1)
    rw [show i+1+1+1+1+1 = i from (by decide : ∀ i : Fin 5, i+1+1+1+1+1 = i) i,eq] at e
    exact h e.symm
  have fu := five_inj u uu skip
  choose z uz sz sep no using fun i => C.other (uu i) (xu i).symm (xu (i+1)).symm
  have hit (i : Fin 5) := C.finish_five (degree (u (i+1)))
    (uu i).symm (xu (i+1)).symm (uu (i+1)) (uz (i+1)) (sz i)
    (xu i).symm (xu (i+1+1)) (sz (i+1)) (uz i) (skip i) (sep (i+1)) (sep i)
  have zz (i : Fin 5) := (hit i).2.symm
  have fz : Function.Injective z := by
    apply five_inj z zz
    intro i eq
    have az : G.Adj (u (i+1+1)) (z i) := eq ▸ uz (i+1+1)
    exact (C.force (uu (i+1)) (xu (i+1)).symm (xu (i+1+1)).symm
      (uz (i+1)) (sz (i+1)) (sep (i+1)) (sz i) az).elim (sep i).symm (zz i).ne
  have noeq (i j : Fin 5) : u i ≠ z j := fun eq => no j (eq ▸ xu i)
  let U := univ.image u
  let Z := univ.image z
  have cu : U.card = 5 := by simp [U,card_image_of_injective _ fu]
  have cz : Z.card = 5 := by simp [Z,card_image_of_injective _ fz]
  have lim : (insert x (U ∪ Z)).card < (univ : Finset V).card := by
    rw [card_univ,card]
    have i := card_insert_le x (U ∪ Z)
    have j := card_union_le U Z
    omega
  obtain ⟨w,_,miss⟩ := exists_mem_notMem_of_card_lt_card lim
  rw [mem_insert,mem_union,not_or,not_or] at miss
  have wu (i : Fin 5) : w ≠ u i := fun eq => miss.2.1 (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)
  have wz (i : Fin 5) : w ≠ z i := fun eq => miss.2.2 (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)
  have wx : ¬ G.Adj w x := by
    intro h
    obtain ⟨i,e⟩ := full_five (degree x) u fu xu w h.symm
    exact wu i e
  have nwu (j : Fin 5) : ¬ G.Adj w (u j) := by
    have all (i : Fin 5) : ¬ G.Adj w (u (i+1)) := by
      have hcard : ({u i,x,u (i+1+1),z (i+1),z i} : Finset V) = G.neighborFinset (u (i+1)) := by
        apply eq_of_subset_of_card_le
        · simp [insert_subset_iff,(uu i).symm,(xu (i+1)).symm,uu (i+1),uz (i+1),sz i]
        · rw [card_neighborFinset_eq_degree,degree]
          simp [(xu i).ne.symm,skip i,noeq,(xu (i+1+1)).ne,sep,(zz i).ne.symm]
      intro e
      have hw := (G.mem_neighborFinset _ _).mpr e.symm
      simp [← hcard,wu,miss.1,wz] at hw
    have e : j+4+1 = j := (by decide : ∀ j : Fin 5, j+4+1 = j) j
    exact e ▸ all (j+4)
  have xU : x ∉ U := by simp [U,fun i => (xu i).ne.symm]
  have eq : G.neighborFinset w = (insert w (insert x U))ᶜ := by
    apply eq_of_subset_of_card_le
    · intro y hy
      have adj := (G.mem_neighborFinset _ _).mp hy
      rw [mem_compl,mem_insert,mem_insert]
      rintro (rfl|rfl|hu)
      · exact adj.ne rfl
      · exact wx adj
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hu
        exact nwu i adj
    · rw [card_neighborFinset_eq_degree,degree,card_compl,card,
        card_insert_of_notMem (by simp [miss.1,miss.2.1]),card_insert_of_notMem xU,cu]
  have bot (i : Fin 5) : G.Adj w (z i) := by
    rw [← mem_neighborFinset,eq]
    simp [U,(wz i).symm,(sep i).symm,noeq]
  exact ⟨w,u,z,xu,bot,uu,zz,uz,sz,Ne.symm miss.1,fun i => ⟨sep i,no i⟩,wu,fu,fz⟩

end SmallMaps

namespace SmallMaps

-- Rows of an adjacency matrix have stride twelve. A witness uses four bits
-- per vertex. For each unordered pair x < y, one block stores the coloring,
-- another stores the index and permutation for the edge expansion.
structure Entry where
  graph : ℕ
  maps : ℕ
  steps : ℕ

def bit (m i j : ℕ) : Bool := m.testBit (12*i+j)
def nib (z i : ℕ) : ℕ := (z >>> (4*i)) &&& 15
def block (z x y : ℕ) : ℕ := z >>> (56*(y*(y-1)/2+x))

def every (n : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec true (fun i ok => ok && p i) n

def compatible (i j : ℕ) : Bool :=
  i != j && (4 ≤ i || 4 ≤ j || i+2 == j || j+2 == i)

def pins (a b i j : ℕ) : Bool :=
  (i == a && j == b) || (i == b && j == a)

def checkMap (n m a b z : ℕ) : Bool :=
  nib z a == 0 && nib z b == 1 &&
  every n fun i => nib z i < 6 &&
    every n fun j => !bit m i j || pins a b i j || compatible (nib z i) (nib z j)

def touch (m a b i : ℕ) : Bool :=
  i == a || i == b || (bit m i a && bit m i b)

/-- In the expansion the new vertex has index n. -/
def expanded (n m a b i j : ℕ) : Bool :=
  if i == n then j != n && touch m a b j
  else if j == n then touch m a b i
  else bit m i j && !pins a b i j

/-- A permutation into the next row must preserve the full adjacency
matrix of the expansion, with both orientations and all nonedges. -/
def changeTo (n m a b k z : ℕ) : Bool :=
  every (n+1) fun i => nib z i < n+1 &&
    every (n+1) fun j =>
      (i == j || nib z i != nib z j) &&
      (bit k (nib z i) (nib z j) == expanded n m a b i j)

def child (rows : List Entry) (i : ℕ) : ℕ := ((rows[i]?).getD ⟨0,0,0⟩).graph

def checkStep (n m a b z : ℕ) (rows : List Entry) : Bool :=
  (z &&& 255) < rows.length && changeTo n m a b (child rows (z &&& 255)) (z >>> 8)

def special : ℕ := 0x7c0b30c61c9294aa896155260c303319d26e

def specialEdge (n m a b : ℕ) : Bool :=
  n == 12 && m == special && a == 0 && b == 1

def checkRow (n : ℕ) (rows : List Entry) (r : Entry) : Bool :=
  every n fun b => every b fun a =>
    !bit r.graph a b ||
      ((specialEdge n r.graph a b || checkMap n r.graph a b (block r.maps a b)) &&
        (n == 12 || checkStep n r.graph a b (block r.steps a b) rows))

end SmallMaps

namespace SmallMaps
open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} {n m : ℕ}

structure Labels (G : SimpleGraph V) (n m : ℕ) (f : V → ℕ) : Prop where
  bound : ∀ x, f x < n
  inj : Function.Injective f
  adj : ∀ x y, G.Adj x y ↔ bit m (f x) (f y) = true

def Fits (G : SimpleGraph V) (n m : ℕ) : Prop := ∃ f, Labels G n m f

def oct : ℕ := 0x1b02d03601b02d036
def ico : ℕ := 0x7c0a62d30a9894cc866133291950cb46503e

/-- A closed collection of triangles in a connected mesh with connected
links accounts for the entire graph, including all edges. -/
lemma fits_of_closed [Fintype V] (C : Core G) (o : Fin n) (f : Fin n → V)
    (inj : Function.Injective f)
    (live : ∀ i : Fin n, ∃ j : Fin n, bit m i.val j.val = true)
    (both : ∀ i j : Fin n, bit m i.val j.val = true →
      ∃ k l : Fin n, k ≠ l ∧ bit m i.val k.val = true ∧ bit m j.val k.val = true ∧
        bit m i.val l.val = true ∧ bit m j.val l.val = true)
    (map : ∀ i j : Fin n, bit m i.val j.val = true → G.Adj (f i) (f j)) :
    Fintype.card V = n ∧ Fits G n m := by
  classical
  have full (i : Fin n) (v : V) (e : G.Adj (f i) v) :
      ∃ j : Fin n, bit m i.val j.val = true ∧ f j = v := by
    obtain ⟨j,k⟩ := live i
    apply C.toMesh.in_link (fun z => ∃ j : Fin n, bit m i.val j.val = true ∧ f j = z)
      _ (map _ _ k) e ⟨j,k,rfl⟩
    rintro x y ⟨ix,iy,xy⟩ ⟨u,iu,rfl⟩
    obtain ⟨l,p,ne,il,ul,ip,up⟩ := both i u iu
    rcases C.force ix (map _ _ il) (map _ _ ul) (map _ _ ip) (map _ _ up)
      (inj.ne ne) iy xy with rfl|rfl
    · exact ⟨l,il,rfl⟩
    · exact ⟨p,ip,rfl⟩
  have onto : Function.Surjective f := by
    let P (x : V) := ∃ i, f i = x
    let g (x : V) : K := if P x then 1 else 0
    have along (x y : V) (e : G.Adj x y) (hx : P x) : P y := by
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,_,eq⟩ := full i y e
      exact ⟨j,eq⟩
    have same (x y : V) (e : G.Adj x y) : g x = g y := by
      simp only [g,show P x ↔ P y from ⟨along x y e,along y x e.symm⟩]
    intro x
    change P x
    by_contra h
    have eq := C.joined g same x (f o)
    simp [g,h,show P (f o) from ⟨o,rfl⟩] at eq
  let e := Equiv.ofBijective f ⟨inj,onto⟩
  have card := Fintype.card_congr e.symm
  rw [Fintype.card_fin] at card
  refine ⟨card, fun x => (e.symm x).val,fun x => (e.symm x).isLt,
    Fin.val_injective.comp e.symm.injective,?_⟩
  intro x y
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  rw [e.symm_apply_apply,e.symm_apply_apply]
  refine ⟨?_,map i j⟩
  intro h
  obtain ⟨k,p,eq⟩ := full i (f j) h
  exact inj eq ▸ p

def pair {I : Type} (a b x y : I) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

instance {I : Type} [DecidableEq I] (a b x y : I) : Decidable (pair a b x y) := by
  unfold pair
  infer_instance

lemma pair_map {I : Type} {a b x y : I} {f : I → V} (p : pair a b x y)
    (h : G.Adj (f a) (f b)) : G.Adj (f x) (f y) := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact h.symm

lemma pair_ne {I : Type} {a b x y : I} {f : I → V} (p : pair a b x y)
    (h : f a ≠ f b) : f x ≠ f y := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact h.symm

lemma Wheel.octa [Fintype V] {v a b c d u : V} (W : Wheel G v a b c d) (C : Core G)
    (uv : u ≠ v) (au : G.Adj a u) (bu : G.Adj b u) (cu : G.Adj c u) (du : G.Adj d u) :
    Fintype.card V = 6 ∧ Fits G 6 oct := by
  let f : Fin 6 → V := ![v,a,b,u,c,d]
  have map (i j : Fin 6) (h : bit oct i.val j.val = true) : G.Adj (f i) (f j) := by
    have edges : ∀ i j : Fin 6, bit oct i.val j.val = true →
        pair 0 1 i j ∨ pair 0 2 i j ∨ pair 0 4 i j ∨ pair 0 5 i j ∨
        pair 1 2 i j ∨ pair 1 3 i j ∨ pair 1 5 i j ∨ pair 2 3 i j ∨
        pair 2 4 i j ∨ pair 3 4 i j ∨ pair 3 5 i j ∨ pair 4 5 i j := by decide
    rcases edges _ _ h with p|p|p|p|p|p|p|p|p|p|p|p <;> apply pair_map p
    · exact W.va
    · exact W.vb
    · exact W.vc
    · exact W.vd
    · exact W.ab
    · exact au
    · exact W.ad
    · exact bu
    · exact W.cb.symm
    · exact cu.symm
    · exact du.symm
    · exact W.cd
  have inj : Function.Injective f := by
    have alt : ∀ i j : Fin 6, i = j ∨ bit oct i.val j.val = true ∨
      pair 0 3 i j ∨ pair 1 4 i j ∨ pair 2 5 i j := by decide
    intro i j eq
    rcases alt i j with p|p|p|p|p
    · exact p
    · exact ((map _ _ p).ne eq).elim
    · exact (pair_ne (f := f) p uv.symm eq).elim
    · exact (pair_ne (f := f) p W.ane eq).elim
    · exact (pair_ne (f := f) p W.bne eq).elim
  exact fits_of_closed C 0 f inj (by decide) (by decide) map

def upper (i : Fin 5) : Fin 12 := ⟨i.val+1,by omega⟩
def lower (i : Fin 5) : Fin 12 := ⟨i.val+6,by omega⟩

set_option maxHeartbeats 800000 in
lemma Layers.icosa [Fintype V] {x w : V} {u z : Fin 5 → V} (L : Layers G x w u z) (C : Core G) :
    Fintype.card V = 12 ∧ Fits G 12 ico := by
  let f : Fin 12 → V := ![x,u 0,u 1,u 2,u 3,u 4,z 0,z 1,z 2,z 3,z 4,w]
  have hi (i : Fin 5) : f (upper i) = u i := by fin_cases i <;> rfl
  have lo (i : Fin 5) : f (lower i) = z i := by fin_cases i <;> rfl
  have fx : f 0 = x := rfl
  have fw : f 11 = w := rfl
  have map (i j : Fin 12) (h : bit ico i.val j.val = true) : G.Adj (f i) (f j) := by
    have edges : ∀ i j : Fin 12, bit ico i.val j.val = true →
      ∃ t : Fin 5, pair 0 (upper t) i j ∨ pair 11 (lower t) i j ∨
        pair (upper t) (upper (t+1)) i j ∨ pair (lower t) (lower (t+1)) i j ∨
        pair (upper t) (lower t) i j ∨ pair (upper (t+1)) (lower t) i j := by decide
    obtain ⟨t,h⟩ := edges i j h
    rcases h with p|p|p|p|p|p <;> apply pair_map p <;> simp only [fx,fw,hi,lo]
    · exact L.top t
    · exact L.bottom t
    · exact L.outer t
    · exact L.inner t
    · exact L.same t
    · exact L.shift t
  have inj : Function.Injective f := by
    have shape : ∀ i : Fin 12, i = 0 ∨ i = 11 ∨ (∃ t, i = upper t) ∨ (∃ t, i = lower t) := by decide
    have xu (i : Fin 5) := (L.top i).ne
    have xz (i : Fin 5) := (L.disjoint i).1
    have wz (i : Fin 5) := (L.bottom i).ne
    have uz (i j : Fin 5) : u i ≠ z j := fun e => (L.disjoint j).2 (e ▸ L.top i)
    intro i j e
    rcases shape i with p|p|⟨s,p⟩|⟨s,p⟩ <;> rcases shape j with q|q|⟨t,q⟩|⟨t,q⟩ <;>
      rw [p,q] at e ⊢ <;> simp only [hi,lo,fx,fw] at e
    all_goals first
      | rfl
      | exact congrArg upper (L.fu e)
      | exact congrArg lower (L.fz e)
      | exact (L.xw e).elim
      | exact (L.xw e.symm).elim
      | exact (xu _ e).elim
      | exact (xu _ e.symm).elim
      | exact (xz _ e).elim
      | exact (xz _ e.symm).elim
      | exact (L.miss _ e).elim
      | exact (L.miss _ e.symm).elim
      | exact (wz _ e).elim
      | exact (wz _ e.symm).elim
      | exact (uz _ _ e).elim
      | exact (uz _ _ e.symm).elim
  exact fits_of_closed C 0 f inj (by decide) (by decide) map

end SmallMaps

namespace SmallMaps
open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} {n m a b i j : ℕ} {f : V → ℕ}

lemma every_at {p : ℕ → Bool} (h : every n p = true) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (every n p && p n) = true at h
    rw [Bool.and_eq_true_iff] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
    · exact eq ▸ h.2
    · exact ih h.1 lt

lemma read_entry {r : Entry} {rows : List Entry} (h : checkRow n rows r = true)
    (lt : a < b) (le : b < n) (e : bit r.graph a b = true) :
    (specialEdge n r.graph a b = true ∨ checkMap n r.graph a b (block r.maps a b) = true) ∧
    (n = 12 ∨ checkStep n r.graph a b (block r.steps a b) rows = true) := by
  unfold checkRow at h
  have h₁ := every_at h le
  have q := every_at h₁ lt
  simpa [e] using q

lemma Labels.ordered (L : Labels G n m f) {x y : V} (e : G.Adj x y) :
    ∃ a b, a < b ∧ b < n ∧ bit m a b = true ∧ pair a b (f x) (f y) := by
  rcases (L.inj.ne e.ne).lt_or_gt with lt|lt
  · exact ⟨_,_,lt,L.bound y,(L.adj x y).mp e,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,_,lt,L.bound x,(L.adj y x).mp e.symm,.inr ⟨rfl,rfl⟩⟩

lemma pins_iff : pins a b i j = true ↔ pair a b i j := by simp [pins,pair]

lemma exchange (n m a b i j : ℕ) : expanded n m a b i j = expanded n m b a i j := by
  have p : pins a b i j = pins b a i j := by simp [pins,Bool.or_comm]
  have q (x : ℕ) : touch m a b x = touch m b a x := by
    simp [touch,Bool.and_comm,Bool.or_comm,Bool.or_assoc]
  simp only [expanded,p,q]

lemma change_labels {k z : ℕ} (change : changeTo n m a b k z = true)
    (bound : ∀ x, f x < n+1) (inj : Function.Injective f)
    (edge : ∀ x y, G.Adj x y ↔ expanded n m a b (f x) (f y) = true) : Fits G (n+1) k := by
  unfold changeTo at change
  have line (x : V) := Bool.and_eq_true_iff.mp (every_at change (bound x))
  have cell (x y : V) := Bool.and_eq_true_iff.mp (every_at (line x).2 (bound y))
  refine ⟨fun x => nib z (f x),fun x => of_decide_eq_true (line x).1,?_,?_⟩
  · intro x y e
    have h := (cell x y).1
    exact inj (by simpa [e] using h)
  · intro x y
    rw [edge, beq_iff_eq.mp (cell x y).2]

def extend [DecidableEq V] (v : V) (n : ℕ) (f : Rest v → ℕ) (x : V) :=
  if e : x ≠ v then f ⟨x,e⟩ else n

namespace Wheel
variable {v u r s t : V} {lab : Rest v → ℕ}

lemma touched (W : Wheel G v u r s t) (S : Safe G v u r s t) (L : Labels (close G v W.ane) n m lab) (x : Rest v) :
    G.Adj v x.val ↔ touch m (lab ⟨u,W.va.ne.symm⟩) (lab ⟨s,W.vc.ne.symm⟩) (lab x) = true := by
  simp only [touch,Bool.or_eq_true_iff,Bool.and_eq_true_iff,beq_iff_eq,
    L.inj.eq_iff,← L.adj,Subtype.ext_iff]
  constructor
  · intro e
    rcases W.full e with h|h|h|h
    · exact .inl (.inl h)
    · exact .inr ⟨.inl (h ▸ W.ab.symm),.inl (h ▸ W.cb.symm)⟩
    · exact .inl (.inr h)
    · exact .inr ⟨.inl (h ▸ W.ad.symm),.inl (h ▸ W.cd.symm)⟩
  · rintro ((h|h)|⟨h,k⟩)
    · exact h ▸ W.va
    · exact h ▸ W.vc
    · exact (W.common S x.property (rev h) (rev k)).elim (fun p => p ▸ W.vb) (fun p => p ▸ W.vd)

lemma retain (W : Wheel G v u r s t) (L : Labels (close G v W.ane) n m lab) (x y : Rest v) :
    G.Adj x.val y.val ↔
      (bit m (lab x) (lab y) && !pins (lab ⟨u,W.va.ne.symm⟩) (lab ⟨s,W.vc.ne.symm⟩)
        (lab x) (lab y)) = true := by
  rw [Bool.and_eq_true_iff,← L.adj,Bool.not_eq_true',← Bool.not_eq_true,pins_iff]
  simp only [pair,L.inj.eq_iff,Subtype.ext_iff]
  have us := W.ac
  have su : ¬ G.Adj s u := fun h => W.ac h.symm
  change G.Adj x.val y.val ↔ plus G u s x.val y.val ∧ ¬diagon u s x.val y.val
  unfold plus diagon
  grind

lemma reinsert (W : Wheel G v u r s t) [DecidableEq V] (S : Safe G v u r s t)
    (L : Labels (close G v W.ane) n m lab) (x y : V) :
    G.Adj x y ↔ expanded n m (lab ⟨u,W.va.ne.symm⟩) (lab ⟨s,W.vc.ne.symm⟩)
      (extend v n lab x) (extend v n lab y) = true := by
  by_cases vx : x = v
  · subst x
    by_cases vy : y = v
    · subst y; simp [extend,expanded]
    · simpa [extend,vy,expanded,(L.bound ⟨y,vy⟩).ne] using W.touched S L ⟨y,vy⟩
  · by_cases vy : y = v
    · subst y
      rw [G.adj_comm]
      simpa [extend,vx,expanded,(L.bound ⟨x,vx⟩).ne] using W.touched S L ⟨x,vx⟩
    · simpa [extend,vx,vy,expanded,(L.bound ⟨x,vx⟩).ne,(L.bound ⟨y,vy⟩).ne] using
        W.retain L ⟨x,vx⟩ ⟨y,vy⟩

lemma back (W : Wheel G v u r s t) (S : Safe G v u r s t) (L : Labels (close G v W.ane) n m lab)
    {k z : ℕ} (e : pair a b (lab ⟨u,W.va.ne.symm⟩) (lab ⟨s,W.vc.ne.symm⟩))
    (ch : changeTo n m a b k z = true) : Fits G (n+1) k := by
  classical
  apply change_labels (f := extend v n lab) ch
  · intro x
    unfold extend
    split
    · exact Nat.lt_succ_of_lt (L.bound _)
    · exact Nat.lt_succ_self _
  · intro x y h
    unfold extend at h
    split at h <;> split at h
    · exact congrArg Subtype.val (L.inj h)
    · exact ((L.bound _).ne h).elim
    · exact ((L.bound _).ne h.symm).elim
    · grind
  · intro x y
    rw [W.reinsert S L]
    rcases e with ⟨p,q⟩|⟨p,q⟩
    · rw [p,q]
    · rw [p,q,exchange n m a b]

end Wheel

def Listed [Fintype V] (T : ℕ → List Entry) (G : SimpleGraph V) : Prop :=
  ∃ r ∈ T (Fintype.card V), Fits G (Fintype.card V) r.graph

structure Catalogue (T : ℕ → List Entry) : Prop where
  init : ∃ r ∈ T 6, r.graph = oct
  last : ∃ r ∈ T 12, r.graph = ico
  tested : ∀ n, n ≤ 12 → (T n).all (checkRow n (T (n+1))) = true

namespace Catalogue
variable {T : ℕ → List Entry}

lemma grow (H : Catalogue T) [Fintype V] [DecidableEq V] {v u r s t : V}
    (small : Fintype.card V ≤ 12) (W : Wheel G v u r s t) (S : Safe G v u r s t)
    (inT : Listed T (close G v W.ane)) : Listed T G := by
  let n := Fintype.card (Rest v)
  have card : n + 1 = Fintype.card V := rest_card v
  obtain ⟨row,mem,lab,L⟩ := inT
  have e : (close G v W.ane).Adj ⟨u,W.va.ne.symm⟩ ⟨s,W.vc.ne.symm⟩ :=
    .inr (.inl ⟨rfl,rfl⟩)
  obtain ⟨a,b,lt,le,edge,p⟩ := L.ordered e
  have test := List.all_eq_true.mp (H.tested n (by omega)) row mem
  have ok := (read_entry test lt le edge).2.resolve_left (show n ≠ 12 by omega)
  unfold checkStep at ok
  obtain ⟨len,act⟩ := Bool.and_eq_true_iff.mp ok
  have bound := of_decide_eq_true len
  unfold child at act
  rw [List.getElem?_eq_getElem bound] at act
  unfold Listed
  rw [← card]
  exact ⟨_,List.getElem_mem bound,W.back S L p act⟩

/-- Induction on the order of the graph. The list is only required
to contain both base cases and be closed under the verified expansions. -/
lemma list_all (H : Catalogue T) (k : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Core G → Fintype.card V ≤ 12 → Fintype.card V ≤ k → Listed T G := by
  classical
  induction k with
  | zero =>
    intro V inst G C _ h
    have eq := C.euler
    rw [Nat.card_eq_fintype_card (α := V)] at eq
    omega
  | succ k ih =>
    intro V inst G C small le
    rcases C.regular_or_wheel small with ⟨card,reg⟩ | ⟨v,a,b,c,d,W⟩
    · obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      obtain ⟨w,u,z,A⟩ := C.layers card reg x
      obtain ⟨r,mem,eq⟩ := H.last
      unfold Listed
      rw [card]
      exact ⟨r,mem,eq.symm ▸ (A.icosa C).2⟩
    have step {a b c d : V} (Q : Wheel G v a b c d) (S : Safe G v a b c d) : Listed T G := by
      have sz := rest_card v
      exact H.grow small Q S (ih _ _ (Q.reduced C S) (by omega) (by omega))
    rcases W.smooth_or_octa C with h|h|⟨u,uv,au,bu,cu,du⟩
    · exact step W h
    · exact step W.turn h
    · obtain ⟨card,fit⟩ := W.octa C uv au bu cu du
      obtain ⟨r,mem,eq⟩ := H.init
      unfold Listed
      rw [card]
      exact ⟨r,mem,eq.symm ▸ fit⟩

end Catalogue
end SmallMaps

namespace SmallMaps
open OMA.S_mo_334039 SimpleGraph

variable {n m a b z : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n → ℕ}

lemma puncture {x y : Fin n} {d : G.Dart} :
    (G.deleteEdges {d.edge}).Adj x y ↔ G.Adj x y ∧ ¬ pair d.fst d.snd x y := by
  simp only [deleteEdges_adj,Set.mem_singleton_iff,Dart.edge,Sym2.eq_iff,pair]

def adjust (reverse : Bool) (i : Fin 6) : Fin 6 :=
  if reverse then ![1,0,3,2,4,5] i else i

lemma adjust_valid : ∀ (t : Bool) (i j : Fin 6), compatible i.val j.val = true →
    adjust t i ≠ adjust t j ∧ (4 ≤ (adjust t i).val ∨ 4 ≤ (adjust t j).val ∨
      (adjust t i).val+2=(adjust t j).val ∨ (adjust t j).val+2=(adjust t i).val) := by decide

lemma coloring (d : G.Dart) (L : Labels G n m f) (p : pair a b (f d.fst) (f d.snd))
    (ok : checkMap n m a b z = true) :
    ∃ g : Fin n → Fin 6, g d.fst = 0 ∧ g d.snd = 1 ∧ ∀ u v, (G.deleteEdges {d.edge}).Adj u v →
      g u ≠ g v ∧ (4 ≤ (g u).val ∨ 4 ≤ (g v).val ∨ (g u).val+2=(g v).val ∨ (g v).val+2=(g u).val) := by
  unfold checkMap at ok
  obtain ⟨pinsOK,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp pinsOK
  rw [beq_iff_eq] at ha hb
  have line (x : Fin n) := Bool.and_eq_true_iff.mp (every_at all (L.bound x))
  let c (x : Fin n) : Fin 6 := ⟨nib z (f x),of_decide_eq_true (line x).1⟩
  have choose : ∃ t, adjust t (c d.fst) = 0 ∧ adjust t (c d.snd) = 1 := by
    rcases p with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨false,Fin.ext ((congrArg (nib z) l).trans ha),Fin.ext ((congrArg (nib z) r).trans hb)⟩
    · have s : c d.fst = 1 := Fin.ext ((congrArg (nib z) l).trans hb)
      have e : c d.snd = 0 := Fin.ext ((congrArg (nib z) r).trans ha)
      exact ⟨true,by rw [s]; rfl,by rw [e]; rfl⟩
  obtain ⟨t,hx,hy⟩ := choose
  refine ⟨fun x => adjust t (c x),hx,hy,?_⟩
  intro x y e
  apply adjust_valid
  obtain ⟨old,miss⟩ := puncture.mp e
  have no : ¬ pins a b (f x) (f y) = true := by
    rw [pins_iff]
    unfold pair at p ⊢
    intro h
    apply miss
    unfold pair
    rcases p with ⟨l,r⟩|⟨l,r⟩ <;> rcases h with ⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨L.inj (u.trans l.symm),L.inj (v.trans r.symm)⟩
    · exact .inr ⟨L.inj (u.trans r.symm),L.inj (v.trans l.symm)⟩
    · exact .inr ⟨L.inj (u.trans r.symm),L.inj (v.trans l.symm)⟩
    · exact .inl ⟨L.inj (u.trans l.symm),L.inj (v.trans r.symm)⟩
  have good := every_at (line x).2 (L.bound y)
  simpa only [(L.adj x y).mp old,Bool.not_true,Bool.false_or,Bool.or_eq_true_iff,
    no,false_or] using good

/- The exceptional labeled graph is checked directly for both choices
of root. Avoiding all common neighbors avoids both omitted face vertices. -/
def diamond (reverse : Bool) : Fin 10 → Fin 12 :=
  if reverse then ![1,0,4,5,7,6,8,10,11,9] else ![0,1,5,4,6,7,9,10,11,8]

instance diamondDec : DecidableRel birkhoffDiamond.Adj := fun i j => by
  unfold birkhoffDiamond
  rw [fromEdgeSet_adj]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  infer_instance

set_option maxHeartbeats 600000 in
lemma diamond_bits : ∀ t : Bool,
    (∀ i j, diamond t i = diamond t j → i = j) ∧
    (∀ i, ¬(bit special (diamond t 0).val (diamond t i).val = true ∧
      bit special (diamond t 1).val (diamond t i).val = true)) ∧
    ∀ i j, birkhoffDiamond.Adj i j → bit special (diamond t i).val (diamond t j).val = true ∧
      ¬ pair (diamond t 0) (diamond t 1) (diamond t i) (diamond t j) := by decide +kernel

lemma common_tip (r : SphereTriangulation G) (d : G.Dart) :
    G.Adj d.fst (faceNext r.rotate d).snd ∧ G.Adj d.snd (faceNext r.rotate d).snd := by
  have h : oriented r d.fst d.snd (faceNext r.rotate d).snd := ⟨d.adj,rfl⟩
  exact ⟨(spin r (spin r h)).choose.symm,(spin r h).choose⟩

lemma exceptional (r : SphereTriangulation G) (d : G.Dart) (L : Labels G n m f)
    (p : pair a b (f d.fst) (f d.snd)) (ok : specialEdge n m a b = true) :
    ∃ g : Fin 10 ↪ Fin n, g 0 = d.fst ∧ g 1 = d.snd ∧ (∀ i, g i ∈ configurationVertices r d) ∧
      ∀ i j, birkhoffDiamond.Adj i j → (G.deleteEdges {d.edge}).Adj (g i) (g j) := by
  simp only [specialEdge,Bool.and_eq_true_iff,beq_iff_eq] at ok
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := ok
  let code (x : Fin 12) : Fin 12 := ⟨f x,L.bound x⟩
  have bij : Function.Bijective code := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun _ _ eq => L.inj (congrArg Fin.val eq),rfl⟩
  let e := Equiv.ofBijective code bij
  have edge (i j : Fin 12) :
      G.Adj (e.symm i) (e.symm j) ↔ bit special i.val j.val = true := by
    rw [L.adj]
    change bit special (e (e.symm i)).val (e (e.symm j)).val = true ↔ _
    rw [e.apply_symm_apply,e.apply_symm_apply]
  have direction : ∃ t : Bool, diamond t 0 = e d.fst ∧ diamond t 1 = e d.snd := by
    rcases p with ⟨x,y⟩|⟨x,y⟩
    · exact ⟨false,Fin.ext x.symm,Fin.ext y.symm⟩
    · exact ⟨true,Fin.ext x.symm,Fin.ext y.symm⟩
  obtain ⟨t,hx,hy⟩ := direction
  obtain ⟨inj,away,arcs⟩ := diamond_bits t
  let g : Fin 10 ↪ Fin 12 :=
    ⟨fun i => e.symm (diamond t i),fun i j h => inj i j (e.symm.injective h)⟩
  have gx : g 0 = d.fst := e.symm_apply_eq.mpr hx
  have gy : g 1 = d.snd := e.symm_apply_eq.mpr hy
  refine ⟨g,gx,gy,?_,?_⟩
  · intro i
    have no (x : Fin 12) (a : G.Adj d.fst x) (b : G.Adj d.snd x) : g i ≠ x := by
      rintro rfl
      rw [← gx] at a
      rw [← gy] at b
      exact away i ⟨(edge _ _).mp a,(edge _ _).mp b⟩
    exact ⟨no _ (common_tip r d).1 (common_tip r d).2,
      no _ (common_tip r d.symm).2 (common_tip r d.symm).1⟩
  · intro i j h
    obtain ⟨a,b⟩ := arcs i j h
    apply puncture.mpr
    refine ⟨(edge _ _).mpr a,?_⟩
    rw [← gx,← gy]
    change ¬pair (e.symm (diamond t 0)) (e.symm (diamond t 1))
      (e.symm (diamond t i)) (e.symm (diamond t j))
    simpa only [pair,e.symm.injective.eq_iff] using b

end SmallMaps

namespace SmallMaps

/- The rows below were generated by repeated edge expansion, grouping
isomorphic results by traversing their triangles from a marked oriented
face. The counts for orders 6 through 12 are 1, 1, 2, 4, 10, 25 and 87.
The last row of order 12 is the icosahedron.

Each triple consists of the graph, the coloring witnesses and the
expansion witnesses. In each witness field the 56-bit blocks are in order
of increasing larger endpoint, then increasing smaller endpoint. A map
packs the vertex labels starting at the low nibble. An expansion packs
the next row index in the low byte with the relabeling above it.
No correctness or uniqueness property of the generator is assumed. -/

def table6 : List Entry := [
  ⟨0x1b02d03601b02d036,
   0x1042540000000014024500000000000000000000001345040000000014354000000000410425000000003140540000000000000000000000413450000000003410450000000043140500000000000000000000002541040000000024514000000000425410,
   0x6354210000000063452010000000000000000000003654210000000036452010000000643502100000005364210000000000000000000000346502100000005346201000000054360210000000000000000000003254610000000032456010000000342506100⟩]

def table7 : List Entry := [
  ⟨0x3905506e05303301d06e,
   0x10455040000000150445300000001540054000000000000000000000000000000000001534450000000051044530000000000000000000005140054000000000000000000000513445000000005410542000000045150420000000451540200000000000000000000000000000000000504150400000005431540000000005451040000000453514000000004535410,
   0x76543210010000425716300000006754321001000000000000000000000000000000002457163000000045276130000000000000000000005674321001000000000000000000254761300000004567231000000046573210000000463751200000000000000000000000000000000000375462100100002567431000000035742610010000265734100000002637514000⟩]

def table8 : List Entry := [
  ⟨0x7a0a90d50a60c303309d06e,
   0x10454135000000150432540000001340554100000014350145000000000000000000001345420500000000000000000000410255040000000000000000000041520054000000000000000000000000000000000051404520000000451014530000000000000000000035141054000000000000000000004513245000000000000000000000524100450000004051540200000000000000000000000000000000004502150400000054201540000000205451040000000245514000000042535410,
   0x68305724102000482175360000008547623010100068745320102000000000000000004856723100000000000000000000876543210010000000000000000067854321001000000000000000000000000000000038605724102000605832714020000000000000000057684321002000000000000000005768432100000000000000000000654782301010003058627140200000000000000000000000000000003785462100100038745620102000345872610020003547826010100038524617000⟩,
  ⟨0x710990950ee05303301d0ee,
   0x10545204000000150425040000001440224500000000000000000000000000000000000000000000000014452240000000000000000000004120442500000051240054000000000000000000000000000000000041254420000000421044250000000000000000000052140054000000000000000000004215442000000034410345000000344130450000004331440500000000000000000000000000000000002504150400000024451240000000205451040000002445214000000042254410,
   0x87654321003000786543210030004251783600100000000000000000000000000000000000000000000024517836001000000000000000004528716300100067854321003000000000000000000000000000000025487163001000458276130010000000000000000058674321003000000000000000002584761300100048567231001000486573210010004683751200100000000000000000000000000000003785462100300028567431001000375842610030002865734100100026837514001⟩]

def table9 : List Entry := [
  ⟨0xf415a1a91451860c313309d06e,
   0x1045553410000014055531400000154033415000001453034510000000000000000000135444052000000000000000000000000000000000410555134000000000000000000041530354100000514330145000000000000000000051344420500000000000000000004510335140000000000000000000541330154000000000000000000000000000000000531444250000000000000000000000000000000000405122054000000000000000000050412245000000000000000000004502120450000054021240500000000000000000000000000000000004522150400000054221540000003415551040000031455514000000134555410,
   0x8650392741000086059327140000698735402101006978534012010000000000000000897654321002000000000000000000000000000000805632914700000000000000000067984351020100689745320101000000000000000087963451200200000000000000006789345120010000000000000000687954321001000000000000000000000000000000394768152002000000000000000000000000000000378964512001000000000000000039876540210100000000000000003798465102010039785640120100000000000000000000000000000038795462100100389745620101003945872610000039547826010000359428706100⟩,
  ⟨0xe117a1891950a60c303309d16e,
   0x1044520450000014052205400000143025504000000000000000000000000000000000000000000000000000000000000015440254000000410354435000005130455340000051440554000000314450045000000000000000000041335440500000000000000000000000000000000000000000000000341520054000000000000000000000000000000000451204420000005401055240000000000000000000540155024000000000000000000054215542000000000000000000000544100450000054031550400000000000000000000000000000000024502150400000254401540000005403551040000050445514000000542255410,
   0x7386149250040098765432100700897654321007000000000000000000000000000000000000000000000000000000000037861492500400894567231005004173286590010089765432100300798654321004000000000000000046739815200100000000000000000000000000000000000000000000687954321007000000000000000000000000000000594867231005005906823417060000000000000000597684321006000000000000000059768432100100000000000000004976583210030029068534170600000000000000000000000000000038795462100700398654721004002976843510060029765834100300537614928001⟩,
  ⟨0xf115a1891151a60c303309d16e,
   0x1055420540000014035513400000153041534000001455002540000000000000000000000000000000000000000000000013445524000000410054435000000000000000000051440554000000314450045000000000000000000051304550400000000000000000000000000000000000000000000000341510354000000000000000000000000000000000451504420000004501044250000000000000000000315143054000000000000000000040515442000000000000000000003544100450000054031550400000000000000000000000000000000024505120400000254401540000002505421040000020445514000000435254410,
   0x4182375690010098765432100600984567231006004173286590010000000000000000000000000000000000000000000089765432100000418237569008000000000000000098674532010400498567231008000000000000000049856723100100000000000000000000000000000000000000000000687954321006000000000000000000000000000000218437569008004173286590080000000000000000684597231006000000000000000021734865900800000000000000004976583210080049765832100100000000000000000000000000000038795462100600298567431008003845972610060029765834100800359824617000⟩,
  ⟨0xd11311190951ee05303301d1ee,
   0x1055400540000015004550400000000000000000001544055430000000000000000000000000000000000000000000000015443554000000000000000000005100455040000051440554300000000000000000000000000000000000000000000000514435540000000000000000000054150445300000501540054000000000000000000000000000000000541534450000004551044530000000000000000000055140054000000000000000000045513445000000455410542000005445150420000054451540200000000000000000000000000000000005504150400000455431540000005005451040000054453514000000544535410,
   0x9876543210090089765432100900000000000000004251873960070000000000000000000000000000000000000000000024518739600700000000000000007896543210090045281793600700000000000000000000000000000000000000000000254817936007000000000000000045829716300700697854321009000000000000000000000000000000258497163007004859276130070000000000000000589674321009000000000000000028594761300700489567231007004986573210070049683751200700000000000000000000000000000039785462100900289567431007003795842610090029865734100700296837514007⟩]

def table10 : List Entry := [
  ⟨0x1f026125a3893152a60c303309d16e,
   0x10344510450000140554425000001540355134000015530415340000155440254000000000000000000000000000000000000000000000000000000000000000000000000000512034550400005113045534000000000000000000000000000000000000000000000000000000000000512440554000004510355134000000000000000000521440554000003114450045000000000000000000511334550400000000000000000000000000000000000000000000003551140524000000000000000000000000000000004551204420000045521005240000000000000000003541155024000000000000000000450215442000000000000000000031544100450000514331550400000000000000000000000000000000155334150400002554401540000015433551040000250445514000000442255410,
   0x482a5179360010873416a2950040482715a3960030482a5179360030873a61492500400000000000000000000000000000000000000000000000000000000000000000000000673a9148250020376a914825002000000000000000000000000000000000000000000000000000000000284a5179360010473816a2950030000000000000008a9765432100404a985672310010000000000000004a9856723100300000000000000000000000000000000000000000006a87954321002000000000000000000000000000005a948672310000473a6189250030000000000000006a845972310020000000000000005a976843210000000000000000004a9765832100104a97658321003000000000000000000000000000003a8795462100202a9856743100103a8459726100202a976583410010385a924617000⟩,
  ⟨0x1e12b435a2893051860c313309d26e,
   0x10435552040000140435214500001540332154000014530115340000000000000000000000000000000000000000000000000000000000001354412540000041055443510000000000000000004150034415000031455034510000000000000000003151444025000000000000000000000000000000004310154435000000000000000000541420554000003414150345000000000000000000431315440500000000000000000000000000000000000000000000003541110354000000000000000000000000000000004251504420000000000000000000000000000000003545120054000000000000000000450512445000000000000000000004542100450000254001240500000000000000000000000000000000504322150400002054421540000013435551040000240455514000004152534410,
   0x89506a234170203710682945a040a98765432100709a876543210080000000000000000000000000000000000000000000000000000000009a876543210030906523a47810100000000000000067a98354021060321054697a80800000000000000089a7654321009000000000000000000000000000003021654798a050000000000000008a976543210060689a74532010500000000000000046a739815200300000000000000000000000000000000000000000006987a54321007000000000000000000000000000006021354798a05000000000000000000000000000005a8769432100800000000000000037a98654021060000000000000004a976583210060621054397a808000000000000000000000000000003987a546210070389a745620105029a7684351002038a54792601010354a928617004⟩,
  ⟨0x1f023425a2a93453860c313309d06e,
   0x10354445130000150544425000001550444205000015540334150000154530345100000000000000000000000000000000000000000000000000000000000000000000000000000000000000004102054425000041205044520000000000000000003115444052000000000000000000000000000000004210555042000000000000000000541420554000003414150345000000000000000000531314550400000000000000000054410255040000000000000000003441510354000000000000000000000000000000005331415540000000000000000000000000000000003515143054000000000000000000452510445000000000000000000035514130450000455201440500000000000000000000000000000000044522150400000454221540000024405551040000240455514000001334555410,
   0x6935a70812409036917a04528030369710a4582030598602a347100059806a234170000000000000000000000000000000000000000000000000000000000000000000000000000000000000006734a9180250903764a918025090000000000000003965a70812409000000000000000000000000000005032961874a000000000000000003746a8192050306a897453201090000000000000003956a80721400000000000000000374a6189250030000000000000006a8795432100900000000000000000000000000000395a608724100000000000000000000000000000005a876943210000000000000000003a987654021030000000000000005a8674932010003a97856401203000000000000000000000000000003a8795462100903a897456201090384a52791600303845a729106030385a429706100⟩,
  ⟨0xe10b236a2893951260c303319d26e,
   0x150442204500001240545204000015450425040000000000000000000000000000000000000000000000000000000000001254402540000051044552400000000000000000005142040254000021544025400000000000000000000000000000000021405452040000000000000000004410354435000044150244520000000000000000003514420045000000000000000000441335440500000000000000000000000000000000000000000000005241040254000000000000000000000000000000004431504450000044501044250000000000000000005342140054000000000000000000443513445000000000000000000025044120450000445031440500000000000000000000000000000000254504150400002254401540000022405451040000520445514000004435534410,
   0x52a940683710b0a98765432100a09a8765432100a00000000000000000000000000000000000000000000000000000000025a940683710b098a547623010a0000000000000005a2069438170b0a89547623010a000000000000000000000000000002a5069438170b00000000000000098a547623010c052a940683710600000000000000058a947623010b00000000000000058a947623010600000000000000000000000000000000000000000006987a5432100a0000000000000000000000000000048a597623010c09a8765432100c0000000000000005a8769432100b0000000000000005a87694321006000000000000000689547a23010a04a8765932100c000000000000000000000000000003987a5462100a028a947653010b02a8769435100b0389547a26010a05387614a29006⟩,
  ⟨0x1612f214a3893151260c303319d26e,
   0x10544500450000000000000000001540345504000015430455040000000000000000000000000000000000000000000000000000000000001504405540000051044552400000514034215400005143041254000051544025400000000000000000000000000000000031455422040000000000000000005410024452000000000000000000000000000000000514420045000000000000000000041552440200000000000000000000000000000000000000000000005341140354000000000000000000000000000000005431204450000054311044530000000000000000005341143054000000000000000000540213445000000000000000000005244100450000042551440200000000000000000000000000000000024554120400005054421540000002455421040000502445514000002435534410,
   0xa98765432100d000000000000000a98765432100f09a8765432100f0000000000000000000000000000000000000000000000000000000009a8765432100d0a89674532010b04812973560a0504813792650a050a89547623010b0000000000000000000000000000089a76543210040000000000000006903a5274180e00000000000000000000000000000689a74532010b0000000000000003906a5274180e00000000000000000000000000000000000000000006987a5432100e0000000000000000000000000000048a5976230105069025a347180e00000000000000069845a723100e00000000000000048a6795320105000000000000000689547a23010b039025a647180e000000000000000000000000000003987a5462100e0389a74562010b039845a726100e0389547a26010b09813742650a04⟩,
  ⟨0x17123405a2993053c60c313309d26e,
   0x10354445130000000000000000001440555204000014450335140000155440024500000000000000000000000000000000000000000000001404555240000000000000000000000000000000004120054405000041455024500000000000000000003125540054000000000000000000000000000000005210444052000000000000000000541420554000000214450045000000000000000000521304550400000000000000000000000000000000455100324500005441330154000000000000000000000000000000004031555240000000000000000000000000000000003525140054000000000000000000452510445000000000000000000035544100450000355411240500000000000000000000000000000000525304150400005254401540000024405551040000240455514000002034555410,
   0x9a53680721411000000000000000a98765432101009a876543210110529604a38710500000000000000000000000000000000000000000005243091687a050000000000000000000000000000067a983540210c0a76983540210c0000000000000005a93680721411000000000000000000000000000009635a70812411000000000000000a89674532010c0689a74532010c0000000000000005639a7081241100000000000000000000000000000506923a47810509678a34512011000000000000000000000000000005034261978a05000000000000000000000000000005a8769432101100000000000000037a986540210c000000000000000589674a3201050576983a402105000000000000000000000000000005678a349120110389a74562010c0a28715439601005843791620a0505734861902a05⟩,
  ⟨0x1c12b135a2891151a60c303309d36e,
   0x10432550240000140425204500001540025504000000000000000000000000000000000000000000000000000000000000000000000000001454202540000041055441530000000000000000003151043514000051425002540000000000000000000000000000000000000000000000513445524000004310154435000000000000000000541420554000003414250045000000000000000000451504450200000000000000000000000000000000000000000000005241500254000000000000000000000000000000004251504420000024501044250000000000000000002505142054000000000000000000240515442000000000000000000043524100450000254031550400000000000000000000000000000000024505120400002454201540000020505421040000520445514000005434255410,
   0xa9876543210140421853796a00e09a8765432101400000000000000000000000000000000000000000000000000000000000000000000000241853796a00e0421853796a00800000000000000089a765432101304317628a59007000000000000000000000000000000000000000000089a7654321002076a43981520110000000000000008a9765432100b049a856723100e00000000000000049a856723100800000000000000000000000000000000000000000006a879543210140000000000000000000000000000036a479815201104317628a5901200000000000000059a76843210130000000000000002317648a590120000000000000004a9765832101204a97658321007000000000000000000000000000003a87954621014029a856743100e038a459726101302a976583410120269738a154002⟩,
  ⟨0x1c12a137a2891950a60c303309d36e,
   0x10455200540000140425204500001540025504000000000000000000000000000000000000000000000000000000000000000000000000001454202540000041024540250000000000000000005140025504000000000000000000000000000000000000000000000000000000000000415240452000004310454135000035150432540000351440554100003414350145000000000000000000431345420500000000000000000000000000000000000000000000005041520054000000000000000000000000000000004251404520000015451014530000000000000000001535141054000000000000000000254513245000000000000000000020544100450000504051540200000000000000000000000000000000054502150400002454201540000050205451040000250445514000005242535410,
   0xa98765432101508524917a3601009a87654321015000000000000000000000000000000000000000000000000000000000000000000000005824917a3601007638a1492500f00000000000000089a76543210150000000000000000000000000000000000000000000000000000000003678a1492500f089a456723101004317628a5900708a9765432100a07a9865432100f00000000000000046a739815200700000000000000000000000000000000000000000006a879543210150000000000000000000000000000059a4867231010059a068234171400000000000000059a76843210140000000000000005a976843210070000000000000004a9765832100a029a0685341714000000000000000000000000000003a8795462101503a9865472100f029a768435101402a9765834100a05637a14928007⟩,
  ⟨0x1e12b234a2893151260c303319d26e,
   0x10544500450000140552205400001340542054000015450425040000000000000000000000000000000000000000000000000000000000001534405540000051044552400000000000000000004152050245000031544002450000000000000000000000000000000051403455040000000000000000004510314435000000000000000000000000000000003514420045000000000000000000541302550400000000000000000000000000000000000000000000005241040254000000000000000000000000000000004131534450000054311044530000000000000000005342140054000000000000000000450213554000000000000000000025044120450000042551440200000000000000000000000000000000254504150400002054421540000002425451040000520445514000005434255410,
   0x52a940683710604812973560a050a98765432101209a8765432100e0000000000000000000000000000000000000000000000000000000009a87654321001098a547623010e000000000000000418732965a0050a8954762301120000000000000000000000000000098a547623010100000000000000098a547623011700000000000000000000000000000689a74532011600000000000000058a947623010500000000000000000000000000000000000000000006987a543210120000000000000000000000000000048a597623011709a876543210170000000000000005a876943210160000000000000005a87694321005000000000000000689547a23011204a87659321017000000000000000000000000000003987a546210120389a745620116039845a72610160389547a2601120358a924617003⟩,
  ⟨0x1912512311190953ee05303301d3ee,
   0x10552400540000150254005400000000000000000000000000000000144220442500000000000000000000000000000000000000000000001442254420000000000000000000512004550400000000000000000041244022450000000000000000000000000000000000000000000000412445224000000000000000000052100455040000421440224500000000000000000000000000000000000000000000004214452240000000000000000000244120442500002501540054000000000000000000000000000000002441254420000024421044250000000000000000002055140054000000000000000000244215442000004334410345000043344130450000344331440500000000000000000000000000000000205504150400004224451240000025005451040000422445214000002442254410,
   0xa98765432101809a87654321018000000000000000000000000000004251837a6901500000000000000000000000000000000000000000002451837a6901500000000000000089a765432101800000000000000045281a7396015000000000000000000000000000000000000000000025481a73960150000000000000007a8965432101804582a1793601500000000000000000000000000000000000000000002584a17936015000000000000000485a297163015069a785432101800000000000000000000000000000285a497163015048a59276130150000000000000005a8967432101800000000000000028a594761301504a8956723101504a98657321015049a68375120150000000000000000000000000000039a785462101802a895674310150397a58426101802a98657341015029a6837514015⟩]

def table11 : List Entry := [
  ⟨0x3d056163445a6893055860c313309d26e,
   0x10554442205000150532415340001350514235400015440055204000000000000000001454520245000000000000000000000000000000000000000000000000000000000000410355544130000000000000000051440325504000314450115340000000000000000000000000000000000000000000000000000000000051424505240000000000000000000000000000000034141053415000431255044510000000000000000034115544052000000000000000000000000000000045210455042000000000000000004521340554100031414350145000000000000000003511444550200000000000000000000000000000000000000000000035441110354000000000000000000000000000000054241505420000000000000000000000000000000013535141054000000000000000002454510245000000000000000000425504120450005434011240500000000000000000000000000000001535314150400025454201540000254403551040000242455514000004242555410,
   0x4829715b3a6004a506923b478106a529604b3871064817923b56a00400000000000000ab98765432100700000000000000000000000000000000000000000000000000000000ba98765432100500000000000000ab9876543210026ba7893451200300000000000000000000000000000000000000000000000000000000387b416a29500000000000000000000000000000006b7a9835402101ab76983540210600000000000000b428715a3960050000000000000000000000000000ba67893451200500000000000000ab8967453201066b89a74532010100000000000000b417823a5690050000000000000000000000000000000000000000006b987a5432100300000000000000000000000000003814b72a65900000000000000000000000000000003ba78964512003000000000000003b7a9865402101000000000000004ba976583210044b679a3851200400000000000000000000000000003b987a546210033b89a745620101a428715b3960023a9b45682710003a54b928617000⟩,
  ⟨0x3e04614b254a6897151260c303319d26e,
   0x10354450045000150544522400001550440554000015540425502000144530544050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041250542204000412050422540000000000000000000000000000000000000000000000000000000000051204405540000521044552400000000000000000042150052245000351544025400000000000000000000000000000000521404522050000000000000000045510025542000000000000000000000000000000031514420045000000000000000005441305440500000000000000000000000000000000000000000000053341140354000000000000000000000000000000054431204450000544311044530000000000000000053341143054000000000000000005440213445000000000000000000205044120450002445051440200000000000000000000000000000000224554120400025054421540000022455421040005220445514000004452534410,
   0x6a39b705824109952ab40683711048b12973560a11a5b2069438170f4928b517a3600d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006738ba1492500b3768ba1492500b000000000000000000000000000000000000000000000000000000003a69b7058241099b8a547623011000000000000000ba89547623010eab8954762301080000000000000000000000000000b529a40683710e00000000000000a0325614b8970f00000000000000000000000000006b89a745320109000000000000004ba8956723100d0000000000000000000000000000000000000000006b987a5432100b00000000000000000000000000004b8a597623010165b029a347180c000000000000005ba8769432100a000000000000005ba87694321004000000000000006b89547a23010835b029a647180c00000000000000000000000000003b987a5462100b3b89a7456201092ba8769435100a3b89547a2601085738b614a29004⟩,
  ⟨0x3b05c162165a2895154a60c303309d36e,
   0x10542355134000140524301450001430554435100000000000000000145500445020001534250025400000000000000000000000000000000000000000000000000000000000410355113540004130415234500051340135514000000000000000000000000000000000000000000000000000000000000000000000000041554202540000000000000000000000000000000045120055204000000000000000000000000000000000000000000000000000000000005410242554000054110344135000000000000000004521450524000043114350145000000000000000005421304420500000000000000000000000000000000000000000000025041500254000000000000000000000000000000004551244520000415541015430000000000000000051335141054000000000000000005244513245000000000000000000341524100450005314131550400000000000000000000000000000002054505120400042554201540000052205451040000522445514000005442255410,
   0x4812735b69a0154812735b69a00b8412735b69a010000000000000004852b917a360178763ba1492501800000000000000000000000000000000000000000000000000000000ba9876543210134825719b3a60169ab8765432101400000000000000000000000000000000000000000000000000000000000000000000005482b917a3600200000000000000000000000000008a9b7654321013000000000000000000000000000000000000000000000000000000002814735b69a00b4713826b5a9012000000000000008ba976543210104b9a8567231012000000000000004b9a85672310160000000000000000000000000000000000000000006ab8795432101400000000000000000000000000002713846b5a90124763ba18925017000000000000003452a817b69013000000000000005ba97684321003000000000000004ba9765832100b4ba9765832101500000000000000000000000000003ab879546210142b9a85674310126452a817b390132ba9765834100b3895ba24617002⟩,
  ⟨0x3e04614b455a6897051860c313309d26e,
   0x10354441135000140455224500001340455534100015540332154000154530115340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041050542204000512430055240000000000000000000000000000000000000000000000000000000000031154432540000421055544200000000000000000042150034415000341455024500000000000000000050134451045000000000000000000000000000000045510034452000000000000000005441330554100050414250045000000000000000005431315440500000000000000000000000000000000000000000000035541110354000000000000000000000000000000035151444520000000000000000000000000000000043505142054000000000000000004550212445000000000000000000044522100450002454001240500000000000000000000000000000002004555120400025054421540000133455521040003551443514000042135554410,
   0x4285019a3b670f5249018a3b6716842a715b39600e52810943a76b0242910583a76b0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab9876543210179ba87654321017000000000000000000000000000000000000000000000000000000008245019a3b670f314702865ba904000000000000007b689a345120199245018a3b6717000000000000004738b619a25006000000000000000000000000000030a21654798b06000000000000008ba9765432100f7ba9865432100d00000000000000b734a6189250050000000000000000000000000000000000000000006b987a5432101500000000000000000000000000003418a72b65900500000000000000000000000000005ba87694321016000000000000003b689a74512004000000000000004ba9765832100fa24501893b671700000000000000000000000000003b987a546210153ba9865472100d3854b927a160023529a40b86710e3945b82a706106⟩,
  ⟨0x3f046149254a6896155260c303319d26e,
   0x10454452205000140455422500001550443554000015540345504000155430455040001553440554000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051240345504000512430455040000000000000000000000000000000000000000000000000000000000051204405540000521044355400000000000000000000000000000000521344055400000000000000000000000000000000521400455040000000000000000045510315534000000000000000000000000000000050314410345000000000000000005441302440500000000000000000000000000000000000000000000053041140354000000000000000000000000000000054431204450000455021055240000000000000000053041143054000000000000000005440213445000000000000000000503144130450005442031440500000000000000000000000000000000254554120400005254451240000025455421040000525445214000045352254410,
   0x31648702b59a1131467820b5a911ba89674532010eba98765432100eba98456723100eba89547623010e000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab9876543210189ba876543210180000000000000000000000000000000000000000000000000000000061348702b59a11ab89674532011800000000000000000000000000009b8a6745320118000000000000000000000000000061437820b5a91100000000000000a0536921b4781600000000000000000000000000006b89a745320110000000000000004ba895672310060000000000000000000000000000000000000000006b987a5432101000000000000000000000000000004b8a5976230106a03521694b8716000000000000006b9845a7231010000000000000004b8a6795320106000000000000006b89547a2301104ba8765932100600000000000000000000000000003b987a546210103b89a7456201103b9845a72610103b89547a260110385ab924617007⟩,
  ⟨0x3e153469254a4896053060c323319d46e,
   0x10453454205000140455200540001540533215400014540325504000145450225040000000000000000000000000000000000000000000000000000000000013534415540000410503544250000000000000000000000000000000415310344150005141330445100000000000000000413155440520000000000000000000000000000000541042355400000000000000000000000000000000541342055400000000000000000000000000000000531401455040000000000000000043510114435000000000000000000000000000000034514110345000000000000000005041322550400000000000000000000000000000000000000000000054041220054000000000000000000000000000000042051554420000000000000000000000000000000054042120054000000000000000004520510445000000000000000000045242100450000545221440500000000000000000000000000000000454522150400040535221540000135435451040005313445514000041352554410,
   0xba98765432100cba987654321011ba987654321024ba98765432101dab98765432102100000000000000000000000000000000000000000000000000000000ab987654321006a069523b478112000000000000000000000000000060a9523b47811b9ba8765432101e000000000000009ab876543210220000000000000000000000000000b89a67453201230000000000000000000000000000a89b67453201200000000000000000000000000000a89b674532010d00000000000000506a923b47811c0000000000000000000000000000689ab74532011a000000000000007a98b65432101f0000000000000000000000000000000000000000006a987b5432101d0000000000000000000000000000206a953b47811c00000000000000000000000000005b9876a43210210000000000000030a9526b47811b00000000000000589b674a3201204ba8765932101e00000000000000000000000000003a987b5462101d389ab74562011a39b845a726100a38b9547a2601123a459b8261070e⟩,
  ⟨0x2e15b429274a4896053060c323319d46e,
   0x10245540254000000000000000001420550225400015040342154000150450402540000000000000000000000000000000000000000000000000000000000015045442250000310455403540004140553445000000000000000000414500544050004143550445000000000000000000313455400540000000000000000000000000000000541042355400000000000000000000000000000000241540002450000000000000000000000000000000251400452040000000000000000045410014435000000000000000000000000000000034314150345000000000000000004541302440500000000000000000000000000000000000000000000035041140354000000000000000000000000000000040451554420000000000000000000000000000000035045140054000000000000000004540510445000000000000000000043542100450004542001440500000000000000000000000000000005054324150400024054551240000152433451040002420455514000040452554410,
   0x9a5206b438170b00000000000000250314968a7b10ba987654321026ab98765432102700000000000000000000000000000000000000000000000000000000ab98765432100f32160547a8b921ba98765432101100000000000000ab9876543210256ab7895340121e00000000000000a20314568b790f00000000000000000000000000003206145b8a792600000000000000000000000000006203145b8a7926000000000000000000000000000062130547a8b92100000000000000302416597a8b1e0000000000000000000000000000689ab745320121000000000000007a98b6543210190000000000000000000000000000000000000000006a987b543210260000000000000000000000000000602413597a8b1e00000000000000000000000000005b9876a4321027000000000000005b9876a432102500000000000000b20314568a79263ab7895640121e00000000000000000000000000003a987b54621026389ab7456201212ab87694351010987314b62a050b587314b62a0911⟩,
  ⟨0x2c15a12b475a4893051860c313309d66e,
   0x10545220054000000000000000001450422204500015040225504000000000000000000000000000000000000000000000000000000000000000000000000014054222540000510415554130005140455514300000000000000000314510335140000000000000000000000000000000000000000000000000000000000041352444520000541045553410000000000000000024150034415000351453034510000000000000000043150444025000000000000000000000000000000043510444135000000000000000003541430554100034514330145000000000000000004351344420500000000000000000000000000000000000000000000050541220054000000000000000000000000000000042051444520000000000000000000000000000000025405122054000000000000000002450512445000000000000000000404522100450002054021240500000000000000000000000000000000504522150400024054221540000513405551040005240455514000052042555410,
   0xba9876543210290000000000000037120645b9a823ab987654321029000000000000000000000000000000000000000000000000000000000000000000000073120645b9a82389b506a234171436710a82945b18000000000000006ba7893451202a000000000000000000000000000000000000000000000000000000009ab876543210158314762ba590080000000000000043120685b9a72635210946b7a82a000000000000008a9b765432102b0000000000000000000000000000ba678934512028000000000000008ba976543210267ba986543210230000000000000046ab73981520150000000000000000000000000000000000000000006b987a5432102900000000000000000000000000009a678b3451202800000000000000000000000000003ba7896451202a0000000000000083120645b9a726000000000000004ba9765832102665210943b7a82a00000000000000000000000000003b987a546210293ba9865472102329ba76843510142a9b76583410083954ba28617018⟩,
  ⟨0x3c15216b455a4893051860c313309d66e,
   0x10453211534000140432514350001340415234500013540112354000000000000000000000000000000000000000000000000000000000000000000000000015454202540000410504442050000000000000000000000000000000314510335140000000000000000000000000000000000000000000000000000000000041505444250000451054443510000000000000000034141053415000341455034510000000000000000043150444025000000000000000000000000000000040510444135000000000000000003541430554100031414350145000000000000000004051344420500000000000000000000000000000000000000000000031541330154000000000000000000000000000000045051444520000000000000000000000000000000025405122054000000000000000002454510245000000000000000000204542100450002454001240500000000000000000000000000000002504522150400025454201540000513405551040005240455514000054042555410,
   0xba98765432102a36710a82945b1836a01792854b18ba67893451202a0000000000000000000000000000000000000000000000000000000000000000000000ab9876543210164128735b69a01b00000000000000000000000000009ab8765432102a000000000000000000000000000000000000000000000000000000002148735b69a01b8137426b5a9009000000000000007b689a345120208b679a34512027000000000000004637ba1892501700000000000000000000000000004137826b5a901b000000000000008ba976543210277ba986543210200000000000000046ab73981520170000000000000000000000000000000000000000009a678b3451202a00000000000000000000000000002137846b5a901b00000000000000000000000000005ab8769432102a000000000000003b689a74512020000000000000004ba976583210274b679a3851202700000000000000000000000000005a678b3491202a3ba9865472102029ba76843510132a9b76583410102a67b938514010⟩,
  ⟨0x3b04e143465a2897055860c313309d26e,
   0x10445552204000130514442050001430554415300000000000000000145500344150001344550025400000000000000000000000000000000000000000000000000000000000000000000000004130455514300031440555204000514450225040000000000000000000000000000000000000000000000000000000000051334415540000000000000000000000000000000042150034415000401255044520000000000000000050125444052000000000000000000000000000000054410035542000000000000000004521400554200054415030542000000000000000003511444550200000000000000000000000000000000000000000000005441220054000000000000000000000000000000054431215540000000000000000000000000000000053445120054000000000000000005433511445000000000000000000315544100450005244001550400000000000000000000000000000005244502150400054435211540000204425551040001533445514000014335554410,
   0x31640a72985b178734b619a2502c367a18b045290f000000000000004819732b65a00159a806b2341703000000000000000000000000000000000000000000000000000000000000000000000031740682a95b06ab98765432102b3764ba18925017000000000000000000000000000000000000000000000000000000003874b619a2500600000000000000000000000000004958ba2761302c8954ba2761302c000000000000004738b619a2502c00000000000000000000000000006509a32b74812200000000000000302a14568b790f6b89a7453201220000000000000032540a91687b060000000000000000000000000000000000000000006b987a5432102b00000000000000000000000000003509a62b74812200000000000000000000000000005ba87694321003000000000000003b7a986540210f000000000000004ba9765832100132540981a76b1700000000000000000000000000003b987a5462102b3b89a7456201223854b927a16017352a940b86710f3954ba28617006⟩,
  ⟨0x2c14a10b276a4893951260c303319d66e,
   0x10045540054000000000000000001550440554300015540045504000000000000000000000000000000000000000000000000000000000000000000000000015534405540000000000000000005150440554300000000000000000515400455040000000000000000000000000000000000000000000000000000000000051534405540000251044552400000000000000000005145040254000201544002450000000000000000000000000000000501405452040000000000000000054410504452000454150244520000000000000000045515400542000000000000000004551542450200000000000000000000000000000000000000000000050041540054000000000000000000000000000000054431504450000244501044250000000000000000005345140054000000000000000004543513445000000000000000000203544100450002445031440500000000000000000000000000000000554504150400045535401540000502405451040002520445514000054434535410,
   0xba9876543210310000000000000095284a17b3602fab987654321031000000000000000000000000000000000000000000000000000000000000000000000059284a17b3602f00000000000000452b8917a3602e000000000000009ab8765432103100000000000000000000000000000000000000000000000000000000254b8917a3602eba98765432102d000000000000005ab206943817308a9b765432102d00000000000000000000000000002ab50694381730000000000000009ab8456723102f5ba206943817260000000000000049ab856723102e0000000000000056320b14a897260000000000000000000000000000000000000000006b987a5432103100000000000000000000000000005ab8496723102f9ba87654321032000000000000005ab87694321030000000000000005ba87694321026000000000000004a9b765832102d4ba8765932103200000000000000000000000000003b987a5462103129ab856743102e2ab876943510302a9b765834102d56387b14a29026⟩,
  ⟨0x2c15b129274a4892153260c303319d66e,
   0x10545542204000000000000000001420425204500015240045504000000000000000000000000000000000000000000000000000000000000000000000000014254202540000510425400540004140553445300000000000000000515400455040005153440554300000000000000000000000000000000000000000000051534435540000241042520450000000000000000000000000000000241542025400000000000000000000000000000000251400455040000000000000000043410154435000000000000000000000000000000034314250045000000000000000004341315440500000000000000000000000000000000000000000000050241540054000000000000000000000000000000054131534450000545041055430000000000000000005045140054000000000000000005450413554000000000000000000545045150420000452551440200000000000000000000000000000002054524150400024254201540000505405451040005450453514000054534535410,
   0xba98765432103000000000000000421b853796a034ab9876543210300000000000000000000000000000000000000000000000000000000000000000000000241b853796a034ba98765432103742189537a6b021000000000000009ab8765432103643187629b5a01d0000000000000000000000000000000000000000009ab87654321010ab89674532012e00000000000000000000000000009b8a674532012e00000000000000000000000000008a9b7654321037000000000000009ab84567231035000000000000000000000000000049ab8567231034000000000000004ab895672310210000000000000000000000000000000000000000006b987a5432103000000000000000000000000000005ab84967231035431b7628a59033000000000000005ab8769432103600000000000000231b7648a59033000000000000004a9b76583210334ba8765932101d00000000000000000000000000003b987a5462103029ab856743103439b845a72610362a9b765834103393187624a5b010⟩,
  ⟨0xe11342b256a4897853060c323319d46e,
   0x1020445224500010240545204000145450225040000000000000000000000000000000000000000000000000000000000010254452240000010544503450000000000000000000000000000000414500544050004140550445000000000000000000013544500450000000000000000000000000000000531044551430000000000000000055142040254000051544002450000000000000000000000000000000241405552040000000000000000041410354435000454150044520000000000000000031314450345000000000000000004041555440200000000000000000000000000000000000000000000055241040254000000000000000000000000000000055131444250000000000000000000000000000000055342140054000000000000000004543510445000000000000000000053544100450004545001440500000000000000000000000000000002254504150400020254451240000242405551040005313445514000040435554410,
   0x635ab709824135ba987654321032ab98765432103200000000000000000000000000000000000000000000000000000000365ab709824135a35b670982413a0000000000000000000000000000ab9876543210399ba876543210390000000000000053ab670982413a0000000000000000000000000000b89a674532012f000000000000005b9206a438171da89b674532013a000000000000000000000000000053420619b8a71d00000000000000ba9876543210385a6029b347181e00000000000000689ab7453201350000000000000054302916a7b81e0000000000000000000000000000000000000000006a987b5432103200000000000000000000000000006a987b5432103800000000000000000000000000005b9876a432101d000000000000005a6789b340121e00000000000000589b674a32013a4ba8765932103900000000000000000000000000003a987b54621032389ab74562013553487619b2a01db89217453a062f54378916a0b21e⟩,
  ⟨0x3604614f214a7897151260c303319d26e,
   0x10524420045000150544522400000000000000000014420504452000144050244520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041240542054000412450402540000000000000000000000000000000000000000000000000000000000051024425540000521044552400004214054205400042145040254000521544025400000000000000000000000000000000401455422040000000000000000024410504452000000000000000000000000000000020514420045000000000000000000441552440200000000000000000000000000000000000000000000043341540054000000000000000000000000000000034431504450000344051044530000000000000000043345140054000000000000000003440513445000000000000000000205244100450000442551440200000000000000000000000000000004024554120400025054421540000402455421040002502445514000004435534410,
   0x6a39b705824137a639b7058241370000000000000063709a12b4583b36709a12b4583b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006738ba1492503b3768ba1492503b000000000000000000000000000000000000000000000000000000003a69b705824137ab89674532013748b12973560a1148b13792650a11ab895476230137000000000000000000000000000043618702b59a110000000000000069b03a5274183b00000000000000000000000000006b89a7453201370000000000000039b06a5274183b0000000000000000000000000000000000000000006b987a5432103b00000000000000000000000000004b8a597623011169b025a347183b000000000000006b9845a723103b000000000000004b8a6795320111000000000000006b89547a23013739b025a647183b00000000000000000000000000003b987a5462103b3b89a7456201373b9845a726103b3b89547a260137463ab705829111⟩,
  ⟨0x3c15216b254a4893151260c303319d66e,
   0x10435521054000150452400540001340552205400013540145504000000000000000000000000000000000000000000000000000000000000000000000000015354412540000410524500450000000000000000000000000000000514200255040000000000000000000000000000000000000000000000000000000000041502405540000451024355400000000000000000035145040254000431524002450000000000000000000000000000000531405452040000000000000000041510314435000000000000000000000000000000031514420045000000000000000005241302550400000000000000000000000000000000000000000000052041540054000000000000000000000000000000045051254420000154351044530000000000000000015345140054000000000000000002540513445000000000000000000205044120450005042051440200000000000000000000000000000000254504150400025054421540000502405451040005202445514000052434535410,
   0xba987654321041ba98765432101b5ab02963471823ab98765432103f0000000000000000000000000000000000000000000000000000000000000000000000ab987654321012ba98765432103b00000000000000000000000000009ab87654321041000000000000000000000000000000000000000000000000000000009ab8765432103bba98765432103400000000000000b9a8456723101ca8b9547623013300000000000000000000000000008a9b7654321010000000000000009ab8456723103d000000000000000000000000000049ab856723103c000000000000004ab895672310230000000000000000000000000000000000000000006b987a5432103f00000000000000000000000000005ab8496723103d9ba87654321040000000000000005ab8769432103e000000000000005ba8769432101a0000000000000068b9547a2301334ba8765932104000000000000000000000000000003b987a5462103f29ab856743103c39b845a726103e38b9547a2601333958ba24617016⟩,
  ⟨0x3415216f214a5893151260c303319d66e,
   0x10425520054000140542500450000000000000000015420025504000000000000000000000000000000000000000000000000000000000000000000000000014504205540000410524500450000000000000000000000000000000514200255040000000000000000000000000000000000000000000000000000000000041502405540000351044553410005314054205400035145040254000351544035410000000000000000000000000000000531435452040000000000000000050410504452000000000000000000000000000000020514420045000000000000000000541505440200000000000000000000000000000000000000000000051341540054000000000000000000000000000000052431504450000154051044530000000000000000015345140054000000000000000002540513445000000000000000000205244100450005045051440200000000000000000000000000000000524504150400025054421540000502405451040002502445514000052452534410,
   0xba987654321043ba98765432104200000000000000ab9876543210430000000000000000000000000000000000000000000000000000000000000000000000ab987654321042b9a8456723104200000000000000000000000000009ab8765432104300000000000000000000000000000000000000000000000000000000a9b84567231042ba98765432102e5ab029634718235ba03692741823b9a8456723102e00000000000000000000000000008a9b7654321018000000000000006b903a5274184100000000000000000000000000007a98b65432102e000000000000003b906a527418410000000000000000000000000000000000000000006b987a5432104100000000000000000000000000005ab8496723102369b025a34718410000000000000069b845a7231041000000000000005ba876943210230000000000000079a8456b23102e39b025a647184100000000000000000000000000003b987a546210413a98b65472102e39b845a726104139a8456b27102e8a903652741b18⟩,
  ⟨0x25153123405a4993057c60c313309d66e,
   0x10225540054000000000000000000000000000000015220045504000000000000000001455400024500000000000000000000000000000000000000000000014004555240000510514445130000000000000000000000000000000514410355140005144230552400000000000000000000000000000000000000000000051352444520000000000000000000000000000000024120054405000241455024500000000000000000013125540054000000000000000000000000000000050510444052000000000000000002541420554000020214450045000000000000000001521304550400000000000000000000000000000005244150325400051441530154000000000000000000000000000000052531444250000000000000000000000000000000013525140054000000000000000002452510445000000000000000000345542100450003455401240500000000000000000000000000000001525304150400025254401540000513205451040002430455514000024034555410,
   0xba9876543210460000000000000000000000000000ab98765432104600000000000000736b41a8295042000000000000000000000000000000000000000000376b41a82950429ab5368072144500000000000000000000000000009ab876543210454217b53896a0280000000000000000000000000000000000000000003674ba1892502800000000000000000000000000007b689a3451202f8b679a3451202f000000000000005ab9368072144500000000000000000000000000009a635b70812445000000000000008ba9765432102f7ba9865432102f000000000000005a639b708124450000000000000000000000000000425b71983a60289a678b34512045000000000000000000000000000036ab479815202800000000000000000000000000005ab87694321045000000000000003b689a7451202f000000000000004ba976583210234b679a3851202300000000000000000000000000005a678b349120453ba9865472102f38ab45972610444ba536907218234b635a70912823⟩,
  ⟨0x35152163405a4993055c60c313309d66e,
   0x10525240054000150132455340000000000000000015320145504000000000000000001355440024500000000000000000000000000000000000000000000014304555420000410204542050000000000000000000000000000000514420055240000000000000000000000000000000000000000000000000000000000041525404250000000000000000000000000000000034131054415000431255044510000000000000000054120544052000000000000000000000000000000050210444052000000000000000002541420554000020414250045000000000000000001531314550400000000000000000000000000000004055140324500050441530154000000000000000000000000000000045031455240000000000000000000000000000000013525140054000000000000000002452510445000000000000000000315544100450003455401240500000000000000000000000000000001535314150400052054421540000513205451040004530245514000024034555410,
   0xba98765432104a4217b53896a02800000000000000ab98765432104500000000000000425971a83b6020000000000000000000000000000000000000000000376b41a8295012713892645ba04700000000000000000000000000009ab8765432104a00000000000000000000000000000000000000000000000000000000317892645ba04700000000000000000000000000007b689a345120478b679a34512035000000000000004637ba189250280000000000000000000000000000ba678934512049000000000000008ba9765432103a7ba9865432103a000000000000008a67b9345120490000000000000000000000000000413792685ba01a6b987a5432104800000000000000000000000000003124b75869a01c00000000000000000000000000005ab8769432104a000000000000003b689a74512047000000000000004ba976583210204b679a3851201a00000000000000000000000000003b987a546210483ba9865472103aa25871943b604539ab45682710123954ba2861701c⟩,
  ⟨0x2c15a12b274a4893151260c303319d66e,
   0x10245540054000000000000000001420405224500015240045504000000000000000000000000000000000000000000000000000000000000000000000000014254502240000510425400540004140550445300000000000000000515400455040000000000000000000000000000000000000000000000000000000000051534405540000541045351430000000000000000004154050245000431524002450000000000000000000000000000000251403455040000000000000000043410154435000000000000000000000000000000034314150345000000000000000004541505440200000000000000000000000000000000000000000000052041540054000000000000000000000000000000045431204450000454051044530000000000000000005345140054000000000000000005450413554000000000000000000413524100450004045051440200000000000000000000000000000000254504150400024254501240000502405451040002520445514000042452534410,
   0xba98765432104d0000000000000073148629b5a03dab98765432104d000000000000000000000000000000000000000000000000000000000000000000000037148629b5a03d5ba20694381726ba98765432101b000000000000009ab8765432103f000000000000000000000000000000000000000000000000000000009ab8765432100bba9876543210330000000000000043187629b5a01d8a9b765432104b00000000000000000000000000008a9b7654321008000000000000009ab8456723104700000000000000000000000000007a98b65432103c000000000000004ab895672310200000000000000000000000000000000000000000006b987a5432104d00000000000000000000000000005ab849672310479ba8765432104e000000000000005ab8769432104c000000000000005ba8769432101d000000000000004a9b765832104b4ba8765932104e00000000000000000000000000003b987a5462104d3a98b65472103c2ab8769435104c2a9b765834104b3958ba24617017⟩,
  ⟨0x3914c143165a2891155a60c303309d76e,
   0x10342155314000130512435140001550204552400000000000000000000000000000001554020552400000000000000000000000000000000000000000000015442255420000000000000000004100445204500051240502254000000000000000000000000000000000000000000000000000000000000000000000000041554402540000000000000000000000000000000052105042254000401544002450000000000000000000000000000000000000000000004510445524000034110344135000000000000000004551440554000043014450045000000000000000003551304550400000000000000000000000000000000000000000000053241500254000000000000000000000000000000024551244520000204421004250000000000000000052305142054000000000000000002544215542000000000000000000403544100450003554031550400000000000000000000000000000000224505120400042554401540000022505421040004520445514000025442255410,
   0xba98765432104fba89456723104f421573986ba02a000000000000000000000000000042518937b6a02a0000000000000000000000000000000000000000002451a837b6901300000000000000412385679ab03f9ab8765432104f0000000000000000000000000000000000000000000000000000000000000000000000214385679ab03f00000000000000000000000000009a8b456723104f41327658a9b03f00000000000000000000000000000000000000000021347658a9b03f7a6b439815204a000000000000008ba976543210364b9a856723103f000000000000004a6b739815202a0000000000000000000000000000000000000000006ab8795432104f00000000000000000000000000003a6b479815204a7ab6893451204a000000000000006a8b459723104f000000000000003ab6897451204a000000000000004ba9765832103f4ab6893751202a00000000000000000000000000003ab8795462104f2b9a856743103f3a8b459726104f2ba9765834103f29b6a837514013⟩,
  ⟨0x3814c14b175a2891151a60c303309d76e,
   0x10545200524000150402550240001440205442500000000000000000000000000000000000000000000000000000000000000000000000000000000000000014452504420000000000000000004120445204500051240055204000000000000000000000000000000000000000000000000000000000000000000000000041254402540000521055420540000000000000000031153041534000501455002540000000000000000000000000000000000000000000004513445524000034410054435000000000000000004551440554000043314450045000000000000000003551304550400000000000000000000000000000000000000000000005241500254000000000000000000000000000000024451504420000044501044250000000000000000053315143054000000000000000005440515442000000000000000000403544100450000554031550400000000000000000000000000000005024505120400042254401540000022505421040004520445514000054435254410,
   0xba987654321050ab98765432105042518937b6a04100000000000000000000000000000000000000000000000000000000000000000000000000000000000024518937b6a0410000000000000071324658a9b0459ab87654321050000000000000000000000000000000000000000000000000000000000000000000000031724658a9b04542518937b6a02a000000000000008b9a765432104f43617a28b590290000000000000000000000000000000000000000008b9a76543210147a6b4398152045000000000000008ba976543210304b9a8567231041000000000000004b9a856723102a0000000000000000000000000000000000000000006ab8795432105000000000000000000000000000003a6b479815204543617a28b5904d000000000000005b9a768432104f0000000000000023617a48b5904d000000000000004ba9765832104d4ba9765832102900000000000000000000000000003ab879546210502b9a85674310412b9a768435104f2ba9765834104d296b738a154014⟩,
  ⟨0x3814c14a177a2891950a60c303309d76e,
   0x10545022504000150425200540001440225442500000000000000000000000000000000000000000000000000000000000000000000000000000000000000014452204420000000000000000004120445204500051240025504000000000000000000000000000000000000000000000000000000000000000000000000041254402540000421044520450000000000000000052140025504000000000000000000000000000000000000000000000000000000000004215440254000034410354435000355130455340004551440554000043314450045000000000000000003441335440500000000000000000000000000000000000000000000025041520054000000000000000000000000000000024451204420000055401055240000000000000000005540155024000000000000000002554215542000000000000000000400544100450000554031550400000000000000000000000000000002054502150400042254401540000055403551040004550445514000025542255410,
   0xba987654321051ab98765432105185924b17a3604600000000000000000000000000000000000000000000000000000000000000000000000000000000000058924b17a3604600000000000000ba9876543210449ab8765432105100000000000000000000000000000000000000000000000000000000000000000000009ab8765432104476a38b14925043000000000000008b9a76543210510000000000000000000000000000000000000000000000000000000036a78b149250438b9a456723104643617a28b590298ba976543210317ba98654321043000000000000004a6b73981520290000000000000000000000000000000000000000006ab8795432105100000000000000000000000000005b9a48672310465b9a0682341750000000000000005b9a7684321050000000000000005ba97684321029000000000000004ba976583210312b9a068534175000000000000000000000000000003ab879546210513ba986547210432b9a76843510502ba9765834103156a37b14928029⟩,
  ⟨0x3c153169254a4892153260c303319d66e,
   0x10435521054000150452400540001340551235400013540545204000000000000000000000000000000000000000000000000000000000000000000000000014534205540000510425400540000000000000000000000000000000315450425040003141550325400000000000000000000000000000000000000000000041502435540000531044553410000000000000000000000000000000351544035410000000000000000000000000000000351410455040000000000000000041510344135000000000000000000000000000000031514430145000000000000000005241305520400000000000000000000000000000000000000000000052041540054000000000000000000000000000000045051244520000045421004250000000000000000025045140054000000000000000005404215542000000000000000000135344110450002545031250400000000000000000000000000000002054524150400025054421540000205405451040005202445514000054342255410,
   0xba98765432103e42189537a6b021ba98765432101cab98765432104c0000000000000000000000000000000000000000000000000000000000000000000000ab98765432100a412873596ab0210000000000000000000000000000a9b8456723104cb9a8456723101c000000000000000000000000000000000000000000a9b8456723100aab89674532013c0000000000000000000000000000a8b9547623013c00000000000000000000000000008a9b7654321009000000000000009ab84567231053000000000000000000000000000049ab8567231052000000000000004ab8956723101a0000000000000000000000000000000000000000006b987a5432104c00000000000000000000000000005ab849672310539ba876543210530000000000000069b845a723104c000000000000005ba87694321053000000000000004a9b76583210524ba8765932101a00000000000000000000000000003b987a5462104c29ab856743105239b845a726104c2a9b7658341052a214853796b002⟩,
  ⟨0x1e11346b254a4897053060c323319d46e,
   0x120544500450001540533215400010450552204000154350012540000000000000000000000000000000000000000000000000000000000012534405540000510424455200000000000000000000000000000000214540524050002140550445000000000000000000113544500450000000000000000000000000000000441025552400000000000000000044152050245000541343055410000000000000000000000000000000531404455020000000000000000043510114435000000000000000000000000000000034514110345000000000000000005041322550400000000000000000000000000000000000000000000055041240054000000000000000000000000000000042051554420000000000000000000000000000000035415123054000000000000000005540210445000000000000000000045242100450002545001440500000000000000000000000000000002254504150400044535201540000234505521040005313445514000041352554410,
   0x5a6029b347181e5a6029b347181aba98765432104eab98765432104000000000000000000000000000000000000000000000000000000000b56029a347180cba9876543210540000000000000000000000000000b56029a347184e65b029a347184e000000000000009ab876543210540000000000000000000000000000b89a674532013d00000000000000ba98765432100c347129865b0a53000000000000000000000000000032a014568b790f0000000000000095602ba34718540000000000000000000000000000689ab745320153000000000000003a506b9274181c0000000000000000000000000000000000000000006a987b5432104e0000000000000000000000000000b56029a347185400000000000000000000000000005b9876a432101a000000000000005b9876a432101e00000000000000647129835b0a5335b029a647184e00000000000000000000000000003a987b5462104e389ab74562015339b845a726101cb4712983560a3d3549ba2861700f⟩,
  ⟨0x3114914512311190957ee05303301d7ee,
   0x10550045504000150055400540000000000000000000000000000000000000000000001544550445300000000000000000000000000000000000000000000015445534450000000000000000005100554005400000000000000000000000000000005144550445300000000000000000000000000000000000000000000051445534450000000000000000005015004550400000000000000000541544055430000000000000000000000000000000000000000000005415443554000000000000000000055100455040004551440554300000000000000000000000000000000000000000000045514435540000000000000000004554150445300005501540054000000000000000000000000000000045541534450000544551044530000000000000000050055140054000000000000000005445513445000054455410542000455445150420004554451540200000000000000000000000000000005005504150400054455431540000055005451040004554453514000045544535410,
   0xba987654321055ab987654321055000000000000000000000000000000000000000000425183a76b9051000000000000000000000000000000000000000000245183a76b9051000000000000009ab87654321055000000000000000000000000000045281a37b6905100000000000000000000000000000000000000000025481a37b69051000000000000008b9a7654321055000000000000004582a1b73960510000000000000000000000000000000000000000002584a1b7396051000000000000007ab89654321055485a2b17936051000000000000000000000000000000000000000000285a4b179360510000000000000048a5b2971630516b9a7854321055000000000000000000000000000028a5b4971630514a8b5927613051000000000000005ab89674321055000000000000002a8b59476130514ab895672310514ba986573210514b9a683751205100000000000000000000000000003b9a78546210552ab8956743105139b7a5842610552ba986573410512b9a6837514051⟩]

def table12 : List Entry := [
  ⟨0x7c0b30c61c9294aa896155260c303319d26e,
   0x1044532544050015035441034500153045140354001455042055400014554002550400000000000000000000000000000000000000000000000000000000000000000000000000000000000000510314453045005130415430540000000000000000000000000000004155200455040041550240554000000000000000000000000000000000000000000000000000000000000000000000000000000000000000541240502254003415450225040000000000000000000000000000000000000000000000000000000000351154432540005421040522450000000000000000000000000000003451542025400000000000000000000000000000003511453425040000000000000000425510405542000000000000000000000000000000542314050245000000000000000052441305440500000000000000000000000000000000000000000000543241500254000000000000000000000000000000524431504450002455041055430000000000000000453205142054000000000000000025440513445000000000000000004523504120450025445031440500000000000000000000000000000004254502150400045254201540004025205451040040520245514000000000000000,
   0x0⟩,
  ⟨0x7a08e1934a92d4a489e053060c323319d46e,
   0x1053454400520015054244552000134045520054001554024042500000000000000000154540025504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041020554225400311540545314005120430455240000000000000000000000000000000000000000000000000000000000315145442250004310545533410000000000000000000000000000005414200544050034141550445000000000000000005313144530450000000000000000000000000000005441022355400000000000000000000000000000003151544002450000000000000000000000000000005241400552040000000000000000542410054435000000000000000000000000000000531314450345000000000000000054241305440500000000000000000000000000000000000000000000055241240054000000000000000000000000000000240451554420000000000000000000000000000000534045120054000000000000000034541510445000000000000000001353544100450024545001440500000000000000000000000000000025454302150400025254401240000242405551040024450253514000240452554410,
   0x0⟩,
  ⟨0x7d0a41d21a3485ac893059860c313309d66e,
   0x1045540422050015044355520400145053444531001435054443510015344055520400000000000000001345453034510000000000000000000000000000000000000000000000000000000000410505222054000000000000000000000000000000415050222504000000000000000000000000000000000000000000000000000000000000000000000000514004225540004510315544130000000000000000000000000000005314410255040000000000000000000000000000000000000000000000000000000000541302444520000000000000000000000000000000534141033415004351253044510000000000000000504124540052000000000000000000000000000000450210455042000000000000000043521540354100531414330145000000000000000050421404550200000000000000000000000000000000000000000000531441520054000000000000000000000000000000542031444250000000000000000000000000000000513443121054000000000000000002454512245000000000000000004205504120450052434011240500000000000000000000000000000002544502150400025454221540000524425551040005242455514000054242555410,
   0x0⟩,
  ⟨0x790ac1d21a34c5a4893059860c313309d66e,
   0x1054450522040015044055520400145052444520001435054443510000000000000000000000000000001345453034510000000000000000000000000000000000000000000000000000000000510445520054000000000000000041310445234500315440055204000000000000000000000000000000000000000000000000000000000000000000000000514245502450004510315544130000000000000000000000000000003514400155340000000000000000000000000000000000000000000000000000000000541425504250000000000000000000000000000000314143051435005241455024500000000000000000513135541054000000000000000000000000000000341510444135000000000000000043521440554100431314450145000000000000000034511544450200000000000000000000000000000000000000000000052441520054000000000000000000000000000000245051444520000000000000000000000000000000025445120054000000000000000002454512245000000000000000004205544100450052434011240500000000000000000000000000000052044522150400425254401540002504405551040005242455514000254042555410,
   0x0⟩,
  ⟨0x7c0a61d34a9294ac896053060c323319d46e,
   0x1043542500450014045325440500134045520054001545042055400015454002550400000000000000000000000000000000000000000000000000000000000000000000000000000000000000410205542254000000000000000000000000000000514240555204003145450225040000000000000000000000000000000000000000000000000000000000514204555240004310514533450000000000000000000000000000005414200544050054140250445000000000000000004313155430540000000000000000000000000000005241045552400000000000000000000000000000003541542025400000000000000000000000000000005241405552040000000000000000450510425542000000000000000000000000000000314514330145000000000000000050241455540200000000000000000000000000000000000000000000354141330154000000000000000000000000000000542041555420000000000000000000000000000000254040122054000000000000000024540510445000000000000000002045042120450024545001440500000000000000000000000000000020454522150400254054221540005242405551040052420455514000145435234410,
   0x0⟩,
  ⟨0x720bd0c61c3445a689b055860c313309d26e,
   0x1044255500420014055242004500143015554431000000000000000000000000000000154420005542000000000000000000000000000000000000000000000000000000000000000000000000510334451145004150532415340031550444225000514440052205000000000000000031454510145300000000000000000000000000000000000000000000000000000000000000000000000000000000000000351440522054005314450115340000000000000000000000000000000000000000000000000000000000351114435540000000000000000000000000000000542120054405003411255044530000000000000000450124540052000000000000000000000000000000045210455042000000000000000054321540354100531114450345000000000000000045111334550400000000000000000000000000000000000000000000153441520054000000000000000000000000000000154331514450000000000000000000000000000000413535141054000000000000000031454513245000000000000000000425504120450054335111440500000000000000000000000000000041535314150400542335411540004523205451040054230545214000042235554410,
   0x0⟩,
  ⟨0x7e0861934a9294ac89e053060c323319d46e,
   0x1034544511350015054344553100134045520054001554044022500015454032550400154543025504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410250542204004125130455340000000000000000000000000000000000000000000000000000000000512404405520004010255403540000000000000000000000000000004213500544150054141330445100000000000000005013144530450000000000000000000000000000005041042520450000000000000000000000000000005441311055430000000000000000000000000000005241400552040000000000000000452510005542000000000000000000000000000000504314250045000000000000000050041442550200000000000000000000000000000000000000000000534341110354000000000000000000000000000000455131234450000000000000000000000000000000534041123054000000000000000045520210445000000000000000001353544100450004545221440500000000000000000000000000000015454332150400153534411540000242455521040035515443214000421535534410,
   0x0⟩,
  ⟨0x7c0990961e34c5aa893055860c313309d26e,
   0x1034455522040015044552005400154045522450001554042255400015544002550400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004150524445200041250544425000000000000000000000000000000051244050225400000000000000000000000000000000000000000000000000000000004510055422540000000000000000501440555204003514450225040000000000000000000000000000000000000000000000000000000000521404555240000000000000000000000000000000544102054425003541455024500000000000000000453105542054000000000000000000000000000000455010245534000000000000000035541420554000542014450245000000000000000045501324550400000000000000000000000000000000000000000000355441220054000000000000000000000000000000524041555420000000000000000000000000000000255440122054000000000000000024450512445000000000000000002504455100540025544001550400000000000000000000000000000025044522150400245054421540005024405551040052240455514000524042555410,
   0x0⟩,
  ⟨0x3b02c1ca1892f4a489a159260c303319d66e,
   0x15054054520400153042540054001545045351430000000000000000125540045504001155344055430000000000000000000000000000000000000000000000000000000000210545542204000000000000000021440550445300215540045504000000000000000000000000000000000000000000000000000000000000000000000000114435534450000000000000000045150453514300000000000000005512400455040000000000000000000000000000000000000000000000000000000000551134435540005521044355400000000000000000000000000000005511344055430000000000000000000000000000005521400455040000000000000000354410514452000000000000000000000000000000345515410542000000000000000044551502440200000000000000000000000000000000000000000000250041540054000000000000000000000000000000154431534450004155341055430000000000000000305145140054000000000000000055413413554000000000000000003545145150420044052551440200000000000000000000000000000020554504150400145535431540002505405451040015453453514000154434535410,
   0x0⟩,
  ⟨0x790ac1c31892d4a489215b260c303319d66e,
   0x1055450425040015054054520400135045240054001455052445200000000000000000000000000000001545425054200000000000000000000000000000000000000000000000000000000000510045540054000000000000000041550440554300315540045504000000000000000000000000000000000000000000000000000000000000000000000000514245502450000000000000000000000000000000000000000000003515400455040045150440554300000000000000000000000000000000000000000000541205544250004521044552400000000000000000000000000000004251544025400000000000000000000000000000005201402455040000000000000000341510344135000000000000000000000000000000431314450045000000000000000034141335440500000000000000000000000000000000000000000000250041540054000000000000000000000000000000245051244520002045421004250000000000000000205045140054000000000000000025404215542000000000000000004133544100450031445331440500000000000000000000000000000020554504150400425254401540002505405451040045220445514000154342255410,
   0x0⟩,
  ⟨0x7c0a41d31a9294ac892153260c303319d66e,
   0x1043542500450014045345420500134054250045001545042055400015454052540200000000000000000000000000000000000000000000000000000000000000000000000000000000000000410205542054000000000000000000000000000000415250042504000000000000000000000000000000000000000000000000000000000000000000000000514204205540005310415430540000000000000000000000000000004515200455040054143150445300000000000000000000000000000000000000000000451502435540005041042520450000000000000000000000000000003541542025400000000000000000000000000000003151450425040000000000000000450510425542000000000000000000000000000000504314250045000000000000000054041325440500000000000000000000000000000000000000000000531341540054000000000000000000000000000000542431504450002545041055430000000000000000205045140054000000000000000025450413554000000000000000002545045150420024545041450200000000000000000000000000000002524504150400025254401540002505405451040025450453514000054542535410,
   0x0⟩,
  ⟨0x7a0ac1c218b2d4a489b151260c303319d66e,
   0x1055453425040014035245004500143052450045001434055044510000000000000000145450054402000000000000000000000000000000000000000000000000000000000000000000000000410153541134000000000000000041550413554300513340142354000000000000000000000000000000000000000000000000000000000000000000000000315154432540000000000000000000000000000000000000000000004515200455040000000000000000000000000000000000000000000000000000000000541202405540004511045351430000000000000000402154050245003411524002450000000000000000000000000000005201404522050000000000000000542410054435000000000000000000000000000000531314450045000000000000000054241305440500000000000000000000000000000000000000000000250041540054000000000000000000000000000000042451504420005144351044530000000000000000513345140054000000000000000052440513445000000000000000001433524100450024045051440200000000000000000000000000000020554504150400025254401540000522405451040054220245514000042452534410,
   0x0⟩,
  ⟨0x7209e1934e9254a489e053060c323319d46e,
   0x1034524541350015042042450200144020555042000000000000000000000000000000144352050245000000000000000000000000000000000000000000000000000000000000000000000000000000000000004120455400540031140553445300410540545204004125450425040000000000000000000000000000000000000000000000000000000000311534435540004210455403540000000000000000000000000000005413500544150031143550445300000000000000005113544500450000000000000000000000000000005441022355400000000000000000000000000000005441311055430000000000000000000000000000004531401455040000000000000000244510005542000000000000000000000000000000244515000542000000000000000025541402540200000000000000000000000000000000000000000000455041240054000000000000000000000000000000044531505240000000000000000000000000000000455042140054000000000000000034513513445000000000000000005443522100450053345111440500000000000000000000000000000040054524150400044535201540004035425451040035513443514000341535534410,
   0x0⟩,
  ⟨0x760861934ad214ad89e053060c323319d46e,
   0x1053544103450014040555442000134024555341000000000000000015542042405200154504005542000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410540545204004120450405240000000000000000000000000000000000000000000000000000000000311504435540004010455403540000000000000000000000000000005414500544050034140550445000000000000000005013544500450000000000000000000000000000005041042520450045514024205400000000000000003541341055430000000000000000000000000000004331451425040000000000000000240410524452000000000000000000000000000000504314250045000000000000000024041555440200000000000000000000000000000000000000000000455341240054000000000000000000000000000000341431534450000000000000000000000000000000455240142054000000000000000034540510445000000000000000001353544100450024545001440500000000000000000000000000000040024524150400250534421540000242455521040035513443514000240435554410,
   0x0⟩,
  ⟨0x6c0bb0c61492d4aa896155260c303319d26e,
   0x1042455422500014025425240500000000000000001455042055400015424004220500000000000000000000000000000000000000000000000000000000000000000000000000000000000000410452454205003140455422500051440253445000000000000000005145400422050041553140554300000000000000000000000000000000000000000000000000000000000000000000000000000000000000531540545204003512450425040000000000000000000000000000000000000000000000000000000000351314415540005421040522450000000000000000000000000000000421545022400000000000000000000000000000000521450425040000000000000000534410154435000000000000000000000000000000531514410345000000000000000053441315440500000000000000000000000000000000000000000000315341340154000000000000000000000000000000514431534450002455041055430000000000000000453205142054000000000000000005404214552000000000000000003513144130450054052451540200000000000000000000000000000005224504150400205254451240005025405451040020525445214000045352254410,
   0x0⟩,
  ⟨0x6e08619b4292b4ac89e053060c323319d46e,
   0x1031544501450015054344553100000000000000001342045553410015504034215400154254000542000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410250542204005145130155340000000000000000000000000000000000000000000000000000000000512504405540003110455403540042140553445000000000000000004214500544050042143550445000000000000000003113544500450000000000000000000000000000005041042520450000000000000000000000000000000541542025400000000000000000000000000000002551400452040000000000000000425410014435000000000000000000000000000000504514220045000000000000000041541332440500000000000000000000000000000000000000000000355041140354000000000000000000000000000000455431204450000000000000000000000000000000435205142054000000000000000045540210445000000000000000005045042120450042542001440500000000000000000000000000000051154334150400054254201540001335455421040015513443514000042452554410,
   0x0⟩,
  ⟨0x7b0ac1c21892d4a489a159260c303319d66e,
   0x1055453425040014045045420500153042540054001454054341530000000000000000135545042504001455314055430000000000000000000000000000000000000000000000000000000000410135531154000000000000000041320415234500513240145504000000000000000000000000000000000000000000000000000000000000000000000000415254202540000000000000000000000000000000000000000000004515200255040000000000000000000000000000000000000000000000000000000000541202405540004201042520450000000000000000000000000000004251542025400000000000000000000000000000005021420455040000000000000000541410314435000000000000000000000000000000431314350145000000000000000054241302440500000000000000000000000000000000000000000000052241540054000000000000000000000000000000045451254420004535021055240000000000000000513045140054000000000000000052414513245000000000000000005313144130450054142031440500000000000000000000000000000002554524150400425254201540000525405451040002525445214000045452254410,
   0x0⟩,
  ⟨0x780ae1d34a92d4a4896053060c323319d46e,
   0x1045452225040014045255442000154042220054001454052044500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410254450245000000000000000051420435214500514240555204003145450225040000000000000000000000000000000000000000000000000000000000415254402240005310455403540000000000000000000000000000005414200544050054140550445000000000000000005313455400540000000000000000000000000000005241045552400000000000000000000000000000004051544002450000000000000000000000000000005041425552040000000000000000540410254435000000000000000000000000000000534314150345000000000000000054041325440500000000000000000000000000000000000000000000254041220054000000000000000000000000000000240451554420000000000000000000000000000000254042120054000000000000000024540510445000000000000000004053544100450004545001440500000000000000000000000000000025054324150400024254551240005042425551040052420455514000240452554410,
   0x0⟩,
  ⟨0x7c0a41d21ab294ac893151260c303319d66e,
   0x1043541503450014043550445200134045523451001454052044500015454002540200000000000000000000000000000000000000000000000000000000000000000000000000000000000000410205542054000000000000000000000000000000415250042504000000000000000000000000000000000000000000000000000000000000000000000000514204502450004310514530450000000000000000000000000000004515200455040000000000000000000000000000000000000000000000000000000000451502405540004251054325400000000000000000314154050245003151544015430000000000000000000000000000005241403524050000000000000000450510405542000000000000000000000000000000531314450045000000000000000054241305440500000000000000000000000000000000000000000000531341540054000000000000000000000000000000542431504450002454051044530000000000000000135345140054000000000000000025450413554000000000000000004313514130450024045051440200000000000000000000000000000002524504150400025254401540005202405451040002525445214000042452534410,
   0x0⟩,
  ⟨0x701bb0cc1c2165a2895154a60c303309db6e,
   0x1044502440250014055220052400143015533154000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015440524452000410342450025004130414533150051440554425000000000000000003144500442050051334550025400000000000000000000000000000000000000000000000000000000000000000000000034110435214500351140315534000000000000000000000000000000000000000000000000000000000000000000000000541254502240000000000000000000000000000000345120055204000000000000000000000000000000000000000000000000000000000045214540225000054410344135000000000000000024551420554000143314150345000000000000000005441304420500000000000000000000000000000000000000000000513341530154000000000000000000000000000000504451244520002405521005240000000000000000153315143054000000000000000025441513445000000000000000004311544100450035114331550400000000000000000000000000000002554305120400542254501240005022505421040042550445514000205442255410,
   0x0⟩,
  ⟨0x7819b08c1c21e5a2895154a60c303309db6e,
   0x1055402550240015034213551400155040205524001455022550240000000000000000000000000000000000000000000000000000000000000000000000000000000000000015544220542000000000000000004100544301450051440554425000000000000000003115530415340051244550245000000000000000000000000000000000000000000000000000000000000000000000000042100445204500521040502254000000000000000000000000000000000000000000000000000000000000000000000000421554402540000000000000000000000000000000355140025504000000000000000000000000000000000000000000000000000000000045510442554000354410344135000000000000000045521440554000433114450045000000000000000035511334550400000000000000000000000000000000000000000000523041500254000000000000000000000000000000204451244520002405521005240000000000000000135540155024000000000000000024450515442000000000000000004301544100450035514031550400000000000000000000000000000002254505120400422554401540003155403551040042550445514000205442255410,
   0x0⟩,
  ⟨0x7a0ac1c218b4d5a489b051860c313309d66e,
   0x1055454200520014035044413500154042555420001544045552400000000000000000135451033514000000000000000000000000000000000000000000000000000000000000000000000000410353541134000000000000000041550524205400513340115534000000000000000000000000000000000000000000000000000000000000000000000000315154432540000000000000000000000000000000000000000000004512020455240000000000000000000000000000000000000000000000000000000000341152444520004521025544200000000000000000402152034415003141455014530000000000000000513134451045000000000000000000000000000000543310154435000000000000000053441430554100431514330145000000000000000054331315440500000000000000000000000000000000000000000000135541330154000000000000000000000000000000042251504420000000000000000000000000000000425505142054000000000000000042550512445000000000000000000244542100450002454021240500000000000000000000000000000052004522150400025254401540000524205551040025440455514000254042555410,
   0x0⟩,
  ⟨0x7c0a41d21ab495ac893051860c313309d66e,
   0x1043541114350015045452004200134045523451001354043255410015454002540200000000000000000000000000000000000000000000000000000000000000000000000000000000000000410505242054000000000000000000000000000000415050242504000000000000000000000000000000000000000000000000000000000000000000000000514024555240004510514445130000000000000000000000000000003514510335140000000000000000000000000000000000000000000000000000000000451502444250004351054443510000000000000000524140052405003141455014530000000000000000453152540024000000000000000000000000000000420510444135000000000000000031541410554300520414250045000000000000000051431315440500000000000000000000000000000000000000000000351541330154000000000000000000000000000000452051444520000000000000000000000000000000205405122054000000000000000002452510445000000000000000002404502120450024054021240500000000000000000000000000000020504522150400025254401540005313415551040005242455514000542042555410,
   0x0⟩,
  ⟨0x7e0a41c218b495ac89b051860c313309d66e,
   0x1044543301450014034345113500134045523451001544045552400015334055513400154454000542000000000000000000000000000000000000000000000000000000000000000000000000410205542054000000000000000000000000000000415250042504000000000000000000000000000000000000000000000000000000000000000000000000514404225540000000000000000000000000000000000000000000004512500425040000000000000000000000000000000000000000000000000000000000541242405520004521025544200000000000000000402152034415005041423004250000000000000000540142450025000000000000000000000000000000425510345134000000000000000052441420554000504414250045000000000000000041331315440500000000000000000000000000000000000000000000452251040524000000000000000000000000000000452251504420000000000000000000000000000000405505142054000000000000000042550512445000000000000000000244542100450052434011240500000000000000000000000000000045225304150400025254401540001533435551040025440455514000452152534410,
   0x0⟩,
  ⟨0x7f0a41c2189294ac89a159260c303319d66e,
   0x1044543524050014045345420500134045543351001355044355410015354054520400135545042504001355344055410000000000000000000000000000000000000000000000000000000000410205502254000000000000000000000000000000415250052204000000000000000000000000000000000000000000000000000000000000000000000000514404202450000000000000000000000000000000000000000000004512500522040000000000000000000000000000000000000000000000000000000000541202405540004201055321540000000000000000000000000000004201355012540000000000000000000000000000005021420455040000000000000000450310514452000000000000000000000000000000520314410345000000000000000051441302440500000000000000000000000000000000000000000000531041340154000000000000000000000000000000452131534450004152051044530000000000000000513043141054000000000000000042513513445000000000000000005203144130450052442031440500000000000000000000000000000002554524150400025254451240000525425451040002525445214000054452254410,
   0x0⟩,
  ⟨0x7c8a61d34a9290ac096053068c323319d46e,
   0x1045345250420014045555442000154043255024001454052044500014545002440500000000000000000000000000000013435415034500000000000000000000000000000000000000000000410523545204000000000000000000000000000000415200342154005142430012540000000000000000000000000000000000000000000000000000000000415255402240004510523405240000000000000000000000000000005414200544050054140250445000000000000000004313155430540000000000000000000000000000004251004321450000000000000000000000000000005241340012450000000000000000000000000000004251550422040000000000000000000000000000000000000000000000000000000000405312410345000000000000000054041025440500000000000000000000000000000000000000000000435021140354000000000000000000000000000000540401524450000000000000000000000000000000534041123054000000000000000004542510445000000000000000005043142130450004545201440500000000000000000000000000000045025324150400420535421540004135235451040045313245514000240455554410,
   0x0⟩,
  ⟨0x5c1b21534e9294a8896053060c323319dc6e,
   0x1054352210540000000000000000154045220054001354051123540013454012550400000000000000000000000000000000000000000000000000000000000000000000000014053422554000510420555204004140523501450000000000000000000000000000003145450225040000000000000000000000000000000000000000000000000000000000413502415540005410425554200000000000000000000000000000003415410334150035141530445100000000000000004513154440520000000000000000000000000000004541022355400000000000000000000000000000003541543035410000000000000000000000000000005341405552040000000000000000413510444135000000000000000000000000000000314514330145000000000000000052041355520400000000000000000000000000000000000000000000524041520054000000000000000000000000000000452051444520000000000000000000000000000000254045120054000000000000000054520210445000000000000000002045042120450020545021440500000000000000000000000000000020454522150400254054221540003135415451040052402455514000541342555410,
   0x0⟩,
  ⟨0x780ac1d21ab2d4a4893151260c303319d66e,
   0x1045422004250014045025440500134045523451001454052044500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000510435521054000000000000000041350442204500315140342154000000000000000000000000000000000000000000000000000000000000000000000000514045522450004310544500450000000000000000000000000000004515200455040000000000000000000000000000000000000000000000000000000000451504405540004251044552400000000000000000314154050245004251544025400000000000000000000000000000005131435452040000000000000000542410054435000000000000000000000000000000431514420045000000000000000054241305440500000000000000000000000000000000000000000000135341140354000000000000000000000000000000042451504420002454051044530000000000000000135345140054000000000000000025450413554000000000000000004205044120450024045051440200000000000000000000000000000005254304150400024254501240005202405451040042505445214000042452534410,
   0x0⟩,
  ⟨0x5c0b41531e9294ac892153260c303319d66e,
   0x1024544522050000000000000000142045542250001524045024500014254004220500000000000000000000000000000000000000000000000000000000000000000000000000000000000000310415523054005140242500450000000000000000515420025504000000000000000000000000000000000000000000000000000000000000000000000000314514205540002510405420540000000000000000000000000000001315450425040013143550125400000000000000000000000000000000000000000000241505432540005341042520450000000000000000000000000000003541542025400000000000000000000000000000005351410455040000000000000000520410254435000000000000000000000000000000313514410345000000000000000051341315440500000000000000000000000000000000000000000000353141540054000000000000000000000000000000545131435540004045021044250000000000000000425025140054000000000000000045405215442000000000000000003135144130450052542031550400000000000000000000000000000002054524150400054254201540000205455421040025205445214000454352254410,
   0x0⟩,
  ⟨0x4c1ba1534692d4a8896053060c323319dc6e,
   0x1045452225040000000000000000000000000000001452040022450015024024550400000000000000000000000000000000000000000000000000000000000000000000000014025455224000410451554413005140425200540041340551445300000000000000005145400255040000000000000000000000000000000000000000000000000000000000513534415540003410545533410000000000000000000000000000002413500544150045140530445100000000000000000513454400520000000000000000000000000000002451043321450000000000000000000000000000000451540002450000000000000000000000000000002531401455040000000000000000435410114435000000000000000000000000000000345314110345000000000000000045241505440200000000000000000000000000000000000000000000504241500254000000000000000000000000000000545131234450000000000000000000000000000000054045120054000000000000000024520510445000000000000000000453542100450040545021440500000000000000000000000000000020454522150400240254551240005135405451040054313455514000420452554410,
   0x0⟩,
  ⟨0x5e1b24514e9294a889c053060c363319d86e,
   0x1054355012540000000000000000145045540054001354055321540014054054520400140545042504000000000000000000000000000000000000000000000000000000000013453440554000510413324451004150255244500000000000000000000000000000004135130144350000000000000000000000000000003145144230450000000000000000000000000000005410400455240000000000000000000000000000000000000000000053143110445300000000000000000415425450240000000000000000000000000000005341044355400000000000000000000000000000004341311055430000000000000000000000000000005431400455040000000000000000413510314435000000000000000000000000000000314514410345000000000000000052041302550400000000000000000000000000000000000000000000545041240054000000000000000000000000000000452051254420000000000000000000000000000000545042140054000000000000000043513513445000000000000000000245244100450005345221440500000000000000000000000000000004054524150400404535201540000435425451040053413445514000451352254410,
   0x0⟩,
  ⟨0x5c8b61534e9290ac096053068c323319d46e,
   0x1054354240520000000000000000145053244025001514033344510014153033441500000000000000000000000000000013545410042500000000000000000000000000000000000000000000510423454205004140533511450000000000000000414520325504004145230255040000000000000000000000000000000000000000000000000000000000313514415540005410235443510000000000000000000000000000001415330344150015143330445100000000000000005413105440520000000000000000000000000000004541022355400000000000000000000000000000004541322055400000000000000000000000000000003531411455040000000000000000000000000000000000000000000000000000000000404512220045000000000000000050541222440500000000000000000000000000000000000000000000454021220054000000000000000000000000000000545021224450000000000000000000000000000000454022120054000000000000000054502212445000000000000000004045222100450050542221440500000000000000000000000000000045025324150400420535421540004135235451040045313245514000050452254410,
   0x0⟩,
  ⟨0x741a21d34ad214a9896053060c323319dc6e,
   0x1045432255040014040552445300134054150345000000000000000015454002550400000000000000000000000000000000000000000000000000000000000000000000000015450420554000410250452245000000000000000000000000000000000000000000003145410255040000000000000000000000000000000000000000000000000000000000415205402240004510254443510000000000000000000000000000003414510544050054140250445000000000000000005313415430540000000000000000000000000000005241045552400040515043214500000000000000003541343055410000000000000000000000000000003151544422050000000000000000540410524452000000000000000000000000000000204514220045000000000000000004541502440200000000000000000000000000000000000000000000504341510354000000000000000000000000000000450531425540000000000000000000000000000000254045120054000000000000000024540510445000000000000000002045242100450024545001440500000000000000000000000000000015454302150400254534201540005134205551040052402455514000245435234410,
   0x0⟩,
  ⟨0x7c1a21d34a9294a8896053060c323319dc6e,
   0x1045452225040014045425240500134045520054001354051123540015454002550400000000000000000000000000000000000000000000000000000000000000000000000015435421254000410252450245000000000000000000000000000000000000000000005142420002540000000000000000000000000000000000000000000000000000000000415202405240004310524503450000000000000000000000000000003414540524050054140250445000000000000000005313425400540000000000000000000000000000005241045552400000000000000000000000000000005241345052400000000000000000000000000000005041405552040000000000000000413510444135000000000000000000000000000000314514330145000000000000000052041355520400000000000000000000000000000000000000000000504041520054000000000000000000000000000000452051444520000000000000000000000000000000534042120054000000000000000024504512245000000000000000002045042120450004545201440500000000000000000000000000000025054524150400254054221540005042405551040052420455514000541342555410,
   0x0⟩,
  ⟨0x7309e1834c9254a489e05b060c323319d46e,
   0x1034524541350015034144551300143025544153000000000000000000000000000000145531034415001554133044510000000000000000000000000000000000000000000000000000000000000000000000004100455214530031440551235400311540545314004125430055240000000000000000000000000000000000000000000000000000000000513354412540000000000000000000000000000000000000000000004210500544250040124550045200000000000000005012454400520000000000000000000000000000003441025552400000000000000000000000000000005321544035410000000000000000000000000000005331411455040000000000000000345510114435000000000000000000000000000000135514430145000000000000000005441322550400000000000000000000000000000000000000000000055241240054000000000000000000000000000000240051554420000000000000000000000000000000355142140054000000000000000054331511445000000000000000003155344110450053345111440500000000000000000000000000000050024524150400520054421540001335415451040015331445514000143352554410,
   0x0⟩,
  ⟨0x541b21534ed214a9896053060c323319dc6e,
   0x1054252200540000000000000000145054220045000000000000000015042022550400000000000000000000000000000000000000000000000000000000000000000000000014050422554000510451554413004140523501450000000000000000000000000000003145410255040000000000000000000000000000000000000000000000000000000000413502415540005410245553410000000000000000000000000000003415310344150035140530445100000000000000001315435450240000000000000000000000000000005341045553410053414053215400000000000000003541543035410000000000000000000000000000003531451425040000000000000000502410504452000000000000000000000000000000204514220045000000000000000005241505440200000000000000000000000000000000000000000000514341510354000000000000000000000000000000520431524450000000000000000000000000000000254045120054000000000000000024502512445000000000000000002045242100450020545021440500000000000000000000000000000005024524150400254054221540003135415451040052402455514000250435254410,
   0x0⟩,
  ⟨0x5c0b61534e9294ac896053060c323319d46e,
   0x1054542224050000000000000000145045222450001504042224500014054022240500000000000000000000000000000000000000000000000000000000000000000000000000000000000000510434555413005140243501450000000000000000514340555314003145450225040000000000000000000000000000000000000000000000000000000000313514415540002410455433510000000000000000000000000000003415410334150035141430345100000000000000001413455400520000000000000000000000000000005341045553410000000000000000000000000000003541542025400000000000000000000000000000003531411455040000000000000000525410014435000000000000000000000000000000314514330145000000000000000051541332440500000000000000000000000000000000000000000000354141330154000000000000000000000000000000545131234450000000000000000000000000000000254040122054000000000000000024504512245000000000000000002045042120450020545421240500000000000000000000000000000020454522150400254054221540000542423551040002452453514000141535534410,
   0x0⟩,
  ⟨0x6e1a24d94292b4a889c053060c363319d86e,
   0x1042544015430014054534250400000000000000001545044220450014524054520400143545042504000000000000000000000000000000000000000000000000000000000013425440254000410452554420000000000000000000000000000000000000000000004154200244050000000000000000000000000000005142044550420000000000000000000000000000005410421403540045140523445000000000000000000000000000000045143520445000000000000000005413422400540000000000000000000000000000005041044552400000000000000000000000000000002041544025400000000000000000000000000000000451425452040000000000000000425410014435000000000000000000000000000000354514420045000000000000000042541302440500000000000000000000000000000000000000000000542041240054000000000000000000000000000000420451554420000000000000000000000000000000542042140054000000000000000045240510445000000000000000002545044120450042542001440500000000000000000000000000000024054504150400204254401540000452425451040053420445514000420452554410,
   0x0⟩,
  ⟨0x4c1aa15b4292f4a8896053060c323319dc6e,
   0x1050452400540000000000000000000000000000001452040022450015054024550400000000000000000000000000000000000000000000000000000000000000000000000014025455224000510541445513000000000000000051420455514300000000000000005145310355140000000000000000000000000000000000000000000000000000000000415135444250005310425403540024140553445000000000000000002414500544050014143550445300000000000000005313425400540000000000000000000000000000002541042355400000000000000000000000000000004241520002450000000000000000000000000000005251400452040000000000000000435410114435000000000000000000000000000000345314110345000000000000000043541312440500000000000000000000000000000000000000000000505041240054000000000000000000000000000000420451554420000000000000000000000000000000054025120054000000000000000024540510445000000000000000004043522100450040542021440500000000000000000000000000000005054524150400240254551240005152403451040052420455514000420452554410,
   0x0⟩,
  ⟨0x6c1a21db4292b4a8896053060c323319dc6e,
   0x1041535511340015054524250400000000000000001342041523450013504014235400000000000000000000000000000000000000000000000000000000000000000000000015425420254000410252450245000000000000000000000000000000000000000000005145200255040000000000000000000000000000000000000000000000000000000000415202405240005310425403540043140553445100000000000000003413410534150043143550445100000000000000005313425400540000000000000000000000000000005241045552400000000000000000000000000000002541542025400000000000000000000000000000000251420452040000000000000000425410014435000000000000000000000000000000314314350145000000000000000042541302440500000000000000000000000000000000000000000000520241540254000000000000000000000000000000420451554420000000000000000000000000000000054025120054000000000000000024524510245000000000000000002043542100450042542001440500000000000000000000000000000025054524150400254254201540003152413451040052420455514000420452554410,
   0x0⟩,
  ⟨0x720b41c21cf415a589b051860c313309d66e,
   0x1044255500420014050244402500145025444502000000000000000000000000000000135451033514000000000000000000000000000000000000000000000000000000000000000000000000410315543154005140542224050000000000000000315450122504000000000000000000000000000000000000000000000000000000000000000000000000415504222450000000000000000000000000000000000000000000005314510335140000000000000000000000000000000000000000000000000000000000351154432540003541045553410054114035240500534154033415003411455014530000000000000000531134451045000000000000000000000000000000250410555134000000000000000053441530354100134514330145000000000000000051441305420500000000000000000000000000000000000000000000435541220054000000000000000000000000000000045531214450000000000000000000000000000000315405122054000000000000000042550412245000000000000000005244502120450002454021240500000000000000000000000000000042504522150400052254401540002504205551040002551443514000354134555410,
   0x0⟩,
  ⟨0x6818c19a12b4f5a4893051860c313309de6e,
   0x1050452225040015054222005400000000000000001442020544250000000000000000000000000000000000000000000000000000000000000000000000000000000000000014425250442000000000000000000000000000000041240405224500512040555204000000000000000000000000000000000000000000000000000000000000000000000000412054422540005210405552040042140435214500000000000000003114530115340000000000000000000000000000000000000000000000000000000000421354412540005441055443510000000000000000044150034415005331455034510000000000000000423150444025000000000000000000000000000000344310154435000000000000000045541420554000433414150345000000000000000034431315440500000000000000000000000000000000000000000000250541220054000000000000000000000000000000244251504420000000000000000000000000000000503545120054000000000000000054450512445000000000000000004004542100450002254001240500000000000000000000000000000020504522150400422054421540005213405551040045240455514000244152534410,
   0x0⟩,
  ⟨0x7019c1921eb455a4893051860c313309de6e,
   0x1054520005240015040255502400144050224405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014450522445000000000000000005120435552040031140435214500311540332154000000000000000000000000000000000000000000000000000000000000000000000000512454502240004210404522050000000000000000000000000000005214500225040000000000000000000000000000000000000000000000000000000000421545402250003451054443510000000000000000344150034415005341455034510000000000000000433151444025000000000000000000000000000000240510444135000000000000000025541420554000133414150345000000000000000024051344420500000000000000000000000000000000000000000000133541110354000000000000000000000000000000544251504420000000000000000000000000000000025405122054000000000000000024450512445000000000000000002004542100450042254001240500000000000000000000000000000025504322150400522454501240005113435551040052240455514000544152534410,
   0x0⟩,
  ⟨0x3b02c1ca1834e5a489b059860c313309d66e,
   0x15044055520400143053444531001455054442500000000000000000124550034415001355453034510000000000000000000000000000000000000000000000000000000000210445552204000000000000000021440405224500015440225504000000000000000000000000000000000000000000000000000000000000000000000000014454222540000000000000000045130455514300000000000000005514400255040000000000000000000000000000000000000000000000000000000000551334415540000000000000000000000000000000442102054425004401255044520000000000000000345115444052000000000000000000000000000000443310154435000000000000000055441420554000334414150345000000000000000055331314550400000000000000000000000000000000000000000000052441520054000000000000000000000000000000442251504420000000000000000000000000000000335515143054000000000000000044550512445000000000000000003415524100450055244001550400000000000000000000000000000050244502150400024454221540002504405551040025440455514000052242555410,
   0x0⟩,
  ⟨0x6e88619b4292b0ac09e053068c323319d46e,
   0x1031544531450015054444552000000000000000001442055042500014415035413500154533035514000000000000000013314554015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000410520545204004150250402540000000000000000000000000000000000000000000000000000000000512504402540003110455413540045150333554100000000000000004214500524050041143550145300000000000000003113544510450000000000000000000000000000005041042520450000000000000000000000000000000541542025400000000000000000000000000000002551400452040000000000000000000000000000000000000000000000000000000000504514220045000000000000000054341015440500000000000000000000000000000000000000000000455421220054000000000000000000000000000000540421224450000000000000000000000000000000455022140054000000000000000034541510445000000000000000005445222100450004542221440500000000000000000000000000000051154334150400521534431540001552433451040015513443514000240455554410,
   0x0⟩,
  ⟨0x1a22c14a1832e6a489b951260c303399d66e,
   0x120054450045001255044055400000000000000000105445020452000000000000000000000000000000000000000000001504405254020000000000000000210045540054000000000000000051400425204500215540045504000000000000000000000000000000000000000000000000000000000000000000000000014554202540000000000000000054100245402500000000000000002515400455040000000000000000000000000000000000000000000000000000000000041552404520000000000000000000000000000000405125040254005251044055400000000000000000000000000000004501205452040000000000000000543110454135005342140532450000000000000000534114350145000000000000000054321345420500000000000000000000000000000000000000000000250041540054000000000000000000000000000000454231504450004245501044250000000000000000415335141054000000000000000032544513245000000000000000000205544100450042455031440500000000000000000000000000000020554504150400024554201540004502205451040052500445514000352442535410,
   0x0⟩,
  ⟨0x1c2341521e7284ad893151260c303399d66e,
   0x125054452240001245042055400015044052205400000000000000000000000000000000000000000000000000000000001054450225040000000000000000010445520054005140242500450000000000000000515440025504000000000000000000000000000000000000000000000000000000000000000000000000214504205540004410524540250000000000000000000000000000005514400255040000000000000000000000000000000000000000000000000000000000441552404520000000000000000044315045413500435125040254003451154035410000000000000000000000000000005531435452040000000000000000520410254435000000000000000000000000000000524014250045000000000000000051341315440500000000000000000000000000000000000000000000350441520054000000000000000000000000000000454331514450002154051044530000000000000000415325140054000000000000000022540513445000000000000000000205544100450025045051440200000000000000000000000000000020544502150400225054421540005502405451040052500445514000552442535410,
   0x0⟩,
  ⟨0x451a314340d214a999605f460c323319dc6e,
   0x1020455400540000000000000000000000000000000000000000000015254004550400000000000000001455240002450000000000000000000000000000000000000000000014020455524000510351444513000000000000000000000000000000000000000000005145410355140051454230552400000000000000000000000000000000000000000000513052444520000000000000000000000000000000000000000000002414500544050024140550445000000000000000005312405420540000000000000000000000000000002401045552400050214054205400000000000000002541542025400000000000000000000000000000000521450425040000000000000000205510444135000000000000000000000000000000245514000245000000000000000013551344420500000000000000000000000000000054243150445300502341540054000000000000000000000000000000541431534450000000000000000000000000000000535240142054000000000000000024540510445000000000000000003455242100450043545311440500000000000000000000000000000005224504150400252254401540005135405451040024320455514000420452554410,
   0x0⟩,
  ⟨0x6818c19b1292f4a4892153260c303319de6e,
   0x1050452400540015054054520400000000000000001445022044250000000000000000000000000000000000000000000000000000000000000000000000000000000000000014405225442000000000000000000000000000000041250440224500510540245504000000000000000000000000000000000000000000000000000000000000000000000000412054452240005010455400540052140553215400000000000000005215400455040041153440124500000000000000000000000000000000000000000000421354452240004551044355400000000000000000000000000000004551344055400000000000000000000000000000000551400455040000000000000000344510314435000000000000000000000000000000433514410345000000000000000034451302440500000000000000000000000000000000000000000000250241540054000000000000000000000000000000244051254420002445021044250000000000000000205045140054000000000000000024405215442000000000000000004335144130450004452031440500000000000000000000000000000050054524150400422054451240005205405451040042205445214000244352254410,
   0x0⟩,
  ⟨0x6818c18a10b2f6a4893951260c303319de6e,
   0x1055450425040015004254005400000000000000001444022544250000000000000000000000000000000000000000000000000000000000000000000000000000000000000014445225442000000000000000000000000000000041250442204500512540045504000000000000000000000000000000000000000000000000000000000000000000000000412254402540000000000000000042150442204500000000000000005215400455040000000000000000000000000000000000000000000000000000000000421254402540004551044552400000000000000000205145040254004221544025400000000000000000000000000000002501405452040000000000000000344410354435005444150244520000000000000000433514420045000000000000000034441335440500000000000000000000000000000000000000000000250041540054000000000000000000000000000000244451254420000444501044250000000000000000205345140054000000000000000054443513445000000000000000004225044120450004445031440500000000000000000000000000000020554504150400422254401540002502405451040045520445514000544435534410,
   0x0⟩,
  ⟨0x4c18a11342b2d6a8897853060c323319dc6e,
   0x1020455400540000000000000000000000000000001445042220450015254004550400000000000000000000000000000000000000000000000000000000000000000000000014405422254000000000000000000000000000000041250244402500000000000000005145400255040000000000000000000000000000000000000000000000000000000000412052444520002010544503450000000000000000000000000000002414500544050024140550445000000000000000002013544500450000000000000000000000000000005441045552400000000000000000055145040254002051544002450000000000000000000000000000005041405552040000000000000000433510444135003554150032540000000000000000344514330145000000000000000053041355520400000000000000000000000000000000000000000000502041540054000000000000000000000000000000422051444520000000000000000000000000000000055345140054000000000000000025534511245000000000000000002053544100450024545001440500000000000000000000000000000005254504150400244054221540005042405551040054420455514000521342555410,
   0x0⟩,
  ⟨0x3822c1da1a32e4a4893151260c303399d66e,
   0x15044252005400104054520042001545042055400000000000000000000000000000000000000000000000000000000000000000000000001254400255040000000000000000210445520054000000000000000051420405224500215440025504000000000000000000000000000000000000000000000000000000000000000000000000014254502240004410504540250054140235442500000000000000005514400255040000000000000000000000000000000000000000000000000000000000441552404520000000000000000000000000000000524104052245003351144055410000000000000000000000000000005531405452040000000000000000443110454135000000000000000000000000000000534214050245000000000000000054341315440500000000000000000000000000000000000000000000250441520054000000000000000000000000000000154331514450002454051044530000000000000000425305142054000000000000000025450413554000000000000000002405524100450024045051440200000000000000000000000000000022054524150400024254501240005502405451040022500445514000552442535410,
   0x0⟩,
  ⟨0x582bc1521e32c4a4893151260c303399d66e,
   0x1024455200540000000000000000142052450045001425024055400000000000000000000000000000000000000000000000000000000000000000000000001524400255040000000000000000310445520054005140342510450051430415234500515440025504000000000000000000000000000000000000000000000000000000000000000000000000314554202540002410524500450000000000000000000000000000002514400255040000000000000000000000000000000000000000000000000000000000241502405540000000000000000000000000000000435115043254005451024055400000000000000000000000000000004531205452040000000000000000543110454135000000000000000000000000000000534114350145000000000000000054021345420500000000000000000000000000000000000000000000252041540054000000000000000000000000000000042551404520003154451014530000000000000000415335141054000000000000000002544513245000000000000000002025544100450025044051540200000000000000000000000000000020254504150400024554201540004502205451040025200445514000352442535410,
   0x0⟩,
  ⟨0x5d1a3143489294a889605f060c323319dc6e,
   0x1023455400540000000000000000131045540354001455043321450015254004550400000000000000001455340012450000000000000000000000000000000000000000000014035455224000510042540254000000000000000000000000000000000000000000005150420402540041525240024500000000000000000000000000000000000000000000414202555240000000000000000000000000000000000000000000000414520544050054140250445000000000000000005310425400540000000000000000000000000000004201024552400000000000000000000000000000004521314055430000000000000000000000000000005201405452040000000000000000435510114435000000000000000000000000000000345514110345000000000000000040551322440500000000000000000000000000000000000000000000502041540054000000000000000000000000000000420051554420000000000000000000000000000000535042140054000000000000000054540210445000000000000000004353524100450043552011440500000000000000000000000000000005254504150400452535401540005132405451040042420255514000420352554410,
   0x0⟩,
  ⟨0x7918c1831892d4a489215b260c303319de6e,
   0x1055450425040015054054520400155042240054001444055344530000000000000000000000000000001444355044530000000000000000000000000000000000000000000014445225442000000000000000000000000000000041250440224500512240045504000000000000000000000000000000000000000000000000000000000000000000000000415254402540000000000000000000000000000000000000000000005212400455040042150440224500000000000000000000000000000000000000000000451204455240004521044552400000000000000000000000000000004251544025400000000000000000000000000000005221400455040000000000000000344410054435000000000000000000000000000000432514400245000000000000000034441305440500000000000000000000000000000000000000000000055241240054000000000000000000000000000000544431504450002444501044250000000000000000055242140054000000000000000054440513445000000000000000004235044120450034445031440500000000000000000000000000000002554504150400425254401540000525405451040045220445514000244452254410,
   0x0⟩,
  ⟨0x3902c1cb1892f4a489215b260c303319d66e,
   0x15054054520400105045240054001244052544200000000000000000000000000000001244502044250000000000000000000000000000000000000000000000000000000000510045540054000000000000000051440550445300015540045504000000000000000000000000000000000000000000000000000000000000000000000000514435504450000000000000000054120554415300000000000000005512400455040044125240024500000000000000000000000000000000000000000000451134455240004521044552400000000000000000000000000000004421524002450000000000000000000000000000005501402455040000000000000000554410504452000000000000000000000000000000445515400542000000000000000034551504450200000000000000000000000000000000000000000000550041540054000000000000000000000000000000554431504450002244501044250000000000000000205045140054000000000000000022440515442000000000000000004433524100450032445031440500000000000000000000000000000000554504150400445535401540002505405451040045220445514000154434255410,
   0x0⟩,
  ⟨0x4c88e11342b2d2ac097853068c323319d46e,
   0x1020455430540000000000000000000000000000001424055044500014245005440500000000000000000000000000000013204554005400000000000000000000000000000000000000000000000000000000000000000000000051020445224500512040542054003125450415340000000000000000000000000000000000000000000000000000000000410255452240002010544503450000000000000000000000000000002414500544050024140550445000000000000000002013544500450000000000000000000000000000002531044551430000000000000000025145042254002051544002450000000000000000000000000000000241455522040000000000000000000000000000004554110032540000000000000000531314450345000000000000000053051144420500000000000000000000000000000000000000000000532041540054000000000000000000000000000000542401504450000000000000000000000000000000135345143054000000000000000005534411245000000000000000002053544100450024545001440500000000000000000000000000000031154534150400420255451240000242455521040015313445514000021344555410,
   0x0⟩,
  ⟨0xe13245146b296a889d853060c363319d86e,
   0x1245044220450014524054520400140545042504000000000000000000000000000000000000000000000000000000000012405442254000410405554420002140544225400000000000000000000000000000004154500244050000000000000000000000000000002145044220450000000000000000000000000000000410455403540000000000000000000000000000000000000000000045140520445000000000000000000413455400540000000000000000000000000000005541044552400000000000000000545142040254002341544025400000000000000000000000000000002451405452040000000000000000450410354435004524150044520000000000000000324514420045000000000000000042041555440200000000000000000000000000000000000000000000545041240054000000000000000000000000000000405431504450000000000000000000000000000000545342140054000000000000000045243510445000000000000000002245044120450042545001440500000000000000000000000000000024054504150400224054421540002452405451040055420445514000420435554410,
   0x0⟩,
  ⟨0x651a21c340d214a999605b460c323319dc6e,
   0x1050452400540015024524250400000000000000000000000000000013524014235400000000000000001355244002450000000000000000000000000000000000000000000015450423554000410250452245000000000000000000000000000000000000000000005145400255040000000000000000000000000000000000000000000000000000000000415205402240000000000000000000000000000000000000000000003412540524050043140550445100000000000000005312405420540000000000000000000000000000002501044552400050214054205400000000000000002541342055400000000000000000000000000000002501452425040000000000000000205510444135000000000000000000000000000000205514400245000000000000000013551344420500000000000000000000000000000042545100442500502341540054000000000000000000000000000000420451554420000000000000000000000000000000135045140054000000000000000024520410245000000000000000003155244100450042545301440500000000000000000000000000000025024524150400520054421540003152453421040052450453514000420452554410,
   0x0⟩,
  ⟨0x720bc1c21cb254a489b151260c303319d66e,
   0x1044255044520014035245004500143052450045000000000000000000000000000000154420024452000000000000000000000000000000000000000000000000000000000000000000000000410345540054004130455400540031440550445300415540045504000000000000000000000000000000000000000000000000000000000000000000000000315534405540000000000000000000000000000000000000000000004512420402540000000000000000000000000000000000000000000000000000000000341502405540003451024355400000000000000000452142040254005401524002450000000000000000000000000000004501405452040000000000000000045510405542000000000000000000000000000000045515400542000000000000000005441452540200000000000000000000000000000000000000000000450041540054000000000000000000000000000000045531405540003544311044530000000000000000453342140054000000000000000035440213445000000000000000005403524100450005442051440200000000000000000000000000000040554504150400045535401540004502405451040005220445514000054434535410,
   0x0⟩,
  ⟨0x7c2a41d21a3284ac893151260c303399d66e,
   0x1043541503450015044352105400154034525042001545042055400015344052205400000000000000000000000000000000000000000000000000000000001354450225040000000000000000410225540054000000000000000000000000000000415220045504000000000000000000000000000000000000000000000000000000000000000000000000514204505240004310255400540000000000000000000000000000005314410255040000000000000000000000000000000000000000000000000000000000351514405540000000000000000000000000000000504124050245005131244002450000000000000000000000000000004251203455040000000000000000450210504452000000000000000000000000000000502014450045000000000000000040521505440200000000000000000000000000000000000000000000351441520054000000000000000000000000000000452031524450000454251044530000000000000000405325140054000000000000000005452413554000000000000000000425524100450054042051440200000000000000000000000000000020544502150400025254401540004502205451040002522445514000542442535410,
   0x0⟩,
  ⟨0x541b31434cd214a9896057060c323319dc6e,
   0x1044135551340000000000000000145054220045000000000000000015442002550400000000000000000000000000000000000000000000000000000000000000000000000014050422554000410531444513005130425401540000000000000000000000000000005144310355140031442550025400000000000000000000000000000000000000000000413502444520000000000000000000000000000000000000000000000412540524050034150430554100000000000000005311435410540000000000000000000000000000005401045552400053114054235400000000000000005421340055420000000000000000000000000000003521450425040000000000000000505410424052000000000000000000000000000000045514220045000000000000000050441355520400000000000000000000000000000000000000000000513341540154000000000000000000000000000000525431404250000000000000000000000000000000054425120054000000000000000024502512445000000000000000000455242100450025442001550400000000000000000000000000000005224504150400250054421540003135415451040054302455514000520452554410,
   0x0⟩,
  ⟨0x7019c1931e9254a4892153260c303319de6e,
   0x1054522005240015040225502400144052250045000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014450220554000000000000000005120455400540051240550225400311540545204000000000000000000000000000000000000000000000000000000000000000000000000415354412540005210455400540000000000000000000000000000003115450425040052140550225400000000000000000000000000000000000000000000451314455240004531044553410000000000000000000000000000004351544035410000000000000000000000000000003551400455040000000000000000341510344135000000000000000000000000000000432514400245000000000000000005241305520400000000000000000000000000000000000000000000255041240054000000000000000000000000000000245051244520002045421004250000000000000000255042140054000000000000000025404215542000000000000000004235044120450002545031250400000000000000000000000000000020054524150400422054451240002005425451040042205445214000544352254410,
   0x0⟩,
  ⟨0x7818c1921ab2d4a4893151260c303319de6e,
   0x1035451425040015054024550400155042240054001454051344530000000000000000000000000000000000000000000000000000000000000000000000000000000000000015453420554000000000000000000000000000000041050442204500510240545204000000000000000000000000000000000000000000000000000000000000000000000000415054422540004010544500450000000000000000000000000000003515400455040000000000000000000000000000000000000000000000000000000000451504405540004551044552400000000000000000355142040254004251544025400000000000000000000000000000005231405452040000000000000000341410354435000000000000000000000000000000430514420045000000000000000054041552440200000000000000000000000000000000000000000000255041240054000000000000000000000000000000542431504450001454351044530000000000000000155342140054000000000000000024540513445000000000000000004205044120450002545031250400000000000000000000000000000002254504150400425054421540005202405451040045520445514000542435534410,
   0x0⟩,
  ⟨0x5c1921134eb294a8897053060c323319dc6e,
   0x1034535511340000000000000000155045240054001554052220540013454012550400000000000000000000000000000000000000000000000000000000000000000000000014435455224000000000000000004120524500450000000000000000000000000000005124020055240000000000000000000000000000000000000000000000000000000000412502405540005210424455200000000000000000000000000000000214540524050052140250445000000000000000000215424400250000000000000000000000000000005441045552400000000000000000544134035542003441543035410000000000000000000000000000005341405552040000000000000000433510114435000000000000000000000000000000344514220045000000000000000050041322550400000000000000000000000000000000000000000000522041540054000000000000000000000000000000422051554420000000000000000000000000000000255405122054000000000000000025540510445000000000000000002445042120450002545201440500000000000000000000000000000002254504150400422535401540002034505521040054402455514000520434555410,
   0x0⟩,
  ⟨0x7019c1921eb254a4893151260c303319de6e,
   0x1054522005240013041552305400144052250045000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014450220554000000000000000005120455400540051040552205400311540345504000000000000000000000000000000000000000000000000000000000000000000000000415354412540004210544500450000000000000000000000000000005214500225040000000000000000000000000000000000000000000000000000000000421504405540004551044552400000000000000000355142040254004331544002450000000000000000000000000000003551403455040000000000000000044510314435000000000000000000000000000000430514420045000000000000000005541302550400000000000000000000000000000000000000000000255041240054000000000000000000000000000000544051254420001554311044530000000000000000155342140054000000000000000025540213445000000000000000004205044120450050042551440200000000000000000000000000000002254504150400425054421540005002425451040045502445514000255434255410,
   0x0⟩,
  ⟨0x740a41d21af214ad893151260c303319d66e,
   0x1043541503450014040550445200154024540052000000000000000014542002445200000000000000000000000000000000000000000000000000000000000000000000000000000000000000410245540054000000000000000000000000000000415240042254000000000000000000000000000000000000000000000000000000000000000000000000514204502450005310544500450000000000000000000000000000004515400455040000000000000000000000000000000000000000000000000000000000351504405540003151044551430045314054205400504154050245003151544015430000000000000000000000000000004131455422040000000000000000540410504452000000000000000000000000000000531314450045000000000000000024041552440200000000000000000000000000000000000000000000451341540054000000000000000000000000000000542431504450000454051044530000000000000000405345140054000000000000000005450413554000000000000000005313544100450024042551440200000000000000000000000000000042024554120400025254401540004202455421040002520445514000042435534410,
   0x0⟩,
  ⟨0x701941921ef214a5893151260c303319de6e,
   0x1034255200540013042552005400144052250045000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014450220554000000000000000004120544500450000000000000000315420025504000000000000000000000000000000000000000000000000000000000000000000000000412504405540004210544500450000000000000000000000000000003514200255040000000000000000000000000000000000000000000000000000000000421504405540004551044552400035514034215400355143041254004551544025400000000000000000000000000000005331455422040000000000000000055410024452000000000000000000000000000000400514420045000000000000000050041552440200000000000000000000000000000000000000000000155341140354000000000000000000000000000000255431204450001554311044530000000000000000155341143054000000000000000025540213445000000000000000004005244100450050042551440200000000000000000000000000000050024554120400455054421540005002455421040045502445514000522435534410,
   0x0⟩,
  ⟨0x6c0b81c414a1d7aa891950a60c303309d76e,
   0x1045450204520014005442004500000000000000001455044552400015404052540200000000000000000000000000000000000000000000000000000000000000000000000000000000000000410535141354003150415230540051340425204500000000000000000000000000000000000000000000000000000000000000000000000000000000000000315454202540000000000000000000000000000000451020545204000000000000000000000000000000000000000000000000000000000000000000000000541504425540005401044520450000000000000000250145022504000000000000000000000000000000000000000000000000000000000004515440254000542310454135004315150432540054251440554000540314450045000000000000000054131345420500000000000000000000000000000000000000000000315341520054000000000000000000000000000000345251404520003145451014530000000000000000413535141054000000000000000002454513245000000000000000002400544100450025404051540200000000000000000000000000000025024502150400045254401540004520205451040024550445514000054242535410,
   0x0⟩,
  ⟨0x711851921a3405a499305dc60c313309de6e,
   0x1035251403540013044155520400155020245504000000000000000000000000000000000000000000001554420055240000000000000000000000000000000000000000000014451523445000000000000000000000000000000000000000000000512020545204000000000000000041055440024500000000000000000000000000000000000000000000415004455240004010244502450000000000000000000000000000005214450005240000000000000000000000000000000000000000000000000000000000451524405240000000000000000000000000000000344120054405005441455024500000000000000000503125540054000000000000000000000000000000055210444052000000000000000025541420554000200414250045000000000000000025501324550400000000000000000000000000000025044150325400153441530154000000000000000000000000000000255031444250000000000000000000000000000000133525140054000000000000000024452510445000000000000000004305544100450043255401240500000000000000000000000000000025505324150400455254401540003515203451040042530445514000422034555410,
   0x0⟩,
  ⟨0x61185193123405a499305fc60c313309de6e,
   0x1031255403540013022554005400000000000000000000000000000000000000000000000000000000001445520002450000000000000000000000000000000000000000000014400255524000000000000000000000000000000000000000000000315220045504000000000000000041255440024500000000000000000000000000000000000000000000412004455240005110354445130000000000000000000000000000005114450335140052144530052400000000000000000000000000000000000000000000521305444520000000000000000000000000000000044120054405005441455024500000000000000000503125540054000000000000000000000000000000055210444052000000000000000045541420554000400214450045000000000000000005521304550400000000000000000000000000000025544100325400155441330154000000000000000000000000000000255031444250000000000000000000000000000000503525140054000000000000000054452510445000000000000000004335544100450043355411240500000000000000000000000000000005525304150400455254401540003513205451040042240455514000422034555410,
   0x0⟩,
  ⟨0x551a314348d214a989605f060c323319dc6e,
   0x1023455400540000000000000000131045540354000000000000000013442055520400000000000000001544250002540000000000000000000000000000000000000000000015150443554000510351444513000000000000000000000000000000000000000000005144310355140041525040224500000000000000000000000000000000000000000000414205552240000000000000000000000000000000000000000000002414500544050054140250445000000000000000005312405420540000000000000000000000000000003131044521450040215045204500000000000000004521354015430000000000000000000000000000003521450425040000000000000000542410504452000000000000000000000000000000245514000245000000000000000014241305440500000000000000000000000000000000000000000000502341540054000000000000000000000000000000452531405540000000000000000000000000000000535240142054000000000000000054520410245000000000000000003455242100450034545101440500000000000000000000000000000005224504150400540054221540003135415451040024302455514000240435554410,
   0x0⟩,
  ⟨0x7118d1921a3445a489305d860c313309de6e,
   0x1053521405240013044555220400155020245504000000000000000000000000000000000000000000001554400055240000000000000000000000000000000000000000000014430555442000000000000000000000000000000051020554205400315440055204000000000000000051044550025400000000000000000000000000000000000000000000415034455240004210044522450000000000000000000000000000005214400055240000000000000000000000000000000000000000000000000000000000421554402240000000000000000000000000000000344120054405005241455024500000000000000000523105542054000000000000000000000000000000244010254435000000000000000025541420554000430214450045000000000000000025501324550400000000000000000000000000000000000000000000250441500254000000000000000000000000000000244551204420000000000000000000000000000000133515143054000000000000000024452510445000000000000000003415524100450034455001440500000000000000000000000000000031515334150400425254401540005213505421040042530445514000244035554410,
   0x0⟩,
  ⟨0x3302d1c3183445a489b05f860c313309d66e,
   0x12055444220500125005444520000000000000000000000000000000124404052245001244545022400000000000000000000000000000000000000000000000000000000000210035541254000000000000000001550524205400413040555204000000000000000021544500025400000000000000000000000000000000000000000000014434555240000000000000000000000000000000000000000000005512200455040044155030442500000000000000000000000000000000000000000000551002444520000000000000000000000000000000442120054405004421255044500000000000000000331115543054000000000000000000000000000000442210054435000000000000000055441420554000034414250045000000000000000055221304550400000000000000000000000000000000000000000000552441000254000000000000000000000000000000442251504420000000000000000000000000000000325505142054000000000000000044552510445000000000000000005344542100450033455111440500000000000000000000000000000051335314150400524454201540001533205451040002440455514000442035554410,
   0x0⟩,
  ⟨0x701951921e3405a4993055c60c313309de6e,
   0x1054420552040015044250025400144020254405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014452520445000000000000000004150354445130000000000000000510440555204000000000000000051244500052400000000000000000000000000000000000000000000512404555240004210504442050000000000000000000000000000005214450005240000000000000000000000000000000000000000000000000000000000421505444250000000000000000000000000000000344120054405005441455024500000000000000000533125540054000000000000000000000000000000455210444052000000000000000025541420554000200414250045000000000000000025501324550400000000000000000000000000000024055140324500250441530154000000000000000000000000000000245031455240000000000000000000000000000000025440155024000000000000000024452510445000000000000000005304455100540043255401240500000000000000000000000000000025505324150400455254401540005204405551040052240455514000524034555410,
   0x0⟩,
  ⟨0x3a22c1ca1832e4a489b151260c303399d66e,
   0x14055242004500143052450045001543045153410000000000000000124450054435000000000000000000000000000000000000000000001255403455040000000000000000210445520054000000000000000051420405224500215540045504000000000000000000000000000000000000000000000000000000000000000000000000014254502240000000000000000044120550445300000000000000004315510435140000000000000000000000000000000000000000000000000000000000551234405540000000000000000000000000000000425105042254005521044055400000000000000000000000000000004201505422040000000000000000543110454135000000000000000000000000000000534214050245000000000000000044521505440200000000000000000000000000000000000000000000250441520054000000000000000000000000000000154431504450004435501044250000000000000000425305142054000000000000000052440515442000000000000000002405524100450044155031440500000000000000000000000000000050224504150400024254501240004202505421040022500445514000554434255410,
   0x0⟩,
  ⟨0x7818c1931a92d4a4892153260c303319de6e,
   0x1035455422040015054054520400155042240054001454051344530000000000000000000000000000000000000000000000000000000000000000000000000000000000000015453420554000000000000000000000000000000041250440224500510240245504000000000000000000000000000000000000000000000000000000000000000000000000415254402540005010455400540000000000000000000000000000003515400455040052140550225400000000000000000000000000000000000000000000451504435540004231044520450000000000000000000000000000004251544025400000000000000000000000000000003551400455040000000000000000341410354435000000000000000000000000000000432514400245000000000000000034141335440500000000000000000000000000000000000000000000255041240054000000000000000000000000000000542431504450002045421004250000000000000000255042140054000000000000000025404215542000000000000000004235044120450002545031250400000000000000000000000000000020054524150400425254401540002505405451040042205445214000254542535410,
   0x0⟩,
  ⟨0x6818c19a12b2f4a4893151260c303319de6e,
   0x1052450402540015024254005400000000000000001445022044250000000000000000000000000000000000000000000000000000000000000000000000000000000000000014405225442000000000000000000000000000000041250442204500512540045504000000000000000000000000000000000000000000000000000000000000000000000000412054422540005010455400540052140552205400000000000000005215400455040000000000000000000000000000000000000000000000000000000000451534405540004551044552400000000000000000204154050245004031544002450000000000000000000000000000000551403455040000000000000000344510314435000000000000000000000000000000433514420045000000000000000035541302550400000000000000000000000000000000000000000000052041540054000000000000000000000000000000244051254420001454351044530000000000000000205345140054000000000000000025450413554000000000000000004225044120450042145031440500000000000000000000000000000050254504150400422054421540005202405451040045520445514000455434255410,
   0x0⟩,
  ⟨0x4c19a11346b2d4a8897053060c323319dc6e,
   0x1045452225040000000000000000000000000000001445042220450015524004520400000000000000000000000000000000000000000000000000000000000000000000000014405422254000000000000000005120425400540041240550445300000000000000005145400255040000000000000000000000000000000000000000000000000000000000512534405540005210424455200000000000000000000000000000004214500544050042140550445000000000000000004113524500450000000000000000000000000000005441045552400000000000000000044154050245003441543035410000000000000000000000000000005341405552040000000000000000433410154435000000000000000000000000000000344514220045000000000000000045241505440200000000000000000000000000000000000000000000522041540054000000000000000000000000000000455431204450000000000000000000000000000000255405122054000000000000000045540510445000000000000000002445042120450042545001440500000000000000000000000000000002254504150400244054221540002034505521040054420455514000420452554410,
   0x0⟩,
  ⟨0x6819918c1431e5a2891155a60c303309df6e,
   0x1052400552040015024550025400000000000000001442020544250000000000000000000000000000000000000000000000000000000000000000000000000000000000000014425250442000000000000000003110532415340051250524205400000000000000000000000000000051144550145300000000000000000000000000000000000000000000512445532450000000000000000042140425204500501240055204000000000000000000000000000000000000000000000000000000000000000000000000421554402540000000000000000000000000000000255102045524002401544002450000000000000000000000000000000000000000000024510445524000344210054435000000000000000034551440554100433414250045000000000000000035521304550400000000000000000000000000000000000000000000055241500254000000000000000000000000000000244251504420004224501044250000000000000000522505142054000000000000000052440515442000000000000000002403544100450005544051540200000000000000000000000000000050024505120400422554401540000220505421040024520445514000255442535410,
   0x0⟩,
  ⟨0x6819818c14b1f5a2891151a60c303309df6e,
   0x1055402055240015004525002400000000000000001442020544250000000000000000000000000000000000000000000000000000000000000000000000000000000000000014425250442000000000000000005120402550240041240425204500000000000000000000000000000000000000000000000000000000000000000000000000000000000000412454202540000000000000000042140425204500501240055204000000000000000000000000000000000000000000000000000000000000000000000000421454202540005441055441530000000000000000133151043514002501455002540000000000000000000000000000000000000000000045513445524000344310154435000000000000000045541420554000433414250045000000000000000054451504450200000000000000000000000000000000000000000000055241500254000000000000000000000000000000244251504420002044501044250000000000000000522505142054000000000000000025440515442000000000000000002403544100450020554031550400000000000000000000000000000025024505120400422454201540000220505421040024520445514000455434255410,
   0x0⟩,
  ⟨0x6819818c14a1f7a2891950a60c303309df6e,
   0x1055400255040015004552005400000000000000001442024540250000000000000000000000000000000000000000000000000000000000000000000000000000000000000014425240452000000000000000005100455200540041240425204500000000000000000000000000000000000000000000000000000000000000000000000000000000000000412454202540000000000000000042140425204500501540025504000000000000000000000000000000000000000000000000000000000000000000000000421454202540002441024540250000000000000000055140025504000000000000000000000000000000000000000000000000000000000024415240452000344310454135005335150432540034551440554100433414350145000000000000000034431345420500000000000000000000000000000000000000000000055041520054000000000000000000000000000000244251404520005115451014530000000000000000511535141054000000000000000052254513245000000000000000002400544100450005504051540200000000000000000000000000000050054502150400422454201540000550205451040024550445514000255242535410,
   0x0⟩,
  ⟨0x782ac1d21a32c4a4893151260c303399d66e,
   0x1053451403540015044252005400134054250045001545042055400000000000000000000000000000000000000000000000000000000000000000000000001354410255040000000000000000410235541054000000000000000041520504225400315140342154000000000000000000000000000000000000000000000000000000000000000000000000514234505240005310144530450000000000000000000000000000005314410255040000000000000000000000000000000000000000000000000000000000351514405540000000000000000000000000000000524104052245003151544015430000000000000000000000000000004251503425040000000000000000542410054435000000000000000000000000000000534214050245000000000000000045251304550400000000000000000000000000000000000000000000250441520054000000000000000000000000000000042451504420002454051044530000000000000000425305142054000000000000000025450413554000000000000000002405524100450024045051440200000000000000000000000000000050244502150400024554201540004502205451040024500245514000542435534410,
   0x0⟩,
  ⟨0x5c1b31434c9294a8896057060c323319dc6e,
   0x1044535511340000000000000000145054220045001544052220540015434011235400000000000000000000000000000000000000000000000000000000000000000000000014053422554000410535444513005130425401540000000000000000000000000000003144510335140031441550325400000000000000000000000000000000000000000000413505444520000000000000000000000000000000000000000000000412520544050004124550045200000000000000005311425400540000000000000000000000000000005401045552400000000000000000000000000000005421340055420000000000000000000000000000003521410455040000000000000000435510114435000000000000000000000000000000345514220045000000000000000050241455540200000000000000000000000000000000000000000000502241540054000000000000000000000000000000450051444520000000000000000000000000000000254405122054000000000000000054520210445000000000000000002455042120450024554001240500000000000000000000000000000005224504150400240054221540003135415451040054320455514000540342555410,
   0x0⟩,
  ⟨0x3301e1834cb254a489f05b060c323319d46e,
   0x12050544452000125045442250000000000000000000000000000000124450052204001244055022540000000000000000000000000000000000000000000000000000000000000000000000002100544502450001440552205400014450552204005144530115340000000000000000000000000000000000000000000000000000000000215534405240000000000000000000000000000000000000000000004412500544050040124550045200000000000000003311544500450000000000000000000000000000003441025552400000000000000000442150054435005321544035410000000000000000000000000000005511403455040000000000000000445510014435000000000000000000000000000000035514420045000000000000000025441305520400000000000000000000000000000000000000000000554241000254000000000000000000000000000000441131534450000000000000000000000000000000534415123054000000000000000035540211445000000000000000003255044120450033545111440500000000000000000000000000000055224304150400520054421540000244505521040015331445514000440352554410,
   0x0⟩,
  ⟨0x611911891451231119095fee05303301dfee,
   0x1055200455040015025004550400000000000000000000000000000000000000000000000000000000001442244022450000000000000000000000000000000000000000000014422445224000000000000000005120055400540000000000000000000000000000000000000000000041244220442500000000000000000000000000000000000000000000412442254420000000000000000052100554005400000000000000000000000000000042144220442500000000000000000000000000000000000000000000421442254420000000000000000025015004550400000000000000002441244022450000000000000000000000000000000000000000000024412445224000000000000000002055100455040024421440224500000000000000000000000000000000000000000000244214452240000000000000000042244120442500205501540054000000000000000000000000000000422441254420004224421044250000000000000000250055140054000000000000000042244215442000344334410345003443344130450043344331440500000000000000000000000000000025005504150400244224451240002055005451040024422445214000422442254410,
   0x0⟩,
  ⟨0x7c0a62d30a9894cc866133291950cb46503e,
   0x1053544141530015043445151300135045145143001345045145130015354014154300000000000000000000000000000000000000000000000000000000000000000000000000000000000000510204454250000000000000000000000000000000513140543541003151450431450000000000000000000000000000000000000000000031541541340500000000000000005310415453410000000000000000000000000000003515410413450035151440431500000000000000000000000000000000000000000000000000000000005131044545310000000000000000000000000000003151544041350034515114043500000000000000000000000000000000000000000000520410425450000000000000000000000000000000341515340415003145153140450000000000000000000000000000000000000000000000000000000000000000000000003541511340450035145143140500000000000000001354341051540000000000000000000000000000001534341515040053413115454000143543510514000000000000000000000000000000413513514540001343541510540000000000000000145353241450005204345251040015435325414000431315545410,
   0x0⟩]

end SmallMaps

namespace SmallMaps

def atlas : ℕ → List Entry
  | 6 => table6
  | 7 => table7
  | 8 => table8
  | 9 => table9
  | 10 => table10
  | 11 => table11
  | 12 => table12
  | _ => []

lemma segment {xs : List Entry} {p : Entry → Bool} (k : ℕ)
    (first : (xs.take k).all p = true) (rest : (xs.drop k).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop k xs,List.all_append,first,rest]
  rfl

-- Small independent kernel reductions keep the peak memory bounded.
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem certified : Catalogue atlas where
  init := ⟨_,List.getElem_mem (show 0 < table6.length by decide),rfl⟩
  last := ⟨_,List.getElem_mem (show 86 < table12.length by decide),rfl⟩
  tested := by
    intro n h
    interval_cases n
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply segment 5
      · decide +kernel
      decide +kernel
    · iterate 4
        apply segment 5
        · decide +kernel
      decide +kernel
    · iterate 8
        apply segment 10
        · decide +kernel
      decide +kernel

end SmallMaps

open SmallMaps

theorem OMA.solution : OMA.R_mo_334039_R1.H1 := by
  intro n G r d lowerBound upperBound
  have small : Fintype.card (Fin n) ≤ 12 := by simpa using upperBound
  have listed := certified.list_all 12 _ G (ofSphere r lowerBound) small small
  unfold Listed at listed
  rw [Fintype.card_fin] at listed
  obtain ⟨row,mem,f,L⟩ := listed
  obtain ⟨a,b,lt,le,edge,orient⟩ := L.ordered d.adj
  have ok := List.all_eq_true.mp (certified.tested n upperBound) row mem
  rcases (read_entry ok lt le edge).1 with h|h
  · exact Or.inl (exceptional r d L orient h)
  · exact Or.inr (coloring d L orient h)
