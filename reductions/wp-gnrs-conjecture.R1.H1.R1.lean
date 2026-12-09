import OMAReductions.R_wp_gnrs_conjecture_R1

-- Reduction wp-gnrs-conjecture.R1.H1.R1 of step wp-gnrs-conjecture.R1.H1
-- Credit: @ordinarybob

/-!
# Lossless one-point gluing and the pentagonal obstruction

A single retraction into each side constructs a common cut family on the union.
Iterating this construction incurs no additional distortion. The remaining two
problems concern only indecomposable terminal subsets, distinguished by the
five-point cut inequalities. An explicit nine-cut certificate realizes the sharp
four-thirds loss on three two-edge paths with common endpoints.
For context see the exact complete bipartite calculation, arXiv:2602.23745.
-/
namespace OMA.R_wp_gnrs_conjecture_R1_H1_R1
open OMA.S_wp_gnrs_conjecture Finset

private structure Family (V : Type*) where
  n : ℕ
  cut : Fin n → V → Bool
  w : Fin n → ℝ
  pos : ∀i,0≤w i

private def total {V : Type*} (f : Family V) (u v : V) :=
  ∑ i, if f.cut i u=f.cut i v then 0 else f.w i

private theorem total_self {V : Type*} (f : Family V) (u : V) : total f u u=0 := by simp [total]
private theorem total_triangle {V : Type*} (f : Family V) (u v x : V) : total f u x ≤ total f u v+total f v x := by
  simp only [total,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases f.cut i u <;> cases f.cut i v <;> cases f.cut i x <;> simp <;> linarith [f.pos i]

private def joinF {U V W : Type*} (f : Family U) (g : Family V) (l : W→U) (r : W→V) : Family W where
  n := f.n+g.n
  cut := Fin.addCases (fun i x => f.cut i (l x)) (fun i x => g.cut i (r x))
  w := Fin.addCases f.w g.w
  pos := fun i => Fin.addCases (fun j => by simp [f.pos j]) (fun j => by simp [g.pos j]) i

private theorem total_join {U V W : Type*} (f : Family U) (g : Family V) (l : W→U) (r : W→V) (x y : W) :
    total (joinF f g l r) x y=total f (l x) (l y)+total g (r x) (r y) := by
  let col (i : Fin (f.n+g.n)) := if (joinF f g l r).cut i x=(joinF f g l r).cut i y then (0:ℝ) else (joinF f g l r).w i
  calc total (joinF f g l r) x y = ∑i,col i := rfl
       _ = (∑i : Fin f.n,col (i.castAdd g.n)) + ∑j : Fin g.n,col (j.natAdd f.n) := Fin.sum_univ_add col
       _ = _ := by simp [col,joinF,total]

private def packs {V : Type*} (d : V→V→ℝ) (C : ℝ) (U : Finset V) : Prop :=
  ∃ f : Family V, ∀u∈U,∀v∈U,d u v≤total f u v ∧ total f u v≤C*d u v

private def retract {V : Type*} [DecidableEq V] (A : Finset V) (o x : V) := if x∈A then x else o
private theorem retr_mem {V : Type*} [DecidableEq V] {A : Finset V} {o : V} (h : o∈A) (x : V) : retract A o x∈A := by
  unfold retract;split <;> assumption

private def sep {V : Type*} [DecidableEq V] (d : V→V→ℝ) (U A B : Finset V) (o : V) : Prop :=
  A⊂U ∧ B⊂U ∧ A∪B=U ∧ A∩B={o} ∧ o∈A ∧ o∈B ∧
  ∀x∈U,∀y∈U,d x y=d (retract A o x) (retract A o y)+d (retract B o x) (retract B o y)

private def atom {V : Type*} [DecidableEq V] (d : V→V→ℝ) (U : Finset V) :=
  ¬∃ A B o,sep d U A B o

/-- Gluing two weighted cut families at a single common point incurs no
increase in distortion. The embeddings may use unrelated cuts and weights. -/
theorem one_point {V : Type*} [DecidableEq V] {d : V→V→ℝ} {C : ℝ} {U A B : Finset V} {o : V}
    (h : sep d U A B o) (left : packs d C A) (right : packs d C B) : packs d C U := by
  obtain ⟨_,_,_,_,oA,oB,eq⟩ := h
  obtain ⟨f,lf⟩ := left
  obtain ⟨g,rg⟩ := right
  refine ⟨joinF f g (retract A o) (retract B o),?_⟩
  intro x hx y hy
  rw [total_join,eq x hx y hy,mul_add]
  have h1 := lf _ (retr_mem oA x) _ (retr_mem oA y)
  have h2 := rg _ (retr_mem oB x) _ (retr_mem oB y)
  exact ⟨add_le_add h1.1 h2.1,add_le_add h1.2 h2.2⟩

/-- Induction on strict subsets permits any finite depth of one-point
separators with the same distortion constant throughout. -/
theorem glue_all {V : Type*} [DecidableEq V] {d : V→V→ℝ} {C : ℝ} (U : Finset V)
    (base : ∀T⊆U,atom d T→packs d C T) : packs d C U := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : atom d U
    · exact base U (Subset.refl _) h
    · obtain ⟨A,B,o,hsep⟩ := Classical.not_not.mp (show ¬¬∃A B o,sep d U A B o from h)
      apply one_point hsep
      · exact ih A hsep.1 (fun T ht => base T (ht.trans hsep.1.subset))
      · exact ih B hsep.2.1 (fun T ht => base T (ht.trans hsep.2.1.subset))

/-- The pentagonal inequality on two anchors and three middle vertices. -/
private def pent {V : Type*} (d : V→V→ℝ) (a b x y z : V) : Prop :=
  d a b+d x y+d x z+d y z ≤ d a x+d a y+d a z+d b x+d b y+d b z

theorem cut_pent {V : Type*} (f : Family V) (a b x y z : V) : pent (total f) a b x y z := by
  unfold pent total
  simp only [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases h1 : f.cut i a <;> cases h2 : f.cut i b <;> cases h3 : f.cut i x <;>
    cases h4 : f.cut i y <;> cases h5 : f.cut i z <;> simp <;> linarith [f.pos i]

/-- Three unit two-edge paths with the same pair of endpoints force
distortion at least 4/3, even if the common edge of weight 2 is retained. -/
theorem two_point_loss {V : Type*} (f : Family V) (C : ℝ) (a b x y z : V)
    (large : 2≤total f a b ∧ 2≤total f x y ∧ 2≤total f x z ∧ 2≤total f y z)
    (small : total f a x≤C ∧ total f a y≤C ∧ total f a z≤C ∧ total f b x≤C ∧ total f b y≤C ∧ total f b z≤C) :
    4/3≤C := by
  obtain ⟨h1,h2,h3,h4⟩ := large
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := small
  have h := cut_pent f a b x y z
  unfold pent at h
  linarith

private noncomputable def ofSet {V : Type*} (S : Finset ℕ) (cut : ℕ→V→Bool) (a : ℕ→ℝ) (ha : ∀ i∈S,0≤a i) : Family V :=
  let e := (Fintype.equivFin ↥S).symm
  ⟨Fintype.card ↥S,fun i => cut (e i),fun i => a (e i),fun i => ha _ (e i).2⟩
private theorem ofSet_total {V : Type*} (S : Finset ℕ) (cut : ℕ→V→Bool) (a : ℕ→ℝ) (ha : ∀ i∈S,0≤a i) (u v : V) :
    total (ofSet S cut a ha) u v=∑i∈S,if cut i u=cut i v then 0 else a i := by
  let g (i : ℕ) := if cut i u=cut i v then (0:ℝ) else a i
  let e := (Fintype.equivFin ↥S).symm
  calc total (ofSet S cut a ha) u v=∑i : Fin (Fintype.card ↥S),g (e i) := rfl
       _ = ∑i : ↥S,g i := Fintype.sum_equiv e _ _ fun _ => rfl
       _ = ∑i∈S,g i := Finset.sum_coe_sort _ _

private def fromI {V : Type*} (f : Family V) (i : ℕ) : V→Bool := if h : i<f.n then f.cut ⟨i,h⟩ else fun _ => false
private def fromW {V : Type*} (f : Family V) (i : ℕ) : ℝ := if h : i<f.n then f.w ⟨i,h⟩ else 0
private theorem from_pos {V : Type*} (f : Family V) (i : ℕ) (hi : i∈range f.n) : 0≤fromW f i := by
  simp [fromW,mem_range.mp hi,f.pos]
private theorem from_total {V : Type*} (f : Family V) (u v : V) :
    (∑i∈range f.n,if fromI f i u=fromI f i v then 0 else fromW f i)=total f u v := by
  rw [←Fin.sum_univ_eq_sum_range (fun i => if fromI f i u=fromI f i v then 0 else fromW f i)]
  simp [total,fromI,fromW]

private def fiveMask (i : Fin 9) : ℕ := ([5,9,17,6,10,18,4,8,16] : List ℕ)[i.val]!
private def fiveBit (i : Fin 9) (x : Fin 5) : Bool := (fiveMask i).testBit x.val
private noncomputable def fiveFamily : Family (Fin 5) :=
  ⟨9,fiveBit,fun _ => 1/3,fun _ => by norm_num⟩
private theorem five_table (u v : Fin 5) :
    (∑i : Fin 9,if fiveBit i u=fiveBit i v then (0:ℕ) else 1) =
      if u=v then 0 else if (u.val<2 ↔ v.val<2) then 6 else 4 := by
  have tab : ∀u v : Fin 5,(∑i : Fin 9,if fiveBit i u=fiveBit i v then (0:ℕ) else 1) =
      if u=v then 0 else if (u.val<2 ↔ v.val<2) then 6 else 4 := by decide +kernel
  exact tab u v

/-- Nine explicit cuts attain the lower bound on the five vertices. -/
theorem attain_two_point (u v : Fin 5) :
    total fiveFamily u v=if u=v then 0 else if (u.val<2 ↔ v.val<2) then 2 else 4/3 := by
  let bits (i : Fin 9) : ℕ := if fiveBit i u=fiveBit i v then 0 else 1
  have tab : ∑i,bits i=if u=v then 0 else if (u.val<2 ↔ v.val<2) then 6 else 4 := five_table u v
  have rep : total fiveFamily u v=(∑i,(bits i:ℝ))/3 := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro i _
    by_cases h : fiveBit i u=fiveBit i v <;> simp [fiveFamily,bits,h]
  rw [rep,←Nat.cast_sum,tab]
  by_cases eq : u=v <;> by_cases side : u.val<2 ↔ v.val<2 <;> simp only [if_pos,if_neg,eq,side,not_false_eq_true] <;> norm_num

private noncomputable def distN {n : ℕ} (G : SimpleGraph (Fin n)) (z : Sym2 (Fin n)→ℕ) := weightedDist G (fun e => (z e:ℝ))
private def passes {V : Type*} (d : V→V→ℝ) (U : Finset V) : Prop :=
  ∀a∈U,∀b∈U,∀x∈U,∀y∈U,∀z∈U,pent d a b x y z

/-- The terminal metrics admitting no further one-point split and satisfying
every five-point cut inequality. -/
def H1 : Prop := ∀t : ℕ,∃C : ℝ,1≤C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  ¬IsMinor (⊤ : SimpleGraph (Fin t)) G → G.Connected → ∀z : Sym2 (Fin n)→ℕ,
  ∀U : Finset (Fin n),atom (distN G z) U → passes (distN G z) U → packs (distN G z) C U

/-- The indecomposable terminal metrics possessing a five-point violation.
They necessarily have a quantitative obstruction to distortion one. -/
def H2 : Prop := ∀t : ℕ,∃C : ℝ,1≤C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  ¬IsMinor (⊤ : SimpleGraph (Fin t)) G → G.Connected → ∀z : Sym2 (Fin n)→ℕ,
  ∀U : Finset (Fin n),atom (distN G z) U → ¬passes (distN G z) U → packs (distN G z) C U

theorem metric_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (con : G.Connected) (z : Sym2 (Fin n)→ℕ) (x y : Fin n) : 0≤distN G z x y := by
  let _ : Nonempty (G.Walk x y) := con.preconnected x y
  apply le_ciInf
  intro walk
  exact List.sum_nonneg (by intro v hv;obtain ⟨e,_,rfl⟩ := List.mem_map.mp hv;positivity)

theorem walk_upper {n : ℕ} {G : SimpleGraph (Fin n)} (f : Family (Fin n)) (C : ℝ) (z : Sym2 (Fin n)→ℕ)
    (edge : ∀u v,G.Adj u v → total f u v≤C*(z s(u,v):ℝ)) {x y : Fin n} (p : G.Walk x y) :
    total f x y ≤ C*(p.edges.map (fun e => (z e:ℝ))).sum := by
  induction p with
  | nil => simp [total]
  | @cons u v w uv tail ih =>
    simp only [SimpleGraph.Walk.edges_cons,List.map_cons,List.sum_cons,mul_add]
    exact (total_triangle f u v w).trans (add_le_add (edge u v uv) ih)

theorem metric_upper {n : ℕ} {G : SimpleGraph (Fin n)} (con : G.Connected) (f : Family (Fin n)) (C : ℝ)
    (cp : 0<C) (z : Sym2 (Fin n)→ℕ) (edge : ∀u v,G.Adj u v → total f u v≤C*(z s(u,v):ℝ)) (u v : Fin n) :
    total f u v≤C*distN G z u v := by
  let _ : Nonempty (G.Walk u v) := con.preconnected u v
  rw [mul_comm C]
  apply (div_le_iff₀ cp).mp
  apply le_ciInf
  intro p
  apply (div_le_iff₀ cp).mpr
  simpa [mul_comm] using walk_upper f C z edge p

theorem exact_converse (orig : OMA.R_wp_gnrs_conjecture_R1.H1) : H1 ∧ H2 := by
  have pack (t : ℕ) : ∃C : ℝ,1≤C ∧ ∀(n : ℕ) (G : SimpleGraph (Fin n)),¬IsMinor (⊤ : SimpleGraph (Fin t)) G →
      G.Connected → ∀z : Sym2 (Fin n)→ℕ,∀U : Finset (Fin n),packs (distN G z) C U := by
    obtain ⟨C,hC,old⟩ := orig t
    refine ⟨C,hC,?_⟩
    intro n G ex con z U
    obtain ⟨S,cut,a,ha,lo,hi⟩ := old n G ex con z
    let f := ofSet S cut a ha
    have edge (u v : Fin n) (uv : G.Adj u v) : total f u v≤C*(z s(u,v):ℝ) := by
      rw [show total f u v=_ from ofSet_total S cut a ha u v];exact hi u v uv
    refine ⟨f,fun u _ v _ => ⟨?_,metric_upper con f C (by linarith) z edge u v⟩⟩
    rw [show total f u v=_ from ofSet_total S cut a ha u v];exact lo u v
  constructor <;> intro t <;> obtain ⟨C,hC,h⟩ := pack t <;>
    exact ⟨C,hC,fun n G ex con z U _ _ => h n G ex con z U⟩

theorem main : H1 → H2 → OMA.R_wp_gnrs_conjecture_R1.H1 := by
  intro good bad t
  obtain ⟨a,ha,one⟩ := good t
  obtain ⟨b,hb,two⟩ := bad t
  let C := max a b
  refine ⟨C,ha.trans (le_max_left _ _),?_⟩
  intro n G ex con z
  let d := distN G z
  have monotone (U : Finset (Fin n)) {q : ℝ} (le : q≤C) (h : packs d q U) : packs d C U := by
    obtain ⟨F,hF⟩ := h
    exact ⟨F,fun x hx y hy => ⟨(hF x hx y hy).1,
      (hF x hx y hy).2.trans (mul_le_mul_of_nonneg_right le (metric_nonneg G con z x y))⟩⟩
  have all := glue_all (d:=d) (C:=C) (univ : Finset (Fin n)) (by
    intro U _ hu
    by_cases five : passes d U
    · exact monotone U (le_max_left _ _) (one n G ex con z U hu five)
    · exact monotone U (le_max_right _ _) (two n G ex con z U hu five))
  obtain ⟨f,bounds⟩ := all
  refine ⟨range f.n,fromI f,fromW f,from_pos f,?_,?_⟩
  · intro u v;rw [from_total];exact (bounds u (mem_univ _) v (mem_univ _)).1
  · intro u v uv
    rw [from_total]
    have path := OMA.R_wp_gnrs_conjecture_R1.walk_cost_le (fun e => (z e:ℝ))
      (fun _ _ => by positivity) (SimpleGraph.Walk.cons uv SimpleGraph.Walk.nil)
    have dv : d u v ≤ (z s(u,v):ℝ) := by simpa [d,distN] using path
    exact (bounds u (mem_univ _) v (mem_univ _)).2.trans (mul_le_mul_of_nonneg_left dv (ha.trans (le_max_left _ _) |> le_trans (by norm_num : (0:ℝ)≤1)))

end OMA.R_wp_gnrs_conjecture_R1_H1_R1

