import OMAStatements.S_arxiv_2111_01213

open OMA.S_arxiv_2111_01213
namespace RAEx
abbrev RR (X : Type*) := SetRel X X
abbrev box {X : Type*} (a b : Set X) : RR X := a ×ˢ b
abbrev row {X : Type*} (a : Set X) : RR X := box a Set.univ
abbrev col {X : Type*} (a : Set X) : RR X := box Set.univ a
abbrev joinOp : Op := .inr (.inr 0)

def sig : Signature := fun o => match o with
  | .inl _ => True
  | .inr (.inr k) => k ≠ 1
  | _ => False

structure CAlg (X : Type*) where
  C : Set (RR X)
  fin : C.Finite
  zero : ∅ ∈ C
  one : SetRel.id ∈ C
  top : Set.univ ∈ C
  add : ∀ {a b}, a ∈ C → b ∈ C → a ∪ b ∈ C
  mul : ∀ {a b : RR X}, a ∈ C → b ∈ C → a.comp b ∈ C

lemma CAlg.closed {X} (c : CAlg X) (o : Op) (h : o ∈ sig) (r : Fin (arity o) → RR X) (hr : ∀ i, r i ∈ c.C) : concreteOp X o r ∈ c.C := by
  rcases o with k | k | k
  · fin_cases k
    · exact c.zero
    · exact c.top
    · exact c.one
  · exact False.elim h
  · fin_cases k
    · exact c.add (hr (0 : Fin 2)) (hr (1 : Fin 2))
    · exact (h rfl).elim
    · exact c.mul (hr (0 : Fin 2)) (hr (1 : Fin 2))

structure H {X : Type*} (c : CAlg X) (Y : Type*) where
  f : RR X → RR Y
  inj : Set.InjOn f c.C
  zero : f ∅ = ∅
  one : f SetRel.id = SetRel.id
  top : f Set.univ = Set.univ
  add : ∀ {a b}, a ∈ c.C → b ∈ c.C → f (a ∪ b) = f a ∪ f b
  mul : ∀ {a b : RR X}, a ∈ c.C → b ∈ c.C → f (a.comp b) = (f a).comp (f b)

lemma H.mono {X Y} {c : CAlg X} (h : H c Y) {a b : RR X} (ha : a ∈ c.C) (hb : b ∈ c.C) (hab : a ⊆ b) : h.f a ⊆ h.f b := by
  have he := h.add ha hb
  rw [Set.union_eq_right.mpr hab] at he
  exact Set.union_eq_right.mp he.symm

universe u v w

def liftR {X : Type} (r : RR X) : RR (ULift.{v} X) := {p | (p.1.down,p.2.down) ∈ r}
lemma lift_inj {X : Type} : Function.Injective (@liftR.{v} X) := by
  intro r s h
  ext ⟨x,y⟩; exact Set.ext_iff.mp h (ULift.up x,ULift.up y)
lemma lift_op {X : Type} (o : Op) (r : Fin (arity o) → RR X) : liftR.{v} (concreteOp X o r) = concreteOp _ o (fun i => liftR (r i)) := by
  rcases o with k | k | k
  · fin_cases k
    · rfl
    · rfl
    · ext ⟨⟨x⟩,⟨y⟩⟩; simp [liftR,concreteOp,SetRel.id]
  · fin_cases k <;> rfl
  · fin_cases k
    · rfl
    · rfl
    · ext ⟨⟨x⟩,⟨y⟩⟩; exact ⟨fun ⟨m,h,g⟩ => ⟨ULift.up m,h,g⟩,fun ⟨m,h,g⟩ => ⟨m.down,h,g⟩⟩

lemma from_frp {X : Type} (c : CAlg X) (frp : FiniteRepresentationProperty.{u,v,w} sig) : ∃ (Y : Type w) (_ : Finite Y), Nonempty (H c Y) := by
  classical
  let A := ULift.{u} c.C
  let a : ReductAlgebra sig A := fun o r => ⟨⟨concreteOp X o.val (fun i => (r i).down.val),c.closed _ o.property _ (fun i => (r i).down.property)⟩⟩
  let t : A → RR X := fun z => z.down.val
  have ti : Function.Injective t := Subtype.val_injective.comp ULift.down_injective
  let _ : Finite c.C := c.fin.to_subtype
  have hN : Nonempty A := ⟨⟨⟨_,c.one⟩⟩⟩
  obtain ⟨Y,hY,e,he⟩ := frp A hN inferInstance a ⟨ULift.{v} X,⟨fun z => liftR (t z),lift_inj.comp ti⟩,fun o r => lift_op _ _⟩
  let f : RR X → RR Y := fun d => if hd : d ∈ c.C then e ⟨⟨d,hd⟩⟩ else ∅
  have spec (o : Op) (ho : o ∈ sig) (r : Fin (arity o) → RR X) (hr : ∀ i, r i ∈ c.C) : f (concreteOp X o r) = concreteOp Y o (fun i => f (r i)) := by
    simpa [f,c.closed o ho r hr,hr,a] using he ⟨o,ho⟩ (fun i => ⟨⟨r i,hr i⟩⟩)
  refine ⟨Y,hY,⟨⟨f,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro a ha b hb heq
    simp only [f,dif_pos ha,dif_pos hb,EmbeddingLike.apply_eq_iff_eq] at heq
    exact congrArg t heq
  · exact spec (.inl 0) trivial (fun _ => ∅) (fun _ => c.zero)
  · exact spec (.inl 2) trivial (fun _ => ∅) (fun _ => c.zero)
  · exact spec (.inl 1) trivial (fun _ => ∅) (fun _ => c.zero)
  · intro a b ha hb; exact spec joinOp (by change (0 : Fin 3) ≠ 1; decide) ![a,b] (fun i => by fin_cases i <;> assumption)
  · intro a b ha hb; exact spec composition (by change (2 : Fin 3) ≠ 1; decide) ![a,b] (fun i => by fin_cases i <;> assumption)

section Closure
variable {X : Type*}
def pre (a : RR X) (s : Set X) := {x | ∃ y ∈ s, (x,y) ∈ a}
def post (a : RR X) (s : Set X) := {y | ∃ x ∈ s, (x,y) ∈ a}
def basis (g : Set (RR X)) (l : Set (Set X)) :=
  insert ∅ (g ∪ Set.image2 box (Set.image2 pre g l) (Set.image2 post g l))
def carr (g : Set (RR X)) (l : Set (Set X)) := Set.sUnion '' (basis g l).powerset

lemma carr_fin {g : Set (RR X)} {l : Set (Set X)} (hg : g.Finite) (hl : l.Finite) : (carr g l).Finite := by
  apply Set.Finite.image
  apply Set.Finite.powerset
  exact (hg.union ((hg.image2 _ hl).image2 _ (hg.image2 _ hl))).insert _

lemma comp_box (r : RR X) (A B : Set X) : r.comp (box A B) = box (pre r A) B := by
  ext ⟨x,y⟩; constructor
  · rintro ⟨k,hk,ha,hb⟩; exact ⟨⟨k,ha,hk⟩,hb⟩
  · rintro ⟨⟨k,ha,hk⟩,hb⟩; exact ⟨k,hk,ha,hb⟩
lemma box_comp (r : RR X) (A B : Set X) : (box A B).comp r = box A (post r B) := by
  ext ⟨x,y⟩; constructor
  · rintro ⟨k,⟨ha,hb⟩,hk⟩; exact ⟨ha,k,hb,hk⟩
  · rintro ⟨ha,k,hb,hk⟩; exact ⟨k,⟨ha,hb⟩,hk⟩
lemma pre_comp (r s : RR X) (A : Set X) : pre (r.comp s) A = pre r (pre s A) := by
  ext x; simp only [pre, Set.mem_ofPred_eq, SetRel.mem_comp]; grind
lemma post_comp (r s : RR X) (A : Set X) : post (r.comp s) A = post s (post r A) := by
  ext x; simp only [post, Set.mem_ofPred_eq, SetRel.mem_comp]; grind

lemma basis_comp {g : Set (RR X)} {l : Set (Set X)} (hg : ∀ r ∈ g, ∀ s ∈ g, r.comp s ∈ g)
    (r : RR X) (hr : r ∈ basis g l) (s : RR X) (hs : s ∈ basis g l) : r.comp s ∈ basis g l := by
  rcases hr with rfl | hr | ⟨a,ha,b,hb,rfl⟩
  · exact Or.inl (SetRel.empty_comp _)
  · rcases hs with rfl | hs | ⟨c,⟨t,ht,k,hk,rfl⟩,d,hd,rfl⟩
    · exact Or.inl (SetRel.comp_empty _)
    · exact Or.inr (Or.inl (hg _ hr _ hs))
    · rw [comp_box, ← pre_comp]; exact Or.inr (Or.inr ⟨_,⟨_,hg _ hr _ ht,_,hk,rfl⟩,_,hd,rfl⟩)
  · rcases hs with rfl | hs | ⟨c,hc,d,hd,rfl⟩
    · exact Or.inl (SetRel.comp_empty _)
    · obtain ⟨t,ht,k,hk,rfl⟩ := hb
      rw [box_comp, ← post_comp]; exact Or.inr (Or.inr ⟨_,ha,_,⟨_,hg _ ht _ hs,_,hk,rfl⟩,rfl⟩)
    · by_cases h : (b ∩ c).Nonempty
      · obtain ⟨z,hb',hc'⟩ := h
        refine Or.inr (Or.inr ⟨a,ha,d,hd,?_⟩)
        ext ⟨x,y⟩; exact ⟨fun ⟨h₁,h₂⟩ => ⟨z,⟨h₁,hb'⟩,hc',h₂⟩, fun ⟨_,h₁,h₂⟩ => ⟨h₁.1,h₂.2⟩⟩
      · apply Or.inl; apply Set.eq_empty_iff_forall_notMem.mpr
        rintro ⟨x,y⟩ ⟨z,hz,hz'⟩; exact h ⟨z,hz.2,hz'.1⟩

lemma mem_carr {g : Set (RR X)} {l : Set (Set X)} {r} (h : r ∈ basis g l) : r ∈ carr g l :=
  ⟨{r},Set.singleton_subset_iff.mpr h,Set.sUnion_singleton _⟩
lemma carr_union {g : Set (RR X)} {l : Set (Set X)} {r s : RR X} (hr : r ∈ carr g l) (hs : s ∈ carr g l) : r ∪ s ∈ carr g l := by
  obtain ⟨a,ha,rfl⟩ := hr; obtain ⟨b,hb,rfl⟩ := hs
  exact ⟨a ∪ b,Set.union_subset ha hb,Set.sUnion_union _ _⟩
lemma carr_comp {g : Set (RR X)} {l : Set (Set X)} (hg : ∀ r ∈ g, ∀ s ∈ g, r.comp s ∈ g)
    {r s : RR X} (hr : r ∈ carr g l) (hs : s ∈ carr g l) : r.comp s ∈ carr g l := by
  obtain ⟨a,ha,rfl⟩ := hr; obtain ⟨b,hb,rfl⟩ := hs
  refine ⟨Set.image2 SetRel.comp a b, ?_,?_⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩; exact basis_comp hg _ (ha hx) _ (hb hy)
  · ext ⟨x,y⟩; constructor
    · rintro ⟨_,⟨r,hr,s,hs,rfl⟩,z,hz,hz'⟩; exact ⟨z,⟨r,hr,hz⟩,s,hs,hz'⟩
    · rintro ⟨z,⟨r,hr,hz⟩,s,hs,hz'⟩; exact ⟨_,⟨r,hr,s,hs,rfl⟩,z,hz,hz'⟩
lemma box_in {g : Set (RR X)} {l : Set (Set X)} (hi : SetRel.id ∈ g) {a b} (ha : a ∈ l) (hb : b ∈ l) : box a b ∈ carr g l := by
  apply mem_carr; refine Or.inr (Or.inr ⟨a,⟨_,hi,_,ha,?_⟩,b,⟨_,hi,_,hb,?_⟩,rfl⟩)
  · ext; simp [pre,SetRel.id]
  · ext; simp [post,SetRel.id]
end Closure

abbrev X := ℕ ⊕ Bool
abbrev p : X := .inr false
abbrev q : X := .inr true
abbrev S : Set X := Set.range Sum.inl
abbrev T : Set X := Set.range (fun n : ℕ => (Sum.inl (n+1) : X))
abbrev B : Set X := {p,q}
abbrev I : RR X := SetRel.id
abbrev U : RR X := Set.univ

def F : RR X := {z | z.2 = p ∨ z.1 ∈ B ∨ ∃ n : ℕ, z = (Sum.inl n,Sum.inl (n+1))}
def K : RR X := {z | z.2 = q ∨ z.1 = q ∨ ∃ n : ℕ, z = (Sum.inl (n+1),Sum.inl n)}

lemma sat (R V : RR X) (m : X) (h : ∀ x, (x,m) ∈ R) (g : ∀ y, (m,y) ∈ V) : R.comp V = U := by
  ext ⟨x,y⟩; exact ⟨fun _ => trivial, fun _ => ⟨m,h _,g _⟩⟩

lemma FF : F.comp F = U := sat _ _ p (fun _ => Or.inl rfl) (fun _ => Or.inr (Or.inl (Or.inl rfl)))
lemma KK : K.comp K = U := sat _ _ q (fun _ => Or.inl rfl) (fun _ => Or.inr (Or.inl rfl))
lemma KF : K.comp F = U := sat _ _ q (fun _ => Or.inl rfl) (fun _ => Or.inr (Or.inl (Or.inr rfl)))
lemma FU : F.comp U = U := sat _ _ p (fun _ => Or.inl rfl) (fun _ => trivial)
lemma KU : K.comp U = U := sat _ _ q (fun _ => Or.inl rfl) (fun _ => trivial)
lemma UF : U.comp F = U := sat _ _ p (fun _ => trivial) (fun _ => Or.inr (Or.inl (Or.inl rfl)))
lemma UK : U.comp K = U := sat _ _ q (fun _ => trivial) (fun _ => Or.inr (Or.inl rfl))
lemma UU : U.comp U = U := sat _ _ q (fun _ => trivial) (fun _ => trivial)

abbrev core : Set (RR X) := {I,F,K,F.comp K,U}
lemma comp_core {a b : RR X} (ha : a ∈ core) (hb : b ∈ core) : a.comp b ∈ core := by
  simp only [core,Set.mem_insert_iff,Set.mem_singleton_iff] at *
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl <;> simp only [I,SetRel.id_comp,SetRel.comp_id,SetRel.comp_assoc,FF,KK,KF,UF,UK,FU,KU,UU,true_or,or_true,eq_self] <;> simp only [← SetRel.comp_assoc,FF,KK,KF,UF,UK,FU,KU,UU,true_or,or_true,eq_self]

lemma guard : F.comp K ⊆ (I ∪ row B) ∪ col B := by
  rintro ⟨x,y⟩ ⟨z,hf,hk⟩
  by_cases hx : x ∈ B
  · exact Or.inl (Or.inr ⟨hx,trivial⟩)
  by_cases hy : y ∈ B
  · exact Or.inr ⟨trivial,hy⟩
  apply Or.inl; apply Or.inl
  change x = y
  rcases hf with hz | hb | ⟨n,hn⟩ <;> rcases hk with hq | hq | ⟨m,hm⟩ <;> simp_all [B,p,q]

lemma totalF : row S ⊆ F.comp (row T) := by
  rintro ⟨_,y⟩ ⟨⟨n,rfl⟩,_⟩
  exact ⟨Sum.inl (n+1), Or.inr (Or.inr ⟨n,rfl⟩),⟨n,rfl⟩,trivial⟩
lemma totalK : row T ⊆ K.comp (row S) := by
  rintro ⟨_,y⟩ ⟨⟨n,rfl⟩,_⟩
  exact ⟨Sum.inl n, Or.inr (Or.inr ⟨n,rfl⟩),⟨n,rfl⟩,trivial⟩
lemma properT : row T ≠ row S := by
  intro h
  have hh : (Sum.inl 0,p) ∈ row T := h.symm ▸ (show (Sum.inl 0,p) ∈ row S from ⟨⟨0,rfl⟩,trivial⟩)
  obtain ⟨n,hn⟩ := hh.1; simp at hn
lemma smallT : row T ⊆ row S := by rintro ⟨_,y⟩ ⟨⟨n,rfl⟩,_⟩; exact ⟨⟨_,rfl⟩,trivial⟩
lemma mixed (a b : Set X) (h : Disjoint a b) : (col a).comp (row b) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ ⟨k,hk,hk'⟩; exact Set.disjoint_left.mp h hk.2 hk'.1
lemma separate : Disjoint B S := by simp [B,S,p,q]
lemma cover : col B ∪ col S = U := by
  apply Set.eq_univ_of_forall
  rintro ⟨x, y|b⟩
  · exact Or.inr ⟨trivial,y,rfl⟩
  · cases b <;> simp [B,p,q]

abbrev labels : Set (Set X) := {S,T,B,Set.univ}
lemma core_mem {r} (hr : r ∈ core) : r ∈ carr core labels := mem_carr (Or.inr (Or.inl hr))
def exampleAlg : CAlg X where
  C := carr core labels
  fin := carr_fin (by simp [core]) (by simp [labels])
  zero := mem_carr (Or.inl rfl)
  one := core_mem (Or.inl rfl)
  top := core_mem (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  add := carr_union
  mul := carr_comp (fun _ ha _ hb => comp_core ha hb)

lemma obstruction {Y : Type*} [Finite Y] (s t f k d c g : RR Y)
    (ht : t ⊆ s) (hn : t ≠ s) (front : s ⊆ f.comp t) (back : t ⊆ k.comp s)
    (mask : f.comp k ⊆ (SetRel.id ∪ d) ∪ c) (part : c ∪ g = Set.univ)
    (hcs : c.comp s = ∅) (hgd : g.comp d = ∅) : False := by
  classical
  have hn' : ¬ s ⊆ t := fun h => hn (Set.Subset.antisymm ht h)
  obtain ⟨⟨a,b⟩,has,hat⟩ := Set.not_subset.mp hn'
  let V := {x : Y // (x,b) ∈ s}
  have step (x : V) : ∃ y : V, (x.val,y.val) ∈ f ∧ (y.val,b) ∈ t := by
    obtain ⟨y,hxy,hy⟩ := front x.property
    exact ⟨⟨y,ht hy⟩,hxy,hy⟩
  choose j hj using step
  have nc (y : V) (x : Y) : (x,y.val) ∉ c := by
    intro h
    have hem : (x,b) ∈ c.comp s := ⟨y.val,h,y.property⟩
    rw [hcs] at hem; exact hem
  have nd (x : V) (y : Y) : (x.val,y) ∉ d := by
    intro h
    have hu : (x.val,x.val) ∈ c ∪ g := part.symm ▸ (show (x.val,x.val) ∈ (Set.univ : RR Y) from trivial)
    have hgf := hu.resolve_left (nc _ _)
    have hem : (x.val,y) ∈ g.comp d := ⟨x.val,hgf,h⟩
    rw [hgd] at hem; exact hem
  have ident (x : V) (z : V) (h : (x.val,z.val) ∈ f.comp k) : x = z := by
    have h' := ((mask h).resolve_right (nc _ _)).resolve_right (nd _ _)
    exact Subtype.ext h'
  have inj : Function.Injective j := by
    intro x y h
    obtain ⟨z,hkz,hzs⟩ := back (hj x).2
    have h₂ : ((j y).val,z) ∈ k := h ▸ hkz
    exact (ident x ⟨z,hzs⟩ ⟨_,(hj x).1,hkz⟩).trans (ident y ⟨z,hzs⟩ ⟨_,(hj y).1,h₂⟩).symm
  obtain ⟨x,hx⟩ := (Finite.surjective_of_injective inj) (⟨a,has⟩ : V)
  have hxt := (hj x).2
  rw [hx] at hxt; exact hat hxt

lemma fail : ¬FiniteRepresentationProperty.{u,v,w} sig := by
  intro frp
  obtain ⟨Y,hy,⟨h⟩⟩ := from_frp exampleAlg frp
  have hf : F ∈ exampleAlg.C := core_mem (by simp [core])
  have hk : K ∈ exampleAlg.C := core_mem (by simp [core])
  have rect {a b : Set X} (ha : a ∈ labels) (hb : b ∈ labels) : box a b ∈ exampleAlg.C := box_in (Or.inl rfl : I ∈ core) ha hb
  have hs : row S ∈ exampleAlg.C := rect (by simp [labels]) (by simp [labels])
  have ht : row T ∈ exampleAlg.C := rect (by simp [labels]) (by simp [labels])
  have hd : row B ∈ exampleAlg.C := rect (by simp [labels]) (by simp [labels])
  have hc : col B ∈ exampleAlg.C := rect (by simp [labels]) (by simp [labels])
  have hg : col S ∈ exampleAlg.C := rect (by simp [labels]) (by simp [labels])
  have hi := exampleAlg.one
  apply obstruction (h.f (row S)) (h.f (row T)) (h.f F) (h.f K) (h.f (row B)) (h.f (col B)) (h.f (col S))
  · exact h.mono ht hs smallT
  · exact fun he => properT (h.inj ht hs he)
  · rw [← h.mul hf ht]; exact h.mono hs (exampleAlg.mul hf ht) totalF
  · rw [← h.mul hk hs]; exact h.mono ht (exampleAlg.mul hk hs) totalK
  · rw [← h.mul hf hk, ← h.one, ← h.add hi hd, ← h.add (exampleAlg.add hi hd) hc]
    exact h.mono (exampleAlg.mul hf hk) (exampleAlg.add (exampleAlg.add hi hd) hc) guard
  · rw [← h.add hc hg, cover]; exact h.top
  · rw [← h.mul hc hs,mixed _ _ separate,h.zero]
  · rw [← h.mul hg hd,mixed _ _ separate.symm,h.zero]

end RAEx

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2111_01213.main) := by
  intro h
  rcases (h RAEx.sig).mp RAEx.fail with ⟨_,hn⟩ | ⟨_,hm⟩
  · exact hn
  · exact hm rfl