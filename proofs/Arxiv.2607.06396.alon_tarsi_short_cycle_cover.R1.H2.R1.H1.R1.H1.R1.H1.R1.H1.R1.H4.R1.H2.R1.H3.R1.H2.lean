import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
import Mathlib
-- Credit: @vincentkoc

/-!
# Short covers for the square, pentagon and a third odd cycle

A pentagon has no matching chord in a triangle-free cubic graph. At least one
of its five matching edges reaches the third cycle since the square has just
four vertices. Rotate the two odd cycles so this edge is fixed. The other
matching edges can then be checked in first-free-vertex order.

Each colour witness assigns colours to all ring edges. Every paired port must
have the same colour at both ends, and the remaining ports share one colour.
Thus a single witness can finish a whole set of matching completions. For the
uncolourable completions the file checks explicit even edge covers of length
33, or finds a heptagon cut with one edge, excluded by the host hypothesis.
The individual search subtrees have separate kernel certificates.

The target and its proposed split come from @sovrana (Open Math Agents PRs
251198 and 254946). The first-free matching induction, embedding disjoint
cycles and the translation from a proper colouring to two even edge sets use
@sovrana's proof of the sibling (4,5,9) case, PR 254916. The walk indexing uses
OMA PR 254130. Brinkmann, Goedgebeur, Hägglund and Markström already give the
order-14 and order-16 weak-snark census in Table 2 of "Generation and
properties of snarks" (2013).
-/

section
/-! The even-set consequence of a proper cubic edge colouring, from @sovrana, OMA PR 254916. -/
namespace SquarePentagon
open SimpleGraph

noncomputable def excludeColor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → V → Fin 3) (hsym : ∀ a b, color a b = color b a) (k : Fin 3) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (Sym2.lift ⟨fun a b => color a b ≠ k,
    fun a b => propext (by change color a b ≠ k ↔ color b a ≠ k; rw [hsym a b])⟩)

private theorem incident_adjacency_color_filter_card {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → V → Fin 3) (hsym : ∀ a b, color a b = color b a)
    (hinj : ∀ v ⦃a b⦄, G.Adj v a → G.Adj v b → color v a = color v b → a = b)
    (hcub : ∀ v, (G.neighborFinset v).card = 3) (v : V) (k : Fin 3) :
    let S := excludeColor G color hsym k
    (S.filter (v ∈ ·)).card = 2 := by
  classical
  let c := color v
  let R := (G.neighborFinset v).filter (fun a => c a ≠ k)
  let S := excludeColor G color hsym k
  change (S.filter (v ∈ ·)).card = 2
  have gInj : Set.InjOn c (G.neighborFinset v) := by
    intro a ha b hb h
    exact hinj v (G.mem_neighborFinset v a |>.mp ha) (G.mem_neighborFinset v b |>.mp hb) h
  have img : (G.neighborFinset v).image c = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn gInj, hcub]
    rfl
  have rimg : R.image c = Finset.univ.erase k := by
    ext x
    simp only [Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (Finset.mem_filter.mp ha).2
    · intro h
      have hx : x ∈ (G.neighborFinset v).image c := by rw [img]; exact Finset.mem_univ _
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,h⟩,rfl⟩
  have nr : R.card = 2 := by
    rw [← Finset.card_image_of_injOn (s := R) (f := c)
      (fun _ ha _ hb h => gInj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h),
      rimg,Finset.card_erase_of_mem (Finset.mem_univ k)]
    rfl
  have eqR : R.image (fun a => s(v,a)) = S.filter (v ∈ ·) := by
    ext z
    induction z using Sym2.inductionOn with
    | hf a b =>
      simp only [Finset.mem_image,Finset.mem_filter,S,R,excludeColor,SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet,Sym2.lift_mk,Sym2.mem_iff,Sym2.eq_iff]
      constructor
      · rintro ⟨x,⟨hx,hkx⟩, h | h⟩
        · rcases h with ⟨rfl,rfl⟩
          exact ⟨⟨(G.mem_neighborFinset _ _).mp hx,hkx⟩,Or.inl rfl⟩
        · rcases h with ⟨rfl,rfl⟩
          exact ⟨⟨((G.mem_neighborFinset _ _).mp hx).symm,by rwa [hsym]⟩,Or.inr rfl⟩
      · rintro ⟨⟨h,hk⟩, rfl | rfl⟩
        · exact ⟨b,⟨(G.mem_neighborFinset _ _).mpr h,hk⟩,Or.inl ⟨rfl,rfl⟩⟩
        · exact ⟨a,⟨(G.mem_neighborFinset _ _).mpr h.symm,by simpa only [c, ← hsym a v] using hk⟩,Or.inr ⟨rfl,rfl⟩⟩
  rw [← eqR, Finset.card_image_of_injective _ (fun a b h => by
    rcases Sym2.eq_iff.mp h with ⟨_,h⟩ | ⟨h₁,h₂⟩
    · exact h
    · exact h₂.trans h₁),nr]

theorem even_pair_of_symmetric_proper {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → V → Fin 3) (hsym : ∀ a b, color a b = color b a)
    (hinj : ∀ v ⦃a b⦄, G.Adj v a → G.Adj v b → color v a = color v b → a = b)
    (hcub : ∀ v, (G.neighborFinset v).card = 3) :
    ∃ X Y : Finset (Sym2 V), X ⊆ G.edgeFinset ∧ Y ⊆ G.edgeFinset ∧
      (∀ v, Even (X.filter (v ∈ ·)).card) ∧ (∀ v, Even (Y.filter (v ∈ ·)).card) ∧
      X ∪ Y = G.edgeFinset := by
  classical
  let S (k : Fin 3) := excludeColor G color hsym k
  refine ⟨S 1,S 2,(by apply Finset.filter_subset),(by apply Finset.filter_subset),?_,?_,?_⟩
  · intro v
    rw [incident_adjacency_color_filter_card G color hsym hinj hcub v 1]
    exact ⟨1,rfl⟩
  · intro v
    rw [incident_adjacency_color_filter_card G color hsym hinj hcub v 2]
    exact ⟨1,rfl⟩
  · ext z
    induction z using Sym2.inductionOn with
    | hf a b =>
      simp only [Finset.mem_union,S,excludeColor,Finset.mem_filter,Sym2.lift_mk]
      constructor
      · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
      · intro h
        by_cases k : color a b = 1
        · exact Or.inr ⟨h,by rw [k]; decide⟩
        · exact Or.inl ⟨h,k⟩

end SquarePentagon
end

section
/-! First-free-vertex matching enumeration, adapted from @sovrana, OMA PR 254916. -/
namespace SquarePentagon
abbrev Edge (V : Type) := V × V
variable {V : Type} [DecidableEq V]

inductive Suffix (allowed : V → V → Bool) : List V → List (Edge V) → Prop
  | nil : Suffix allowed [] []
  | pair {v w : V} {r : List V} {m : List (Edge V)} :
      w ∈ r → allowed v w = true →
      Suffix allowed (r.erase w) m →
      Suffix allowed (v :: r) ((v,w) :: m)

theorem suffix_of_closed_matching (allowed : V → V → Bool) (mate : V → V)
    (hm : ∀ v, mate (mate v) = v) (hn : ∀ v, mate v ≠ v)
    (r : List V) (hd : r.Nodup)
    (hclosed : ∀ v ∈ r, mate v ∈ r)
    (ha : ∀ v ∈ r, allowed v (mate v) = true) :
    ∃ es : List (Edge V), Suffix allowed r es ∧
      ∀ x y, ((x,y) ∈ es ∨ (y,x) ∈ es) ↔ x ∈ r ∧ mate x = y := by
  have hmInj : Function.Injective mate := by
    intro x y h
    exact (hm x).symm.trans ((congrArg mate h).trans (hm y))
  cases r with
  | nil =>
    exact ⟨[], Suffix.nil, by simp⟩
  | cons v r =>
    have hv : v ∈ v :: r := by simp
    have hw : mate v ∈ r :=
      (List.mem_cons.mp (hclosed v hv)).resolve_left (hn v)
    have hd' : r.Nodup := (List.nodup_cons.mp hd).2
    have sub {x : V} (h : x ∈ r.erase (mate v)) : x ∈ v :: r :=
      List.mem_cons.mpr (Or.inr (List.mem_of_mem_erase h))
    have hclosed' (x : V) (hx : x ∈ r.erase (mate v)) : mate x ∈ r.erase (mate v) := by
      have hx' := hd'.mem_erase_iff.mp hx
      apply hd'.mem_erase_iff.mpr
      refine ⟨fun h => (List.nodup_cons.mp hd).1 (hmInj h ▸ hx'.2), ?_⟩
      apply (List.mem_cons.mp (hclosed x (sub hx))).resolve_left
      intro h
      exact hx'.1 ((hm x).symm.trans (congrArg mate h))
    obtain ⟨es, hs, he⟩ := suffix_of_closed_matching allowed mate hm hn
      (r.erase (mate v)) (hd'.erase _) hclosed' (fun x hx => ha x (sub hx))
    refine ⟨(v,mate v) :: es, Suffix.pair hw (ha v hv) hs, ?_⟩
    intro x y
    constructor
    · rintro (h | h)
      · rcases List.mem_cons.mp h with h | h
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact ⟨hv,rfl⟩
        · exact ⟨sub ((he x y).1 (Or.inl h)).1, ((he x y).1 (Or.inl h)).2⟩
      · rcases List.mem_cons.mp h with h | h
        · obtain ⟨hy,hx⟩ := Prod.mk.inj h
          exact ⟨List.mem_cons.mpr (Or.inr (hx.symm ▸ hw)),
            (congrArg mate hx).trans ((hm v).trans hy.symm)⟩
        · exact ⟨sub ((he x y).1 (Or.inr h)).1, ((he x y).1 (Or.inr h)).2⟩
    · rintro ⟨hx, hxy⟩
      subst y
      by_cases hxv : x = v
      · subst x
        exact Or.inl (by simp)
      by_cases hxw : x = mate v
      · subst x
        exact Or.inr (by simp [hm v])
      have hxr : x ∈ r.erase (mate v) :=
        hd'.mem_erase_iff.mpr ⟨hxw, (List.mem_cons.mp hx).resolve_left hxv⟩
      rcases (he x (mate x)).2 ⟨hxr,rfl⟩ with h | h
      · exact Or.inl (List.mem_cons.mpr (Or.inr h))
      · exact Or.inr (List.mem_cons.mpr (Or.inr h))
termination_by r.length
decreasing_by
  subst_vars
  simp_wf
  have he := List.length_erase_of_mem hw
  omega

end SquarePentagon
end

section
/-! A finite certificate assigns colours to the ring edges and their matching ports. -/
open SimpleGraph
namespace SquarePentagon

structure Word (U : Type) where
  edge : U → Fin 3
  port : U → Fin 3

def Proper {U : Type} (prev : U→U) (w : Word U) :=
  ∀i, w.edge i ≠ w.edge (prev i) ∧ w.edge i ≠ w.port i ∧ w.edge (prev i) ≠ w.port i

theorem even_pair_of_ports {U V : Type} [DecidableEq U] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : U ≃ V) (t : U ≃ U) (m : U → U)
    (inv : Function.Involutive m) (cycle : ∀i,t (t i)≠i)
    (sep : ∀i,m i≠t i ∧ m i≠t.symm i)
    (adj : ∀i j,G.Adj (e i) (e j) ↔ j=t i ∨ j=t.symm i ∨ j=m i)
    (deg : ∀v,G.degree v=3) (w : Word U) (valid : Proper t.symm w)
    (ports : ∀i,w.port (m i)=w.port i) :
    ∃ X Y : Finset (Sym2 V), X⊆G.edgeFinset ∧ Y⊆G.edgeFinset ∧ X∪Y=G.edgeFinset ∧
      (∀ v,Even (X.filter (v∈·)).card) ∧ (∀ v,Even (Y.filter (v∈·)).card) := by
  let c (i j : U) : Fin 3 := if j=t i then w.edge i else if i=t j then w.edge j
    else if j=m i then w.port i else 0
  have sym (i j : U) : c i j=c j i := by
    by_cases h : j=t i
    · subst j
      simp [c,(cycle i).symm]
    by_cases g : i=t j
    · subst i
      simp [c,(cycle j).symm]
    have eq : i=m j ↔ j=m i := ⟨fun v => by rw [v,inv j],fun v => by rw [v,inv i]⟩
    by_cases k : j=m i
    · simp only [c,if_neg h,if_neg g,if_pos k,if_pos (eq.mpr k)]
      exact ((congrArg w.port k).trans (ports i)).symm
    · have n : i ≠ m j := fun v => k (eq.mp v)
      simp only [c,if_neg h,if_neg g,if_neg k,if_neg n]
  have a (i : U) : c i (t i)=w.edge i := by simp [c]
  have b (i : U) : c i (t.symm i)=w.edge (t.symm i) := by
    rw [sym]
    simpa using a (t.symm i)
  have d (i : U) : c i (m i)=w.port i := by
    have h : i≠t (m i) := fun h => (sep i).2 (((t.symm_apply_apply (m i)).symm).trans (congrArg t.symm h.symm))
    simp [c,(sep i).1,h]
  have inj (i j k : U) (hj : G.Adj (e i) (e j)) (hk : G.Adj (e i) (e k))
      (h : c i j=c i k) : j=k := by
    have ⟨h₁,h₂,h₃⟩ := valid i
    rcases (adj i j).mp hj with rfl|rfl|rfl <;> rcases (adj i k).mp hk with rfl|rfl|rfl <;>
      first | rfl | (simp only [a,b,d] at h; grind only)
  obtain ⟨X,Y,hX,hY,vX,vY,full⟩ := even_pair_of_symmetric_proper G
    (fun x y => c (e.symm x) (e.symm y)) (fun x y => sym _ _)
    (by
      intro v x y hx hy hc
      apply e.symm.injective
      exact inj _ _ _ (by simpa using hx) (by simpa using hy) hc) deg
  exact ⟨X,Y,hX,hY,full,vX,vY⟩

end SquarePentagon
end

section
/-! Check a search tree of partial matchings. A colouring certificate can finish
a branch as soon as every remaining matching port has the same colour. -/
open Finset
namespace SquarePentagon

def unpack {n : ℕ} (w : ℕ) : Word (Fin n) where
  edge i := Fin.ofNat 3 ((w >>> (2*(i.val+16))) % 4)
  port i := Fin.ofNat 3 ((w >>> (2*i.val)) % 4)

def asSet {n : ℕ} (l : List (Edge (Fin n))) := (l.map fun e => s(e.1,e.2)).toFinset

def Rows {U : Type} [DecidableEq U] (E : Finset (Sym2 U)) : Prop :=
  ∃ rows : List (Finset (Sym2 U)), (∀ S∈rows,S⊆E ∧ ∀v,Even (S.filter (v∈·)).card) ∧
    (∀ e∈E,∃ S∈rows,e∈S) ∧ 5*(rows.map Finset.card).sum≤7*E.card

def selectEdges {n : ℕ} (l : List (Edge (Fin n))) (w : ℕ) :=
  asSet ((l.zipIdx.filter fun p => w.testBit p.2).map Prod.fst)

def checkRows {n : ℕ} (es : List (Edge (Fin n))) (ws : List ℕ) : Bool :=
  let rs := ws.map (selectEdges es)
  let E := asSet es
  (rs.all fun S => decide (S⊆E) && ((List.finRange n).all fun v => decide (Even (S.filter (v∈·)).card))) &&
    (es.all fun e => rs.any fun S => decide (s(e.1,e.2)∈S)) && decide (5*(rs.map Finset.card).sum≤7*E.card)

theorem checkRows_sound {n : ℕ} {es : List (Edge (Fin n))} {ws : List ℕ}
    (h : checkRows es ws=true) : Rows (asSet es) := by
  simp only [checkRows,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨valid,cov⟩,budget⟩ := h
  refine ⟨_,?_,?_,budget⟩
  · exact fun S hS => ⟨(valid S hS).1,fun v => (valid S hS).2 v (List.mem_finRange v)⟩
  · intro e he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact cov w hw

def Leaves {n : ℕ} (t : Fin n ≃ Fin n) (rings m : List (Edge (Fin n))) : Prop :=
  (∃ w : Word (Fin n), Proper t.symm w ∧ ∀ e∈m,w.port e.1=w.port e.2) ∨
  Rows (asSet (rings++m)) ∨ (m.filter fun e => decide (9≤e.1.val) != decide (9≤e.2.val)).length < 4

structure Bank where
  words : Array ℕ
  covers : Array (List ℕ)
  nodes : Array ℕ

def testWord {n : ℕ} (bank : Bank) (v : ℕ) (p : List (Edge (Fin n))) (r : List (Fin n)) :=
  let w := @unpack n (bank.words[v/3]?.getD 0)
  decide (v/3<bank.words.size) && (p.all fun e => decide (w.port e.1=w.port e.2)) &&
    (r.all fun i => decide (w.port i=Fin.ofNat 3 v))

def smallCut {n : ℕ} (m : List (Edge (Fin n))) : Bool :=
  decide ((m.filter fun e => decide (9≤e.1.val) != decide (9≤e.2.val)).length < 4)

def gate {n : ℕ} (rings : List (Edge (Fin n))) (bank : Bank) (v : ℕ)
    (p : List (Edge (Fin n))) (r : List (Fin n)) :=
  if v<2^21 then testWord bank (v-2^20) p r else
    r.isEmpty && (if v<2^22 then checkRows (rings++p) (bank.covers[v-2^21]?.getD []) else smallCut p)

theorem suffix_mono {n : ℕ} {allow : Fin n → Fin n → Bool} {r m} (hs : Suffix allow r m)
    {w : Fin n → Fin 3} {z : Fin 3} (h : ∀v∈r,w v=z) : ∀e∈m,w e.1=w e.2 := by
  induction hs with
  | nil => simp
  | @pair v u r m hu _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact (h v (by simp)).trans (h u (List.mem_cons_of_mem _ hu)).symm
    · exact ih (fun x hx => h _ (List.mem_cons_of_mem _ (List.mem_of_mem_erase hx))) e he

theorem gate_sound {n : ℕ} (t : Fin n ≃ Fin n) (rings : List (Edge (Fin n))) (bank : Bank)
    (hw : ∀ i : Fin bank.words.size,Proper t.symm (unpack bank.words[i]))
    {v : ℕ} {allow : Fin n → Fin n → Bool} {p r m}
    (hs : Suffix allow r m) (h : gate rings bank v p r=true) : Leaves t rings (p++m) := by
  unfold gate at h
  split at h
  · simp only [testWord,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨bound,known⟩,rest⟩ := h
    left
    have get : bank.words[(v-2^20)/3]?.getD 0=bank.words[(⟨_,bound⟩ : Fin bank.words.size)] := by rw [getElem?_pos bank.words ((v-2^20)/3) bound]; rfl
    refine ⟨_,get.symm ▸ hw ⟨_,bound⟩,?_⟩
    intro e he
    exact (List.mem_append.mp he).elim (known e) (suffix_mono hs rest e)
  · simp only [Bool.and_eq_true,List.isEmpty_iff] at h
    obtain ⟨rfl,h⟩ := h
    cases hs
    simp only [List.append_nil]
    split at h
    · exact .inr (.inl (checkRows_sound h))
    · exact .inr (.inr (of_decide_eq_true h))

def treeCheck {n : ℕ} (allow : Fin n → Fin n → Bool) (rings : List (Edge (Fin n))) (bank : Bank) :
    ℕ → ℕ → List (Edge (Fin n)) → List (Fin n) → Bool
  | 0,_,_,_ => false
  | k+1,node,p,r =>
    let v := bank.nodes[node]?.getD 0
    if 2^20≤v then gate rings bank v p r else
      match r with
      | [] => false
      | x::xs => let opts := xs.filter (allow x)
                 opts.all fun y => treeCheck allow rings bank k (v+opts.idxOf y) (p++[(x,y)]) (xs.erase y)

theorem tree_sound {n : ℕ} (t : Fin n ≃ Fin n) (allow : Fin n → Fin n → Bool)
    (rings : List (Edge (Fin n))) (bank : Bank)
    (hw : ∀i : Fin bank.words.size,Proper t.symm (unpack bank.words[i]))
    {fuel node p r m} (h : treeCheck allow rings bank fuel node p r=true)
    (hs : Suffix allow r m) : Leaves t rings (p++m) := by
  induction fuel generalizing node p r m with
  | zero => simp [treeCheck] at h
  | succ k ih =>
    simp only [treeCheck] at h
    split at h
    · exact gate_sound t rings bank hw hs h
    · cases hs with
      | nil => simp at h
      | @pair x y xs ms hy ha ht =>
        have mem : y ∈ xs.filter (allow x) := List.mem_filter.mpr ⟨hy,ha⟩
        have child := List.all_eq_true.mp h y mem
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih child ht

end SquarePentagon
end

section
namespace SquarePentagon

abbrev Chart (c : ℕ) := Fin 4 ⊕ (Fin 5 ⊕ Fin c)
abbrev Size (c : ℕ) := 4+(5+c)

def number (c : ℕ) : Chart c ≃ Fin (Size c) :=
  ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv

def rotation (c : ℕ) [NeZero c] (a : Fin 4) (b : Fin 5) (k : Fin c) : Chart c ≃ Chart c :=
  (Equiv.addLeft a).sumCongr ((Equiv.addLeft b).sumCongr (Equiv.addLeft k))

def advance (c : ℕ) [NeZero c] : Fin (Size c) ≃ Fin (Size c) :=
  (number c).symm.trans ((rotation c 1 1 1).trans (number c))

def ringEdges (c : ℕ) [NeZero c] := (List.finRange (Size c)).map fun i => (i,advance c i)

def admissible (c : ℕ) (i j : Fin (Size c)) : Bool :=
  let lo := min i.val j.val
  let hi := max i.val j.val
  (decide (lo<4) && decide (4≤hi)) || (decide (lo<9) && decide (9≤hi)) ||
    (decide (9≤lo) && decide (3≤hi-lo) && decide (3≤c-(hi-lo)))

def top (c : ℕ) [NeZero c] : List (Edge (Fin (Size c))) :=
  [(number c (.inr (.inl 0)),number c (.inr (.inr 0)))]

def free (c : ℕ) [NeZero c] : List (Fin (Size c)) :=
  (((List.finRange 5).erase 0).map (fun i => number c (.inr (.inl i)))) ++
  (((List.finRange c).erase 0).map (fun i => number c (.inr (.inr i)))) ++
  ((List.finRange 4).map (fun i => number c (.inl i)))

end SquarePentagon

namespace SquarePentagon
def wordOK (c : ℕ) [NeZero c] (code : ℕ) : Bool :=
  let w := @unpack (Size c) code
  (List.finRange (Size c)).all fun i =>
    let j := (advance c).symm i
    decide (w.edge i≠w.edge j ∧ w.edge i≠w.port i ∧ w.edge j≠w.port i)

theorem wordOK_sound {c : ℕ} [NeZero c] {bank : Bank} (h : bank.words.all (wordOK c)=true) :
    ∀i : Fin bank.words.size,Proper (advance c).symm (unpack bank.words[i]) := by
  intro i v
  have test := Array.all_eq_true.mp h i.val i.isLt
  exact of_decide_eq_true (List.all_eq_true.mp test v (List.mem_finRange v))
end SquarePentagon
end

section
/-! Cycle coordinates from OMA PR 254130 and the disjoint union of embeddings from @sovrana (PR 254916). -/
namespace SquarePentagon
open SimpleGraph
variable {V : Type*} {F : SimpleGraph V} {a b : V} {n : ℕ}

def cycleIndex (p : F.Walk a a) (hp : p.IsCycle) (hlen : p.length = n) : Fin n ↪ V where
  toFun i := p.getVert i.val
  inj' := by
    intro i j h
    apply Fin.ext
    exact hp.getVert_injOn' (by change i.val ≤ p.length - 1; omega)
      (by change j.val ≤ p.length - 1; omega) h

theorem range_cycleIndex (p : F.Walk a a) (hp : p.IsCycle) (hlen : p.length = n) :
    Set.range (cycleIndex p hp hlen) = p.toSubgraph.verts := by
  ext x
  rw [p.mem_verts_toSubgraph]
  constructor
  · rintro ⟨i, rfl⟩
    exact p.getVert_mem_support i.val
  · intro hx
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases he : i = p.length
    · have h0 : 0 < n := by have := hp.three_le_length; omega
      refine ⟨⟨0, h0⟩, ?_⟩
      change p.getVert 0 = x
      simpa [he] using hi
    · exact ⟨⟨i, by omega⟩, hi⟩

theorem cycleIndex_step [NeZero n] (p : F.Walk a a) (hp : p.IsCycle)
    (hlen : p.length = n) (i : Fin n) :
    F.Adj (cycleIndex p hp hlen i) (cycleIndex p hp hlen (i+1)) := by
  have hn : 1 < n := by have := hp.three_le_length; omega
  have hv : ((1 : Fin n) : ℕ) = 1 := Nat.mod_eq_of_lt hn
  have hs := p.adj_getVert_succ (i := i.val) (by omega)
  change F.Adj (p.getVert i.val) (p.getVert (i+1 : Fin n).val)
  rw [Fin.val_add, hv]
  by_cases hb : i.val + 1 < n
  · rwa [Nat.mod_eq_of_lt hb]
  · have he : i.val + 1 = p.length := by omega
    rw [he, p.getVert_length] at hs
    simpa [he, ← hlen] using hs

def ringAdjacent {m : ℕ} [NeZero m] (i j : Fin m) : Prop := j = i+1 ∨ i = j+1

theorem five_diameter : ∀ i j : Fin 5, i = j ∨ ringAdjacent i j ∨
    ∃ k : Fin 5, ringAdjacent i k ∧ ringAdjacent j k := by
  unfold ringAdjacent
  decide

theorem adjacent_of_ringAdjacent {m : ℕ} [NeZero m] (f : Fin m → V)
    (step : ∀ i, F.Adj (f i) (f (i+1))) {i j : Fin m} (h : ringAdjacent i j) :
    F.Adj (f i) (f j) := by
  rcases h with rfl | rfl
  · exact step _
  · exact (step _).symm

theorem five_cycle_mates_outside {G : SimpleGraph V} (mate : V → V) (f : Fin 5 → V)
    (step : ∀ i, F.Adj (f i) (f (i+1))) (hFG : F ≤ G)
    (noLoop : ∀ v, mate v ≠ v) (outside : ∀ v, ¬ F.Adj v (mate v))
    (matching : ∀ v, G.Adj v (mate v)) (ht : G.CliqueFree 3) :
    ∀ i j, mate (f i) ≠ f j := by
  classical
  intro i j he
  obtain rfl | hj | ⟨k, hk, hk'⟩ := five_diameter i j
  · exact noLoop _ he
  · exact outside _ (he ▸ adjacent_of_ringAdjacent f step hj)
  · have h := matching (f i)
    rw [he] at h
    exact ht _ (is3Clique_triple_iff.mpr ⟨h, hFG (adjacent_of_ringAdjacent f step hk),
      hFG (adjacent_of_ringAdjacent f step hk')⟩)


def sumEmbedding {U W V : Type*} (f : U ↪ V) (g : W ↪ V)
    (hfg : Disjoint (Set.range f) (Set.range g)) : Sum U W ↪ V where
  toFun := Sum.elim f g
  inj' := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (f.injective h)
    · exact (Set.disjoint_left.mp hfg ⟨a,rfl⟩ ⟨b,h.symm⟩).elim
    · exact (Set.disjoint_left.mp hfg ⟨b,rfl⟩ ⟨a,h⟩).elim
    · exact congrArg Sum.inr (g.injective h)

theorem sumEmbedding_range {U W V : Type*} (f : U ↪ V) (g : W ↪ V)
    (hfg : Disjoint (Set.range f) (Set.range g)) :
    Set.range (sumEmbedding f g hfg) = Set.range f ∪ Set.range g := by
  ext v
  constructor
  · rintro ⟨x,h⟩
    rcases x with a | b
    · exact Or.inl ⟨a,h⟩
    · exact Or.inr ⟨b,h⟩
  · rintro (⟨a,h⟩ | ⟨b,h⟩)
    · exact ⟨.inl a,h⟩
    · exact ⟨.inr b,h⟩


end SquarePentagon
end

section
open SimpleGraph Finset
namespace SquarePentagon

abbrev A {k : ℕ} (i : Fin 4) : Chart k := .inl i
abbrev B {k : ℕ} (i : Fin 5) : Chart k := .inr (.inl i)
abbrev C {k : ℕ} (i : Fin k) : Chart k := .inr (.inr i)

theorem triple_chart {k : ℕ} [NeZero k] {V : Type} {F : SimpleGraph V} {a b c : V}
    (p : F.Walk a a) (q : F.Walk b b) (r : F.Walk c c)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (lp : p.length=4) (lq : q.length=5) (lr : r.length=k)
    (hab : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (hac : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (hbc : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (cover : ∀v,v∈p.toSubgraph.verts ∨ v∈q.toSubgraph.verts ∨ v∈r.toSubgraph.verts) :
    ∃ e : Chart k ≃ V, (∀i,F.Adj (e i) (e (rotation k 1 1 1 i))) ∧
      Set.range (fun i : Fin k => e (C i))=r.toSubgraph.verts := by
  let x := cycleIndex p hp lp
  let y := cycleIndex q hq lq
  let z := cycleIndex r hr lr
  have xr := range_cycleIndex p hp lp
  have yr := range_cycleIndex q hq lq
  have zr := range_cycleIndex r hr lr
  have yz : Disjoint (Set.range y) (Set.range z) := by simpa only [y,z,yr,zr] using hbc
  let yzEmb := sumEmbedding y z yz
  have yzr : Set.range yzEmb=q.toSubgraph.verts∪r.toSubgraph.verts := by
    rw [show yzEmb=sumEmbedding y z yz by rfl,sumEmbedding_range,show Set.range y=_ from yr,show Set.range z=_ from zr]
  have xyz : Disjoint (Set.range x) (Set.range yzEmb) := by
    rw [show Set.range x=_ from xr,yzr]
    exact disjoint_sup_right.mpr ⟨hab,hac⟩
  let f := sumEmbedding x yzEmb xyz
  have fr : Set.range f=p.toSubgraph.verts∪(q.toSubgraph.verts∪r.toSubgraph.verts) := by
    rw [show f=sumEmbedding x yzEmb xyz by rfl,sumEmbedding_range,show Set.range x=_ from xr,yzr]
  have onto : Function.Surjective f := by intro v; change v∈Set.range f; rw [fr]; exact cover v
  let e := Equiv.ofBijective f ⟨f.injective,onto⟩
  refine ⟨e,?_,zr⟩
  rintro (i|i|i)
  · change F.Adj (x i) (x (1+i))
    rw [add_comm 1 i]
    exact cycleIndex_step p hp lp i
  · change F.Adj (y i) (y (1+i))
    rw [add_comm 1 i]
    exact cycleIndex_step q hq lq i
  · change F.Adj (z i) (z (1+i))
    rw [add_comm 1 i]
    exact cycleIndex_step r hr lr i

theorem bc_spoke {k : ℕ} [NeZero k] {V : Type} {F G : SimpleGraph V} (e : Chart k ≃ V)
    (mate : V→V) (inv : Function.Involutive mate) (fixed : ∀v,mate v≠v)
    (outside : ∀v,¬F.Adj v (mate v)) (incl : F≤G) (ma : ∀v,G.Adj v (mate v))
    (tri : G.CliqueFree 3) (cyc : ∀i,F.Adj (e i) (e (rotation k 1 1 1 i))) :
    ∃i : Fin 5,∃j : Fin k,mate (e (B i))=e (C j) := by
  classical
  by_contra! h
  have noB := five_cycle_mates_outside mate (fun i => e (B i))
    (fun i => by simpa [rotation,add_comm 1 i] using cyc (B i)) incl fixed outside ma tri
  have into (i : Fin 5) : ∃j : Fin 4,mate (e (B i))=e (A j) := by
    obtain ⟨x|x|x,hx⟩ := e.surjective (mate (e (B i)))
    · exact ⟨x,hx.symm⟩
    · exact (noB i x hx.symm).elim
    · exact (h i x hx.symm).elim
  choose f hf using into
  have inj : Function.Injective f := by
    intro i j eq
    have e0 := (hf i).trans ((congrArg (fun i => e (A i)) eq).trans (hf j).symm)
    exact Sum.inl.inj (Sum.inr.inj (e.injective (inv.injective e0)))
  have := Fintype.card_le_of_injective f inj
  simp at this

theorem rot_comm {k : ℕ} [NeZero k] (i : Fin 5) (j : Fin k) (v : Chart k) :
    rotation k 0 i j (rotation k 1 1 1 v)=rotation k 1 1 1 (rotation k 0 i j v) := by
  rcases v with v|v|v <;> simp [rotation,add_left_comm]

theorem range_turn {k : ℕ} [NeZero k] (e : Chart k≃V) (i : Fin 5) (j : Fin k) :
    Set.range (fun v : Fin k => e (rotation k 0 i j (C v)))=Set.range (fun v : Fin k => e (C v)) := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨j+v,rfl⟩
  · rintro ⟨v,rfl⟩
    refine ⟨v-j,?_⟩
    change e (C (j+(v-j)))=e (C v)
    rw [add_comm j (v-j),sub_add_cancel]

end SquarePentagon
end

section
open Finset SimpleGraph
namespace SquarePentagon

theorem mem_asSet {n : ℕ} (l : List (Edge (Fin n))) (i j : Fin n) :
    s(i,j)∈asSet l ↔ (i,j)∈l ∨ (j,i)∈l := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,xy,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    change s(x,y)=s(i,j) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl xy
    · exact .inr xy
  · rintro (h|h)
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,rfl⟩)
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,Sym2.eq_swap⟩)

theorem ring_mem {c : ℕ} [NeZero c] (i j : Fin (Size c)) :
    (i,j)∈ringEdges c ↔ j=advance c i := by
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := List.mem_map.mp h
    cases hx
    rfl
  · rintro rfl
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

theorem chart_edges {c : ℕ} [NeZero c] {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin (Size c) ≃ V) (m : Fin (Size c) → Fin (Size c))
    (adj : ∀i j,G.Adj (e i) (e j) ↔ j=advance c i ∨ j=(advance c).symm i ∨ j=m i)
    (p : List (Edge (Fin (Size c)))) (hp : ∀i j,(i,j)∈p ∨ (j,i)∈p ↔ m i=j) :
    (asSet (ringEdges c++p)).map e.toEmbedding.sym2Map=G.edgeFinset := by
  ext z
  induction z using Sym2.inductionOn with
  | hf x y =>
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    change e.toEmbedding.sym2Map s(i,j)∈_ ↔ _
    rw [Finset.mem_map',mem_asSet,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,adj]
    simp only [List.mem_append,ring_mem]
    have inv : i=advance c j ↔ j=(advance c).symm i := by
      constructor
      · rintro rfl; simp
      · rintro rfl; simp
    rw [inv]
    specialize hp i j
    tauto

theorem lift_rows {U V : Type} [DecidableEq U] [DecidableEq V] (f : U ≃ V)
    {E : Finset (Sym2 U)} (h : Rows E) : Rows (E.map f.toEmbedding.sym2Map) := by
  obtain ⟨rs,valid,cov,budget⟩ := h
  let lift := fun S : Finset (Sym2 U) => S.map f.toEmbedding.sym2Map
  refine ⟨rs.map lift,?_,?_,?_⟩
  · intro S hS
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hS
    refine ⟨Finset.map_subset_map.mpr (valid s hs).1,?_⟩
    intro x; obtain ⟨v,rfl⟩ := f.surjective x
    have hm (z : Sym2 U) : f v ∈ f.toEmbedding.sym2Map z ↔ v∈z := by
      change f v ∈ Sym2.map f z ↔ v ∈ z
      simp
    simpa [lift,Finset.filter_map,hm] using (valid s hs).2 v
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨S,hS,mem⟩ := cov v hv
    exact ⟨lift S,List.mem_map.mpr ⟨S,hS,rfl⟩,Finset.mem_map.mpr ⟨v,mem,rfl⟩⟩
  · simpa [lift,List.map_map,Function.comp_def] using budget

def wireCut {n : ℕ} (p : List (Edge (Fin n))) :=
  p.filter fun e => decide (9≤e.1.val) != decide (9≤e.2.val)

def cutSet {V : Type} (G : SimpleGraph V) (L : Set V) : Set (Sym2 V) :=
  {z | ∃x y,z=s(x,y) ∧ x∈L ∧ y∉L ∧ G.Adj x y}

theorem chart_cut {c : ℕ} [NeZero c] {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Fin (Size c) ≃ V) (m : Fin (Size c) → Fin (Size c))
    (adj : ∀i j,G.Adj (e i) (e j) ↔ j=advance c i ∨ j=(advance c).symm i ∨ j=m i)
    (same : ∀i,9≤(advance c i).val ↔ 9 ≤ i.val)
    (p : List (Edge (Fin (Size c)))) (hp : ∀i j,(i,j)∈p ∨ (j,i)∈p ↔ m i=j) :
    (cutSet G {v | 9≤(e.symm v).val}).ncard ≤ (wireCut p).length := by
  classical
  let edges : List (Sym2 V) := (wireCut p).map fun (z : Edge (Fin (Size c))) => s(e z.1,e z.2)
  have sub : cutSet G {v | 9≤(e.symm v).val} ⊆ (↑edges.toFinset : Set (Sym2 V)) := by
    rintro _ ⟨x,y,rfl,hx,hy,edge⟩
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    change 9≤(e.symm (e i)).val at hx
    change ¬9≤(e.symm (e j)).val at hy
    rw [e.symm_apply_apply] at hx hy
    have h : m i=j := by
      rcases (adj _ _).mp edge with rfl|rfl|rfl
      · exact (hy ((same _).mpr hx)).elim
      · exact (hy ((same ((advance c).symm i)).mp (by simpa using hx))).elim
      · rfl
    apply List.mem_toFinset.mpr
    rcases (hp _ _).mpr h with arrow|arrow
    · exact List.mem_map.mpr ⟨(i,j),List.mem_filter.mpr ⟨arrow,by simp [hx,hy]⟩,rfl⟩
    · exact List.mem_map.mpr ⟨(j,i),List.mem_filter.mpr ⟨arrow,by simp [hx,hy]⟩,Sym2.eq_swap⟩
  calc
    _≤(↑edges.toFinset : Set (Sym2 V)).ncard := Set.ncard_le_ncard sub
    _=edges.toFinset.card := Set.ncard_coe_finset _
    _≤edges.length := List.toFinset_card_le _
    _= (wireCut p).length := by simp [edges]

end SquarePentagon
end

section
open SimpleGraph
namespace SquarePentagon

def Near {U : Type} (t : U ≃ U) (i j : U) := j=t i ∨ i=t j

instance {U : Type} [DecidableEq U] (t : U ≃ U) (i j : U) : Decidable (Near t i j) :=
  inferInstanceAs (Decidable (j=t i ∨ i=t j))

def b0 (k : ℕ) := number k (B 0)
def c0 (k : ℕ) [NeZero k] := number k (C 0)

def Facts (c : ℕ) [NeZero c] : Prop :=
  (∀ i : Fin (Size c), advance c (advance c i) ≠ i) ∧
  (∀ i j : Fin (Size c), admissible c i j=false →
    i=j ∨ Near (advance c) i j ∨ ∃z,Near (advance c) i z ∧ Near (advance c) j z) ∧
  (∀ i : Fin (Size c), (9 ≤ (advance c i).val ↔ 9 ≤ i.val)) ∧
  (∀ i : Fin (Size c), (9 ≤ i.val ↔ ∃j : Fin c, i=number c (C j))) ∧
  (free c).Nodup ∧ (∀i,i∈free c ↔ i≠b0 c ∧ i≠c0 c) ∧ b0 c≠c0 c

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem facts5 : Facts 5 := by unfold Facts; decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem facts7 : Facts 7 := by unfold Facts; decide +kernel

theorem near_adj {U V : Type} {F : SimpleGraph V} (e : U≃V) (t : U ≃ U)
    (step : ∀i,F.Adj (e i) (e (t i))) {i j : U} (h : Near t i j) : F.Adj (e i) (e j) := by
  rcases h with rfl|rfl
  · exact step _
  · exact (step _).symm

theorem ok_match {c : ℕ} [NeZero c] {V : Type} {F G : SimpleGraph V}
    (e : Fin (Size c) ≃ V) (m : Fin (Size c) → Fin (Size c))
    (step : ∀i,F.Adj (e i) (e (advance c i))) (facts : Facts c)
    (fixed : ∀i,m i≠i) (out : ∀i,¬F.Adj (e i) (e (m i)))
    (inc : F≤G) (ma : ∀i,G.Adj (e i) (e (m i))) (tri : G.CliqueFree 3) :
    ∀i,admissible c i (m i)=true := by
  classical
  intro i
  cases h : admissible c i (m i) with
  | true => rfl
  | false =>
    rcases facts.2.1 i (m i) h with eq|near|⟨z,hz,hz'⟩
    · exact (fixed _ eq.symm).elim
    · exact (out i (near_adj e _ step near)).elim
    · exact (tri _ (is3Clique_triple_iff.mpr ⟨ma i,inc (near_adj e _ step hz),inc (near_adj e _ step hz')⟩)).elim

theorem enumerate_anchored {U : Type} [DecidableEq U] (allowed : U→U→Bool) (m : U→U)
    (hm : Function.Involutive m) (hn : ∀i,m i≠i) (ha : ∀i,allowed i (m i)=true)
    (x y : U) (anchor : m x=y) (r : List U) (nd : r.Nodup) (mem : ∀i,i∈r ↔ i≠x ∧ i≠y) :
    ∃ms,Suffix allowed r ms ∧ ∀i j,(i,j)∈[(x,y)]++ms ∨ (j,i)∈[(x,y)]++ms ↔ m i=j := by
  have rev : m y=x := anchor ▸ hm x
  have closed (i : U) (hi : i∈r) : m i∈r := (mem _).mpr
    ⟨fun h => (mem i).mp hi |>.2 <| (hm.injective (h.trans rev.symm)),
     fun h => (mem i).mp hi |>.1 <| (hm.injective (h.trans anchor.symm))⟩
  obtain ⟨ms,suf,eq⟩ := suffix_of_closed_matching allowed m hm hn r nd closed (fun i _ => ha i)
  refine ⟨ms,suf,?_⟩
  intro i j
  simp only [List.singleton_append,List.mem_cons,Prod.mk.injEq]
  specialize eq i j
  constructor
  · rintro ((⟨rfl,rfl⟩|h)|(⟨rfl,rfl⟩|h))
    · exact anchor
    · exact (eq.mp (.inl h)).2
    · exact rev
    · exact (eq.mp (.inr h)).2
  · intro h
    by_cases ix : i=x
    · exact .inl (.inl ⟨ix,h.symm.trans ((congrArg m ix).trans anchor)⟩)
    by_cases iy : i=y
    · exact .inr (.inl ⟨h.symm.trans ((congrArg m iy).trans rev),iy⟩)
    exact (eq.mpr ⟨(mem _).mpr ⟨ix,iy⟩,h⟩).elim (fun h => .inl (.inr h)) (fun h => .inr (.inr h))

end SquarePentagon
end

section
namespace SquarePentagon

def Pass (c : ℕ) [NeZero c] (p : List (Edge (Fin (Size c)))) (r : List (Fin (Size c))) : Prop :=
  ∀s,Suffix (admissible c) r s → Leaves (advance c) (ringEdges c) (p++s)

theorem pass_bank {c : ℕ} [NeZero c] (bank : Bank) {p r fuel}
    (w : bank.words.all (wordOK c)=true)
    (h : treeCheck (admissible c) (ringEdges c) bank fuel 0 p r=true) : Pass c p r :=
  fun _ hs => tree_sound (advance c) (admissible c) (ringEdges c) bank (wordOK_sound w) h hs

theorem pass_split {c : ℕ} [NeZero c] {x : Fin (Size c)} {xs ys} {p : List (Edge (Fin (Size c)))}
    (choices : xs.filter (admissible c x)=ys)
    (next : ∀y∈ys,Pass c (p++[(x,y)]) (xs.erase y)) : Pass c p (x::xs) := by
  intro s hs
  cases hs with
  | @pair _ y _ m hy ha h =>
    have mem : y∈ys := choices ▸ List.mem_filter.mpr ⟨hy,ha⟩
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using next y mem m h

def predLabel (n i : ℕ) := if i=0 then 3 else if i=4 then 8 else if i=9 then n-1 else i-1

def fastWord (n w : ℕ) := (List.range n).all fun i =>
  let j := predLabel n i
  let edge := fun k => Fin.ofNat 3 ((w >>> (2*(k+16))) % 4)
  let port := Fin.ofNat 3 ((w >>> (2*i)) % 4)
  decide (edge i≠edge j ∧ edge i≠port ∧ edge j≠port)

theorem raw_words {c : ℕ} [NeZero c] (ws : Array ℕ)
    (labels : ∀i : Fin (Size c), ((advance c).symm i).val = predLabel (Size c) i.val)
    (raw : ws.all (fastWord (Size c))=true) : ws.all (wordOK c)=true := by
  apply Array.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro i _
  have h := Array.all_eq_true.mp raw k hk
  have u := of_decide_eq_true (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
  apply decide_eq_true
  simpa only [unpack,labels i] using u

theorem labels5 : ∀i : Fin (Size 5), ((advance 5).symm i).val=predLabel (Size 5) i.val := by decide
theorem labels7 : ∀i : Fin (Size 7), ((advance 7).symm i).val=predLabel (Size 7) i.val := by decide

end SquarePentagon
end

section
open Finset SimpleGraph
namespace SquarePentagon

def HasPair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∃X Y : Finset (Sym2 V), X⊆G.edgeFinset ∧ Y⊆G.edgeFinset ∧ X∪Y=G.edgeFinset ∧
    (∀v,Even (X.filter (v∈·)).card) ∧ (∀v,Even (Y.filter (v∈·)).card)

theorem three_adj {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v a b c : V) (deg : G.degree v=3) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (u : V) :
    G.Adj v u ↔ u=a ∨ u=b ∨ u=c := by
  have sub : ({a,b,c}:Finset V)⊆G.neighborFinset v := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simpa using ‹G.Adj _ _›
  have eq := eq_of_subset_of_card_le sub (by simp [hab,hac,hbc,deg])
  rw [←G.mem_neighborFinset,←eq]
  simp

theorem numbered_result {c : ℕ} [NeZero c] (facts : Facts c)
    (checked : Pass c (top c) (free c))
    {V : Type} [Fintype V] [DecidableEq V] (G F : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin (Size c) ≃ V) (mate : V→V) (inv : Function.Involutive mate) (fixed : ∀v,mate v≠v)
    (inc : F≤G) (out : ∀v,¬F.Adj v (mate v)) (ma : ∀v,G.Adj v (mate v)) (tri : G.CliqueFree 3)
    (deg : ∀v,G.degree v=3) (noPair : ¬HasPair G) (step : ∀i,F.Adj (e i) (e (advance c i)))
    (lower : 4≤(cutSet G {v | 9 ≤ (e.symm v).val}).ncard) (anchor : mate (e (b0 c))=e (c0 c)) :
    Rows G.edgeFinset := by
  let t := advance c
  let m := fun i => e.symm (mate (e i))
  have back (i) : e (m i)=mate (e i) := e.apply_symm_apply _
  have mi : Function.Involutive m := fun i => by simp [m,inv (e i)]
  have nf (i) : m i≠i := fun h => fixed _ ((back i).symm.trans (congrArg e h))
  have forbidden (i) : ¬F.Adj (e i) (e (m i)) := by rw [back]; exact out _
  have matched (i) : G.Adj (e i) (e (m i)) := by rw [back]; exact ma _
  have prev (i) : F.Adj (e i) (e (t.symm i)) := by simpa [t] using (step (t.symm i)).symm
  have sep (i) : m i≠t i ∧ m i≠t.symm i :=
    ⟨fun h => forbidden _ (h ▸ step i),fun h => forbidden _ (h ▸ prev i)⟩
  have diff (i) : t i≠t.symm i := fun h => facts.1 i ((congrArg t h).trans (t.apply_symm_apply i))
  have adj (i j) : G.Adj (e i) (e j) ↔ j=t i ∨ j=t.symm i ∨ j=m i := by
    simpa only [e.injective.eq_iff] using three_adj G (e i) (e (t i)) (e (t.symm i)) (e (m i))
      (deg _) (e.injective.ne (diff i)) (e.injective.ne (sep i).1.symm) (e.injective.ne (sep i).2.symm)
      (inc (step i)) (inc (prev i)) (matched i) (e j)
  have allowed := ok_match e m step facts nf forbidden inc matched tri
  have initial : m (b0 c)=c0 c := by apply e.injective; exact (back _).trans anchor
  obtain ⟨rs,legal,enumerated⟩ := enumerate_anchored (admissible c) m mi nf allowed (b0 c) (c0 c)
    initial (free c) facts.2.2.2.2.1 facts.2.2.2.2.2.1
  let all := top c++rs
  have pairs (i j) : (i,j)∈all ∨ (j,i)∈all ↔ m i=j := enumerated _ _
  obtain ⟨w,proper,agree⟩|ok|small := checked _ legal
  · have port (i) : w.port (m i)=w.port i := by
      rcases (pairs i (m i)).mpr rfl with f|f
      · exact (agree _ f).symm
      · exact agree _ f
    exact (noPair (even_pair_of_ports G e t m mi facts.1 sep adj deg w proper port)).elim
  · have h := lift_rows e ok
    rwa [chart_edges G e m adj all pairs] at h
  · have lb := lower.trans (chart_cut G e m adj facts.2.2.1 all pairs)
    exact (Nat.not_lt_of_ge lb small).elim

end SquarePentagon
end

section
open Finset SimpleGraph
namespace SquarePentagon

def HasCycle {V : Type} (G : SimpleGraph V) (L : Set V) :=
  ∃v,∃p : G.Walk v v,p.IsCycle ∧ p.toSubgraph.verts⊆L

theorem from_cycles {k : ℕ} [NeZero k] (facts : Facts k)
    (checked : Pass k (top k) (free k))
    {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V} [DecidableRel G.Adj] {a b c : V}
    (p : F.Walk a a) (q : F.Walk b b) (r : F.Walk c c)
    (hp : p.IsCycle) (hq : q.IsCycle) (hr : r.IsCycle)
    (lp : p.length=4) (lq : q.length=5) (lr : r.length=k)
    (hab : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (hac : Disjoint p.toSubgraph.verts r.toSubgraph.verts)
    (hbc : Disjoint q.toSubgraph.verts r.toSubgraph.verts)
    (cover : ∀v,v∈p.toSubgraph.verts ∨ v∈q.toSubgraph.verts ∨ v∈r.toSubgraph.verts)
    (mate : V→V) (inv : Function.Involutive mate) (fixed : ∀v,mate v≠v) (out : ∀v,¬F.Adj v (mate v))
    (edge : ∀x y,G.Adj x y ↔ F.Adj x y ∨ mate x=y) (tri : G.CliqueFree 3)
    (deg : ∀v,G.degree v=3) (cut : ∀L,HasCycle G L → HasCycle G Lᶜ → 4≤(cutSet G L).ncard)
    (noPair : ¬HasPair G) : Rows G.edgeFinset := by
  obtain ⟨E,cyc,side⟩ := triple_chart p q r hp hq hr lp lq lr hab hac hbc cover
  have inc : F≤G := fun _ _ h => (edge _ _).mpr (.inl h)
  have ma (v) : G.Adj v (mate v) := (edge _ _).mpr (.inr rfl)
  obtain ⟨i,j,h⟩ := bc_spoke E mate inv fixed out inc ma tri cyc
  let rot := rotation k 0 i j
  let e := (number k).symm.trans (rot.trans E)
  have at_num (v : Chart k) : e (number k v)=E (rot v) := by simp [e]
  have st (v) : F.Adj (e v) (e (advance k v)) := by
    obtain ⟨x,rfl⟩ := (number k).surjective v
    have adv : advance k (number k x)=number k (rotation k 1 1 1 x) := by simp [advance]
    rw [adv,at_num,at_num,show rot (rotation k 1 1 1 x)=_ from rot_comm i j x]
    exact cyc _
  have anchor : mate (e (b0 k))=e (c0 k) := by
    change mate (e (number k (B 0)))=e (number k (C 0))
    rw [at_num,at_num]
    change mate (E (B (i+0)))=E (C (j+0))
    simpa using h
  apply numbered_result facts checked G F e mate inv fixed inc out ma tri deg noPair st _ anchor
  have shore : {v | 9 ≤ (e.symm v).val}=Set.range (fun u : Fin k => e (number k (C u))) := by
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu⟩ := (facts.2.2.2.1 (e.symm v)).mp hv
      exact ⟨u,(congrArg e hu).symm.trans (e.apply_symm_apply v)⟩
    · rintro ⟨u,rfl⟩
      change 9 ≤ (e.symm (e _)).val
      rw [e.symm_apply_apply]
      exact (facts.2.2.2.1 _).mpr ⟨u,rfl⟩
  rw [shore]
  simp only [at_num]
  rw [show Set.range (fun u : Fin k => E (rot (C u)))=_ from range_turn E i j,side]
  have verts {v : V} (w : F.Walk v v) : (w.mapLe inc).toSubgraph.verts=w.toSubgraph.verts := by
    ext y
    simp only [Walk.mem_verts_toSubgraph,Walk.support_mapLe_eq_support]
  apply cut
  · exact ⟨c,r.mapLe inc,(Walk.isCycle_mapLe inc).mpr hr,by rw [verts]⟩
  · exact ⟨a,p.mapLe inc,(Walk.isCycle_mapLe inc).mpr hp,by rw [verts]; exact fun x hx h => Set.disjoint_left.mp hac hx h⟩

end SquarePentagon
end

section
namespace SquarePentagon
open Finset SimpleGraph
theorem original_of (su : Pass 5 (top 5) (free 5)) (sv : Pass 7 (top 7) (free 7)) :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro V _ _ G F _ mate rs cycles disjoint span _ inv fixed out adj tri deg cut noPair lens
  rcases rs with _|⟨p,rs⟩
  · simp at lens
  rcases rs with _|⟨q,rs⟩
  · simp at lens
  rcases rs with _|⟨r,rs⟩
  · simp at lens
  rcases rs with _|⟨s,tail⟩
  · have hp := cycles p (by simp)
    have hq := cycles q (by simp)
    have hr := cycles r (by simp)
    have dp := List.pairwise_cons.mp disjoint
    have dq := List.pairwise_cons.mp dp.2
    have pq := dp.1 q (by simp)
    have pr := dp.1 r (by simp)
    have qr := dq.1 r (by simp)
    have full (x : V) : x∈p.2.toSubgraph.verts ∨ x∈q.2.toSubgraph.verts ∨ x∈r.2.toSubgraph.verts := by
      obtain ⟨w,hw,hx⟩ := span x
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr hx)
    simp at lens
    rcases lens with ⟨lp,lq,lr⟩|⟨lp,lq,lr⟩
    · exact from_cycles facts5 su p.2 q.2 r.2 hp hq hr lp lq lr pq pr qr full mate inv fixed out adj tri deg cut noPair
    · exact from_cycles facts7 sv p.2 q.2 r.2 hp hq hr lp lq lr pq pr qr full mate inv fixed out adj tri deg cut noPair
  · simp at lens
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size14
def words : Array ℕ := #[
  308798132896048298, 82498848685721258, 109520446418486954, 437170513335962282, 79451002457336234, 172343379660280330, 437170788213869161, 79451139896289546,
  653625045320812905, 441661193696478825, 658115450803422569, 163362568695061002, 653695276625955082, 653659954814953898, 685974738956362762, 653660092253907210,
  328843604236341865, 309096375424997481, 658953141223597066, 315332805369959017, 328913972980437609, 163682389139679914, 114919185943273738, 163682526578633226,
  596200851603806313, 453193833708103690, 439683034841720842, 685974601517409450, 437009022565558794, 110980872736642409, 109643866598561385, 613917282441274473,
  596183259417782377, 603559882919420265, 326812806262465641, 437009160004512361, 151508871289284969, 165019670155667817, 163682664017586793, 109520583857440266,
  79486324268337418, 437170650774915594, 309078783238973545, 109661321345631754, 163576973462489610, 82498986124674570, 163362706134014569, 436956383446440553,
  82512042825239210, 459447855839089162, 82512317703146089, 79416092963195241, 154556717517669993, 151460492777719145, 315359056210041354, 329070928265381546,
  437157319196444330, 315678876654660266, 689128138300891402, 82297912935717481, 439402659376702474, 315359193648994921, 109363491133543017, 331316268445639690,
  109293122389447273, 659233516688615434, 605190321223084042, 689128000861938090, 617635830762345833, 82350552054835722, 329194348445455977, 164458919225631081,
  604120633849457001, 658163829314988393, 315679151532567145, 437157456635397642, 82350689493789289, 329211803192526346, 329071065704334858, 163336317854978665,
  595902609074857130, 329189675521043114, 459474244118125066, 82499123563628137, 79402898823677289, 172584172706744842, 689688889230928138, 604125031895962985,
  115515121245358346, 308815999959979113, 315573323538516650, 329084122404899498, 315560404276905577, 653183041646437737, 459675592184989289, 689640648158315881,
  689724073602976010, 685992468581340265, 459688648885553674, 109520721296393833, 78974089288820073, 109533640558004906, 163576836023536298, 110928096178570601,
  613934874627298409, 437157594074351209, 315679014093613578, 653611851181294953, 109639193674148522, 172369767939316234, 109639331113101834, 308798407773955177,
  115479936873310474, 165024068202173801, 595920476138787945, 172422544497388042, 452913595682038889, 689211838623458665, 459527020676196874, 154675327334377994,
  689688751791974826, 595902883952764009, 315573460977469962, 154569774218234378, 689159062065386857, 154569911657187945, 151473686917237097, 614197657906292841,
  329189950398949993, 441459983068568169, 617596248343791977, 459688786324507241, 689653842297833833, 453193971147057257, 154355506889759337, 164984485783619945,
  154355369450805770, 163577110901443177, 441674387835996777, 658128644942940521, 328922769073449577, 327093181727484009, 109639468552055401, 459474381557078633,
  686272844046358633, 614215250092316777, 441779940952140393, 154675464773331561, 459527158115150441, 327110773913507945, 653099341323870474, 109372287226554985,
  309140218451103754, 315332667931005450, 659242312781627402, 453255406359187466, 78925573338300682, 109292984950493706, 604085449477409129, 596030289862483978,
  686316687072464906, 315573598416423529, 328931427727507978, 436929857728451082, 110941290318088553, 308925813683675146, 154328981171769866, 614259093118423050,
  109380945880613386, 163336180416025098, 596244694629912586, 439691830934732810, 653134525695918346, 78890388966252810, 308820260567531530, 689163322672939274,
  595924736746340362, 329071203143288425, 617583054204274025, 163563916761925225, 614044688350994442]
def covers : Array (List ℕ) := #[
]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem valid_words : words.all (wordOK 5)=true :=
  raw_words words labels5 (by decide +kernel)
end Size14
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size14
private def b1 : Bank := ⟨words,covers,#[
  1048578]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state1 : Pass 5 [(4,9),(5,10)] [6,7,8,11,12,13,0,1,2,3] :=
  pass_bank b1 valid_words (fuel:=6) (by decide +kernel)
private def b3 : Bank := ⟨words,covers,#[
  1048581]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state3 : Pass 5 [(4,9),(5,11),(6,10)] [7,8,12,13,0,1,2,3] :=
  pass_bank b3 valid_words (fuel:=5) (by decide +kernel)
private def b4 : Bank := ⟨words,covers,#[
  1048584]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state4 : Pass 5 [(4,9),(5,11),(6,12)] [7,8,10,13,0,1,2,3] :=
  pass_bank b4 valid_words (fuel:=5) (by decide +kernel)
private def b5 : Bank := ⟨words,covers,#[
  1, 7, 1048587, 24, 34, 44, 54, 12, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1048590, 29, 1048591, 32, 1048602, 32, 32, 32, 1048595, 1048599, 1048590, 39, 1048591, 1048604, 42, 42, 42, 42, 1048608, 1048599, 1048590, 49, 52, 1048604,
  1048614, 52, 52, 52, 1048609, 1048608, 1048590, 59, 1048602, 62, 1048614, 62, 62, 62, 1048609, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state5 : Pass 5 [(4,9),(5,11),(6,13)] [7,8,10,12,0,1,2,3] :=
  pass_bank b5 valid_words (fuel:=5) (by decide +kernel)
private def b6 : Bank := ⟨words,covers,#[
  1, 7, 17, 24, 31, 38, 47, 12, 1048617, 1048618, 15, 1048629, 15, 15, 15, 1048621, 1048626, 1048590, 1048617, 1048630, 22, 1048638, 1048621, 1048635,
  1048590, 1048641, 1048642, 29, 1048650, 1048645, 1048635, 1048651, 1048654, 1048642, 36, 37, 1048657, 1048657, 1048590, 43, 1048617, 45, 46, 1048660, 1048665, 1048657, 1048657, 1048590,
  1048668, 1048617, 52, 53, 1048657, 1048657]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state6 : Pass 5 [(4,9),(5,11),(6,0)] [7,8,10,12,13,1,2,3] :=
  pass_bank b6 valid_words (fuel:=5) (by decide +kernel)
private def b7 : Bank := ⟨words,covers,#[
  1, 7, 17, 24, 31, 38, 45, 12, 1048617, 1048618, 1048670, 15, 15, 15, 15, 1048621, 1048673, 1048590, 1048617, 1048630, 1048676, 22, 1048621, 1048673,
  1048590, 1048641, 1048642, 1048679, 29, 1048645, 1048682, 1048651, 1048654, 1048642, 36, 37, 1048657, 1048657, 1048685, 1048688, 1048679, 43, 44, 1048657, 1048657, 1048590, 50, 1048617,
  52, 53, 1048660, 1048691, 1048657, 1048657]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state7 : Pass 5 [(4,9),(5,11),(6,1)] [7,8,10,12,13,0,2,3] :=
  pass_bank b7 valid_words (fuel:=5) (by decide +kernel)
private def b8 : Bank := ⟨words,covers,#[
  1, 7, 17, 24, 31, 40, 47, 12, 1048617, 15, 1048670, 1048698, 15, 15, 15, 1048673, 1048695, 1048590, 1048617, 22, 1048676, 1048707, 1048699, 1048704,
  1048590, 1048641, 29, 1048679, 1048614, 1048708, 1048704, 1048590, 36, 1048617, 38, 39, 1048691, 1048713, 1048657, 1048657, 1048685, 1048688, 1048679, 45, 46, 1048657, 1048657, 1048590,
  1048707, 1048617, 52, 53, 1048657, 1048657]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state8 : Pass 5 [(4,9),(5,11),(6,2)] [7,8,10,12,13,0,1,3] :=
  pass_bank b8 valid_words (fuel:=5) (by decide +kernel)
private def b9 : Bank := ⟨words,covers,#[
  1, 7, 17, 24, 31, 38, 47, 12, 1048617, 1048629, 15, 1048698, 15, 15, 15, 1048626, 1048695, 1048590, 1048617, 1048638, 22, 1048707, 1048699, 1048715,
  1048590, 1048641, 1048650, 29, 1048614, 1048708, 1048718, 1048590, 1048668, 1048617, 36, 37, 1048657, 1048657, 1048590, 43, 1048617, 45, 46, 1048665, 1048713, 1048657, 1048657, 1048590,
  1048707, 1048617, 52, 53, 1048657, 1048657]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state9 : Pass 5 [(4,9),(5,11),(6,3)] [7,8,10,12,13,0,1,2] :=
  pass_bank b9 valid_words (fuel:=5) (by decide +kernel)
private def b11 : Bank := ⟨words,covers,#[
  1, 1048722, 7, 24, 34, 44, 54, 12, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  29, 1048617, 1048723, 32, 1048731, 32, 32, 32, 1048621, 1048728, 39, 1048617, 1048723, 1048733, 42, 42, 42, 42, 1048621, 1048736, 49, 1048617, 52, 1048733,
  1048698, 52, 52, 52, 1048736, 1048740, 59, 1048617, 1048731, 62, 1048698, 62, 62, 62, 1048728, 1048740]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state11 : Pass 5 [(4,9),(5,12),(6,10)] [7,8,11,13,0,1,2,3] :=
  pass_bank b11 valid_words (fuel:=5) (by decide +kernel)
private def b12 : Bank := ⟨words,covers,#[
  1048743]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state12 : Pass 5 [(4,9),(5,12),(6,11)] [7,8,10,13,0,1,2,3] :=
  pass_bank b12 valid_words (fuel:=5) (by decide +kernel)
private def b13 : Bank := ⟨words,covers,#[
  1048746]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state13 : Pass 5 [(4,9),(5,12),(6,13)] [7,8,10,11,0,1,2,3] :=
  pass_bank b13 valid_words (fuel:=5) (by decide +kernel)
private def b14 : Bank := ⟨words,covers,#[
  1, 7, 14, 21, 31, 38, 47, 1048749, 1048617, 1048750, 12, 1048629, 1048621, 1048755, 1048590, 1048617, 1048756, 19, 1048764, 1048621, 1048761, 1048590, 26, 1048765,
  29, 1048650, 29, 29, 29, 1048769, 1048599, 1048750, 1048771, 1048774, 36, 37, 1048777, 1048777, 1048590, 43, 1048617, 45, 46, 1048781, 1048785, 1048777, 1048777, 1048590,
  1048788, 1048617, 52, 53, 1048777, 1048777]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state14 : Pass 5 [(4,9),(5,12),(6,0)] [7,8,10,11,13,1,2,3] :=
  pass_bank b14 valid_words (fuel:=5) (by decide +kernel)
private def b15 : Bank := ⟨words,covers,#[
  1, 7, 14, 21, 31, 38, 45, 1048749, 1048617, 1048750, 1048670, 12, 1048621, 1048673, 1048590, 1048617, 1048756, 1048790, 19, 1048621, 1048673, 1048590, 26, 1048765,
  1048679, 29, 29, 29, 29, 1048704, 1048599, 1048750, 1048771, 1048774, 36, 37, 1048777, 1048777, 1048670, 1048793, 1048796, 43, 44, 1048777, 1048777, 1048590, 50, 1048617,
  52, 53, 1048800, 1048785, 1048777, 1048777]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state15 : Pass 5 [(4,9),(5,12),(6,1)] [7,8,10,11,13,0,2,3] :=
  pass_bank b15 valid_words (fuel:=5) (by decide +kernel)
private def b16 : Bank := ⟨words,covers,#[
  1, 7, 14, 21, 31, 40, 47, 1048749, 1048617, 12, 1048670, 1048698, 1048801, 1048806, 1048590, 1048617, 19, 1048790, 1048809, 1048801, 1048704, 1048590, 26, 29,
  1048679, 1048614, 29, 29, 29, 1048810, 1048704, 1048590, 36, 1048617, 38, 39, 1048801, 1048800, 1048777, 1048777, 1048670, 1048793, 1048796, 45, 46, 1048777, 1048777, 1048590,
  1048809, 1048617, 52, 53, 1048777, 1048777]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state16 : Pass 5 [(4,9),(5,12),(6,2)] [7,8,10,11,13,0,1,3] :=
  pass_bank b16 valid_words (fuel:=5) (by decide +kernel)
private def b17 : Bank := ⟨words,covers,#[
  1, 7, 14, 21, 31, 38, 47, 1048749, 1048617, 1048629, 12, 1048698, 1048801, 1048814, 1048590, 1048617, 1048764, 19, 1048809, 1048801, 1048814, 1048590, 26, 1048650,
  29, 1048614, 29, 29, 29, 1048810, 1048769, 1048590, 1048788, 1048617, 36, 37, 1048777, 1048777, 1048590, 43, 1048617, 45, 46, 1048801, 1048781, 1048777, 1048777, 1048590,
  1048809, 1048617, 52, 53, 1048777, 1048777]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state17 : Pass 5 [(4,9),(5,12),(6,3)] [7,8,10,11,13,0,1,2] :=
  pass_bank b17 valid_words (fuel:=5) (by decide +kernel)
private def b18 : Bank := ⟨words,covers,#[
  1048818]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state18 : Pass 5 [(4,9),(5,13)] [6,7,8,10,11,12,0,1,2,3] :=
  pass_bank b18 valid_words (fuel:=6) (by decide +kernel)
private def b20 : Bank := ⟨words,covers,#[
  1, 1048722, 7, 14, 1048834, 24, 1048845, 1048821, 1048617, 1048822, 12, 1048830, 1048621, 1048827, 19, 1048641, 1048831, 22, 1048830, 22, 22, 22, 1048645, 1048827,
  29, 31, 1048617, 1048822, 1048830, 1048838, 1048842, 1048660, 1048665]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state20 : Pass 5 [(4,9),(5,0),(6,10)] [7,8,11,12,13,1,2,3] :=
  pass_bank b20 valid_words (fuel:=5) (by decide +kernel)
private def b21 : Bank := ⟨words,covers,#[
  1, 1048848, 1048851, 7, 14, 21, 30, 1048590, 1048641, 1048831, 12, 1048857, 1048645, 1048854, 1048651, 1048654, 1048617, 19, 20, 1048858, 1048861, 1048590, 26, 1048617,
  28, 29, 1048864, 1048665, 1048858, 1048861, 1048590, 1048668, 1048617, 35, 36, 1048867, 1048867]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state21 : Pass 5 [(4,9),(5,0),(6,11)] [7,8,10,12,13,1,2,3] :=
  pass_bank b21 valid_words (fuel:=5) (by decide +kernel)
end Size14
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size14
private def b22 : Bank := ⟨words,covers,#[
  1, 7, 1048881, 1048884, 14, 21, 30, 1048749, 1048617, 1048870, 12, 1048878, 1048621, 1048875, 1048590, 1048771, 1048774, 19, 20, 1048858, 1048861, 1048590, 26, 1048617,
  28, 29, 1048864, 1048887, 1048858, 1048861, 1048590, 1048788, 1048617, 35, 36, 1048889, 1048864]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state22 : Pass 5 [(4,9),(5,0),(6,12)] [7,8,10,11,13,1,2,3] :=
  pass_bank b22 valid_words (fuel:=5) (by decide +kernel)
private def b23 : Bank := ⟨words,covers,#[
  1, 7, 17, 1048587, 1048912, 24, 1048920, 1048749, 12, 1048870, 15, 1048899, 15, 15, 15, 1048892, 1048896, 1048590, 1048902, 1048903, 22, 1048899, 1048906, 1048911,
  1048590, 29, 31, 1048903, 1048899, 1048864, 1048839, 1048864, 1048917]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state23 : Pass 5 [(4,9),(5,0),(6,13)] [7,8,10,11,12,1,2,3] :=
  pass_bank b23 valid_words (fuel:=5) (by decide +kernel)
private def b24 : Bank := ⟨words,covers,#[
  1, 1048834, 7, 14, 1048912, 21, 28, 1048651, 1048654, 1048921, 12, 13, 1048924, 1048927, 1048930, 1048771, 1048774, 19, 20, 1048934, 1048927, 1048930, 26, 27,
  1048921, 28, 1048936, 1048936, 1048930, 33, 34, 1048921, 35, 1048936, 1048936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state24 : Pass 5 [(4,9),(5,0),(6,1)] [7,8,10,11,12,13,2,3] :=
  pass_bank b24 valid_words (fuel:=5) (by decide +kernel)
private def b25 : Bank := ⟨words,covers,#[
  1, 7, 14, 21, 28, 35, 42, 1048749, 12, 1048617, 1048870, 1048878, 1048940, 1048944, 1048590, 1048902, 1048617, 19, 20, 1048924, 1048927, 1048590, 1048821, 1048617,
  26, 27, 1048946, 1048927, 1048590, 33, 1048641, 1048831, 1048857, 1048708, 1048911, 1048670, 40, 41, 1048679, 42, 1048936, 1048936, 1048590, 47, 48, 1048617, 49, 1048936,
  1048936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state25 : Pass 5 [(4,9),(5,0),(6,2)] [7,8,10,11,12,13,1,3] :=
  pass_bank b25 valid_words (fuel:=5) (by decide +kernel)
private def b26 : Bank := ⟨words,covers,#[
  1, 1048845, 7, 14, 1048920, 21, 28, 1048590, 1048902, 1048617, 12, 13, 1048867, 1048867, 1048590, 1048821, 1048617, 19, 20, 1048948, 1048948, 1048590, 26, 27,
  1048617, 28, 1048936, 1048936, 1048590, 33, 34, 1048617, 35, 1048936, 1048936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state26 : Pass 5 [(4,9),(5,0),(6,3)] [7,8,10,11,12,13,1,2] :=
  pass_bank b26 valid_words (fuel:=5) (by decide +kernel)
private def b28 : Bank := ⟨words,covers,#[
  1, 1048722, 7, 14, 1048834, 1048958, 24, 1048821, 1048617, 1048822, 1048952, 12, 1048621, 1048955, 19, 1048641, 1048831, 1048952, 22, 22, 22, 22, 1048645, 1048955,
  29, 31, 1048617, 1048822, 1048952, 1048962, 1048842, 1048660, 1048691]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state28 : Pass 5 [(4,9),(5,1),(6,10)] [7,8,11,12,13,0,2,3] :=
  pass_bank b28 valid_words (fuel:=5) (by decide +kernel)
private def b29 : Bank := ⟨words,covers,#[
  1, 1048848, 1048851, 7, 14, 21, 28, 1048590, 1048641, 1048831, 1048964, 12, 1048645, 1048967, 1048651, 1048654, 1048617, 19, 20, 1048969, 1048972, 1048685, 1048688, 1048617,
  26, 27, 1048975, 1048975, 1048590, 33, 1048617, 35, 36, 1048864, 1048691, 1048972, 1048969]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state29 : Pass 5 [(4,9),(5,1),(6,11)] [7,8,10,12,13,0,2,3] :=
  pass_bank b29 valid_words (fuel:=5) (by decide +kernel)
private def b30 : Bank := ⟨words,covers,#[
  1, 7, 1048881, 1048884, 14, 21, 28, 1048749, 1048617, 1048870, 1048979, 12, 1048621, 1048982, 1048590, 1048771, 1048774, 19, 20, 1048969, 1048972, 1048590, 1048793, 1048796,
  26, 27, 1048985, 1048864, 1048590, 33, 1048617, 35, 36, 1048864, 1048988, 1048972, 1048969]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state30 : Pass 5 [(4,9),(5,1),(6,12)] [7,8,10,11,13,0,2,3] :=
  pass_bank b30 valid_words (fuel:=5) (by decide +kernel)
private def b31 : Bank := ⟨words,covers,#[
  1, 7, 17, 1048587, 1048912, 1049000, 24, 1048749, 12, 1048870, 1048991, 15, 15, 15, 15, 1048995, 1048896, 1048590, 1048902, 1048903, 1048991, 22, 1048906, 1048997,
  1048590, 29, 31, 1048903, 1048991, 1048864, 1048961, 1048864, 1049003]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state31 : Pass 5 [(4,9),(5,1),(6,13)] [7,8,10,11,12,0,2,3] :=
  pass_bank b31 valid_words (fuel:=5) (by decide +kernel)
private def b32 : Bank := ⟨words,covers,#[
  1, 1048834, 7, 14, 1048912, 21, 28, 1048651, 1048654, 1048921, 12, 13, 1049005, 1049008, 1048930, 1048771, 1048774, 19, 20, 1049005, 1049012, 1048930, 26, 27,
  1048921, 28, 1048936, 1048936, 1048930, 33, 34, 1048921, 35, 1048936, 1048936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state32 : Pass 5 [(4,9),(5,1),(6,0)] [7,8,10,11,12,13,2,3] :=
  pass_bank b32 valid_words (fuel:=5) (by decide +kernel)
private def b33 : Bank := ⟨words,covers,#[
  1, 1048958, 7, 14, 1049000, 21, 28, 1048685, 1048688, 1049015, 12, 13, 1048975, 1048975, 1049018, 1048793, 1048796, 19, 20, 1049020, 1049020, 1049018, 26, 27,
  1049015, 28, 1048936, 1048936, 1049018, 33, 34, 1049015, 35, 1048936, 1048936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state33 : Pass 5 [(4,9),(5,1),(6,2)] [7,8,10,11,12,13,0,3] :=
  pass_bank b33 valid_words (fuel:=5) (by decide +kernel)
private def b34 : Bank := ⟨words,covers,#[
  1, 7, 14, 21, 28, 35, 42, 1048749, 12, 1048617, 1048870, 1048979, 1049025, 1048944, 1048590, 1048902, 1048617, 19, 20, 1049008, 1049005, 1048590, 1048821, 1048617,
  26, 27, 1049012, 1049005, 1048590, 33, 1048641, 1048831, 1048964, 1048708, 1049012, 1048590, 40, 41, 1048617, 42, 1048936, 1048936, 1048590, 47, 48, 1048617, 49, 1048936,
  1048936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state34 : Pass 5 [(4,9),(5,1),(6,3)] [7,8,10,11,12,13,0,2] :=
  pass_bank b34 valid_words (fuel:=5) (by decide +kernel)
private def b36 : Bank := ⟨words,covers,#[
  1, 1048722, 7, 14, 24, 1048958, 1049046, 1048821, 1048617, 12, 1048952, 1049034, 1049026, 1049031, 19, 1048641, 22, 1048952, 1049034, 22, 22, 22, 1048955, 1049037,
  29, 31, 1048617, 1048723, 1048731, 1049038, 1048962, 1049041, 1049004]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state36 : Pass 5 [(4,9),(5,2),(6,10)] [7,8,11,12,13,0,1,3] :=
  pass_bank b36 valid_words (fuel:=5) (by decide +kernel)
private def b37 : Bank := ⟨words,covers,#[
  1, 1048848, 1048851, 7, 14, 23, 30, 1048590, 1048641, 12, 1048964, 1049055, 1049047, 1049052, 1048590, 19, 1048617, 21, 22, 1049056, 1049061, 1048969, 1048972, 1048685,
  1048688, 1048617, 28, 29, 1048975, 1048975, 1048590, 1049064, 1048617, 35, 36, 1048972, 1048969]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state37 : Pass 5 [(4,9),(5,2),(6,11)] [7,8,10,12,13,0,1,3] :=
  pass_bank b37 valid_words (fuel:=5) (by decide +kernel)
private def b38 : Bank := ⟨words,covers,#[
  1, 7, 1048881, 1048884, 14, 23, 30, 1048749, 1048617, 12, 1048979, 1049073, 1049065, 1049070, 1048590, 19, 1048617, 21, 22, 1049065, 1048800, 1048969, 1048972, 1048590,
  1048793, 1048796, 28, 29, 1049075, 1049078, 1048590, 1049082, 1048617, 35, 36, 1048972, 1048969]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state38 : Pass 5 [(4,9),(5,2),(6,12)] [7,8,10,11,13,0,1,3] :=
  pass_bank b38 valid_words (fuel:=5) (by decide +kernel)
private def b39 : Bank := ⟨words,covers,#[
  1, 7, 17, 1048587, 24, 1049000, 1049094, 1048749, 12, 15, 1048991, 1049088, 15, 15, 15, 1049083, 1048995, 1048590, 1048902, 22, 1048991, 1049088, 1049083, 1048995,
  1048590, 29, 31, 1048591, 1048602, 1049083, 1048800, 1049003, 1049091]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state39 : Pass 5 [(4,9),(5,2),(6,13)] [7,8,10,11,12,0,1,3] :=
  pass_bank b39 valid_words (fuel:=5) (by decide +kernel)
private def b40 : Bank := ⟨words,covers,#[
  1, 7, 14, 21, 28, 35, 42, 1048749, 12, 1048617, 1048750, 1048629, 1049026, 1049025, 1048590, 1048902, 1048617, 19, 20, 1049005, 1049008, 1048590, 1048821, 1048617,
  26, 27, 1049005, 1049012, 1048590, 33, 1048641, 1048642, 1048650, 1049012, 1049097, 1048750, 40, 41, 1048642, 42, 1048936, 1048936, 1048590, 47, 48, 1048617, 49, 1048936,
  1048936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state40 : Pass 5 [(4,9),(5,2),(6,0)] [7,8,10,11,12,13,1,3] :=
  pass_bank b40 valid_words (fuel:=5) (by decide +kernel)
private def b41 : Bank := ⟨words,covers,#[
  1, 1048958, 7, 14, 1049000, 21, 28, 1048685, 1048688, 1049015, 12, 13, 1048975, 1048975, 1049018, 1048793, 1048796, 19, 20, 1049020, 1049020, 1048750, 26, 27,
  1048642, 28, 1048936, 1048936, 1049018, 33, 34, 1049015, 35, 1048936, 1048936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state41 : Pass 5 [(4,9),(5,2),(6,1)] [7,8,10,11,12,13,0,3] :=
  pass_bank b41 valid_words (fuel:=5) (by decide +kernel)
end Size14
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size14
private def b42 : Bank := ⟨words,covers,#[
  1, 1049100, 7, 14, 1049106, 21, 28, 1048590, 1048902, 1048617, 12, 13, 1049008, 1049005, 1048590, 1048821, 1048617, 19, 20, 1049101, 1049005, 1048590, 26, 27,
  1048617, 28, 1048936, 1048936, 1048590, 33, 34, 1048617, 35, 1048936, 1048936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state42 : Pass 5 [(4,9),(5,2),(6,3)] [7,8,10,11,12,13,0,1] :=
  pass_bank b42 valid_words (fuel:=5) (by decide +kernel)
private def b44 : Bank := ⟨words,covers,#[
  1, 1048722, 7, 14, 1048845, 24, 1049046, 1048821, 1048617, 1048830, 12, 1049034, 1049026, 1048940, 19, 1048641, 1048830, 22, 1049034, 22, 22, 22, 1048827, 1049037,
  29, 31, 1048617, 1048723, 1048733, 1049038, 1048838, 1049041, 1048916]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state44 : Pass 5 [(4,9),(5,3),(6,10)] [7,8,11,12,13,0,1,2] :=
  pass_bank b44 valid_words (fuel:=5) (by decide +kernel)
private def b45 : Bank := ⟨words,covers,#[
  1, 1048848, 1048851, 7, 14, 21, 30, 1048590, 1048641, 1048857, 12, 1049055, 1049047, 1049108, 1048590, 1048668, 1048617, 19, 20, 1048867, 1048867, 1048590, 26, 1048617,
  28, 29, 1049056, 1049111, 1048861, 1048858, 1048590, 1049064, 1048617, 35, 36, 1048861, 1048858]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state45 : Pass 5 [(4,9),(5,3),(6,11)] [7,8,10,12,13,0,1,2] :=
  pass_bank b45 valid_words (fuel:=5) (by decide +kernel)
private def b46 : Bank := ⟨words,covers,#[
  1, 7, 1048881, 1048884, 14, 21, 30, 1048749, 1048617, 1048878, 12, 1049073, 1049065, 1049114, 1048590, 1048788, 1048617, 19, 20, 1048889, 1048889, 1048590, 26, 1048617,
  28, 29, 1049065, 1048781, 1048861, 1048858, 1048590, 1049082, 1048617, 35, 36, 1048861, 1048858]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state46 : Pass 5 [(4,9),(5,3),(6,12)] [7,8,10,11,13,0,1,2] :=
  pass_bank b46 valid_words (fuel:=5) (by decide +kernel)
private def b47 : Bank := ⟨words,covers,#[
  1, 7, 17, 1048587, 1048920, 24, 1049094, 1048749, 12, 1048899, 15, 1049088, 15, 15, 15, 1049083, 1048892, 1048590, 1048902, 1048899, 22, 1049088, 1049083, 1048892,
  1048590, 29, 31, 1048591, 1048604, 1049083, 1048781, 1048917, 1049091]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state47 : Pass 5 [(4,9),(5,3),(6,13)] [7,8,10,11,12,0,1,2] :=
  pass_bank b47 valid_words (fuel:=5) (by decide +kernel)
private def b48 : Bank := ⟨words,covers,#[
  1, 1048845, 7, 14, 1048920, 21, 28, 1048590, 1048902, 1048617, 12, 13, 1048867, 1048867, 1048590, 1048821, 1048617, 19, 20, 1048948, 1048948, 1048750, 26, 27,
  1048642, 28, 1048936, 1048936, 1048590, 33, 34, 1048617, 35, 1048936, 1048936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state48 : Pass 5 [(4,9),(5,3),(6,0)] [7,8,10,11,12,13,1,2] :=
  pass_bank b48 valid_words (fuel:=5) (by decide +kernel)
private def b49 : Bank := ⟨words,covers,#[
  1, 7, 14, 21, 28, 35, 42, 1048749, 12, 1048617, 1048750, 1048670, 1049026, 1048940, 1048590, 1048902, 1048617, 19, 20, 1048927, 1048924, 1048590, 1048821, 1048617,
  26, 27, 1048927, 1049117, 1048590, 33, 1048641, 1048642, 1048679, 1048911, 1049097, 1048750, 40, 41, 1048642, 42, 1048936, 1048936, 1048670, 47, 48, 1048679, 49, 1048936,
  1048936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state49 : Pass 5 [(4,9),(5,3),(6,1)] [7,8,10,11,12,13,0,2] :=
  pass_bank b49 valid_words (fuel:=5) (by decide +kernel)
private def b50 : Bank := ⟨words,covers,#[
  1, 1049100, 7, 14, 1049106, 21, 28, 1048590, 1048902, 1048617, 12, 13, 1048927, 1048924, 1048590, 1048821, 1048617, 19, 20, 1048927, 1049101, 1048590, 26, 27,
  1048617, 28, 1048936, 1048936, 1048670, 33, 34, 1048679, 35, 1048936, 1048936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state50 : Pass 5 [(4,9),(5,3),(6,2)] [7,8,10,11,12,13,0,1] :=
  pass_bank b50 valid_words (fuel:=5) (by decide +kernel)
end Size14
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size14
theorem state2 : Pass 5 [(4,9),(5,11)] [6,7,8,10,12,13,0,1,2,3] := by
  apply pass_split (ys:=[10,12,13,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state3
  · exact state4
  · exact state5
  · exact state6
  · exact state7
  · exact state8
  · exact state9
theorem state10 : Pass 5 [(4,9),(5,12)] [6,7,8,10,11,13,0,1,2,3] := by
  apply pass_split (ys:=[10,11,13,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state11
  · exact state12
  · exact state13
  · exact state14
  · exact state15
  · exact state16
  · exact state17
theorem state19 : Pass 5 [(4,9),(5,0)] [6,7,8,10,11,12,13,1,2,3] := by
  apply pass_split (ys:=[10,11,12,13,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state20
  · exact state21
  · exact state22
  · exact state23
  · exact state24
  · exact state25
  · exact state26
theorem state27 : Pass 5 [(4,9),(5,1)] [6,7,8,10,11,12,13,0,2,3] := by
  apply pass_split (ys:=[10,11,12,13,0,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state28
  · exact state29
  · exact state30
  · exact state31
  · exact state32
  · exact state33
  · exact state34
theorem state35 : Pass 5 [(4,9),(5,2)] [6,7,8,10,11,12,13,0,1,3] := by
  apply pass_split (ys:=[10,11,12,13,0,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state36
  · exact state37
  · exact state38
  · exact state39
  · exact state40
  · exact state41
  · exact state42
theorem state43 : Pass 5 [(4,9),(5,3)] [6,7,8,10,11,12,13,0,1,2] := by
  apply pass_split (ys:=[10,11,12,13,0,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state44
  · exact state45
  · exact state46
  · exact state47
  · exact state48
  · exact state49
  · exact state50
theorem state0 : Pass 5 [(4,9)] [5,6,7,8,10,11,12,13,0,1,2,3] := by
  apply pass_split (ys:=[10,11,12,13,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state1
  · exact state2
  · exact state10
  · exact state18
  · exact state19
  · exact state27
  · exact state35
  · exact state43
theorem verified : Pass 5 (top 5) (free 5) := state0
end Size14
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
def words : Array ℕ := #[
  4920484154007790762, 1235420355976922794, 1262441953709688490, 1808868445752920490, 10453492744644241834, 9549058669944153258, 9531324921798568041, 5209012772352907369,
  10485807528785650698, 1838902842780976650, 9549058944822060137, 5228760001164251753, 10453492882083195146, 1808868583191873802, 5048856534447704746, 5265029316309830314,
  1232372509748537770, 9660824026777733546, 2613640587603634858, 5269519721792439978, 2757650359834528266, 1811881245048210954, 9660824301655640425, 4920764804350716009,
  7066255035271354985, 5269519996670346857, 2613640725042588170, 5053347214808221289, 1232372647187491082, 9876997083517765993, 5265029591187737193, 10549199871611539466,
  6996924092712593418, 5048856809325611625, 7088746507664003594, 9837306912824251497, 2478186390216151562, 11029918586782435689, 9665314707138250089, 2614977868619622761,
  2748630103889708649, 7359190221337560681, 10540219060646320138, 1839043580269168138, 11029988818087577866, 1768305537706136937, 11065456864134562058, 2613640862481541737,
  1750251281921165738, 2631536238836483754, 2614942684247574889, 1750251556799072617, 7030199712576344586, 2631536513714390633, 1766845386265888361, 5048962087563848362,
  1811881107609257642, 7354699678415997450, 10458785931052885002, 1316336989983287913, 2469205716689885801, 2416289520641512809, 5215249202297868905, 1748843907038988970,
  2613535034487491242, 1317940902568962474, 2613535309365398121, 1316604171308788329, 7033014462340698122, 10540131099716200458, 9660859211149781418, 10981492658777718794,
  5048962362441755241, 9660859348588734730, 2416823883292513641, 1317941177446869353, 9660859486027688297, 9881540265558447465, 6994197303878359562, 1768252761148065129,
  10540131237155154025, 9549076262130177194, 1316603896430881450, 1748949460155132586, 6998901976689444522, 2757435955067099658, 2622301578124235274, 10525515429104142697,
  10457948240632710505, 7066469440038783593, 6998902251567351401, 1748949597594085898, 4938498827374208105, 5264867962978380393, 6994411571206834858, 2416823608414606762,
  6994411846084741737, 5051369055953463306, 1808833261380872618, 5265135144303880809, 1808833398819825930, 9684508744163037194, 1750286466293213610, 1748949735033039465,
  2631659659016558185, 7032961685782626314, 2766416766032318986, 1750286603732166922, 9549076537008084073, 10453457835150100841, 9665367483696321897, 1750286741171120489,
  2632996665154639209, 7070959845521393257, 5208995180166883433, 2613320767159015946, 5048695043677301258, 1316336852544334346, 7030287673506464266, 10530005834586752361,
  10453528066455243018, 11029953633715529994, 5269643141972514409, 5053470360110388841, 4940529625348084329, 11062268280417985546, 4920782396536739945, 1766968531568055913,
  4927018826481701481, 11035246682685219850, 1316284213425216105, 4940599994092180073, 5048642404558183017, 11062409017906177034, 7354538050206640650, 1748629777149467241,
  1263902380027843945, 5265134869425973930, 10485948128834888874, 2757755912950671882, 1844301444866810122, 9531342513984591977, 7370722861349185546, 7357212062482802698,
  11029953496276576682, 7082492485533018122, 11035246545246266538, 11062268142979032234, 10485948266273842186, 7030199850015298153, 1262565373889762921, 9877032267889813865,
  9819555297614735465, 9837289320638227561, 9826931921116373353, 9840513088726851945, 2469525674573458025, 2632515079061710185, 7066307811829426793, 5226729203190375529,
  2457351881845156201, 2470862680711539049, 2745582257661323625, 9552282712910684521, 1750251419360119050, 1317905855635867914, 1262442091148641802, 1232407831559538954,
  1235420493415876106, 10488996112502227210, 6998902114128397834, 1262582828636833290, 5048695181116254825, 6994411708645788170, 5051369193392416873, 1750321788104214794,
  2613535171926444554, 5269519859231393290, 2631536376275437066, 2622301715563188841, 2415486877154432617, 2613320904597969513, 9819572889800759401, 6994197441317313129,
  1235433550116440746, 1757851106283244202, 10488960928130179338, 1757851243722197514, 5269318786042436201, 2388355053381110442, 2385259103519066473, 1304382000068920681,
  7232888083851123210, 5071133876950831626, 2388355328259017321, 1307478224808871529, 5265135006864927242, 1304381725191013802, 2622542371170699786, 5064941427470929930,
  2632996390276732330, 1235433824994347625, 7376976883480171018, 1757851381161151081, 1232337600254396777, 2457303503333590377, 2460399728073541225, 2637447488218695017,
  6994250080436431370, 4927045077321783818, 6998700903500487178, 4940756949377124010, 5048843340308186794, 4927364897766402730, 7233102351179598506, 7354686484276479498,
  7233102488618551818, 1235272196784990825, 2469179328410849897, 4927365035205356042, 1811894301748775594, 1811894439187728906, 5215275590576904809, 1768252486270158250,
  10459066306517903370, 1748844181916895849, 4927365172644309609, 7246600093345416714, 7246599955906463402, 1772756223331239178, 2748629966450755082, 7354686346837526186,
  5051088543049491626, 9909688725269417994, 9841007868959298921, 9539262296230242665, 7246740830833608202, 1235272059346037258, 7088746645102957161, 10993876595665896809,
  9660863609196287402, 6998915170828962474, 10525502234964624745, 10457961434772228457, 7066456245899265641, 6998915445706869353, 9660863746635240714, 9660329246545286570,
  9552777218265224618, 2637500127337813258, 9660329383984239882, 10486096837782634601, 10539872851922665577, 1303952915656156586, 7233207904295742122, 7233208041734695434,
  1235219420226919017, 11065421679762514186, 1757636976393722473, 9660863884074194281, 4927045214760737385, 7356931687017784330, 1262284998424744553, 5215595273582570154,
  9552777493143131497, 5229110745373365865, 1757956796838341130, 7248845296086721546, 2415136132945318505, 1316328193890275945, 1811732810978372106, 9666152397558424586,
  4943002289557382154, 2622647786847890090, 1316257825146180201, 2622647924286843402, 5051088680488444938, 10525073150551860650, 6998701040939440745, 11035527058150238218,
  10981483862684706826, 10980414037872126218, 9881535730072987914, 7356931549578831018, 11065421542323560874, 6998753680058558986, 1772809137328264553, 10993447648692086026,
  5064941564909883497, 5264867825539426826, 4940880369557198441, 5048966760488261225, 2388193700049660521, 5269638743926008425, 2470301929781502313, 5215595548460477033,
  2416258734315970921, 6998753817497512553, 10529577025051895145, 9827492672046410089, 9881535867511941481, 9882605692324522089, 10980414175311079785, 10981484000123660393,
  2622648061725796969, 9909474457940942953, 4927259482089212426, 6998915308267915786, 1757689752951794281, 10525502097525671178, 1235433687555394058, 4940897824304268810,
  10486096700343681034, 1748844044477942282, 10539872714483712010, 5269371562600508009, 5048984215235331594, 5265029453748783626, 10547507860656791913, 1748682553707539049,
  5048843477747140106, 1317450795260928361, 2388140923491588713, 2622328103842224745, 9660329521423193449, 10993929372223968617, 1317410937964467626, 5208732122009982122,
  1317945300615468458, 1325492485858428426, 1317945438054421770, 9552772820218718634, 10980418435918632202, 10489521679060216074, 5215599946506983017, 4940875971510692457,
  1750290864339719594, 1757837912143726250, 9666174525229908073, 7370784434000269322, 9827497070092916073, 9552773095096625513, 9882614488417534057, 1757978787070871050,
  1268436628536559882, 4927259344650259114, 4940770143516641962, 7030440505622809098, 7030440368183855786, 2631335303086479977, 5053119615901274729, 9552737635846670762,
  2622542233731746474, 1838675243874030090, 9552737910724577641, 9539227111858194793, 5228987600071198313, 5215476801204815465, 6994250217875384937, 5215476526326908586,
  10993876458226943242, 1757838049582679562, 4927259619528165993, 11062610228534087690, 9840954817523320234, 4940770418394548841, 7088974106570950154, 9840955092401227113,
  2748402504982762089, 10489556863432263946, 1235219282787965450, 1316485149175219882, 1748830712899471018, 10525501960086717866, 2757409566788063754, 9675501544918781962,
  1262560700965350058, 2622327966403271178, 1262560838404303370, 4940875696632785578, 5208714529823958186, 7246613287484934666, 7246613150045981354, 1808272647889789194,
  1262293794517756521, 2415162521224354409, 5208714804701865065, 4940875834071738890, 9827496795215009194, 11035535854243250186, 10539850724251182090, 10539850586812228778,
  5048616016279147113, 7370570029232840714, 7030278877413452298, 2631654986092145322, 1750291139217626473, 11062395823766659082, 7246718840601078282, 7246718703162124970,
  10981203487219688458, 1317411212842374505, 5048686385023242857, 10489521541621262762, 2469530072619964009, 1268401444164512010, 1317945575493375337, 10548857923495437322,
  5208732396887889001, 5264859166885368425, 9549356912473102441, 2637495729291307274, 10972196150536479914, 7249125671551739914, 7032952889689614346, 7246451659275577866,
  2631387942205598218, 1316608569355294313, 1748954133079545449, 2456874693798733161, 2631655260970052201, 9840526282866369897, 9660298735097651561, 9880975116581904745,
  2415215297782426217, 2415482479107926633, 1263897981981337961, 9664802334719779177, 9549339320287078505, 4938779202839226473, 2416819485246007657, 2632992267108133225,
  1316485286614173194, 1303953190534063465, 7370464476116697098, 1262455285288159754, 11062290270650515466, 4940770280955595274, 5267550633908600842, 1316626024102364682,
  1304381862629967114, 1748971587826615818, 11062557451976015882, 5064727160142454889, 7028449427506440297, 7030546196177906281, 2456821917240661353, 9909688862708371561,
  2388341859241592490, 11029392882785493258, 7232861695572087306, 1304395194208438633, 9819274922149717097, 2388342134119499369, 1307491418948389481, 2385245909379548521,
  1262560975843256937, 9881539990680540586, 2470867078758045033, 1811741607071384074, 7030427311483291146, 7030427174044337834, 6996643717247575050, 2631308914807444073,
  9881005902907446633, 5053146004180310633, 5301045056586286602, 1811653646141264394, 7249134467644751882, 11035588630801321994, 5301185794074478090, 1317905718196914602,
  7354458885369532938, 1317905993074821481, 1263862797609290089, 2469406927317796457, 2415363731852265065, 1307277014180960873, 1262455147849206442, 1316498343314737834,
  10489556725993310634, 5267261462350570506, 1766617787358941801, 1316498618192644713, 7357273635133886474, 1262455422727113321, 2748402367543808522, 7354458747930579626,
  2470814302199973225, 7088974244009903721, 5051457016883582986, 5265016122170312362, 6994398377067316906, 1748603388870431337, 4938796795025250409, 5267402062399808682,
  9882465916908741642, 7246372631877423721, 4940556013627120233, 7082212110067999754, 10979853286942089482, 9882325179420550154, 11029392745346539946, 5048962225002801674,
  7032672514224595978, 1748673757614527081, 5303290259327591434, 9666432773023442954, 10549138298960455690, 9684447171511953418, 5267402199838761994, 5265139542350386793,
  10979923793125138793, 9827015483999987049, 2745021506731286889, 9882325316859503721, 2632431516178096489, 10548068611586828649, 9665363085649815913, 10530054213098318185,
  1749796358985179497, 6994398514506270218, 1307329790739032681, 5265016259609265674, 5053465962063882857, 5265156997097457162, 9660824164216686858, 9552737773285624074,
  2613294516318933609, 9877036665936319849, 7232861833011040873, 9531044271455642794, 1235420630854829673, 7377003271759206922, 1757838187021633129, 10547538646982333801,
  1232324406114878825, 9539266694276748649, 1844897380168894730, 7370810822279305226, 5301163803841948170, 2415482204230019754, 2766657559078783498, 11065982430692550922,
  4920502021071721577, 7088987300710468106, 4927246425388648041, 5215489720466426538, 11066017615064598794, 4940757224255030889, 10453015831475725673, 7246600230784370281,
  7356931824456737897, 7377204619826071145, 10980365796799513961, 9827444293534844265, 11065934189619938665, 2631335165647526410, 5269318648603482634, 9552724716585059689,
  11035615019080357898, 11035264412310197353, 11062286010042963049, 1316485424053126761, 1262442228587595369, 7377217676526635530, 1231895596580021609, 1263849603469772137,
  4920484428885697641, 1317892798935303529, 2415376651113876138, 11035246820124173417, 7246398882717506058, 5048642267119229450, 10489473437987603817, 7357300023412922378,
  7246723376086537833, 7356949416642761833, 5051106410113422441, 5269532915931957930, 9660811107516122473, 5265016397048219241, 5048843615186093673, 7088772895943039498,
  1808785157747213673, 2613522115225880169, 1748830987777377897, 5071480223113439754, 7030226100855380490, 1811881382487164521, 1750238362659554665, 10980449222244174090,
  6994398651945223785, 5269638469048101546, 10453444641010582889, 1839021590036638218, 2614982266666128745, 2766443154311354890, 5051088817927398505, 1316604033869834762,
  1844862195796846858, 5269371425161554442, 9531062138519573609, 2766495930869426698, 7370442623323120745, 10979936987264656745, 11065505380085081449, 7377056048317278730,
  2460518337890249226, 2470385492665116009, 2421322947429181706, 2478532736378759690, 7354537912767687338, 10980413900433172906, 11035526920711284906, 11065982293253597610,
  7357211925043849386, 7088825672501111306, 2631549570414955018, 5269533053370911242, 9552295907050202473, 5048856671886658058, 2460412784774105610, 1317463989400446313,
  10489044628452746601, 1808356348212356457, 1749809553124697449, 10485948403712795753, 10539850861690135657, 10981203624658642025, 11065452603527009641, 10972214017600410729,
  11029423806549988713, 2457316697473108329, 2460412922213059177, 2637460682358212969, 7030279014852405865, 5229106347326859881, 9837569696103245929, 9840968286540745065,
  2748428893261797993, 9827457487674362217, 7070758634893482601, 7246613424923888233, 2470862543272585482, 7377217813965589097, 10980378990939031913, 11035544787775215721,
  11065947383759456617, 7357212199921756265, 7370722998788139113, 2622542508609653353, 7030440643061762665, 5215489995344333417, 2470827496339491177, 2416784300873959785,
  2460198517445630569, 2469420121457314409, 9837587288289269865, 2415376925991783017, 9827492534607456522, 7357229792107780201, 11035527195589191785, 2460198380006677002,
  7088987438149421673, 9665327901277768041, 5269533190809864809, 9881500683139893609, 2748643298029226601, 2632957082736085353, 1768265955287583081, 2631549707853908585,
  2745547073289275753, 10530019028726270313, 7070973039660911209, 5228839166001359465, 1766964133521549929, 5227009578655393897, 7246399020156459625, 7377003409198160489,
  11062566385507981417, 7071078592777054825, 2460518475329202793, 7377056185756232297, 7244622209368565865, 7359041787267721833, 7089092991265565289, 2748748851145370217,
  7030226238294334057, 9827527718979504394, 7088773033381993065, 2470897727644633354, 9882623284510546025, 10540219198085273705, 7226669246092185610, 4927018689042747914,
  6998674515221451274, 4920826239562846218, 10459075102610915338, 6998744883965547018, 5269362629068542474, 10452932131153158410, 1766696952196049513, 9882614350978580490,
  7246718978040031849, 1231847080629502218, 1235192894508929546, 10486149476901752842, 1262214492241695242, 9531171952243269642, 2631308777368490506, 5269292260324446730,
  2470301792342548746, 4940617448839250442, 9826966968049467658, 5227027170841417833, 4940529487909130762, 7246372494438470154, 10548033427214780777, 4920611834795417610,
  4943344237673484298, 1811732948417325673, 1231811896257454346, 5051430628604547082, 1749725852802130186, 5048615878840193546, 7249187244202823690, 9826931783677419786,
  10489486632127121769, 2460171991727641098, 9837631131315376138, 1262302453171814922, 1316345648637346314, 7233208179173649001, 2470336976714596618, 10540192672367284234,
  1748603251431477770, 10972538236091535370, 5053360408947739241, 1316257687707226634, 10981545435335790602, 5051377852046475274, 1808798351886731625, 5269380221254566410,
  5048703839770313226, 5264876621632438794, 6994170915599323658, 5264788660702319114, 5267603410466672650, 5209056615379013642, 7354546846299652618, 1748691212361597450,
  2613294378879980042, 9531386357010698250, 2415206364250460682, 2388184766517694986, 6996932888805605386, 9540393556254953482, 10452967315525206282, 10979923655686185226,
  9666520871392516201, 9660298597658697994, 9880974979142951178, 5051386785578440809, 9909474320501989386, 4920506281679273994, 11035268672917749770, 7356953677250314250,
  10972218278207963146, 11029428067157541130, 9531066399127126026, 9531044546333549673, 10980418573357585769, 7030427448922244713, 9876983889378248041, 9882466054347695209,
  9837416726547947530, 10993447786131039593]
def covers : Array (List ℕ) := #[
  [15,423968,6295554,9552136,656784,819776], [15,423968,496,198160,16306821], [6295554,9715912,360496,656480,15806213], [15,423968,496,819776,15806213],
  [12591106,3279128,656480,360496,16306821], [15,423968,6295556,9552129,656784,819776], [15,423968,496,198160,16306821], [15,423968,6295560,9552130,656784,819776],
  [15,423968,496,198160,16306821], [15,423968,6295556,9552129,656784,819776], [15,423968,496,819776,15806213], [15,423968,496,819776,15806213],
  [6295553,9715908,360496,656480,15806218], [15,423968,496,819776,15806213], [6295553,15,423968,9552132,656784,819776], [15,423968,496,198160,16306821],
  [12591105,15,423968,3673220,198160,360896], [12591105,3279124,656480,360496,16306826], [6295553,12591106,9715908,3279128,427552,590720], [12591106,3279128,656480,360496,16306821],
  [6295553,9715908,360496,656480,15806218], [6295554,9715912,360496,656480,15806213], [12591105,3279124,656480,360496,16306826], [12591105,6295554,3279124,9715912,427552,590720],
  [15,1175808,6299650,9208392,198160,1181920], [15,1175808,496,1576064,15115813], [6299650,8749112,590720,1181968,15490117], [15,1175808,496,198160,15490117],
  [12599298,2496552,496,1634944,198160,15], [15,1175808,6299652,9208385,198160,1181920], [15,1175808,496,1576064,15115813], [15,1175808,6299656,9208386,198160,1181920],
  [15,1175808,496,1576064,15115813], [15,1175808,6299652,9208385,198160,1181920], [15,1175808,496,198160,15490117], [15,1175808,496,198160,15490117],
  [6299649,8749108,590720,1181968,15490122], [15,1175808,496,198160,15490117], [6299649,15,1175808,9208388,198160,1181920], [15,1175808,496,1576064,15115813],
  [12599297,15,1175808,2496548,590448,1576064], [12599297,2496548,496,1634944,198160,15], [6299649,12599298,8749108,3412168,1117952,656480], [12599298,2496552,496,1634944,198160,15],
  [6299649,8749108,590720,1181968,15490122], [6299650,8749112,590720,1181968,15490117], [12599297,2496548,496,1634944,198160,15], [12599297,6299650,2496548,9208392,496,1117952],
  [15,258064,6299650,9208392,1181920,1115904], [15,258064,496,396320,16295557], [6299650,9011592,328240,1181968,15490117], [15,258064,496,1115904,15490117],
  [12599298,2756712,1181968,328240,16295557], [15,258064,6299652,9208385,1181920,1115904], [15,258064,496,396320,16295557], [15,258064,6299656,9208386,1181920,1115904],
  [15,258064,496,396320,16295557], [15,258064,6299652,9208385,1181920,1115904], [15,258064,496,1115904,15490117], [15,258064,496,1115904,15490117],
  [6299649,9011588,328240,1181968,15490122], [15,258064,496,1115904,15490117], [6299649,15,258064,9208388,1181920,1115904], [15,258064,496,396320,16295557],
  [12599297,15,258064,3676292,396320,328640], [12599297,2756708,1181968,328240,16295562], [6299649,12599298,9011588,2756712,200208,1311936], [12599298,2756712,1181968,328240,16295557],
  [6299649,9011588,328240,1181968,15490122], [6299650,9011592,328240,1181968,15490117], [12599297,2756708,1181968,328240,16295562], [12599297,6299650,2756708,9011592,200208,1311936],
  [15,65024,6292482,9048168,1188112,360896], [15,65024,360496,1327296,15340949], [15,65024,1188112,1327296,15272565], [15,65024,1188112,1327296,15272565],
  [12584962,2916936,417824,1163520,15340949], [15,65024,6292484,9048161,1188112,360896], [15,65024,360496,1327296,15340949], [15,65024,6292488,9048162,1188112,360896],
  [15,65024,360496,1327296,15340949], [15,65024,6292484,9048161,1188112,360896], [15,65024,1188112,1327296,15272565], [15,65024,1188112,1327296,15272565],
  [15,65024,1188112,1327296,15272565], [15,65024,1188112,1327296,15272565], [15,65024,6292481,9048164,1188112,360896], [15,65024,360496,1327296,15340949],
  [12584961,15,65024,2687876,360496,1188064], [12584961,2916932,417824,1163520,15340954], [15,65024,6292481,9048164,1188112,360896], [12584962,2916936,417824,1163520,15340949],
  [15,65024,1188112,1327296,15272565], [15,65024,1188112,1327296,15272565], [12584961,2916932,417824,1163520,15340954], [12584961,15,65024,2687876,360496,1188064],
  [15,408608,6293506,9986184,245776,328640], [15,408608,245776,328640,16279685], [6293506,9986184,496,212496,819776,15], [15,408608,496,245776,16291461],
  [12587010,3409096,328240,671840,15853829], [15,408608,6293508,9986177,245776,328640], [15,408608,245776,328640,16279685], [15,408608,6293512,9986178,245776,328640],
  [15,408608,245776,328640,16279685], [15,408608,6293508,9986177,245776,328640], [15,408608,496,245776,16291461], [15,408608,496,245776,16291461],
  [6293505,9986180,496,212496,819776,15], [15,408608,496,245776,16291461], [6293505,15,408608,9986180,245776,328640], [15,408608,245776,328640,16279685],
  [12587009,15,408608,3213060,672144,819776], [12587009,3409092,328240,671840,15853834], [6293505,12587010,9986180,3213064,496,442912], [12587010,3409096,328240,671840,15853829],
  [6293505,9986180,496,212496,819776,15], [6293506,9986184,496,212496,819776,15], [12587009,3409092,328240,671840,15853834], [12587009,6293506,3409092,9576728,442912,622976],
  [15,65024,6292482,9703624,1188112,622704], [15,65024,622976,671840,15996213], [15,65024,1188112,671840,15010757], [15,65024,1188112,671840,15010757],
  [12584962,2425400,622976,1188112,15496261], [15,65024,6292484,9703617,1188112,622704], [15,65024,622976,671840,15996213], [15,65024,6292488,9703618,1188112,622704],
  [15,65024,622976,671840,15996213], [15,65024,6292484,9703617,1188112,622704], [15,65024,1188112,671840,15010757], [15,65024,1188112,671840,15010757],
  [15,65024,1188112,671840,15010757], [15,65024,1188112,671840,15010757], [15,65024,6292481,9703620,1188112,622704], [15,65024,622976,671840,15996213],
  [12584961,15,65024,2425396,1188064,622976], [12584961,2425396,622976,1188112,15496266], [15,65024,6292481,9703620,1188112,622704], [12584962,2425400,622976,1188112,15496261],
  [15,65024,1188112,671840,15010757], [15,65024,1188112,671840,15010757], [12584961,2425396,622976,1188112,15496266], [12584961,15,65024,2425396,1188064,622976],
  [15,1603712,6295554,8634392,1312048,819776], [15,1603712,496,1115904,15127077], [6295554,8634392,496,818240,1115904,15], [15,1603712,496,819776,14888469],
  [12591106,3279128,1311936,622976,15127077], [15,1603712,6295556,8634385,1312048,819776], [15,1588352,6293506,8806440,590448,1163520], [15,1588352,1163520,590448,15099941],
  [6293506,8806440,496,1130240,819776,15], [15,1588352,496,1163520,15111717], [12587010,2753640,590720,1327296,14936085], [15,1588352,6293508,8806433,590448,1163520],
  [15,1603712,496,1115904,15127077], [15,1603712,6295560,8634386,1312048,819776], [15,1603712,496,1115904,15127077], [15,1603712,6295556,8634385,1312048,819776],
  [15,1603712,496,819776,14888469], [15,1603712,496,819776,14888469], [15,1588352,1163520,590448,15099941], [15,1588352,6293512,8806434,590448,1163520],
  [15,1588352,1163520,590448,15099941], [15,1588352,6293508,8806433,590448,1163520], [15,1588352,496,1163520,15111717], [15,1588352,496,1163520,15111717],
  [6295553,8634388,496,818240,1115904,15], [15,1603712,496,819776,14888469], [6295553,15,1603712,8634388,1312048,819776], [15,1603712,496,1115904,15127077],
  [12591105,15,1603712,2493476,622704,1115904], [12591105,3279124,1311936,622976,15127082], [6293505,8806436,496,1130240,819776,15], [15,1588352,496,1163520,15111717],
  [6293505,15,1588352,8806436,590448,1163520], [15,1588352,1163520,590448,15099941], [12587009,15,1588352,2295316,1327408,819776], [12587009,2753636,590720,1327296,14936090],
  [6295553,12591106,8634388,2493480,496,1607296], [12591106,3279128,1311936,622976,15127077], [6295553,8634388,496,818240,1115904,15], [6295554,8634392,496,818240,1115904,15],
  [12591105,3279124,1311936,622976,15127082], [12591105,6295554,3279124,9060456,1607296,328240], [6293505,12587010,8806436,2295320,496,1622656], [12587010,2753640,590720,1327296,14936085],
  [6293505,8806436,496,1130240,819776,15], [6293506,8806440,496,1130240,819776,15], [12587009,2753636,590720,1327296,14936090], [12587009,6293506,2753636,9576728,1622656,360496]]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem valid_words : words.all (wordOK 7)=true :=
  raw_words words labels7 (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b1 : Bank := ⟨words,covers,#[
  1048578]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state1 : Pass 7 [(4,9),(5,10)] [6,7,8,11,12,13,14,15,0,1,2,3] :=
  pass_bank b1 valid_words (fuel:=7) (by decide +kernel)
private def b3 : Bank := ⟨words,covers,#[
  1048581]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state3 : Pass 7 [(4,9),(5,11),(6,10)] [7,8,12,13,14,15,0,1,2,3] :=
  pass_bank b3 valid_words (fuel:=6) (by decide +kernel)
private def b4 : Bank := ⟨words,covers,#[
  1048584]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state4 : Pass 7 [(4,9),(5,11),(6,12)] [7,8,10,13,14,15,0,1,2,3] :=
  pass_bank b4 valid_words (fuel:=6) (by decide +kernel)
private def b6 : Bank := ⟨words,covers,#[
  1, 8, 1048587, 1048590, 24, 34, 44, 54, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1048593, 28, 30, 32, 1048595, 1048599, 1048600, 1048599, 1048600, 1048605, 1048593, 38, 40, 42, 1048607, 1048611, 1048600, 1048605, 1048600, 1048607, 1048593, 48, 50, 52,
  1048612, 1048611, 1048612, 1048617, 1048611, 1048607, 1048593, 58, 60, 62, 1048612, 1048617, 1048612, 1048595, 1048599, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state6 : Pass 7 [(4,9),(5,11),(6,13),(7,10)] [8,12,14,15,0,1,2,3] :=
  pass_bank b6 valid_words (fuel:=5) (by decide +kernel)
private def b7 : Bank := ⟨words,covers,#[
  1048620]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state7 : Pass 7 [(4,9),(5,11),(6,13),(7,12)] [8,10,14,15,0,1,2,3] :=
  pass_bank b7 valid_words (fuel:=5) (by decide +kernel)
private def b8 : Bank := ⟨words,covers,#[
  1048623]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state8 : Pass 7 [(4,9),(5,11),(6,13),(7,14)] [8,10,12,15,0,1,2,3] :=
  pass_bank b8 valid_words (fuel:=5) (by decide +kernel)
private def b9 : Bank := ⟨words,covers,#[
  1, 1048626, 1048629, 1048632, 8, 14, 20, 26, 1048635, 1048636, 12, 1048647, 1048639, 1048644, 1048635, 1048636, 1048649, 18, 1048639, 1048652, 1048635, 24, 1048649, 1048662,
  1048654, 1048659, 1048635, 1048647, 30, 1048662, 1048654, 1048664]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state9 : Pass 7 [(4,9),(5,11),(6,13),(7,15)] [8,10,12,14,0,1,2,3] :=
  pass_bank b9 valid_words (fuel:=5) (by decide +kernel)
private def b10 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 18, 1048590, 24, 29, 32, 1048635, 12, 14, 16, 1048643, 1048668, 1048669, 1048668, 1048669, 1048641, 1048600, 21, 1048599, 1048593, 1048672, 1048677,
  1048678, 1048682, 27, 1048639, 1048685, 1048635, 1048682, 1048662, 1048635, 35, 1048662, 1048593, 1048687]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state10 : Pass 7 [(4,9),(5,11),(6,13),(7,0)] [8,10,12,14,15,1,2,3] :=
  pass_bank b10 valid_words (fuel:=5) (by decide +kernel)
private def b11 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 18, 1048590, 24, 29, 34, 1048635, 12, 14, 16, 1048691, 1048653, 1048669, 1048641, 1048669, 1048691, 1048600, 1048607, 21, 1048593, 1048672, 1048694,
  1048678, 27, 1048647, 1048639, 1048685, 1048697, 32, 1048662, 1048652, 1048699, 1048635, 1048647, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state11 : Pass 7 [(4,9),(5,11),(6,13),(7,1)] [8,10,12,14,15,0,2,3] :=
  pass_bank b11 valid_words (fuel:=5) (by decide +kernel)
private def b12 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 18, 1048590, 24, 27, 32, 1048635, 12, 14, 16, 1048702, 1048653, 1048702, 1048707, 1048653, 1048691, 21, 1048607, 1048617, 1048593, 1048708, 1048713,
  1048635, 1048714, 1048647, 1048697, 1048714, 30, 1048652, 1048699, 1048635, 1048647, 35, 1048593, 1048708]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state12 : Pass 7 [(4,9),(5,11),(6,13),(7,2)] [8,10,12,14,15,0,1,3] :=
  pass_bank b12 valid_words (fuel:=5) (by decide +kernel)
private def b13 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 18, 1048590, 24, 29, 32, 1048635, 12, 14, 16, 1048702, 1048707, 1048702, 1048643, 1048668, 1048643, 1048599, 21, 1048617, 1048593, 1048708, 1048718,
  1048635, 1048714, 27, 1048593, 1048687, 1048635, 1048714, 1048682, 1048635, 35, 1048682, 1048593, 1048708]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state13 : Pass 7 [(4,9),(5,11),(6,13),(7,3)] [8,10,12,14,15,0,1,2] :=
  pass_bank b13 valid_words (fuel:=5) (by decide +kernel)
private def b15 : Bank := ⟨words,covers,#[
  1, 8, 1048722, 1048590, 24, 34, 44, 54, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1048725, 28, 30, 32, 1048727, 1048731, 1048732, 1048731, 1048732, 1048605, 1048725, 38, 40, 42, 1048736, 1048740, 1048732, 1048605, 1048732, 1048736, 1048725, 48, 50, 52,
  1048612, 1048740, 1048612, 1048617, 1048740, 1048736, 1048725, 58, 60, 62, 1048612, 1048617, 1048612, 1048727, 1048731, 1048727]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state15 : Pass 7 [(4,9),(5,11),(6,14),(7,10)] [8,12,13,15,0,1,2,3] :=
  pass_bank b15 valid_words (fuel:=5) (by decide +kernel)
private def b16 : Bank := ⟨words,covers,#[
  1, 1048626, 1048743, 1048590, 8, 14, 20, 26, 1048746, 1048747, 12, 1048647, 1048750, 1048755, 1048746, 1048747, 1048757, 18, 1048750, 1048760, 1048746, 24, 1048757, 1048662,
  1048612, 1048764, 1048746, 1048647, 30, 1048662, 1048612, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state16 : Pass 7 [(4,9),(5,11),(6,14),(7,12)] [8,10,13,15,0,1,2,3] :=
  pass_bank b16 valid_words (fuel:=5) (by decide +kernel)
private def b17 : Bank := ⟨words,covers,#[
  1048767]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state17 : Pass 7 [(4,9),(5,11),(6,14),(7,13)] [8,10,12,15,0,1,2,3] :=
  pass_bank b17 valid_words (fuel:=5) (by decide +kernel)
private def b18 : Bank := ⟨words,covers,#[
  1048770]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state18 : Pass 7 [(4,9),(5,11),(6,14),(7,15)] [8,10,12,13,0,1,2,3] :=
  pass_bank b18 valid_words (fuel:=5) (by decide +kernel)
private def b19 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 18, 1048590, 24, 29, 32, 1048773, 12, 14, 16, 1048775, 1048779, 1048780, 1048779, 1048780, 1048641, 1048783, 21, 1048731, 1048788, 1048789, 1048794,
  1048732, 1048682, 27, 1048639, 1048685, 1048746, 1048682, 1048662, 1048746, 35, 1048662, 1048795, 1048687]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state19 : Pass 7 [(4,9),(5,11),(6,14),(7,0)] [8,10,12,13,15,1,2,3] :=
  pass_bank b19 valid_words (fuel:=5) (by decide +kernel)
private def b20 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 18, 1048590, 24, 29, 34, 1048773, 12, 14, 16, 1048799, 1048803, 1048780, 1048641, 1048780, 1048799, 1048783, 1048805, 21, 1048788, 1048789, 1048808,
  1048732, 27, 1048647, 1048639, 1048685, 1048736, 32, 1048662, 1048795, 1048699, 1048746, 1048647, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state20 : Pass 7 [(4,9),(5,11),(6,14),(7,1)] [8,10,12,13,15,0,2,3] :=
  pass_bank b20 valid_words (fuel:=5) (by decide +kernel)
private def b21 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 18, 1048590, 24, 27, 32, 1048773, 12, 14, 16, 1048810, 1048803, 1048810, 1048707, 1048803, 1048799, 21, 1048805, 1048617, 1048788, 1048708, 1048815,
  1048746, 1048714, 1048647, 1048736, 1048714, 30, 1048763, 1048699, 1048746, 1048647, 35, 1048817, 1048708]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state21 : Pass 7 [(4,9),(5,11),(6,14),(7,2)] [8,10,12,13,15,0,1,3] :=
  pass_bank b21 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b22 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 18, 1048590, 24, 29, 32, 1048773, 12, 14, 16, 1048810, 1048707, 1048810, 1048775, 1048779, 1048775, 1048731, 21, 1048617, 1048788, 1048708, 1048775,
  1048746, 1048714, 27, 1048725, 1048687, 1048746, 1048714, 1048682, 1048746, 35, 1048682, 1048725, 1048708]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state22 : Pass 7 [(4,9),(5,11),(6,14),(7,3)] [8,10,12,13,15,0,1,2] :=
  pass_bank b22 valid_words (fuel:=5) (by decide +kernel)
private def b25 : Bank := ⟨words,covers,#[
  1, 5, 8, 11, 14, 8, 8, 8, 11, 11, 11, 14, 14, 14, 17, 17, 17]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state25 : Pass 7 [(4,9),(5,11),(6,15),(7,10),(8,12)] [13,14,0,1,2,3] :=
  pass_bank b25 valid_words (fuel:=4) (by decide +kernel)
private def b26 : Bank := ⟨words,covers,#[
  1, 5, 8, 11, 14, 8, 8, 8, 11, 11, 11, 14, 14, 14, 17, 17, 17]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state26 : Pass 7 [(4,9),(5,11),(6,15),(7,10),(8,13)] [12,14,0,1,2,3] :=
  pass_bank b26 valid_words (fuel:=4) (by decide +kernel)
private def b27 : Bank := ⟨words,covers,#[
  1, 5, 8, 11, 14, 8, 8, 8, 11, 11, 11, 14, 14, 14, 17, 17, 17]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state27 : Pass 7 [(4,9),(5,11),(6,15),(7,10),(8,14)] [12,13,0,1,2,3] :=
  pass_bank b27 valid_words (fuel:=4) (by decide +kernel)
private def b28 : Bank := ⟨words,covers,#[
  1, 4, 8, 12, 6, 7, 2097152, 2097153, 10, 11, 2097154, 2097155, 14, 15, 2097156, 2097157]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state28 : Pass 7 [(4,9),(5,11),(6,15),(7,10),(8,0)] [12,13,14,1,2,3] :=
  pass_bank b28 valid_words (fuel:=4) (by decide +kernel)
private def b29 : Bank := ⟨words,covers,#[
  1, 4, 8, 12, 6, 7, 2097158, 2097159, 10, 11, 2097160, 2097161, 14, 15, 2097162, 2097163]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state29 : Pass 7 [(4,9),(5,11),(6,15),(7,10),(8,1)] [12,13,14,0,2,3] :=
  pass_bank b29 valid_words (fuel:=4) (by decide +kernel)
private def b30 : Bank := ⟨words,covers,#[
  1, 4, 8, 12, 6, 7, 2097164, 2097165, 10, 11, 2097166, 2097167, 14, 15, 2097168, 2097169]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state30 : Pass 7 [(4,9),(5,11),(6,15),(7,10),(8,2)] [12,13,14,0,1,3] :=
  pass_bank b30 valid_words (fuel:=4) (by decide +kernel)
private def b31 : Bank := ⟨words,covers,#[
  1, 4, 8, 12, 6, 7, 2097170, 2097171, 10, 11, 2097172, 2097173, 14, 15, 2097174, 2097175]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state31 : Pass 7 [(4,9),(5,11),(6,15),(7,10),(8,3)] [12,13,14,0,1,2] :=
  pass_bank b31 valid_words (fuel:=4) (by decide +kernel)
private def b32 : Bank := ⟨words,covers,#[
  1048821]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state32 : Pass 7 [(4,9),(5,11),(6,15),(7,12)] [8,10,13,14,0,1,2,3] :=
  pass_bank b32 valid_words (fuel:=5) (by decide +kernel)
private def b33 : Bank := ⟨words,covers,#[
  1, 1048626, 1048824, 1048827, 8, 14, 20, 26, 1048830, 1048831, 12, 1048842, 1048834, 1048839, 1048830, 1048831, 1048844, 18, 1048834, 1048847, 1048830, 24, 1048844, 1048662,
  1048849, 1048854, 1048830, 1048842, 30, 1048662, 1048849, 1048856]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state33 : Pass 7 [(4,9),(5,11),(6,15),(7,13)] [8,10,12,14,0,1,2,3] :=
  pass_bank b33 valid_words (fuel:=5) (by decide +kernel)
private def b34 : Bank := ⟨words,covers,#[
  1048860]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state34 : Pass 7 [(4,9),(5,11),(6,15),(7,14)] [8,10,12,13,0,1,2,3] :=
  pass_bank b34 valid_words (fuel:=5) (by decide +kernel)
private def b35 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 19, 29, 1048894, 39, 1048905, 1048773, 1048863, 13, 15, 17, 1048865, 1048779, 1048834, 1048779, 1048834, 1048869, 1048872, 23, 25, 27, 1048874,
  1048794, 1048876, 1048794, 1048876, 1048881, 1048884, 33, 35, 37, 1048886, 1048890, 1048876, 1048890, 1048876, 1048893, 43, 1048830, 1048844, 1048662, 1048897, 1048902]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state35 : Pass 7 [(4,9),(5,11),(6,15),(7,0)] [8,10,12,13,14,1,2,3] :=
  pass_bank b35 valid_words (fuel:=5) (by decide +kernel)
private def b36 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 19, 29, 1048894, 1048916, 39, 1048773, 1048863, 13, 15, 17, 1048799, 1048803, 1048834, 1048869, 1048834, 1048799, 1048872, 23, 25, 27, 1048808,
  1048908, 1048876, 1048881, 1048876, 1048808, 1048884, 33, 35, 37, 1048910, 1048914, 1048876, 1048893, 1048876, 1048910, 43, 1048830, 1048842, 1048662, 1048897, 1048919]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state36 : Pass 7 [(4,9),(5,11),(6,15),(7,1)] [8,10,12,13,14,0,2,3] :=
  pass_bank b36 valid_words (fuel:=5) (by decide +kernel)
private def b37 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 19, 29, 39, 1048916, 1048938, 1048773, 1048863, 13, 15, 17, 1048921, 1048803, 1048921, 1048926, 1048803, 1048799, 1048872, 23, 25, 27, 1048708,
  1048908, 1048708, 1048929, 1048908, 1048808, 1048884, 33, 35, 37, 1048708, 1048914, 1048708, 1048932, 1048914, 1048910, 43, 1048830, 1048831, 1048842, 1048921, 1048935]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state37 : Pass 7 [(4,9),(5,11),(6,15),(7,2)] [8,10,12,13,14,0,1,3] :=
  pass_bank b37 valid_words (fuel:=5) (by decide +kernel)
private def b38 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 19, 29, 1048905, 39, 1048938, 1048773, 1048863, 13, 15, 17, 1048921, 1048926, 1048921, 1048865, 1048779, 1048865, 1048872, 23, 25, 27, 1048708,
  1048929, 1048708, 1048874, 1048794, 1048874, 1048884, 33, 35, 37, 1048708, 1048932, 1048708, 1048886, 1048890, 1048886, 43, 1048830, 1048831, 1048844, 1048921, 1048865]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state38 : Pass 7 [(4,9),(5,11),(6,15),(7,3)] [8,10,12,13,14,0,1,2] :=
  pass_bank b38 valid_words (fuel:=5) (by decide +kernel)
private def b40 : Bank := ⟨words,covers,#[
  1, 8, 23, 29, 1048590, 1048951, 35, 1048956, 11, 15, 19, 13, 14, 2097176, 2097177, 17, 18, 2097178, 2097179, 21, 22, 2097180, 2097181, 1048788,
  1048939, 27, 1048947, 1048783, 1048944, 1048593, 1048939, 33, 1048950, 1048600, 1048599, 1048593, 1048939, 1048950]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state40 : Pass 7 [(4,9),(5,11),(6,0),(7,10)] [8,12,13,14,15,1,2,3] :=
  pass_bank b40 valid_words (fuel:=5) (by decide +kernel)
private def b41 : Bank := ⟨words,covers,#[
  1, 1048626, 1048743, 8, 1048590, 1048963, 14, 1048971, 1048884, 1048939, 12, 1048962, 1048672, 1048959, 18, 20, 1048939, 1048962, 1048612, 1048764, 1048612, 1048968]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state41 : Pass 7 [(4,9),(5,11),(6,0),(7,12)] [8,10,13,14,15,1,2,3] :=
  pass_bank b41 valid_words (fuel:=5) (by decide +kernel)
private def b42 : Bank := ⟨words,covers,#[
  1, 1048626, 1048824, 1048827, 1048590, 8, 11, 17, 1048600, 1048682, 1048962, 14, 1048975, 1048962, 1048593, 1048612, 1048974, 1048599, 1048975, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state42 : Pass 7 [(4,9),(5,11),(6,0),(7,13)] [8,10,12,14,15,1,2,3] :=
  pass_bank b42 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b43 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 14, 17, 23, 1048773, 1048978, 12, 1048986, 1048750, 1048983, 1048600, 1048682, 1048962, 20, 1048975, 1048962, 1048593, 1048612, 1048950, 1048599,
  1048975, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state43 : Pass 7 [(4,9),(5,11),(6,0),(7,14)] [8,10,12,13,15,1,2,3] :=
  pass_bank b43 valid_words (fuel:=5) (by decide +kernel)
private def b44 : Bank := ⟨words,covers,#[
  1, 1048626, 1048992, 8, 1048632, 1048996, 14, 1049001, 1048872, 1048993, 12, 1048962, 1048876, 1048950, 18, 20, 1048993, 1048962, 1048897, 1048950, 1048876, 1048950]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state44 : Pass 7 [(4,9),(5,11),(6,0),(7,15)] [8,10,12,13,14,1,2,3] :=
  pass_bank b44 valid_words (fuel:=5) (by decide +kernel)
private def b45 : Bank := ⟨words,covers,#[
  1, 1049002, 1049005, 8, 13, 1048996, 18, 25, 1048783, 11, 1048962, 1048876, 1049008, 1049011, 16, 1048962, 1048876, 1049008, 21, 23, 1049017, 1048897, 1049014, 1048795,
  1049014, 28, 30, 1049017, 1048897, 1049014, 1048795, 1049014]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state45 : Pass 7 [(4,9),(5,11),(6,0),(7,1)] [8,10,12,13,14,15,2,3] :=
  pass_bank b45 valid_words (fuel:=5) (by decide +kernel)
private def b46 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 20, 27, 1048773, 12, 1048978, 1048986, 1049020, 1048764, 1048872, 1048975, 1048962, 1048884, 1048975, 1048962, 23, 25, 1049017, 1049024,
  1049014, 1048763, 1049014, 30, 32, 1049017, 1048593, 1049014, 1048593, 1049014]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state46 : Pass 7 [(4,9),(5,11),(6,0),(7,2)] [8,10,12,13,14,15,1,3] :=
  pass_bank b46 valid_words (fuel:=5) (by decide +kernel)
private def b47 : Bank := ⟨words,covers,#[
  1, 1048626, 1049028, 8, 13, 1048590, 18, 25, 1048872, 1048975, 11, 1048788, 1049008, 1048884, 1048975, 16, 1048593, 1049008, 21, 23, 1049017, 1048593, 1049014, 1048593,
  1049014, 28, 30, 1049017, 1048593, 1049014, 1048593, 1049014]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state47 : Pass 7 [(4,9),(5,11),(6,0),(7,3)] [8,10,12,13,14,15,1,2] :=
  pass_bank b47 valid_words (fuel:=5) (by decide +kernel)
private def b49 : Bank := ⟨words,covers,#[
  1, 8, 23, 29, 1048590, 1048951, 1049036, 35, 11, 15, 19, 13, 14, 2097182, 2097183, 17, 18, 2097184, 2097185, 21, 22, 2097186, 2097187, 1048788,
  1048939, 1049030, 27, 1048783, 1048805, 1048593, 1048939, 1049033, 33, 1048600, 1048607, 1048593, 1048939, 1049033]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state49 : Pass 7 [(4,9),(5,11),(6,1),(7,10)] [8,12,13,14,15,0,2,3] :=
  pass_bank b49 valid_words (fuel:=5) (by decide +kernel)
private def b50 : Bank := ⟨words,covers,#[
  1, 1048626, 1048743, 8, 1048590, 1048963, 1049039, 14, 1048884, 1048939, 1049033, 12, 1048672, 1048694, 18, 20, 1048939, 1049033, 1048612, 1048595, 1048612, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state50 : Pass 7 [(4,9),(5,11),(6,1),(7,12)] [8,10,13,14,15,0,2,3] :=
  pass_bank b50 valid_words (fuel:=5) (by decide +kernel)
private def b51 : Bank := ⟨words,covers,#[
  1, 1048626, 1048824, 1048827, 1048590, 8, 11, 14, 1048600, 1049042, 1048647, 1048607, 1048975, 1048662, 17, 1048975, 1049042, 1048593, 1048612, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state51 : Pass 7 [(4,9),(5,11),(6,1),(7,13)] [8,10,12,14,15,0,2,3] :=
  pass_bank b51 valid_words (fuel:=5) (by decide +kernel)
private def b52 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 14, 17, 20, 1048773, 1048978, 1049045, 12, 1048750, 1049048, 1048600, 1049042, 1048647, 1048607, 1048975, 1048662, 23, 1048975, 1049042, 1048593,
  1048612, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state52 : Pass 7 [(4,9),(5,11),(6,1),(7,14)] [8,10,12,13,15,0,2,3] :=
  pass_bank b52 valid_words (fuel:=5) (by decide +kernel)
private def b53 : Bank := ⟨words,covers,#[
  1, 1048626, 1048992, 8, 1048632, 1048996, 1049054, 14, 1048872, 1048993, 1049051, 12, 1048876, 1048919, 18, 20, 1048993, 1049051, 1048897, 1048919, 1048876, 1048919]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state53 : Pass 7 [(4,9),(5,11),(6,1),(7,15)] [8,10,12,13,14,0,2,3] :=
  pass_bank b53 valid_words (fuel:=5) (by decide +kernel)
private def b54 : Bank := ⟨words,covers,#[
  1, 1049002, 1049005, 8, 13, 1048996, 18, 25, 1048783, 1049042, 11, 1048876, 1049008, 1049011, 1049042, 16, 1048876, 1049008, 21, 23, 1049017, 1048897, 1049014, 1048795,
  1049014, 28, 30, 1049017, 1048897, 1049014, 1048795, 1049014]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state54 : Pass 7 [(4,9),(5,11),(6,1),(7,0)] [8,10,12,13,14,15,2,3] :=
  pass_bank b54 valid_words (fuel:=5) (by decide +kernel)
private def b55 : Bank := ⟨words,covers,#[
  1, 1049057, 1049060, 8, 13, 1049054, 18, 25, 1048805, 1048975, 11, 1048919, 1049008, 1049063, 1048975, 16, 1048910, 1049008, 21, 23, 1049017, 1048919, 1049014, 1048817,
  1049014, 28, 30, 1049017, 1048919, 1049014, 1048817, 1049014]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state55 : Pass 7 [(4,9),(5,11),(6,1),(7,2)] [8,10,12,13,14,15,0,3] :=
  pass_bank b55 valid_words (fuel:=5) (by decide +kernel)
private def b56 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 20, 27, 1048773, 12, 1048978, 1049045, 1049020, 1049066, 1048872, 1048975, 1049042, 1048884, 1048975, 1049042, 23, 25, 1049017, 1048593,
  1049014, 1048593, 1049014, 30, 32, 1049017, 1048593, 1049014, 1048593, 1049014]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state56 : Pass 7 [(4,9),(5,11),(6,1),(7,3)] [8,10,12,13,14,15,0,2] :=
  pass_bank b56 valid_words (fuel:=5) (by decide +kernel)
private def b58 : Bank := ⟨words,covers,#[
  1, 8, 23, 29, 1048590, 35, 1049036, 1049079, 11, 15, 19, 13, 14, 2097188, 2097189, 17, 18, 2097190, 2097191, 21, 22, 2097192, 2097193, 1048788,
  27, 1049030, 1049073, 1048805, 1049070, 1048593, 33, 1049033, 1049076, 1048607, 1048617, 1048593, 1049033, 1049076]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state58 : Pass 7 [(4,9),(5,11),(6,2),(7,10)] [8,12,13,14,15,0,1,3] :=
  pass_bank b58 valid_words (fuel:=5) (by decide +kernel)
private def b59 : Bank := ⟨words,covers,#[
  1, 1048626, 1048743, 8, 1048590, 14, 1049039, 1049091, 1048884, 12, 1049033, 1049082, 1048930, 1048911, 18, 20, 1048747, 1048647, 1049083, 1048920, 1049086, 1048920]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state59 : Pass 7 [(4,9),(5,11),(6,2),(7,12)] [8,10,13,14,15,0,1,3] :=
  pass_bank b59 valid_words (fuel:=5) (by decide +kernel)
private def b60 : Bank := ⟨words,covers,#[
  1, 1048626, 1048824, 1048827, 1048590, 8, 14, 17, 11, 1048714, 1048647, 1048593, 1049086, 1049094, 1048607, 1048714, 1049082, 1048617, 1048647, 1049042]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state60 : Pass 7 [(4,9),(5,11),(6,2),(7,13)] [8,10,12,14,15,0,1,3] :=
  pass_bank b60 valid_words (fuel:=5) (by decide +kernel)
private def b61 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 14, 20, 23, 1048773, 12, 1049045, 1049082, 1049095, 1048803, 17, 1048714, 1048647, 1048593, 1049095, 1049100, 1048607, 1048714, 1049082, 1049103,
  1048647, 1049042]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state61 : Pass 7 [(4,9),(5,11),(6,2),(7,14)] [8,10,12,13,15,0,1,3] :=
  pass_bank b61 valid_words (fuel:=5) (by decide +kernel)
private def b62 : Bank := ⟨words,covers,#[
  1, 1048626, 1048992, 8, 1048632, 14, 1049054, 1048938, 1048872, 12, 1049051, 1049082, 1049104, 1048854, 18, 20, 1048636, 1048647, 1049104, 1049100, 1049107, 1049067]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state62 : Pass 7 [(4,9),(5,11),(6,2),(7,15)] [8,10,12,13,14,0,1,3] :=
  pass_bank b62 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b63 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 20, 27, 1048773, 12, 1049045, 1049082, 1049086, 1048779, 1048872, 1049042, 1049082, 1048884, 1049042, 1049082, 23, 25, 1049017, 1049110,
  1049014, 1049107, 1049014, 30, 32, 1049017, 1048593, 1049014, 1048593, 1049014]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state63 : Pass 7 [(4,9),(5,11),(6,2),(7,0)] [8,10,12,13,14,15,1,3] :=
  pass_bank b63 valid_words (fuel:=5) (by decide +kernel)
private def b64 : Bank := ⟨words,covers,#[
  1, 1049057, 1049060, 8, 13, 1049054, 18, 25, 1048805, 11, 1049082, 1049110, 1049008, 1049063, 16, 1049082, 1048910, 1049008, 21, 23, 1049017, 1049110, 1049014, 1049107,
  1049014, 28, 30, 1049017, 1048919, 1049014, 1048817, 1049014]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state64 : Pass 7 [(4,9),(5,11),(6,2),(7,1)] [8,10,12,13,14,15,0,3] :=
  pass_bank b64 valid_words (fuel:=5) (by decide +kernel)
private def b65 : Bank := ⟨words,covers,#[
  1, 1048626, 1049091, 8, 13, 1048590, 18, 25, 1048872, 11, 1049042, 1048788, 1049008, 1048884, 16, 1049042, 1048593, 1049008, 21, 23, 1049017, 1048593, 1049014, 1048593,
  1049014, 28, 30, 1049017, 1048593, 1049014, 1048593, 1049014]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state65 : Pass 7 [(4,9),(5,11),(6,2),(7,3)] [8,10,12,13,14,15,0,1] :=
  pass_bank b65 valid_words (fuel:=5) (by decide +kernel)
private def b67 : Bank := ⟨words,covers,#[
  1, 8, 23, 29, 1048590, 1048956, 35, 1049079, 11, 15, 19, 13, 14, 2097194, 2097195, 17, 18, 2097196, 2097197, 21, 22, 2097198, 2097199, 1048788,
  1048947, 27, 1049073, 1048944, 1049070, 1048593, 1048950, 33, 1049076, 1048599, 1048617, 1048593, 1048950, 1049076]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state67 : Pass 7 [(4,9),(5,11),(6,3),(7,10)] [8,12,13,14,15,0,1,2] :=
  pass_bank b67 valid_words (fuel:=5) (by decide +kernel)
private def b68 : Bank := ⟨words,covers,#[
  1, 1048626, 1048743, 8, 1048590, 1048971, 14, 1049091, 1048884, 1048962, 12, 1049082, 1048930, 1048889, 18, 20, 1048747, 1048757, 1049083, 1048901, 1049086, 1049114]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state68 : Pass 7 [(4,9),(5,11),(6,3),(7,12)] [8,10,13,14,15,0,1,2] :=
  pass_bank b68 valid_words (fuel:=5) (by decide +kernel)
private def b69 : Bank := ⟨words,covers,#[
  1, 1048626, 1048824, 1048827, 1048590, 8, 11, 17, 1048599, 1048714, 1049082, 14, 1048714, 1048682, 1048593, 1049086, 1049114, 1048617, 1048962, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state69 : Pass 7 [(4,9),(5,11),(6,3),(7,13)] [8,10,12,14,15,0,1,2] :=
  pass_bank b69 valid_words (fuel:=5) (by decide +kernel)
private def b70 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 14, 17, 23, 1048773, 1048986, 12, 1049082, 1049095, 1049117, 1048599, 1048714, 1049082, 20, 1048714, 1048682, 1048593, 1049095, 1049120, 1049103,
  1048962, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state70 : Pass 7 [(4,9),(5,11),(6,3),(7,14)] [8,10,12,13,15,0,1,2] :=
  pass_bank b70 valid_words (fuel:=5) (by decide +kernel)
private def b71 : Bank := ⟨words,covers,#[
  1, 1048626, 1048992, 8, 1048632, 1049001, 14, 1048938, 1048872, 1048962, 12, 1049082, 1049104, 1049123, 18, 20, 1048636, 1048649, 1049104, 1049126, 1049107, 1048763]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state71 : Pass 7 [(4,9),(5,11),(6,3),(7,15)] [8,10,12,13,14,0,1,2] :=
  pass_bank b71 valid_words (fuel:=5) (by decide +kernel)
private def b72 : Bank := ⟨words,covers,#[
  1, 1048626, 1049028, 8, 13, 1048590, 18, 25, 1048872, 11, 1049082, 1049110, 1049008, 1048884, 16, 1049082, 1048593, 1049008, 21, 23, 1049017, 1049110, 1049014, 1049107,
  1049014, 28, 30, 1049017, 1048593, 1049014, 1048593, 1049014]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state72 : Pass 7 [(4,9),(5,11),(6,3),(7,0)] [8,10,12,13,14,15,1,2] :=
  pass_bank b72 valid_words (fuel:=5) (by decide +kernel)
private def b73 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 20, 27, 1048773, 12, 1048986, 1049082, 1049086, 1048799, 1048872, 1048962, 1049082, 1048884, 1048962, 1049082, 23, 25, 1049017, 1049110,
  1049014, 1049107, 1049014, 30, 32, 1049017, 1049024, 1049014, 1048763, 1049014]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state73 : Pass 7 [(4,9),(5,11),(6,3),(7,1)] [8,10,12,13,14,15,0,2] :=
  pass_bank b73 valid_words (fuel:=5) (by decide +kernel)
private def b74 : Bank := ⟨words,covers,#[
  1, 1048626, 1049091, 8, 13, 1048590, 18, 25, 1048872, 1048962, 11, 1049024, 1049008, 1048884, 1048962, 16, 1048593, 1049008, 21, 23, 1049017, 1048593, 1049014, 1048593,
  1049014, 28, 30, 1049017, 1049024, 1049014, 1048763, 1049014]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state74 : Pass 7 [(4,9),(5,11),(6,3),(7,2)] [8,10,12,13,14,15,0,1] :=
  pass_bank b74 valid_words (fuel:=5) (by decide +kernel)
private def b77 : Bank := ⟨words,covers,#[
  1049130]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state77 : Pass 7 [(4,9),(5,12),(6,10),(7,11)] [8,13,14,15,0,1,2,3] :=
  pass_bank b77 valid_words (fuel:=5) (by decide +kernel)
private def b78 : Bank := ⟨words,covers,#[
  1, 8, 1048827, 1048590, 24, 35, 46, 57, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1049133, 1048593, 29, 31, 33, 1048595, 1048857, 1049134, 1048857, 1049134, 1049139, 1049133, 1048593, 40, 42, 44, 1048607, 1049142, 1049134, 1049139, 1049134, 1048607, 1049133, 1048593,
  51, 53, 55, 1048612, 1049142, 1048612, 1048851, 1049142, 1048607, 1049133, 1048593, 62, 64, 66, 1048612, 1048851, 1048612, 1048595, 1048857, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state78 : Pass 7 [(4,9),(5,12),(6,10),(7,13)] [8,11,14,15,0,1,2,3] :=
  pass_bank b78 valid_words (fuel:=5) (by decide +kernel)
private def b79 : Bank := ⟨words,covers,#[
  1, 8, 1048989, 1048590, 24, 34, 44, 54, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1049145, 28, 30, 32, 1049147, 1049151, 1049152, 1049151, 1049152, 1049157, 1049145, 38, 40, 42, 1049159, 1049163, 1049152, 1049157, 1049152, 1049159, 1049145, 48, 50, 52,
  1048612, 1049163, 1048612, 1049166, 1049163, 1049159, 1049145, 58, 60, 62, 1048612, 1049166, 1048612, 1049147, 1049151, 1049147]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state79 : Pass 7 [(4,9),(5,12),(6,10),(7,14)] [8,11,13,15,0,1,2,3] :=
  pass_bank b79 valid_words (fuel:=5) (by decide +kernel)
private def b80 : Bank := ⟨words,covers,#[
  1, 8, 1049169, 1048632, 24, 34, 44, 54, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1049145, 28, 30, 32, 1049147, 1049151, 1049170, 1049151, 1049170, 1049157, 1049145, 38, 40, 42, 1049159, 1049163, 1049170, 1049157, 1049170, 1049159, 1049145, 48, 50, 52,
  1048654, 1049163, 1048654, 1049175, 1049163, 1049159, 1049145, 58, 60, 62, 1048654, 1049175, 1048654, 1049147, 1049151, 1049147]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state80 : Pass 7 [(4,9),(5,12),(6,10),(7,15)] [8,11,13,14,0,1,2,3] :=
  pass_bank b80 valid_words (fuel:=5) (by decide +kernel)
private def b81 : Bank := ⟨words,covers,#[
  1, 8, 1049169, 23, 1048590, 1049182, 29, 1049190, 11, 15, 19, 13, 14, 2097200, 2097201, 17, 18, 2097202, 2097203, 21, 22, 2097204, 2097205, 1049178,
  1048939, 27, 1049181, 1048891, 1048887, 33, 1048593, 1048939, 1049181, 1048612, 1049187]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state81 : Pass 7 [(4,9),(5,12),(6,10),(7,0)] [8,11,13,14,15,1,2,3] :=
  pass_bank b81 valid_words (fuel:=5) (by decide +kernel)
private def b82 : Bank := ⟨words,covers,#[
  1, 8, 1049169, 23, 1048590, 1049182, 1049195, 29, 11, 15, 19, 13, 14, 2097206, 2097207, 17, 18, 2097208, 2097209, 21, 22, 2097210, 2097211, 1049178,
  1048939, 1049192, 27, 1048891, 1048913, 33, 1048593, 1048939, 1049192, 1048612, 1049198]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state82 : Pass 7 [(4,9),(5,12),(6,10),(7,1)] [8,11,13,14,15,0,2,3] :=
  pass_bank b82 valid_words (fuel:=5) (by decide +kernel)
private def b83 : Bank := ⟨words,covers,#[
  1, 8, 1049169, 23, 1048590, 29, 1049195, 1049079, 11, 15, 19, 13, 14, 2097212, 2097213, 17, 18, 2097214, 2097215, 21, 22, 2097216, 2097217, 1049178,
  27, 1049192, 1049205, 1049200, 1048713, 33, 1048593, 1049192, 1049205, 1049206, 1049151]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state83 : Pass 7 [(4,9),(5,12),(6,10),(7,2)] [8,11,13,14,15,0,1,3] :=
  pass_bank b83 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b84 : Bank := ⟨words,covers,#[
  1, 8, 1049169, 23, 1048590, 1049190, 29, 1049079, 11, 15, 19, 13, 14, 2097218, 2097219, 17, 18, 2097220, 2097221, 21, 22, 2097222, 2097223, 1049178,
  1049181, 27, 1049205, 1049200, 1048718, 33, 1048593, 1049181, 1049205, 1049206, 1049159]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state84 : Pass 7 [(4,9),(5,12),(6,10),(7,3)] [8,11,13,14,15,0,1,2] :=
  pass_bank b84 valid_words (fuel:=5) (by decide +kernel)
private def b85 : Bank := ⟨words,covers,#[
  1049211]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state85 : Pass 7 [(4,9),(5,12),(6,11)] [7,8,10,13,14,15,0,1,2,3] :=
  pass_bank b85 valid_words (fuel:=6) (by decide +kernel)
private def b86 : Bank := ⟨words,covers,#[
  1049214]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state86 : Pass 7 [(4,9),(5,12),(6,13)] [7,8,10,11,14,15,0,1,2,3] :=
  pass_bank b86 valid_words (fuel:=6) (by decide +kernel)
private def b88 : Bank := ⟨words,covers,#[
  1, 1049217, 1048722, 1048590, 8, 14, 20, 26, 1049220, 1049221, 12, 1049229, 1049224, 1048731, 1049220, 1049221, 1049231, 18, 1049224, 1048736, 1049220, 24, 1049231, 1049235,
  1048612, 1048740, 1049220, 1049229, 30, 1049235, 1048612, 1048727]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state88 : Pass 7 [(4,9),(5,12),(6,14),(7,10)] [8,11,13,15,0,1,2,3] :=
  pass_bank b88 valid_words (fuel:=5) (by decide +kernel)
private def b89 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048590, 24, 30, 36, 42, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1049238, 1049221, 28, 1048647, 1048595, 1049241, 1049238, 1049221, 1049231, 34, 1049244, 1049241, 1049238, 40, 1049231, 1048662, 1048612, 1049244, 1049238, 1048647, 46, 1048662, 1048612, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state89 : Pass 7 [(4,9),(5,12),(6,14),(7,11)] [8,10,13,15,0,1,2,3] :=
  pass_bank b89 valid_words (fuel:=5) (by decide +kernel)
private def b90 : Bank := ⟨words,covers,#[
  1048767]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state90 : Pass 7 [(4,9),(5,12),(6,14),(7,13)] [8,10,11,15,0,1,2,3] :=
  pass_bank b90 valid_words (fuel:=5) (by decide +kernel)
private def b91 : Bank := ⟨words,covers,#[
  1048770]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state91 : Pass 7 [(4,9),(5,12),(6,14),(7,15)] [8,10,11,13,0,1,2,3] :=
  pass_bank b91 valid_words (fuel:=5) (by decide +kernel)
private def b92 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 25, 28, 1049247, 1049221, 12, 1049256, 1049248, 1049253, 1049257, 17, 1048731, 1049262, 1048775, 1049265, 1049257, 1048682, 23, 1049266,
  1049269, 1049274, 1048682, 1048662, 1049274, 31, 1048662, 1049275, 1049269]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state92 : Pass 7 [(4,9),(5,12),(6,14),(7,0)] [8,10,11,13,15,1,2,3] :=
  pass_bank b92 valid_words (fuel:=5) (by decide +kernel)
private def b93 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 25, 30, 1049247, 1049221, 1049279, 12, 1049248, 1049282, 1049257, 1048736, 17, 1049262, 1048815, 1049265, 1049257, 23, 1048647, 1049266,
  1049269, 1048736, 28, 1048662, 1049275, 1049269, 1049274, 1048647, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state93 : Pass 7 [(4,9),(5,12),(6,14),(7,1)] [8,10,11,13,15,0,2,3] :=
  pass_bank b93 valid_words (fuel:=5) (by decide +kernel)
private def b94 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 23, 28, 1049247, 12, 1049279, 1049289, 1049284, 1048815, 17, 1048736, 1048617, 1049262, 1048708, 1048815, 1049274, 1048714, 1048647, 1048736,
  1048714, 26, 1049291, 1049269, 1049274, 1048647, 31, 1049294, 1049269]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state94 : Pass 7 [(4,9),(5,12),(6,14),(7,2)] [8,10,11,13,15,0,1,3] :=
  pass_bank b94 valid_words (fuel:=5) (by decide +kernel)
private def b95 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 25, 28, 1049247, 1049256, 12, 1049289, 1049284, 1048775, 1048731, 17, 1048617, 1049262, 1048708, 1048775, 1049274, 1048714, 23, 1049262,
  1049269, 1049274, 1048714, 1048682, 1049274, 31, 1048682, 1049262, 1049269]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state95 : Pass 7 [(4,9),(5,12),(6,14),(7,3)] [8,10,11,13,15,0,1,2] :=
  pass_bank b95 valid_words (fuel:=5) (by decide +kernel)
private def b97 : Bank := ⟨words,covers,#[
  1, 1049217, 1049298, 8, 24, 30, 36, 42, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1049301, 1049221, 28, 1049307, 1049224, 1049304, 1049301, 1049221, 1049309, 34, 1049224, 1049312, 1049301, 40, 1049309, 1049235, 1049312, 1049316, 1049301, 1049307, 46, 1049235, 1049304, 1049316]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state97 : Pass 7 [(4,9),(5,12),(6,15),(7,10)] [8,11,13,14,0,1,2,3] :=
  pass_bank b97 valid_words (fuel:=5) (by decide +kernel)
private def b98 : Bank := ⟨words,covers,#[
  1048821]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state98 : Pass 7 [(4,9),(5,12),(6,15),(7,11)] [8,10,13,14,0,1,2,3] :=
  pass_bank b98 valid_words (fuel:=5) (by decide +kernel)
private def b99 : Bank := ⟨words,covers,#[
  1049319]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state99 : Pass 7 [(4,9),(5,12),(6,15),(7,13)] [8,10,11,14,0,1,2,3] :=
  pass_bank b99 valid_words (fuel:=5) (by decide +kernel)
private def b100 : Bank := ⟨words,covers,#[
  1048860]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state100 : Pass 7 [(4,9),(5,12),(6,15),(7,14)] [8,10,11,13,0,1,2,3] :=
  pass_bank b100 valid_words (fuel:=5) (by decide +kernel)
private def b101 : Bank := ⟨words,covers,#[
  1, 1048626, 1049322, 1049298, 8, 1048894, 18, 1048905, 1048884, 12, 14, 16, 1048886, 1048890, 1048876, 1048890, 1048876, 1049325, 1049274, 22, 1048682, 1048662, 1048876, 1049313]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state101 : Pass 7 [(4,9),(5,12),(6,15),(7,0)] [8,10,11,13,14,1,2,3] :=
  pass_bank b101 valid_words (fuel:=5) (by decide +kernel)
private def b102 : Bank := ⟨words,covers,#[
  1, 1048626, 1049322, 1049298, 8, 1048894, 1048916, 18, 1048884, 12, 14, 16, 1048910, 1048914, 1048876, 1049325, 1048876, 1048910, 1049274, 22, 1048647, 1048662, 1048876, 1049303]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state102 : Pass 7 [(4,9),(5,12),(6,15),(7,1)] [8,10,11,13,14,0,2,3] :=
  pass_bank b102 valid_words (fuel:=5) (by decide +kernel)
private def b103 : Bank := ⟨words,covers,#[
  1, 1048626, 1049322, 1049298, 8, 18, 1048916, 1048938, 1048884, 12, 14, 16, 1048708, 1048914, 1048708, 1049286, 1048914, 1048910, 1049274, 22, 1048714, 1048647, 1049326, 1049331]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state103 : Pass 7 [(4,9),(5,12),(6,15),(7,2)] [8,10,11,13,14,0,1,3] :=
  pass_bank b103 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b104 : Bank := ⟨words,covers,#[
  1, 1048626, 1049322, 1049298, 8, 1048905, 18, 1048938, 1048884, 12, 14, 16, 1048708, 1049286, 1048708, 1048886, 1048890, 1048886, 1049274, 22, 1048714, 1048682, 1049326, 1049333]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state104 : Pass 7 [(4,9),(5,12),(6,15),(7,3)] [8,10,11,13,14,0,1,2] :=
  pass_bank b104 valid_words (fuel:=5) (by decide +kernel)
private def b106 : Bank := ⟨words,covers,#[
  1, 1049217, 1049337, 8, 1048590, 1049347, 14, 1048956, 1049340, 1048939, 12, 1049346, 1049341, 1048599, 18, 1048593, 1048939, 1049346, 1048612, 1049352]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state106 : Pass 7 [(4,9),(5,12),(6,0),(7,10)] [8,11,13,14,15,1,2,3] :=
  pass_bank b106 valid_words (fuel:=5) (by decide +kernel)
private def b107 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 1049359, 20, 1049364, 1048872, 1048939, 12, 1048947, 1049354, 1048878, 1048884, 1048939, 18, 1049358, 1048672, 1048959, 1049274, 24, 1048939, 1049358,
  1048612, 1049244]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state107 : Pass 7 [(4,9),(5,12),(6,0),(7,11)] [8,10,13,14,15,1,2,3] :=
  pass_bank b107 valid_words (fuel:=5) (by decide +kernel)
private def b108 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048827, 1048590, 1049377, 18, 1049385, 1049367, 12, 14, 16, 1049369, 1049373, 1049248, 1049373, 1049248, 1049376, 21, 1049381, 1048662, 1048593, 1048612, 1049142]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state108 : Pass 7 [(4,9),(5,12),(6,0),(7,13)] [8,10,11,14,15,1,2,3] :=
  pass_bank b108 valid_words (fuel:=5) (by decide +kernel)
private def b109 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 18, 23, 26, 1049367, 12, 14, 16, 1049369, 1049373, 1049248, 1049373, 1049248, 1049388, 1049134, 1048682, 21, 1049389, 1049394, 1049274,
  1048682, 1048662, 1049274, 29, 1048662, 1049164, 1049123]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state109 : Pass 7 [(4,9),(5,12),(6,0),(7,14)] [8,10,11,13,15,1,2,3] :=
  pass_bank b109 valid_words (fuel:=5) (by decide +kernel)
private def b110 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049409, 1048632, 1048996, 19, 1049001, 1049274, 1049397, 13, 15, 17, 1049126, 1049400, 1049401, 1049400, 1049401, 1049406, 1049274, 23, 1048682, 1048662, 1048876,
  1049412]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state110 : Pass 7 [(4,9),(5,12),(6,0),(7,15)] [8,10,11,13,14,1,2,3] :=
  pass_bank b110 valid_words (fuel:=5) (by decide +kernel)
private def b111 : Bank := ⟨words,covers,#[
  1, 1049347, 1049413, 1049416, 8, 1048996, 15, 20, 1049419, 11, 13, 1048876, 1049008, 1048876, 1049008, 1049419, 18, 1049428, 1049422, 1049425, 1049419, 23, 1049428, 1049422,
  1049425]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state111 : Pass 7 [(4,9),(5,12),(6,0),(7,1)] [8,10,11,13,14,15,2,3] :=
  pass_bank b111 valid_words (fuel:=5) (by decide +kernel)
private def b112 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 24, 29, 1049274, 12, 1049279, 1049289, 1049431, 1049436, 1048872, 1049437, 1049442, 1048884, 20, 22, 1049443, 1049008, 1048593, 1049008,
  1049381, 27, 1049428, 1049291, 1049425, 1049274, 32, 1049428, 1048593, 1049425]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state112 : Pass 7 [(4,9),(5,12),(6,0),(7,2)] [8,10,11,13,14,15,1,3] :=
  pass_bank b112 valid_words (fuel:=5) (by decide +kernel)
private def b113 : Bank := ⟨words,covers,#[
  1, 1048626, 1049448, 1049451, 8, 1048590, 15, 20, 1048884, 11, 13, 1049443, 1049008, 1048593, 1049008, 1049274, 18, 1049428, 1048593, 1049425, 1049274, 23, 1049428, 1048593,
  1049425]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state113 : Pass 7 [(4,9),(5,12),(6,0),(7,3)] [8,10,11,13,14,15,1,2] :=
  pass_bank b113 valid_words (fuel:=5) (by decide +kernel)
private def b115 : Bank := ⟨words,covers,#[
  1, 1049217, 1049337, 8, 1048590, 1049347, 1049036, 14, 1049340, 1048939, 1049033, 12, 1049341, 1049453, 18, 1048593, 1048939, 1049033, 1048612, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state115 : Pass 7 [(4,9),(5,12),(6,1),(7,10)] [8,11,13,14,15,0,2,3] :=
  pass_bank b115 valid_words (fuel:=5) (by decide +kernel)
private def b116 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 1049359, 1049459, 20, 1048872, 1048939, 1049030, 12, 1049457, 1048878, 1048884, 1048939, 1049033, 18, 1048672, 1048694, 1049274, 24, 1048939, 1049033,
  1048612, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state116 : Pass 7 [(4,9),(5,12),(6,1),(7,11)] [8,10,13,14,15,0,2,3] :=
  pass_bank b116 valid_words (fuel:=5) (by decide +kernel)
private def b117 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048827, 1048590, 1049377, 1049465, 18, 1049367, 12, 14, 16, 1049282, 1049463, 1049248, 1049376, 1049248, 1049282, 21, 1048647, 1048662, 1048593, 1048612, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state117 : Pass 7 [(4,9),(5,12),(6,1),(7,13)] [8,10,11,14,15,0,2,3] :=
  pass_bank b117 valid_words (fuel:=5) (by decide +kernel)
private def b118 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 18, 23, 28, 1049367, 12, 14, 16, 1049282, 1049463, 1049248, 1049388, 1049248, 1049282, 1049134, 21, 1048647, 1049389, 1049394, 1048607,
  26, 1048662, 1049164, 1048854, 1049274, 1048647, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state118 : Pass 7 [(4,9),(5,12),(6,1),(7,14)] [8,10,11,13,15,0,2,3] :=
  pass_bank b118 valid_words (fuel:=5) (by decide +kernel)
private def b119 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049409, 1048632, 1048996, 1049054, 19, 1049274, 1049397, 13, 15, 17, 1049468, 1049472, 1049401, 1049406, 1049401, 1049468, 1049274, 23, 1048647, 1048662, 1048876,
  1048919]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state119 : Pass 7 [(4,9),(5,12),(6,1),(7,15)] [8,10,11,13,14,0,2,3] :=
  pass_bank b119 valid_words (fuel:=5) (by decide +kernel)
private def b120 : Bank := ⟨words,covers,#[
  1, 1049347, 1049413, 1049416, 8, 1048996, 15, 20, 1049419, 11, 13, 1048876, 1049008, 1048876, 1049008, 1049419, 18, 1049428, 1049422, 1049425, 1049419, 23, 1049428, 1049422,
  1049425]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state120 : Pass 7 [(4,9),(5,12),(6,1),(7,0)] [8,10,11,13,14,15,2,3] :=
  pass_bank b120 valid_words (fuel:=5) (by decide +kernel)
private def b121 : Bank := ⟨words,covers,#[
  1, 1049036, 1049474, 1049477, 8, 1049054, 15, 20, 1049480, 11, 13, 1049443, 1049008, 1049483, 1049008, 1049480, 18, 1049428, 1049486, 1049425, 1049480, 23, 1049428, 1049486,
  1049425]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state121 : Pass 7 [(4,9),(5,12),(6,1),(7,2)] [8,10,11,13,14,15,0,3] :=
  pass_bank b121 valid_words (fuel:=5) (by decide +kernel)
private def b122 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 24, 29, 1049274, 12, 1049256, 1049289, 1049431, 1049489, 1048872, 1049437, 1049492, 1048884, 20, 22, 1049443, 1049008, 1048886, 1049008,
  1049274, 27, 1049428, 1048593, 1049425, 1049274, 32, 1049428, 1048593, 1049425]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state122 : Pass 7 [(4,9),(5,12),(6,1),(7,3)] [8,10,11,13,14,15,0,2] :=
  pass_bank b122 valid_words (fuel:=5) (by decide +kernel)
private def b124 : Bank := ⟨words,covers,#[
  1, 1049217, 1049337, 8, 1048590, 14, 1049036, 1049079, 1049340, 12, 1049033, 1049496, 1049453, 1048617, 18, 1048593, 1049221, 1049229, 1049497, 1049502]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state124 : Pass 7 [(4,9),(5,12),(6,2),(7,10)] [8,11,13,14,15,0,1,3] :=
  pass_bank b124 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b125 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 1049459, 1049511, 1048872, 12, 1049030, 1049508, 1049503, 1049457, 1048884, 18, 1049033, 1049508, 1049284, 1048911, 1049274, 24, 1049221, 1048647,
  1049497, 1048920]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state125 : Pass 7 [(4,9),(5,12),(6,2),(7,11)] [8,10,13,14,15,0,1,3] :=
  pass_bank b125 valid_words (fuel:=5) (by decide +kernel)
private def b126 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048827, 1048590, 18, 1049465, 1049526, 1049367, 12, 14, 16, 1049512, 1049463, 1049512, 1049517, 1049463, 1049282, 21, 1049257, 1048647, 1048593, 1049518, 1049523]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state126 : Pass 7 [(4,9),(5,12),(6,2),(7,13)] [8,10,11,14,15,0,1,3] :=
  pass_bank b126 valid_words (fuel:=5) (by decide +kernel)
private def b127 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 18, 21, 26, 1049367, 12, 14, 16, 1049095, 1049463, 1049095, 1049529, 1049463, 1049282, 1049274, 1048714, 1048647, 1048607, 1048714, 24,
  1049531, 1048854, 1049274, 1048647, 29, 1049534, 1048708]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state127 : Pass 7 [(4,9),(5,12),(6,2),(7,14)] [8,10,11,13,15,0,1,3] :=
  pass_bank b127 valid_words (fuel:=5) (by decide +kernel)
private def b128 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049409, 1048632, 19, 1049054, 1048938, 1049274, 1049397, 13, 15, 17, 1049104, 1049472, 1049104, 1049538, 1049472, 1049468, 1049274, 23, 1048714, 1048647, 1049536,
  1049469]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state128 : Pass 7 [(4,9),(5,12),(6,2),(7,15)] [8,10,11,13,14,0,1,3] :=
  pass_bank b128 valid_words (fuel:=5) (by decide +kernel)
private def b129 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 24, 29, 1049274, 12, 1049221, 1049256, 1049512, 1049463, 1048872, 1049257, 1049541, 1048884, 20, 22, 1049536, 1049008, 1048593, 1049008,
  1049257, 27, 1049428, 1049536, 1049425, 1049274, 32, 1049428, 1048593, 1049425]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state129 : Pass 7 [(4,9),(5,12),(6,2),(7,0)] [8,10,11,13,14,15,1,3] :=
  pass_bank b129 valid_words (fuel:=5) (by decide +kernel)
private def b130 : Bank := ⟨words,covers,#[
  1, 1049036, 1049474, 1049477, 8, 1049054, 15, 20, 1049480, 11, 13, 1049536, 1049008, 1049483, 1049008, 1049257, 18, 1049428, 1049536, 1049425, 1049480, 23, 1049428, 1049486,
  1049425]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state130 : Pass 7 [(4,9),(5,12),(6,2),(7,1)] [8,10,11,13,14,15,0,3] :=
  pass_bank b130 valid_words (fuel:=5) (by decide +kernel)
private def b131 : Bank := ⟨words,covers,#[
  1, 1048626, 1049511, 1049526, 8, 1048590, 15, 20, 1048884, 11, 13, 1048593, 1049008, 1048886, 1049008, 1049274, 18, 1049428, 1048593, 1049425, 1049274, 23, 1049428, 1048593,
  1049425]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state131 : Pass 7 [(4,9),(5,12),(6,2),(7,3)] [8,10,11,13,14,15,0,1] :=
  pass_bank b131 valid_words (fuel:=5) (by decide +kernel)
private def b133 : Bank := ⟨words,covers,#[
  1, 1049217, 1049337, 8, 1048590, 1048956, 14, 1049079, 1049340, 1049346, 12, 1049496, 1048599, 1048617, 18, 1048593, 1049221, 1049231, 1049497, 1049543]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state133 : Pass 7 [(4,9),(5,12),(6,3),(7,10)] [8,11,13,14,15,0,1,2] :=
  pass_bank b133 valid_words (fuel:=5) (by decide +kernel)
private def b134 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 1049364, 20, 1049511, 1048872, 1048947, 12, 1049508, 1049503, 1049354, 1048884, 1049358, 18, 1049508, 1049284, 1048889, 1049274, 24, 1049221, 1049231,
  1049497, 1049546]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state134 : Pass 7 [(4,9),(5,12),(6,3),(7,11)] [8,10,13,14,15,0,1,2] :=
  pass_bank b134 valid_words (fuel:=5) (by decide +kernel)
private def b135 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048827, 1048590, 1049385, 18, 1049526, 1049367, 12, 14, 16, 1049512, 1049517, 1049512, 1049369, 1049373, 1049369, 21, 1049257, 1049381, 1048593, 1049518, 1049549]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state135 : Pass 7 [(4,9),(5,12),(6,3),(7,13)] [8,10,11,14,15,0,1,2] :=
  pass_bank b135 valid_words (fuel:=5) (by decide +kernel)
private def b136 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 18, 23, 26, 1049367, 12, 14, 16, 1049095, 1049529, 1049095, 1049369, 1049373, 1049369, 1049274, 1048714, 21, 1048593, 1049123, 1049274,
  1048714, 1048682, 1049274, 29, 1048682, 1048593, 1048708]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state136 : Pass 7 [(4,9),(5,12),(6,3),(7,14)] [8,10,11,13,15,0,1,2] :=
  pass_bank b136 valid_words (fuel:=5) (by decide +kernel)
private def b137 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049409, 1048632, 1049001, 19, 1048938, 1049274, 1049397, 13, 15, 17, 1049104, 1049538, 1049104, 1049126, 1049400, 1049126, 1049274, 23, 1048714, 1048682, 1049536,
  1049399]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state137 : Pass 7 [(4,9),(5,12),(6,3),(7,15)] [8,10,11,13,14,0,1,2] :=
  pass_bank b137 valid_words (fuel:=5) (by decide +kernel)
private def b138 : Bank := ⟨words,covers,#[
  1, 1048626, 1049448, 1049451, 8, 1048590, 15, 20, 1048884, 11, 13, 1049536, 1049008, 1048593, 1049008, 1049257, 18, 1049428, 1049536, 1049425, 1049274, 23, 1049428, 1048593,
  1049425]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state138 : Pass 7 [(4,9),(5,12),(6,3),(7,0)] [8,10,11,13,14,15,1,2] :=
  pass_bank b138 valid_words (fuel:=5) (by decide +kernel)
private def b139 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 24, 29, 1049274, 12, 1049221, 1049279, 1049512, 1049369, 1048872, 1049257, 1049381, 1048884, 20, 22, 1049536, 1049008, 1049552, 1049008,
  1049257, 27, 1049428, 1049536, 1049425, 1049381, 32, 1049428, 1049291, 1049425]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state139 : Pass 7 [(4,9),(5,12),(6,3),(7,1)] [8,10,11,13,14,15,0,2] :=
  pass_bank b139 valid_words (fuel:=5) (by decide +kernel)
private def b140 : Bank := ⟨words,covers,#[
  1, 1048626, 1049511, 1049526, 8, 1048590, 15, 20, 1048884, 11, 13, 1048593, 1049008, 1049552, 1049008, 1049274, 18, 1049428, 1048593, 1049425, 1049381, 23, 1049428, 1049291,
  1049425]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state140 : Pass 7 [(4,9),(5,12),(6,3),(7,2)] [8,10,11,13,14,15,0,1] :=
  pass_bank b140 valid_words (fuel:=5) (by decide +kernel)
private def b143 : Bank := ⟨words,covers,#[
  1049130]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state143 : Pass 7 [(4,9),(5,13),(6,10),(7,11)] [8,12,14,15,0,1,2,3] :=
  pass_bank b143 valid_words (fuel:=5) (by decide +kernel)
private def b144 : Bank := ⟨words,covers,#[
  1049556]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state144 : Pass 7 [(4,9),(5,13),(6,10),(7,12)] [8,11,14,15,0,1,2,3] :=
  pass_bank b144 valid_words (fuel:=5) (by decide +kernel)
private def b145 : Bank := ⟨words,covers,#[
  1049559]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state145 : Pass 7 [(4,9),(5,13),(6,10),(7,14)] [8,11,12,15,0,1,2,3] :=
  pass_bank b145 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b146 : Bank := ⟨words,covers,#[
  1, 8, 1049562, 1048632, 24, 34, 44, 54, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1049145, 28, 30, 32, 1049147, 1049151, 1049170, 1049151, 1049170, 1049565, 1049145, 38, 40, 42, 1049159, 1049163, 1049170, 1049565, 1049170, 1049159, 1049145, 48, 50, 52,
  1048654, 1049163, 1048654, 1049568, 1049163, 1049159, 1049145, 58, 60, 62, 1048654, 1049568, 1048654, 1049147, 1049151, 1049147]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state146 : Pass 7 [(4,9),(5,13),(6,10),(7,15)] [8,11,12,14,0,1,2,3] :=
  pass_bank b146 valid_words (fuel:=5) (by decide +kernel)
private def b147 : Bank := ⟨words,covers,#[
  1, 8, 1049562, 1049586, 1048590, 1049182, 14, 1049190, 1049571, 1049572, 12, 1049583, 1049575, 1049580, 1049589, 18, 1049593, 1049181, 1049572, 1049592]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state147 : Pass 7 [(4,9),(5,13),(6,10),(7,0)] [8,11,12,14,15,1,2,3] :=
  pass_bank b147 valid_words (fuel:=5) (by decide +kernel)
private def b148 : Bank := ⟨words,covers,#[
  1, 8, 1049562, 1049586, 1048590, 1049182, 1049195, 14, 1049571, 1049572, 1049597, 12, 1049575, 1049600, 1049589, 18, 1049593, 1049192, 1049572, 1049603]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state148 : Pass 7 [(4,9),(5,13),(6,10),(7,1)] [8,11,12,14,15,0,2,3] :=
  pass_bank b148 valid_words (fuel:=5) (by decide +kernel)
private def b149 : Bank := ⟨words,covers,#[
  1, 8, 1049562, 1049586, 1048590, 14, 1049195, 1049079, 1049571, 12, 1049597, 1049610, 1049600, 1049607, 1049589, 18, 1049192, 1049205, 1049152, 1049151]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state149 : Pass 7 [(4,9),(5,13),(6,10),(7,2)] [8,11,12,14,15,0,1,3] :=
  pass_bank b149 valid_words (fuel:=5) (by decide +kernel)
private def b150 : Bank := ⟨words,covers,#[
  1, 8, 1049562, 1049586, 1048590, 1049190, 14, 1049079, 1049571, 1049583, 12, 1049610, 1049580, 1049607, 1049589, 18, 1049181, 1049205, 1049152, 1049159]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state150 : Pass 7 [(4,9),(5,13),(6,10),(7,3)] [8,11,12,14,15,0,1,2] :=
  pass_bank b150 valid_words (fuel:=5) (by decide +kernel)
private def b152 : Bank := ⟨words,covers,#[
  1049613]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state152 : Pass 7 [(4,9),(5,13),(6,11),(7,10)] [8,12,14,15,0,1,2,3] :=
  pass_bank b152 valid_words (fuel:=5) (by decide +kernel)
private def b153 : Bank := ⟨words,covers,#[
  1049616]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state153 : Pass 7 [(4,9),(5,13),(6,11),(7,12)] [8,10,14,15,0,1,2,3] :=
  pass_bank b153 valid_words (fuel:=5) (by decide +kernel)
private def b154 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048590, 24, 30, 36, 42, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1049617, 27, 1048647, 1049622, 1048595, 1049565, 1049617, 1049624, 33, 1049622, 1049628, 1049565, 39, 1049624, 1048662, 1049622, 1048612, 1049628, 1048647, 45, 1048662, 1049622, 1048612, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state154 : Pass 7 [(4,9),(5,13),(6,11),(7,14)] [8,10,12,15,0,1,2,3] :=
  pass_bank b154 valid_words (fuel:=5) (by decide +kernel)
private def b155 : Bank := ⟨words,covers,#[
  1, 1048626, 1049631, 1048632, 8, 14, 20, 26, 1049634, 1049635, 12, 1049643, 1049170, 1049640, 1049634, 1049635, 1049645, 18, 1049170, 1049648, 1049634, 24, 1049645, 1048662,
  1048654, 1049628, 1049634, 1049643, 30, 1048662, 1048654, 1049651]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state155 : Pass 7 [(4,9),(5,13),(6,11),(7,15)] [8,10,12,14,0,1,2,3] :=
  pass_bank b155 valid_words (fuel:=5) (by decide +kernel)
private def b156 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 23, 26, 1049655, 1049656, 12, 1049664, 1049639, 1049661, 1049665, 17, 1049664, 1049670, 1048672, 1049673, 1049674, 1048682, 1049664, 1049655,
  1049665, 1049664, 1049655, 1049665, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state156 : Pass 7 [(4,9),(5,13),(6,11),(7,0)] [8,10,12,14,15,1,2,3] :=
  pass_bank b156 valid_words (fuel:=5) (by decide +kernel)
private def b157 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 23, 26, 1049655, 1049656, 1049678, 12, 1049649, 1049661, 1049665, 1049678, 17, 1049670, 1048672, 1048694, 1049674, 1049678, 1048647, 1049681,
  1049665, 1048662, 1049655, 1049665, 1049678]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state157 : Pass 7 [(4,9),(5,13),(6,11),(7,1)] [8,10,12,14,15,0,2,3] :=
  pass_bank b157 valid_words (fuel:=5) (by decide +kernel)
private def b158 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 23, 26, 1049655, 12, 1049678, 1049610, 1049683, 1049649, 17, 1049678, 1049607, 1049670, 1049200, 1048713, 1049655, 1048714, 1048647, 1049681,
  1048714, 1049688, 1049655, 1048647, 1049678]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state158 : Pass 7 [(4,9),(5,13),(6,11),(7,2)] [8,10,12,14,15,0,1,3] :=
  pass_bank b158 valid_words (fuel:=5) (by decide +kernel)
private def b159 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 23, 26, 1049655, 1049664, 12, 1049610, 1049683, 1049639, 1049664, 17, 1049607, 1049670, 1049200, 1048718, 1049655, 1048714, 1049688, 1049655,
  1048714, 1048682, 1049655, 1049664, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state159 : Pass 7 [(4,9),(5,13),(6,11),(7,3)] [8,10,12,14,15,0,1,2] :=
  pass_bank b159 valid_words (fuel:=5) (by decide +kernel)
private def b160 : Bank := ⟨words,covers,#[
  1049691]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state160 : Pass 7 [(4,9),(5,13),(6,12)] [7,8,10,11,14,15,0,1,2,3] :=
  pass_bank b160 valid_words (fuel:=6) (by decide +kernel)
private def b161 : Bank := ⟨words,covers,#[
  1049694]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state161 : Pass 7 [(4,9),(5,13),(6,14)] [7,8,10,11,12,15,0,1,2,3] :=
  pass_bank b161 valid_words (fuel:=6) (by decide +kernel)
private def b163 : Bank := ⟨words,covers,#[
  1, 1049217, 1049697, 8, 24, 30, 36, 42, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1049301, 1049698, 28, 1049307, 1049224, 1049304, 1049301, 1049698, 1049309, 34, 1049224, 1049312, 1049301, 40, 1049309, 1049235, 1049312, 1049703, 1049301, 1049307, 46, 1049235, 1049304, 1049703]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state163 : Pass 7 [(4,9),(5,13),(6,15),(7,10)] [8,11,12,14,0,1,2,3] :=
  pass_bank b163 valid_words (fuel:=5) (by decide +kernel)
private def b164 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 24, 30, 36, 42, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1049301, 1049698, 28, 1049307, 1049707, 1049304, 1049301, 1049698, 1049309, 34, 1049707, 1049312, 1049301, 40, 1049309, 1048662, 1049312, 1049712, 1049301, 1049307, 46, 1048662, 1049304, 1049712]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state164 : Pass 7 [(4,9),(5,13),(6,15),(7,11)] [8,10,12,14,0,1,2,3] :=
  pass_bank b164 valid_words (fuel:=5) (by decide +kernel)
private def b165 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 8, 24, 31, 38, 45, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1049718, 1049719, 28, 1048647, 1049724, 1049725, 1049730, 1049718, 1049719, 1049732, 35, 1049724, 1049725, 1049735, 1049718, 42, 1049732, 1048662, 1049724, 1049735, 1049739, 1049718, 1048647, 49,
  1048662, 1049724, 1049730, 1049739]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state165 : Pass 7 [(4,9),(5,13),(6,15),(7,12)] [8,10,11,14,0,1,2,3] :=
  pass_bank b165 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b166 : Bank := ⟨words,covers,#[
  1048860]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state166 : Pass 7 [(4,9),(5,13),(6,15),(7,14)] [8,10,11,12,0,1,2,3] :=
  pass_bank b166 valid_words (fuel:=5) (by decide +kernel)
private def b167 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049697, 14, 1048894, 29, 1048905, 1049742, 1049698, 12, 1049256, 1049743, 1049583, 17, 21, 25, 19, 20, 2097224, 2097225, 23, 24, 2097226,
  2097227, 27, 28, 2097228, 2097229, 1049718, 1048682, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state167 : Pass 7 [(4,9),(5,13),(6,15),(7,0)] [8,10,11,12,14,1,2,3] :=
  pass_bank b167 valid_words (fuel:=5) (by decide +kernel)
private def b168 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049697, 14, 1048894, 1048916, 29, 1049742, 1049698, 1049279, 12, 1049743, 1049597, 17, 21, 25, 19, 20, 2097230, 2097231, 23, 24, 2097232,
  2097233, 27, 28, 2097234, 2097235, 1049718, 1048647, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state168 : Pass 7 [(4,9),(5,13),(6,15),(7,1)] [8,10,11,12,14,0,2,3] :=
  pass_bank b168 valid_words (fuel:=5) (by decide +kernel)
private def b169 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049697, 14, 29, 1048916, 1048938, 1049742, 12, 1049279, 1049289, 1048921, 1048935, 17, 21, 25, 19, 20, 2097236, 2097237, 23, 24, 2097238,
  2097239, 27, 28, 2097240, 2097241, 1049718, 1048714, 1048647]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state169 : Pass 7 [(4,9),(5,13),(6,15),(7,2)] [8,10,11,12,14,0,1,3] :=
  pass_bank b169 valid_words (fuel:=5) (by decide +kernel)
private def b170 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049697, 14, 1048905, 29, 1048938, 1049742, 1049256, 12, 1049289, 1048921, 1048865, 17, 21, 25, 19, 20, 2097242, 2097243, 23, 24, 2097244,
  2097245, 27, 28, 2097246, 2097247, 1049718, 1048714, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state170 : Pass 7 [(4,9),(5,13),(6,15),(7,3)] [8,10,11,12,14,0,1,2] :=
  pass_bank b170 valid_words (fuel:=5) (by decide +kernel)
private def b172 : Bank := ⟨words,covers,#[
  1, 1049217, 1049337, 8, 1048590, 1049347, 15, 1048956, 1049340, 1049746, 12, 1049346, 1049751, 1049341, 1049754, 19, 22, 1049755, 1049346, 1049751, 1048612, 1049754, 1049341, 1049754]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state172 : Pass 7 [(4,9),(5,13),(6,0),(7,10)] [8,11,12,14,15,1,2,3] :=
  pass_bank b172 valid_words (fuel:=5) (by decide +kernel)
private def b173 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 1049758, 11, 1049766, 1049763, 1048672, 1048959, 1049746, 1048682, 1049358, 1049718, 1049767, 1049358, 1049718, 1049767, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state173 : Pass 7 [(4,9),(5,13),(6,0),(7,11)] [8,10,12,14,15,1,2,3] :=
  pass_bank b173 valid_words (fuel:=5) (by decide +kernel)
private def b174 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 8, 1048590, 1049776, 14, 1049784, 1049770, 11, 1049766, 1049775, 1048672, 1048959, 1049718, 1049770, 1049781]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state174 : Pass 7 [(4,9),(5,13),(6,0),(7,12)] [8,10,11,14,15,1,2,3] :=
  pass_bank b174 valid_words (fuel:=5) (by decide +kernel)
private def b175 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 1049797, 20, 1049805, 1049575, 11, 1049580, 1049571, 1049248, 1049373, 1049575, 17, 1049796, 1049787, 1049789, 1049793, 1049575, 1049802]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state175 : Pass 7 [(4,9),(5,13),(6,0),(7,14)] [8,10,11,12,15,1,2,3] :=
  pass_bank b175 valid_words (fuel:=5) (by decide +kernel)
private def b176 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049409, 1048632, 1048996, 18, 1049001, 1049397, 12, 14, 16, 1049126, 1049808, 1049401, 1049808, 1049401, 1049793, 1049718, 1048682, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state176 : Pass 7 [(4,9),(5,13),(6,0),(7,15)] [8,10,11,12,14,1,2,3] :=
  pass_bank b176 valid_words (fuel:=5) (by decide +kernel)
private def b177 : Bank := ⟨words,covers,#[
  1, 1049347, 8, 1049815, 1049818, 1048996, 13, 15, 1049575, 1049279, 11, 1049809, 1049812, 1049575, 1049428, 1049575, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state177 : Pass 7 [(4,9),(5,13),(6,0),(7,1)] [8,10,11,12,14,15,2,3] :=
  pass_bank b177 valid_words (fuel:=5) (by decide +kernel)
private def b178 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 14, 1048590, 16, 18, 1049718, 1049279, 1049289, 1049718, 1049821, 1049796, 1049758, 1049766, 1049681, 1049428, 1049718, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state178 : Pass 7 [(4,9),(5,13),(6,0),(7,2)] [8,10,11,12,14,15,1,3] :=
  pass_bank b178 valid_words (fuel:=5) (by decide +kernel)
private def b179 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049829, 1049832, 1048590, 13, 15, 1049718, 11, 1049289, 1049824, 1049812, 1049718, 1049428, 1049718, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state179 : Pass 7 [(4,9),(5,13),(6,0),(7,3)] [8,10,11,12,14,15,1,2] :=
  pass_bank b179 valid_words (fuel:=5) (by decide +kernel)
private def b181 : Bank := ⟨words,covers,#[
  1, 1049217, 1049337, 8, 1048590, 1049347, 1049036, 15, 1049340, 1049746, 1049834, 12, 1049751, 1049341, 1049453, 19, 22, 1049755, 1049834, 1049751, 1048612, 1048595, 1049341, 1049453]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state181 : Pass 7 [(4,9),(5,13),(6,1),(7,10)] [8,11,12,14,15,0,2,3] :=
  pass_bank b181 valid_words (fuel:=5) (by decide +kernel)
private def b182 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 1049758, 1049837, 11, 1049763, 1048672, 1048694, 1049746, 1049840, 1048647, 1049843, 1049767, 1048662, 1049718, 1049767, 1049840]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state182 : Pass 7 [(4,9),(5,13),(6,1),(7,11)] [8,10,12,14,15,0,2,3] :=
  pass_bank b182 valid_words (fuel:=5) (by decide +kernel)
private def b183 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 8, 1048590, 1049776, 1049846, 14, 1049770, 1049837, 11, 1049775, 1048672, 1048694, 1049718, 1049770, 1049849]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state183 : Pass 7 [(4,9),(5,13),(6,1),(7,12)] [8,10,11,14,15,0,2,3] :=
  pass_bank b183 valid_words (fuel:=5) (by decide +kernel)
private def b184 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 1049797, 1049858, 20, 1049575, 1049600, 11, 1049571, 1049248, 1049282, 1049575, 1049852, 17, 1049787, 1049856, 1049793, 1049575, 1049861]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state184 : Pass 7 [(4,9),(5,13),(6,1),(7,14)] [8,10,11,12,15,0,2,3] :=
  pass_bank b184 valid_words (fuel:=5) (by decide +kernel)
private def b185 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049409, 1048632, 1048996, 1049054, 18, 1049397, 12, 14, 16, 1049468, 1049865, 1049401, 1049793, 1049401, 1049468, 1049718, 1048647, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state185 : Pass 7 [(4,9),(5,13),(6,1),(7,15)] [8,10,11,12,14,0,2,3] :=
  pass_bank b185 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b186 : Bank := ⟨words,covers,#[
  1, 1049347, 8, 1049815, 1049818, 1048996, 13, 15, 1049575, 11, 1049256, 1049809, 1049812, 1049575, 1049428, 1049575, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state186 : Pass 7 [(4,9),(5,13),(6,1),(7,0)] [8,10,11,12,14,15,2,3] :=
  pass_bank b186 valid_words (fuel:=5) (by decide +kernel)
private def b187 : Bank := ⟨words,covers,#[
  1, 1049036, 8, 1049867, 1049870, 1049054, 13, 15, 1049600, 11, 1049289, 1049824, 1049812, 1049861, 1049428, 1049861, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state187 : Pass 7 [(4,9),(5,13),(6,1),(7,2)] [8,10,11,12,14,15,0,3] :=
  pass_bank b187 valid_words (fuel:=5) (by decide +kernel)
private def b188 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 14, 1048590, 16, 18, 1049718, 1049256, 1049289, 1049718, 1049821, 1049852, 1049758, 1049837, 1049718, 1049428, 1049718, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state188 : Pass 7 [(4,9),(5,13),(6,1),(7,3)] [8,10,11,12,14,15,0,2] :=
  pass_bank b188 valid_words (fuel:=5) (by decide +kernel)
private def b190 : Bank := ⟨words,covers,#[
  1, 1049217, 1049337, 8, 1048590, 15, 1049036, 1049079, 1049340, 12, 1049834, 1049496, 1049751, 1049453, 1049874, 19, 22, 1049878, 1049229, 1049751, 1049497, 1049877, 1049224, 1049862]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state190 : Pass 7 [(4,9),(5,13),(6,2),(7,10)] [8,11,12,14,15,0,1,3] :=
  pass_bank b190 valid_words (fuel:=5) (by decide +kernel)
private def b191 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 11, 1049837, 1049508, 1049763, 1048694, 1049883, 1049718, 1049884, 1048647, 1049843, 1049884, 1049508, 1049718, 1048647, 1049840]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state191 : Pass 7 [(4,9),(5,13),(6,2),(7,11)] [8,10,12,14,15,0,1,3] :=
  pass_bank b191 valid_words (fuel:=5) (by decide +kernel)
private def b192 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 8, 1048590, 14, 1049846, 1049895, 11, 1049837, 1049892, 1049775, 1048694, 1049889, 1049718, 1049719, 1048647]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state192 : Pass 7 [(4,9),(5,13),(6,2),(7,12)] [8,10,11,14,15,0,1,3] :=
  pass_bank b192 valid_words (fuel:=5) (by decide +kernel)
private def b193 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 1049858, 1049901, 11, 1049600, 1049607, 1049571, 1049095, 1049865, 17, 1049852, 1049898, 1049787, 1049095, 1049856, 1049617, 1048647]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state193 : Pass 7 [(4,9),(5,13),(6,2),(7,14)] [8,10,11,12,15,0,1,3] :=
  pass_bank b193 valid_words (fuel:=5) (by decide +kernel)
private def b194 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049409, 1048632, 18, 1049054, 1048938, 1049397, 12, 14, 16, 1049104, 1049865, 1049104, 1049685, 1049865, 1049468, 1049718, 1048714, 1048647]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state194 : Pass 7 [(4,9),(5,13),(6,2),(7,15)] [8,10,11,12,14,0,1,3] :=
  pass_bank b194 valid_words (fuel:=5) (by decide +kernel)
private def b195 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 14, 1048590, 16, 18, 1049718, 1049902, 1049256, 1049718, 1049656, 1049907, 1049837, 1049892, 1049674, 1049428, 1049718, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state195 : Pass 7 [(4,9),(5,13),(6,2),(7,0)] [8,10,11,12,14,15,1,3] :=
  pass_bank b195 valid_words (fuel:=5) (by decide +kernel)
private def b196 : Bank := ⟨words,covers,#[
  1, 1049036, 8, 1049867, 1049870, 1049054, 13, 15, 1049600, 1049902, 11, 1049909, 1049812, 1049674, 1049428, 1049861, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state196 : Pass 7 [(4,9),(5,13),(6,2),(7,1)] [8,10,11,12,14,15,0,3] :=
  pass_bank b196 valid_words (fuel:=5) (by decide +kernel)
private def b197 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049895, 1049901, 1048590, 13, 15, 1049718, 1049256, 11, 1049912, 1049812, 1049718, 1049428, 1049718, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state197 : Pass 7 [(4,9),(5,13),(6,2),(7,3)] [8,10,11,12,14,15,0,1] :=
  pass_bank b197 valid_words (fuel:=5) (by decide +kernel)
private def b199 : Bank := ⟨words,covers,#[
  1, 1049217, 1049337, 8, 1048590, 1048956, 15, 1049079, 1049340, 1049346, 12, 1049496, 1049751, 1049754, 1049874, 19, 22, 1049878, 1049915, 1049751, 1049497, 1049543, 1049224, 1049543]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state199 : Pass 7 [(4,9),(5,13),(6,3),(7,10)] [8,11,12,14,15,0,1,2] :=
  pass_bank b199 valid_words (fuel:=5) (by decide +kernel)
private def b200 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 1049766, 11, 1049508, 1049763, 1048959, 1049883, 1049718, 1049884, 1049508, 1049718, 1049884, 1048682, 1049718, 1049358, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state200 : Pass 7 [(4,9),(5,13),(6,3),(7,11)] [8,10,12,14,15,0,1,2] :=
  pass_bank b200 valid_words (fuel:=5) (by decide +kernel)
private def b201 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 8, 1048590, 1049784, 14, 1049895, 1049766, 11, 1049892, 1049775, 1048959, 1049889, 1049718, 1049719, 1049732]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state201 : Pass 7 [(4,9),(5,13),(6,3),(7,12)] [8,10,11,14,15,0,1,2] :=
  pass_bank b201 valid_words (fuel:=5) (by decide +kernel)
private def b202 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 1049805, 20, 1049901, 1049580, 11, 1049607, 1049571, 1049095, 1049120, 1049796, 17, 1049898, 1049787, 1049095, 1049789, 1049617, 1049624]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state202 : Pass 7 [(4,9),(5,13),(6,3),(7,14)] [8,10,11,12,15,0,1,2] :=
  pass_bank b202 valid_words (fuel:=5) (by decide +kernel)
private def b203 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049409, 1048632, 1049001, 18, 1048938, 1049397, 12, 14, 16, 1049104, 1049685, 1049104, 1049126, 1049808, 1049126, 1049718, 1048714, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state203 : Pass 7 [(4,9),(5,13),(6,3),(7,15)] [8,10,11,12,14,0,1,2] :=
  pass_bank b203 valid_words (fuel:=5) (by decide +kernel)
private def b204 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049829, 1049832, 1048590, 13, 15, 1049718, 1049902, 11, 1049571, 1049812, 1049674, 1049428, 1049718, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state204 : Pass 7 [(4,9),(5,13),(6,3),(7,0)] [8,10,11,12,14,15,1,2] :=
  pass_bank b204 valid_words (fuel:=5) (by decide +kernel)
private def b205 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 14, 1048590, 16, 18, 1049718, 1049902, 1049279, 1049718, 1049656, 1049918, 1049766, 1049892, 1049674, 1049428, 1049681, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state205 : Pass 7 [(4,9),(5,13),(6,3),(7,1)] [8,10,11,12,14,15,0,2] :=
  pass_bank b205 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b206 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049895, 1049901, 1048590, 13, 15, 1049718, 11, 1049279, 1049571, 1049812, 1049718, 1049428, 1049681, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state206 : Pass 7 [(4,9),(5,13),(6,3),(7,2)] [8,10,11,12,14,15,0,1] :=
  pass_bank b206 valid_words (fuel:=5) (by decide +kernel)
private def b209 : Bank := ⟨words,covers,#[
  1049130]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state209 : Pass 7 [(4,9),(5,14),(6,10),(7,11)] [8,12,13,15,0,1,2,3] :=
  pass_bank b209 valid_words (fuel:=5) (by decide +kernel)
private def b210 : Bank := ⟨words,covers,#[
  1, 1049715, 1048743, 1048590, 8, 14, 20, 26, 1049922, 1049923, 12, 1049730, 1049926, 1049931, 1049922, 1049923, 1049933, 18, 1049926, 1049936, 1049922, 24, 1049933, 1049739,
  1048612, 1049940, 1049922, 1049730, 30, 1049739, 1048612, 1049942]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state210 : Pass 7 [(4,9),(5,14),(6,10),(7,12)] [8,11,13,15,0,1,2,3] :=
  pass_bank b210 valid_words (fuel:=5) (by decide +kernel)
private def b211 : Bank := ⟨words,covers,#[
  1049559]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state211 : Pass 7 [(4,9),(5,14),(6,10),(7,13)] [8,11,12,15,0,1,2,3] :=
  pass_bank b211 valid_words (fuel:=5) (by decide +kernel)
private def b213 : Bank := ⟨words,covers,#[
  1, 5, 8, 11, 14, 8, 8, 8, 11, 11, 11, 14, 14, 14, 17, 17, 17]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state213 : Pass 7 [(4,9),(5,14),(6,10),(7,15),(8,11)] [12,13,0,1,2,3] :=
  pass_bank b213 valid_words (fuel:=4) (by decide +kernel)
private def b214 : Bank := ⟨words,covers,#[
  1, 5, 8, 11, 14, 8, 8, 8, 11, 11, 11, 14, 14, 14, 17, 17, 17]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state214 : Pass 7 [(4,9),(5,14),(6,10),(7,15),(8,12)] [11,13,0,1,2,3] :=
  pass_bank b214 valid_words (fuel:=4) (by decide +kernel)
private def b215 : Bank := ⟨words,covers,#[
  1, 5, 8, 11, 14, 8, 8, 8, 11, 11, 11, 14, 14, 14, 17, 17, 17]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state215 : Pass 7 [(4,9),(5,14),(6,10),(7,15),(8,13)] [11,12,0,1,2,3] :=
  pass_bank b215 valid_words (fuel:=4) (by decide +kernel)
private def b216 : Bank := ⟨words,covers,#[
  1, 4, 8, 12, 6, 7, 2097248, 2097249, 10, 11, 2097250, 2097251, 14, 15, 2097252, 2097253]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state216 : Pass 7 [(4,9),(5,14),(6,10),(7,15),(8,0)] [11,12,13,1,2,3] :=
  pass_bank b216 valid_words (fuel:=4) (by decide +kernel)
private def b217 : Bank := ⟨words,covers,#[
  1, 4, 8, 12, 6, 7, 2097254, 2097255, 10, 11, 2097256, 2097257, 14, 15, 2097258, 2097259]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state217 : Pass 7 [(4,9),(5,14),(6,10),(7,15),(8,1)] [11,12,13,0,2,3] :=
  pass_bank b217 valid_words (fuel:=4) (by decide +kernel)
private def b218 : Bank := ⟨words,covers,#[
  1, 4, 8, 12, 6, 7, 2097260, 2097261, 10, 11, 2097262, 2097263, 14, 15, 2097264, 2097265]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state218 : Pass 7 [(4,9),(5,14),(6,10),(7,15),(8,2)] [11,12,13,0,1,3] :=
  pass_bank b218 valid_words (fuel:=4) (by decide +kernel)
private def b219 : Bank := ⟨words,covers,#[
  1, 4, 8, 12, 6, 7, 2097266, 2097267, 10, 11, 2097268, 2097269, 14, 15, 2097270, 2097271]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state219 : Pass 7 [(4,9),(5,14),(6,10),(7,15),(8,3)] [11,12,13,0,1,2] :=
  pass_bank b219 valid_words (fuel:=4) (by decide +kernel)
private def b220 : Bank := ⟨words,covers,#[
  1, 8, 14, 20, 1048590, 1049182, 27, 1049190, 1049571, 1049743, 12, 1049583, 1049575, 1049580, 1049787, 1049593, 18, 1049946, 1049575, 1048779, 1049949, 1048783, 24, 1049181,
  1048788, 1049926, 1048794, 1049922, 1049593, 1049181]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state220 : Pass 7 [(4,9),(5,14),(6,10),(7,0)] [8,11,12,13,15,1,2,3] :=
  pass_bank b220 valid_words (fuel:=5) (by decide +kernel)
private def b221 : Bank := ⟨words,covers,#[
  1, 8, 14, 20, 1048590, 1049182, 1049195, 27, 1049571, 1049743, 1049597, 12, 1049575, 1049600, 1049787, 1049593, 1049951, 18, 1049575, 1048799, 1049949, 1048783, 1048805, 24,
  1048788, 1049926, 1048808, 1049922, 1049593, 1049192]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state221 : Pass 7 [(4,9),(5,14),(6,10),(7,1)] [8,11,12,13,15,0,2,3] :=
  pass_bank b221 valid_words (fuel:=5) (by decide +kernel)
private def b222 : Bank := ⟨words,covers,#[
  1, 8, 14, 20, 1048590, 27, 1049195, 1049079, 1049571, 12, 1049597, 1049610, 1049600, 1049955, 1049787, 18, 1049951, 1049610, 1048799, 1048926, 1049949, 24, 1048805, 1049205,
  1048788, 1048808, 1048929, 1049922, 1049192, 1049205]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state222 : Pass 7 [(4,9),(5,14),(6,10),(7,2)] [8,11,12,13,15,0,1,3] :=
  pass_bank b222 valid_words (fuel:=5) (by decide +kernel)
private def b223 : Bank := ⟨words,covers,#[
  1, 8, 14, 20, 1048590, 1049190, 27, 1049079, 1049571, 1049583, 12, 1049610, 1049580, 1049955, 1049787, 1049946, 18, 1049610, 1048779, 1048926, 1049949, 1049181, 24, 1049205,
  1048788, 1048794, 1048929, 1049922, 1049181, 1049205]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state223 : Pass 7 [(4,9),(5,14),(6,10),(7,3)] [8,11,12,13,15,0,1,2] :=
  pass_bank b223 valid_words (fuel:=5) (by decide +kernel)
private def b225 : Bank := ⟨words,covers,#[
  1049613]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state225 : Pass 7 [(4,9),(5,14),(6,11),(7,10)] [8,12,13,15,0,1,2,3] :=
  pass_bank b225 valid_words (fuel:=5) (by decide +kernel)
private def b226 : Bank := ⟨words,covers,#[
  1049616]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state226 : Pass 7 [(4,9),(5,14),(6,11),(7,12)] [8,10,13,15,0,1,2,3] :=
  pass_bank b226 valid_words (fuel:=5) (by decide +kernel)
private def b227 : Bank := ⟨words,covers,#[
  1, 1048626, 1048824, 1048590, 8, 14, 20, 26, 1049956, 11, 1048647, 1049961, 1049962, 1049094, 1049956, 1049966, 17, 1049961, 1049962, 1049969, 23, 1049966, 1048662, 1049961,
  1048612, 1049973, 1048647, 29, 1048662, 1049961, 1048612, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state227 : Pass 7 [(4,9),(5,14),(6,11),(7,13)] [8,10,12,15,0,1,2,3] :=
  pass_bank b227 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b228 : Bank := ⟨words,covers,#[
  1, 1048626, 1049631, 8, 24, 30, 36, 42, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1049655, 1049974, 28, 1049643, 1049977, 1049640, 1049655, 1049974, 1049645, 34, 1049977, 1049648, 1049655, 40, 1049645, 1048662, 1049648, 1049685, 1049655, 1049643, 46, 1048662, 1049640, 1049685]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state228 : Pass 7 [(4,9),(5,14),(6,11),(7,15)] [8,10,12,13,0,1,2,3] :=
  pass_bank b228 valid_words (fuel:=5) (by decide +kernel)
private def b229 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 23, 26, 1048773, 1049665, 12, 1049664, 1049980, 1048779, 1049956, 17, 1049664, 1048788, 1049983, 1048794, 1049956, 1048682, 1049664, 1049655,
  1049665, 1049664, 1049655, 1049665, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state229 : Pass 7 [(4,9),(5,14),(6,11),(7,0)] [8,10,12,13,15,1,2,3] :=
  pass_bank b229 valid_words (fuel:=5) (by decide +kernel)
private def b230 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 23, 26, 1048773, 1049665, 1049678, 12, 1049980, 1048799, 1049956, 1048805, 17, 1048788, 1049983, 1048808, 1049956, 1049678, 1048647, 1049966,
  1049665, 1048662, 1049655, 1049665, 1049678]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state230 : Pass 7 [(4,9),(5,14),(6,11),(7,1)] [8,10,12,13,15,0,2,3] :=
  pass_bank b230 valid_words (fuel:=5) (by decide +kernel)
private def b231 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 23, 26, 1048773, 12, 1049678, 1049610, 1049683, 1048803, 17, 1048805, 1049688, 1048788, 1048808, 1049988, 1049655, 1048714, 1048647, 1049966,
  1048714, 1049688, 1049655, 1048647, 1049678]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state231 : Pass 7 [(4,9),(5,14),(6,11),(7,2)] [8,10,12,13,15,0,1,3] :=
  pass_bank b231 valid_words (fuel:=5) (by decide +kernel)
private def b232 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 23, 26, 1048773, 1049664, 12, 1049610, 1049683, 1049639, 1049664, 17, 1049688, 1048788, 1048794, 1049988, 1049655, 1048714, 1049688, 1049655,
  1048714, 1048682, 1049655, 1049664, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state232 : Pass 7 [(4,9),(5,14),(6,11),(7,3)] [8,10,12,13,15,0,1,2] :=
  pass_bank b232 valid_words (fuel:=5) (by decide +kernel)
private def b234 : Bank := ⟨words,covers,#[
  1, 1049217, 1049991, 1048590, 8, 14, 20, 26, 1049961, 1049992, 12, 1050000, 1049956, 1049997, 1049961, 1049992, 1050002, 18, 1049956, 1050005, 1049961, 24, 1050002, 1049235,
  1048612, 1050009, 1049961, 1050000, 30, 1049235, 1048612, 1048595]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state234 : Pass 7 [(4,9),(5,14),(6,12),(7,10)] [8,11,13,15,0,1,2,3] :=
  pass_bank b234 valid_words (fuel:=5) (by decide +kernel)
private def b235 : Bank := ⟨words,covers,#[
  1050012]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state235 : Pass 7 [(4,9),(5,14),(6,12),(7,11)] [8,10,13,15,0,1,2,3] :=
  pass_bank b235 valid_words (fuel:=5) (by decide +kernel)
private def b236 : Bank := ⟨words,covers,#[
  1050015]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state236 : Pass 7 [(4,9),(5,14),(6,12),(7,13)] [8,10,11,15,0,1,2,3] :=
  pass_bank b236 valid_words (fuel:=5) (by decide +kernel)
private def b237 : Bank := ⟨words,covers,#[
  1, 1048626, 1050018, 8, 24, 30, 36, 42, 12, 15, 18, 21, 15, 15, 15, 18, 18, 18, 21, 21, 21, 24, 24, 24,
  1049718, 1049974, 28, 1048647, 1050019, 1049808, 1049718, 1049974, 1050023, 34, 1050019, 1049735, 1049718, 40, 1050023, 1048662, 1049735, 1049685, 1049718, 1048647, 46, 1048662, 1049808, 1049685]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state237 : Pass 7 [(4,9),(5,14),(6,12),(7,15)] [8,10,11,13,0,1,2,3] :=
  pass_bank b237 valid_words (fuel:=5) (by decide +kernel)
private def b238 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 25, 28, 1049718, 1049992, 12, 1049256, 1049248, 1050027, 1049956, 17, 1049997, 1049961, 1050028, 1050033, 1049956, 1048682, 23, 1050034,
  1050037, 1049718, 1048682, 1048662, 1049718, 31, 1048662, 1049961, 1050037]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state238 : Pass 7 [(4,9),(5,14),(6,12),(7,0)] [8,10,11,13,15,1,2,3] :=
  pass_bank b238 valid_words (fuel:=5) (by decide +kernel)
private def b239 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 25, 30, 1049718, 1049992, 1049279, 12, 1049248, 1049282, 1049956, 1050005, 17, 1049961, 1050028, 1050041, 1049956, 23, 1048647, 1050034,
  1050037, 1050005, 28, 1048662, 1050044, 1050037, 1049718, 1048647, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state239 : Pass 7 [(4,9),(5,14),(6,12),(7,1)] [8,10,11,13,15,0,2,3] :=
  pass_bank b239 valid_words (fuel:=5) (by decide +kernel)
private def b240 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 23, 28, 1049718, 12, 1049279, 1049610, 1049683, 1049736, 17, 1050005, 1050048, 1049961, 1050041, 1049988, 1049718, 1048714, 1048647, 1050005,
  1048714, 26, 1050044, 1050037, 1049718, 1048647, 31, 1049961, 1050037]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state240 : Pass 7 [(4,9),(5,14),(6,12),(7,2)] [8,10,11,13,15,0,1,3] :=
  pass_bank b240 valid_words (fuel:=5) (by decide +kernel)
private def b241 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 1048590, 20, 25, 28, 1049718, 1049256, 12, 1049610, 1049683, 1049807, 1049997, 17, 1050048, 1049961, 1050033, 1049988, 1049718, 1048714, 23, 1049961,
  1050037, 1049718, 1048714, 1048682, 1049718, 31, 1048682, 1049961, 1050037]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state241 : Pass 7 [(4,9),(5,14),(6,12),(7,3)] [8,10,11,13,15,0,1,2] :=
  pass_bank b241 valid_words (fuel:=5) (by decide +kernel)
private def b242 : Bank := ⟨words,covers,#[
  1050051]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state242 : Pass 7 [(4,9),(5,14),(6,13)] [7,8,10,11,12,15,0,1,2,3] :=
  pass_bank b242 valid_words (fuel:=6) (by decide +kernel)
private def b243 : Bank := ⟨words,covers,#[
  1050054]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state243 : Pass 7 [(4,9),(5,14),(6,15)] [7,8,10,11,12,13,0,1,2,3] :=
  pass_bank b243 valid_words (fuel:=6) (by decide +kernel)
private def b245 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 1050063, 1048590, 1049347, 14, 1048956, 1049787, 1049923, 12, 1050060, 1049575, 1050057, 17, 1049755, 1049346, 1050064, 1050069]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state245 : Pass 7 [(4,9),(5,14),(6,0),(7,10)] [8,11,12,13,15,1,2,3] :=
  pass_bank b245 valid_words (fuel:=5) (by decide +kernel)
private def b246 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 1048783, 11, 1048944, 1048788, 1049962, 1050072, 1050073, 1048682, 1049358, 1049718, 1049767, 1049358, 1049718, 1049767, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state246 : Pass 7 [(4,9),(5,14),(6,0),(7,11)] [8,10,12,13,15,1,2,3] :=
  pass_bank b246 valid_words (fuel:=5) (by decide +kernel)
private def b247 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 1048590, 8, 13, 16, 1050076, 1048682, 11, 1050079, 1050082, 1049718, 1048682, 1048662, 1049718, 19, 1048662, 1050085, 1050082]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state247 : Pass 7 [(4,9),(5,14),(6,0),(7,12)] [8,10,11,13,15,1,2,3] :=
  pass_bank b247 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b248 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048590, 1050088, 14, 1050093, 1049575, 11, 1049580, 1049571, 1049248, 1049373, 1049575, 1049802]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state248 : Pass 7 [(4,9),(5,14),(6,0),(7,13)] [8,10,11,12,15,1,2,3] :=
  pass_bank b248 valid_words (fuel:=5) (by decide +kernel)
private def b249 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 18, 28, 1050094, 43, 1049001, 1049718, 12, 14, 16, 1050056, 1049808, 1050019, 1049808, 1050019, 1049793, 1048773, 22, 24, 26, 1049789, 1049118,
  1048867, 1049118, 1048867, 1049793, 31, 35, 39, 33, 34, 2097272, 2097273, 37, 38, 2097274, 2097275, 41, 42, 2097276, 2097277, 1049718, 1050023, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state249 : Pass 7 [(4,9),(5,14),(6,0),(7,15)] [8,10,11,12,13,1,2,3] :=
  pass_bank b249 valid_words (fuel:=5) (by decide +kernel)
private def b250 : Bank := ⟨words,covers,#[
  1, 1049347, 8, 13, 1050100, 1050103, 20, 22, 1049575, 1049279, 11, 1050097, 1050082, 1049575, 16, 18, 1050097, 1050082, 1050097, 1050082, 1049575, 1049428, 1049575, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state250 : Pass 7 [(4,9),(5,14),(6,0),(7,1)] [8,10,11,12,13,15,2,3] :=
  pass_bank b250 valid_words (fuel:=5) (by decide +kernel)
private def b251 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 18, 1048590, 20, 22, 1049718, 1049279, 1049289, 1048773, 14, 16, 1048924, 1050082, 1049787, 1050082, 1049966, 1050108, 1049966, 1049428, 1049718, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state251 : Pass 7 [(4,9),(5,14),(6,0),(7,2)] [8,10,11,12,13,15,1,3] :=
  pass_bank b251 valid_words (fuel:=5) (by decide +kernel)
private def b252 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 13, 1050111, 1048590, 20, 22, 1049718, 11, 1049289, 1049571, 1050082, 1048773, 16, 18, 1048924, 1050082, 1049787, 1050082, 1049718, 1049428, 1049718, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state252 : Pass 7 [(4,9),(5,14),(6,0),(7,3)] [8,10,11,12,13,15,1,2] :=
  pass_bank b252 valid_words (fuel:=5) (by decide +kernel)
private def b254 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 1050063, 1048590, 1049347, 1049036, 14, 1049787, 1049923, 1049933, 12, 1049575, 1049861, 17, 1049755, 1049834, 1050064, 1050113]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state254 : Pass 7 [(4,9),(5,14),(6,1),(7,10)] [8,11,12,13,15,0,2,3] :=
  pass_bank b254 valid_words (fuel:=5) (by decide +kernel)
private def b255 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 1048783, 1048805, 11, 1048788, 1049962, 1050116, 1050073, 1049840, 1048647, 1050119, 1049767, 1048662, 1049718, 1049767, 1049840]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state255 : Pass 7 [(4,9),(5,14),(6,1),(7,11)] [8,10,12,13,15,0,2,3] :=
  pass_bank b255 valid_words (fuel:=5) (by decide +kernel)
private def b256 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 1048590, 8, 13, 18, 1050076, 11, 1048647, 1050079, 1050082, 1050122, 16, 1048662, 1050085, 1050082, 1049718, 1048647, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state256 : Pass 7 [(4,9),(5,14),(6,1),(7,12)] [8,10,11,13,15,0,2,3] :=
  pass_bank b256 valid_words (fuel:=5) (by decide +kernel)
private def b257 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048590, 1050088, 1050125, 14, 1049575, 1049600, 11, 1049571, 1049248, 1049282, 1049575, 1049861]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state257 : Pass 7 [(4,9),(5,14),(6,1),(7,13)] [8,10,11,12,15,0,2,3] :=
  pass_bank b257 valid_words (fuel:=5) (by decide +kernel)
private def b258 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 18, 28, 1050094, 1049054, 43, 1049718, 12, 14, 16, 1049735, 1049865, 1050019, 1049793, 1050019, 1049735, 1048773, 22, 24, 26, 1048802, 1049856,
  1048867, 1049793, 1048867, 1048802, 31, 35, 39, 33, 34, 2097278, 2097279, 37, 38, 2097280, 2097281, 41, 42, 2097282, 2097283, 1049718, 1048647, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state258 : Pass 7 [(4,9),(5,14),(6,1),(7,15)] [8,10,11,12,13,0,2,3] :=
  pass_bank b258 valid_words (fuel:=5) (by decide +kernel)
private def b259 : Bank := ⟨words,covers,#[
  1, 1049347, 8, 13, 1050100, 1050103, 20, 22, 1049575, 11, 1049256, 1050097, 1050082, 1049575, 16, 18, 1050097, 1050082, 1050097, 1050082, 1049575, 1049428, 1049575, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state259 : Pass 7 [(4,9),(5,14),(6,1),(7,0)] [8,10,11,12,13,15,2,3] :=
  pass_bank b259 valid_words (fuel:=5) (by decide +kernel)
private def b260 : Bank := ⟨words,covers,#[
  1, 1049036, 8, 13, 1050131, 1050134, 20, 22, 1049600, 11, 1049289, 1050128, 1050082, 1049861, 16, 18, 1048924, 1050082, 1050128, 1050082, 1049861, 1049428, 1049861, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state260 : Pass 7 [(4,9),(5,14),(6,1),(7,2)] [8,10,11,12,13,15,0,3] :=
  pass_bank b260 valid_words (fuel:=5) (by decide +kernel)
private def b261 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 18, 1048590, 20, 22, 1049718, 1049256, 1049289, 1048773, 14, 16, 1048924, 1050082, 1048778, 1050082, 1050138, 1050108, 1049718, 1049428, 1049718, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state261 : Pass 7 [(4,9),(5,14),(6,1),(7,3)] [8,10,11,12,13,15,0,2] :=
  pass_bank b261 valid_words (fuel:=5) (by decide +kernel)
private def b263 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 1050063, 1048590, 14, 1049036, 1049079, 1049787, 12, 1049933, 1049496, 1050139, 1050144, 17, 1049878, 1049229, 1050145, 1049862]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state263 : Pass 7 [(4,9),(5,14),(6,2),(7,10)] [8,11,12,13,15,0,1,3] :=
  pass_bank b263 valid_words (fuel:=5) (by decide +kernel)
private def b264 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 11, 1048805, 1049508, 1048788, 1050139, 1050150, 1049718, 1049884, 1048647, 1050119, 1049884, 1049508, 1049718, 1048647, 1049840]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state264 : Pass 7 [(4,9),(5,14),(6,2),(7,11)] [8,10,12,13,15,0,1,3] :=
  pass_bank b264 valid_words (fuel:=5) (by decide +kernel)
private def b265 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 1048590, 8, 11, 16, 1049718, 1048714, 1048647, 1050122, 1048714, 14, 1049735, 1050082, 1049718, 1048647, 19, 1048754, 1050082]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state265 : Pass 7 [(4,9),(5,14),(6,2),(7,12)] [8,10,11,13,15,0,1,3] :=
  pass_bank b265 valid_words (fuel:=5) (by decide +kernel)
private def b266 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048590, 14, 1050125, 1050153, 11, 1049600, 1049955, 1049571, 1050139, 1049865, 1049956, 1048647]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state266 : Pass 7 [(4,9),(5,14),(6,2),(7,13)] [8,10,11,12,15,0,1,3] :=
  pass_bank b266 valid_words (fuel:=5) (by decide +kernel)
private def b267 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 18, 28, 43, 1049054, 1048938, 1049718, 12, 14, 16, 1050145, 1049865, 1050145, 1049685, 1049865, 1049735, 1048773, 22, 24, 26, 1050154, 1049856,
  1050154, 1050159, 1049856, 1048802, 31, 35, 39, 33, 34, 2097284, 2097285, 37, 38, 2097286, 2097287, 41, 42, 2097288, 2097289, 1049718, 1049974, 1048647]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state267 : Pass 7 [(4,9),(5,14),(6,2),(7,15)] [8,10,11,12,13,0,1,3] :=
  pass_bank b267 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b268 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 18, 1048590, 20, 22, 1049718, 1049902, 1049256, 1048773, 14, 16, 1050145, 1050082, 1049787, 1050082, 1049956, 1050138, 1049956, 1049428, 1049718, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state268 : Pass 7 [(4,9),(5,14),(6,2),(7,0)] [8,10,11,12,13,15,1,3] :=
  pass_bank b268 valid_words (fuel:=5) (by decide +kernel)
private def b269 : Bank := ⟨words,covers,#[
  1, 1049036, 8, 13, 1050131, 1050134, 20, 22, 1049600, 1049902, 11, 1050128, 1050082, 1049861, 16, 18, 1050145, 1050082, 1050128, 1050082, 1049956, 1049428, 1049861, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state269 : Pass 7 [(4,9),(5,14),(6,2),(7,1)] [8,10,11,12,13,15,0,3] :=
  pass_bank b269 valid_words (fuel:=5) (by decide +kernel)
private def b270 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 13, 1050153, 1048590, 20, 22, 1049718, 1049256, 11, 1049571, 1050082, 1048773, 16, 18, 1049787, 1050082, 1048778, 1050082, 1049718, 1049428, 1049718, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state270 : Pass 7 [(4,9),(5,14),(6,2),(7,3)] [8,10,11,12,13,15,0,1] :=
  pass_bank b270 valid_words (fuel:=5) (by decide +kernel)
private def b272 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 1050063, 1048590, 1048956, 14, 1049079, 1049787, 1050060, 12, 1049496, 1050139, 1050161, 17, 1049878, 1049915, 1050145, 1050056]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state272 : Pass 7 [(4,9),(5,14),(6,3),(7,10)] [8,11,12,13,15,0,1,2] :=
  pass_bank b272 valid_words (fuel:=5) (by decide +kernel)
private def b273 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 1048944, 11, 1049508, 1048788, 1050139, 1050164, 1049718, 1049884, 1049508, 1049718, 1049884, 1048682, 1049718, 1049358, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state273 : Pass 7 [(4,9),(5,14),(6,3),(7,11)] [8,10,12,13,15,0,1,2] :=
  pass_bank b273 valid_words (fuel:=5) (by decide +kernel)
private def b274 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 1048590, 8, 13, 16, 1049718, 1048714, 11, 1049808, 1050082, 1049718, 1048714, 1048682, 1049718, 19, 1048682, 1050168, 1050082]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state274 : Pass 7 [(4,9),(5,14),(6,3),(7,12)] [8,10,11,13,15,0,1,2] :=
  pass_bank b274 valid_words (fuel:=5) (by decide +kernel)
private def b275 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048590, 1050093, 14, 1050153, 1049580, 11, 1049955, 1049571, 1050139, 1050161, 1049956, 1049966]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state275 : Pass 7 [(4,9),(5,14),(6,3),(7,13)] [8,10,11,12,15,0,1,2] :=
  pass_bank b275 valid_words (fuel:=5) (by decide +kernel)
private def b276 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 18, 28, 1049001, 43, 1048938, 1049718, 12, 14, 16, 1050145, 1049685, 1050145, 1050056, 1049808, 1050056, 1048773, 22, 24, 26, 1050154, 1050159,
  1050154, 1049789, 1049118, 1049789, 31, 35, 39, 33, 34, 2097290, 2097291, 37, 38, 2097292, 2097293, 41, 42, 2097294, 2097295, 1049718, 1049974, 1050023]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state276 : Pass 7 [(4,9),(5,14),(6,3),(7,15)] [8,10,11,12,13,0,1,2] :=
  pass_bank b276 valid_words (fuel:=5) (by decide +kernel)
private def b277 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 13, 1050111, 1048590, 20, 22, 1049718, 1049902, 11, 1049571, 1050082, 1048773, 16, 18, 1050145, 1050082, 1049787, 1050082, 1049956, 1049428, 1049718, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state277 : Pass 7 [(4,9),(5,14),(6,3),(7,0)] [8,10,11,12,13,15,1,2] :=
  pass_bank b277 valid_words (fuel:=5) (by decide +kernel)
private def b278 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 18, 1048590, 20, 22, 1049718, 1049902, 1049279, 1048773, 14, 16, 1050145, 1050082, 1050056, 1050082, 1049956, 1049966, 1049956, 1049428, 1049966, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state278 : Pass 7 [(4,9),(5,14),(6,3),(7,1)] [8,10,11,12,13,15,0,2] :=
  pass_bank b278 valid_words (fuel:=5) (by decide +kernel)
private def b279 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 13, 1050153, 1048590, 20, 22, 1049718, 11, 1049279, 1049571, 1050082, 1048773, 16, 18, 1049787, 1050082, 1050056, 1050082, 1049718, 1049428, 1049966, 1049428]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state279 : Pass 7 [(4,9),(5,14),(6,3),(7,2)] [8,10,11,12,13,15,0,1] :=
  pass_bank b279 valid_words (fuel:=5) (by decide +kernel)
private def b280 : Bank := ⟨words,covers,#[
  1050171]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state280 : Pass 7 [(4,9),(5,15)] [6,7,8,10,11,12,13,14,0,1,2,3] :=
  pass_bank b280 valid_words (fuel:=7) (by decide +kernel)
private def b283 : Bank := ⟨words,covers,#[
  1049130]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state283 : Pass 7 [(4,9),(5,0),(6,10),(7,11)] [8,12,13,14,15,1,2,3] :=
  pass_bank b283 valid_words (fuel:=5) (by decide +kernel)
private def b284 : Bank := ⟨words,covers,#[
  1, 1049715, 1048743, 8, 1048590, 1050175, 14, 1050186, 1049775, 1048939, 12, 1050174, 1049770, 1049766, 18, 20, 1048939, 1050174, 1048612, 1050180, 1049770, 1050183]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state284 : Pass 7 [(4,9),(5,0),(6,10),(7,12)] [8,11,13,14,15,1,2,3] :=
  pass_bank b284 valid_words (fuel:=5) (by decide +kernel)
private def b285 : Bank := ⟨words,covers,#[
  1, 8, 1048824, 1048827, 1048590, 1050175, 18, 1050186, 1049571, 12, 14, 16, 1050188, 1049580, 1049575, 1049580, 1049575, 1050192, 1049133, 22, 1050193, 1050174, 1048849, 1048608]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state285 : Pass 7 [(4,9),(5,0),(6,10),(7,13)] [8,11,12,14,15,1,2,3] :=
  pass_bank b285 valid_words (fuel:=5) (by decide +kernel)
private def b286 : Bank := ⟨words,covers,#[
  1, 8, 18, 1048989, 1048590, 1050175, 24, 1050186, 1049571, 12, 14, 16, 1050188, 1049580, 1049575, 1049580, 1049575, 1050198, 1049787, 1048978, 22, 1048986, 1049575, 1049796,
  1049145, 1050193, 1050174]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state286 : Pass 7 [(4,9),(5,0),(6,10),(7,14)] [8,11,12,13,15,1,2,3] :=
  pass_bank b286 valid_words (fuel:=5) (by decide +kernel)
private def b287 : Bank := ⟨words,covers,#[
  1, 8, 23, 29, 1048632, 1050202, 35, 1050186, 11, 15, 19, 13, 14, 2097296, 2097297, 17, 18, 2097298, 2097299, 21, 22, 2097300, 2097301, 1050201,
  1048993, 27, 1048986, 1049170, 1049796, 1049145, 1048993, 33, 1050174, 1049170, 1049151, 1049145, 1048993, 1050174]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state287 : Pass 7 [(4,9),(5,0),(6,10),(7,15)] [8,11,12,13,14,1,2,3] :=
  pass_bank b287 valid_words (fuel:=5) (by decide +kernel)
private def b288 : Bank := ⟨words,covers,#[
  1050205]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state288 : Pass 7 [(4,9),(5,0),(6,10),(7,1)] [8,11,12,13,14,15,2,3] :=
  pass_bank b288 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b289 : Bank := ⟨words,covers,#[
  1, 8, 11, 17, 26, 1048590, 1050175, 1050186, 1049571, 1049597, 1049610, 15, 1049787, 1048978, 1048986, 1049821, 1049796, 21, 24, 1050193, 1050174, 1048788, 1049206, 1049151,
  1048615, 1048908, 29, 1050193, 1050174, 1048615, 1048914]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state289 : Pass 7 [(4,9),(5,0),(6,10),(7,2)] [8,11,12,13,14,15,1,3] :=
  pass_bank b289 valid_words (fuel:=5) (by decide +kernel)
private def b290 : Bank := ⟨words,covers,#[
  1050210]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state290 : Pass 7 [(4,9),(5,0),(6,10),(7,3)] [8,11,12,13,14,15,1,2] :=
  pass_bank b290 valid_words (fuel:=5) (by decide +kernel)
private def b292 : Bank := ⟨words,covers,#[
  1049613]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state292 : Pass 7 [(4,9),(5,0),(6,11),(7,10)] [8,12,13,14,15,1,2,3] :=
  pass_bank b292 valid_words (fuel:=5) (by decide +kernel)
private def b293 : Bank := ⟨words,covers,#[
  1049616]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state293 : Pass 7 [(4,9),(5,0),(6,11),(7,12)] [8,10,13,14,15,1,2,3] :=
  pass_bank b293 valid_words (fuel:=5) (by decide +kernel)
private def b294 : Bank := ⟨words,covers,#[
  1, 1048626, 1048824, 1048827, 1048590, 8, 11, 14, 1050211, 1048682, 1050216, 1050219, 1050220, 1050216, 1050219, 1050220, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state294 : Pass 7 [(4,9),(5,0),(6,11),(7,13)] [8,10,12,14,15,1,2,3] :=
  pass_bank b294 valid_words (fuel:=5) (by decide +kernel)
private def b295 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 14, 17, 20, 1048773, 1050220, 12, 1048986, 1049117, 1050192, 1049617, 1048682, 1050216, 1050219, 1050220, 1050216, 1050219, 1050220, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state295 : Pass 7 [(4,9),(5,0),(6,11),(7,14)] [8,10,12,13,15,1,2,3] :=
  pass_bank b295 valid_words (fuel:=5) (by decide +kernel)
private def b296 : Bank := ⟨words,covers,#[
  1, 1048626, 1049631, 8, 1048632, 1050202, 14, 1050228, 1048872, 1048993, 12, 1050216, 1048876, 1050225, 18, 1049634, 1048993, 1050216, 1048897, 1050225]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state296 : Pass 7 [(4,9),(5,0),(6,11),(7,15)] [8,10,12,13,14,1,2,3] :=
  pass_bank b296 valid_words (fuel:=5) (by decide +kernel)
private def b297 : Bank := ⟨words,covers,#[
  1, 1049002, 1049005, 8, 11, 1048590, 14, 21, 1048783, 1049678, 1050216, 1049011, 1049678, 1050216, 17, 19, 1050235, 1048897, 1050229, 1048795, 1050232, 24, 26, 1050244,
  1048897, 1050238, 1048795, 1050242]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state297 : Pass 7 [(4,9),(5,0),(6,11),(7,1)] [8,10,12,13,14,15,2,3] :=
  pass_bank b297 valid_words (fuel:=5) (by decide +kernel)
private def b298 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 20, 27, 1048773, 12, 1050220, 1048986, 1049683, 1049649, 1048872, 1050220, 1050216, 1048884, 1050220, 1050216, 23, 25, 1050235, 1050247,
  1050229, 1050250, 1050232, 30, 32, 1050244, 1050255, 1050238, 1050255, 1050256]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state298 : Pass 7 [(4,9),(5,0),(6,11),(7,2)] [8,10,12,13,14,15,1,3] :=
  pass_bank b298 valid_words (fuel:=5) (by decide +kernel)
private def b299 : Bank := ⟨words,covers,#[
  1, 1048626, 1049028, 8, 11, 1048590, 14, 21, 1048872, 1050220, 1049688, 1048884, 1050220, 1049688, 17, 19, 1050262, 1050247, 1050259, 1050250, 1050259, 24, 26, 1050262,
  1048902, 1050259, 1048902, 1050259]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state299 : Pass 7 [(4,9),(5,0),(6,11),(7,3)] [8,10,12,13,14,15,1,2] :=
  pass_bank b299 valid_words (fuel:=5) (by decide +kernel)
private def b301 : Bank := ⟨words,covers,#[
  1, 1049217, 1049991, 8, 1048590, 1050271, 14, 1050276, 1049340, 1048939, 12, 1050270, 1049341, 1050267, 18, 20, 1048939, 1050270, 1048612, 1050267, 1049341, 1050267]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state301 : Pass 7 [(4,9),(5,0),(6,12),(7,10)] [8,11,13,14,15,1,2,3] :=
  pass_bank b301 valid_words (fuel:=5) (by decide +kernel)
private def b302 : Bank := ⟨words,covers,#[
  1050012]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state302 : Pass 7 [(4,9),(5,0),(6,12),(7,11)] [8,10,13,14,15,1,2,3] :=
  pass_bank b302 valid_words (fuel:=5) (by decide +kernel)
private def b303 : Bank := ⟨words,covers,#[
  1050015]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state303 : Pass 7 [(4,9),(5,0),(6,12),(7,13)] [8,10,11,14,15,1,2,3] :=
  pass_bank b303 valid_words (fuel:=5) (by decide +kernel)
private def b304 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 14, 17, 23, 1049367, 1050220, 12, 1050279, 1049248, 1049373, 1049617, 1048682, 1050282, 20, 1050220, 1050282, 1049622, 1048612, 1050270, 1050285,
  1050220, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state304 : Pass 7 [(4,9),(5,0),(6,12),(7,14)] [8,10,11,13,15,1,2,3] :=
  pass_bank b304 valid_words (fuel:=5) (by decide +kernel)
private def b305 : Bank := ⟨words,covers,#[
  1, 1048626, 1050018, 8, 1048632, 1050202, 15, 1050228, 1048872, 1050220, 12, 1050285, 1050288, 1048876, 1050270, 19, 22, 1050220, 1050282, 1050288, 1048897, 1050270, 1048876, 1050270]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state305 : Pass 7 [(4,9),(5,0),(6,12),(7,15)] [8,10,11,13,14,1,2,3] :=
  pass_bank b305 valid_words (fuel:=5) (by decide +kernel)
private def b306 : Bank := ⟨words,covers,#[
  1, 1048626, 1049413, 1049416, 8, 1048590, 13, 18, 1049419, 11, 1050282, 1048876, 1049008, 1049419, 16, 1050235, 1049422, 1050289, 1049419, 21, 1050244, 1049422, 1050041]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state306 : Pass 7 [(4,9),(5,0),(6,12),(7,1)] [8,10,11,13,14,15,2,3] :=
  pass_bank b306 valid_words (fuel:=5) (by decide +kernel)
private def b307 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 16, 19, 1048590, 22, 27, 12, 14, 1050220, 1050279, 1049683, 1049736, 1049683, 1049436, 1048872, 1050220, 1050285, 1048884, 1050220, 1050282, 1050292, 25,
  1050235, 1050295, 1050289, 1050285, 30, 1050244, 1050300, 1050301]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state307 : Pass 7 [(4,9),(5,0),(6,12),(7,2)] [8,10,11,13,14,15,1,3] :=
  pass_bank b307 valid_words (fuel:=5) (by decide +kernel)
private def b308 : Bank := ⟨words,covers,#[
  1, 1048626, 1049448, 1049451, 8, 1048590, 13, 18, 1048884, 1050220, 11, 1050306, 1049008, 1050292, 16, 1048682, 1050295, 1050307, 1050312, 21, 1050220, 1048902, 1050307]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state308 : Pass 7 [(4,9),(5,0),(6,12),(7,3)] [8,10,11,13,14,15,1,2] :=
  pass_bank b308 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b310 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 1048587, 1048590, 1050271, 19, 1050276, 1050315, 1049787, 13, 15, 17, 1050317, 1050321, 1049575, 1050321, 1049575, 1050192, 1050315, 23, 1049915, 1049235, 1049341,
  1050324]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state310 : Pass 7 [(4,9),(5,0),(6,13),(7,10)] [8,11,12,14,15,1,2,3] :=
  pass_bank b310 valid_words (fuel:=5) (by decide +kernel)
private def b311 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 1050220, 11, 1049766, 1049763, 1048672, 1048959, 1050325, 1048682, 1050282, 1050315, 1050220, 1050282, 1050315, 1050220, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state311 : Pass 7 [(4,9),(5,0),(6,13),(7,11)] [8,10,12,14,15,1,2,3] :=
  pass_bank b311 valid_words (fuel:=5) (by decide +kernel)
private def b312 : Bank := ⟨words,covers,#[
  1048620]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state312 : Pass 7 [(4,9),(5,0),(6,13),(7,12)] [8,10,11,14,15,1,2,3] :=
  pass_bank b312 valid_words (fuel:=5) (by decide +kernel)
private def b313 : Bank := ⟨words,covers,#[
  1048623]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state313 : Pass 7 [(4,9),(5,0),(6,13),(7,14)] [8,10,11,12,15,1,2,3] :=
  pass_bank b313 valid_words (fuel:=5) (by decide +kernel)
private def b314 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048629, 1048632, 1050202, 14, 1050228, 1049397, 1048636, 12, 1050282, 1049401, 1050324, 17, 1050220, 1050282, 1048702, 1048653]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state314 : Pass 7 [(4,9),(5,0),(6,13),(7,15)] [8,10,11,12,14,1,2,3] :=
  pass_bank b314 valid_words (fuel:=5) (by decide +kernel)
private def b315 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049815, 1049818, 1048590, 11, 13, 1049575, 1049279, 1050282, 1049575, 1050235, 1049575, 1050244]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state315 : Pass 7 [(4,9),(5,0),(6,13),(7,1)] [8,10,11,12,14,15,2,3] :=
  pass_bank b315 valid_words (fuel:=5) (by decide +kernel)
private def b316 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 20, 1048590, 22, 24, 11, 1050220, 1050282, 1049571, 1049431, 1049436, 17, 1050220, 1049796, 1049787, 1048702, 1048653, 1050220, 1049766, 1050325, 1050235,
  1050330, 1050244]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state316 : Pass 7 [(4,9),(5,0),(6,13),(7,2)] [8,10,11,12,14,15,1,3] :=
  pass_bank b316 valid_words (fuel:=5) (by decide +kernel)
private def b317 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049829, 1049832, 1048590, 11, 13, 1049580, 1050220, 1049289, 1050325, 1048682, 1049802, 1050220]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state317 : Pass 7 [(4,9),(5,0),(6,13),(7,3)] [8,10,11,12,14,15,1,2] :=
  pass_bank b317 valid_words (fuel:=5) (by decide +kernel)
private def b319 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 1048722, 1048590, 1050271, 18, 1050276, 1049787, 12, 14, 16, 1050332, 1050336, 1049575, 1050336, 1049575, 1050339, 1049220, 1049915, 1049235]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state319 : Pass 7 [(4,9),(5,0),(6,14),(7,10)] [8,11,12,13,15,1,2,3] :=
  pass_bank b319 valid_words (fuel:=5) (by decide +kernel)
private def b320 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 1050220, 11, 1048944, 1048788, 1050164, 1050192, 1050340, 1048682, 1050282, 1049238, 1050220, 1050282, 1049238, 1050220, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state320 : Pass 7 [(4,9),(5,0),(6,14),(7,11)] [8,10,12,13,15,1,2,3] :=
  pass_bank b320 valid_words (fuel:=5) (by decide +kernel)
private def b321 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 1048590, 8, 11, 17, 1049719, 1048682, 1050282, 14, 1050220, 1050282, 1049724, 1048612, 1050345, 1050348, 1050220, 1048662]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state321 : Pass 7 [(4,9),(5,0),(6,14),(7,12)] [8,10,11,13,15,1,2,3] :=
  pass_bank b321 valid_words (fuel:=5) (by decide +kernel)
private def b322 : Bank := ⟨words,covers,#[
  1048767]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state322 : Pass 7 [(4,9),(5,0),(6,14),(7,13)] [8,10,11,12,15,1,2,3] :=
  pass_bank b322 valid_words (fuel:=5) (by decide +kernel)
private def b323 : Bank := ⟨words,covers,#[
  1048770]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state323 : Pass 7 [(4,9),(5,0),(6,14),(7,15)] [8,10,11,12,13,1,2,3] :=
  pass_bank b323 valid_words (fuel:=5) (by decide +kernel)
private def b324 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 1050100, 1050103, 16, 18, 1049575, 1049279, 1050282, 1049575, 14, 1050282, 1050097, 1049793, 1049575, 1050235, 1049575, 1050244]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state324 : Pass 7 [(4,9),(5,0),(6,14),(7,1)] [8,10,11,12,13,15,2,3] :=
  pass_bank b324 valid_words (fuel:=5) (by decide +kernel)
private def b325 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 19, 21, 11, 1050220, 1050282, 1049571, 1050349, 1048815, 1048773, 1050220, 1050282, 1050220, 1050348, 1050340, 1050235, 1050348, 1050244]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state325 : Pass 7 [(4,9),(5,0),(6,14),(7,2)] [8,10,11,12,13,15,1,3] :=
  pass_bank b325 valid_words (fuel:=5) (by decide +kernel)
private def b326 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 1050111, 1048590, 16, 18, 1049580, 1050220, 1049289, 1048773, 1050220, 14, 1049787, 1049789, 1050340, 1048682, 1049802, 1050220]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state326 : Pass 7 [(4,9),(5,0),(6,14),(7,3)] [8,10,11,12,13,15,1,2] :=
  pass_bank b326 valid_words (fuel:=5) (by decide +kernel)
private def b328 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 18, 28, 1050271, 43, 1050360, 1049301, 12, 14, 16, 1050353, 1049304, 1049224, 1049304, 1049224, 1050339, 1050357, 22, 24, 26, 1050164, 1049355,
  1049224, 1049355, 1049224, 1050339, 31, 35, 39, 33, 34, 2097302, 2097303, 37, 38, 2097304, 2097305, 41, 42, 2097306, 2097307, 1049301, 1049309, 1049235]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state328 : Pass 7 [(4,9),(5,0),(6,15),(7,10)] [8,11,12,13,14,1,2,3] :=
  pass_bank b328 valid_words (fuel:=5) (by decide +kernel)
private def b329 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 14, 1050367, 20, 1050360, 1048872, 1050361, 12, 1050282, 1048876, 1049355, 1048884, 1050361, 18, 1050366, 1048876, 1048890, 24, 1049301, 1050361, 1050282,
  1048897, 1050372]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state329 : Pass 7 [(4,9),(5,0),(6,15),(7,11)] [8,10,12,13,14,1,2,3] :=
  pass_bank b329 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b330 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 8, 1050367, 14, 1050360, 1048884, 1050220, 12, 1050366, 1048876, 1048890, 18, 21, 1050220, 1050282, 1049724, 1048897, 1048902, 1048876, 1048848]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state330 : Pass 7 [(4,9),(5,0),(6,15),(7,12)] [8,10,11,13,14,1,2,3] :=
  pass_bank b330 valid_words (fuel:=5) (by decide +kernel)
private def b331 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048827, 1050367, 14, 1050360, 1049367, 1050220, 12, 1050189, 1049374, 1049370, 17, 1050220, 1050282, 1050373, 1048848]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state331 : Pass 7 [(4,9),(5,0),(6,15),(7,13)] [8,10,11,12,14,1,2,3] :=
  pass_bank b331 valid_words (fuel:=5) (by decide +kernel)
private def b332 : Bank := ⟨words,covers,#[
  1048860]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state332 : Pass 7 [(4,9),(5,0),(6,15),(7,14)] [8,10,11,12,13,1,2,3] :=
  pass_bank b332 valid_words (fuel:=5) (by decide +kernel)
private def b333 : Bank := ⟨words,covers,#[
  1050376]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state333 : Pass 7 [(4,9),(5,0),(6,15),(7,1)] [8,10,11,12,13,14,2,3] :=
  pass_bank b333 valid_words (fuel:=5) (by decide +kernel)
private def b334 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 16, 22, 25, 1050367, 1050360, 12, 14, 1050220, 1050189, 1050349, 1049370, 1050379, 1049370, 1048773, 20, 1050220, 1050282, 1048924, 1048800, 1048872, 1050220,
  1050282, 1048884, 1050220, 1050366]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state334 : Pass 7 [(4,9),(5,0),(6,15),(7,2)] [8,10,11,12,13,14,1,3] :=
  pass_bank b334 valid_words (fuel:=5) (by decide +kernel)
private def b335 : Bank := ⟨words,covers,#[
  1050384]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state335 : Pass 7 [(4,9),(5,0),(6,15),(7,3)] [8,10,11,12,13,14,1,2] :=
  pass_bank b335 valid_words (fuel:=5) (by decide +kernel)
private def b337 : Bank := ⟨words,covers,#[
  1050205]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state337 : Pass 7 [(4,9),(5,0),(6,1),(7,10)] [8,11,12,13,14,15,2,3] :=
  pass_bank b337 valid_words (fuel:=5) (by decide +kernel)
private def b338 : Bank := ⟨words,covers,#[
  1, 1049002, 1049005, 8, 11, 1050385, 14, 21, 1048783, 1049840, 1050282, 1049011, 1049840, 1050282, 17, 19, 1050388, 1048897, 1050232, 1048795, 1050232, 24, 26, 1050394,
  1048897, 1050391, 1048795, 1050116]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state338 : Pass 7 [(4,9),(5,0),(6,1),(7,11)] [8,10,12,13,14,15,2,3] :=
  pass_bank b338 valid_words (fuel:=5) (by decide +kernel)
private def b339 : Bank := ⟨words,covers,#[
  1, 1050397, 1049413, 1049416, 8, 1050385, 13, 18, 1049419, 11, 1050282, 1048876, 1049008, 1049419, 16, 1050401, 1049422, 1050289, 1049419, 21, 1050394, 1049422, 1050404]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state339 : Pass 7 [(4,9),(5,0),(6,1),(7,12)] [8,10,11,13,14,15,2,3] :=
  pass_bank b339 valid_words (fuel:=5) (by decide +kernel)
private def b340 : Bank := ⟨words,covers,#[
  1, 1050397, 8, 1049815, 1049818, 1050385, 13, 15, 1049575, 11, 1050282, 1049809, 1050407, 1049575, 1050401, 1049575, 1050394]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state340 : Pass 7 [(4,9),(5,0),(6,1),(7,13)] [8,10,11,12,14,15,2,3] :=
  pass_bank b340 valid_words (fuel:=5) (by decide +kernel)
private def b341 : Bank := ⟨words,covers,#[
  1, 1050397, 8, 13, 1050100, 1050103, 18, 20, 1049575, 11, 1050282, 1050097, 1050410, 1049575, 16, 1050282, 1050097, 1050412, 1049575, 1050401, 1049575, 1050394]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state341 : Pass 7 [(4,9),(5,0),(6,1),(7,14)] [8,10,11,12,13,15,2,3] :=
  pass_bank b341 valid_words (fuel:=5) (by decide +kernel)
private def b342 : Bank := ⟨words,covers,#[
  1050376]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state342 : Pass 7 [(4,9),(5,0),(6,1),(7,15)] [8,10,11,12,13,14,2,3] :=
  pass_bank b342 valid_words (fuel:=5) (by decide +kernel)
private def b343 : Bank := ⟨words,covers,#[
  1, 1050397, 8, 15, 20, 22, 1050385, 24, 11, 13, 1050421, 1049824, 1050415, 1050379, 1050418, 1049821, 18, 1050421, 1048924, 1050424, 1050427, 1050421, 1049758, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state343 : Pass 7 [(4,9),(5,0),(6,1),(7,2)] [8,10,11,12,13,14,15,3] :=
  pass_bank b343 valid_words (fuel:=5) (by decide +kernel)
private def b344 : Bank := ⟨words,covers,#[
  1, 1050397, 8, 15, 20, 22, 1050385, 24, 11, 13, 1050421, 1049824, 1050415, 1050379, 1050418, 1049821, 18, 1050421, 1048924, 1050424, 1050427, 1050421, 1049758, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state344 : Pass 7 [(4,9),(5,0),(6,1),(7,3)] [8,10,11,12,13,14,15,2] :=
  pass_bank b344 valid_words (fuel:=5) (by decide +kernel)
private def b346 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 14, 20, 1048590, 1050271, 1050276, 12, 1049787, 1049933, 1049496, 1049497, 1049877, 1050357, 18, 1049834, 1049496, 1049224, 1048608, 1049340, 1049834, 1049496]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state346 : Pass 7 [(4,9),(5,0),(6,2),(7,10)] [8,11,12,13,14,15,1,3] :=
  pass_bank b346 valid_words (fuel:=5) (by decide +kernel)
private def b347 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 11, 1048590, 14, 21, 1048872, 1050220, 1050282, 1048884, 1050220, 1050282, 17, 19, 1050388, 1050430, 1050232, 1050433, 1050232, 24, 26, 1050394,
  1050438, 1050391, 1050438, 1050116]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state347 : Pass 7 [(4,9),(5,0),(6,2),(7,11)] [8,10,12,13,14,15,1,3] :=
  pass_bank b347 valid_words (fuel:=5) (by decide +kernel)
private def b348 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 8, 1048590, 11, 16, 1048884, 1050220, 1050282, 1049719, 14, 1050443, 1050439, 1050289, 1050447, 19, 1050394, 1050450, 1050404]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state348 : Pass 7 [(4,9),(5,0),(6,2),(7,12)] [8,10,11,13,14,15,1,3] :=
  pass_bank b348 valid_words (fuel:=5) (by decide +kernel)
private def b349 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048827, 1048590, 11, 13, 1049367, 1050220, 1050282, 1050211, 1050443, 1050453, 1050394]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state349 : Pass 7 [(4,9),(5,0),(6,2),(7,13)] [8,10,11,12,14,15,1,3] :=
  pass_bank b349 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b350 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 1048989, 1048590, 14, 16, 1049367, 1050220, 1050282, 1048773, 1050220, 1050282, 1049617, 1050443, 1050456, 1050394]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state350 : Pass 7 [(4,9),(5,0),(6,2),(7,14)] [8,10,11,12,13,15,1,3] :=
  pass_bank b350 valid_words (fuel:=5) (by decide +kernel)
private def b351 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 20, 1048632, 1050202, 1050228, 12, 1049397, 1048636, 1050282, 1049104, 1050372, 1048773, 18, 1050220, 1050282, 1050154, 1050459, 1048872, 1050220, 1050282]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state351 : Pass 7 [(4,9),(5,0),(6,2),(7,15)] [8,10,11,12,13,14,1,3] :=
  pass_bank b351 valid_words (fuel:=5) (by decide +kernel)
private def b352 : Bank := ⟨words,covers,#[
  1, 1049036, 8, 15, 20, 22, 1049054, 24, 11, 13, 1050421, 1049735, 1050415, 1050461, 1050418, 1050122, 18, 1050421, 1050464, 1050424, 1048607, 1050421, 1048607, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state352 : Pass 7 [(4,9),(5,0),(6,2),(7,1)] [8,10,11,12,13,14,15,3] :=
  pass_bank b352 valid_words (fuel:=5) (by decide +kernel)
private def b353 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 15, 20, 22, 1048590, 24, 11, 13, 1050421, 1049571, 1050415, 1049571, 1050418, 1048773, 18, 1050421, 1049787, 1050424, 1048872, 1050421, 1048884, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state353 : Pass 7 [(4,9),(5,0),(6,2),(7,3)] [8,10,11,12,13,14,15,1] :=
  pass_bank b353 valid_words (fuel:=5) (by decide +kernel)
private def b355 : Bank := ⟨words,covers,#[
  1050210]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state355 : Pass 7 [(4,9),(5,0),(6,3),(7,10)] [8,11,12,13,14,15,1,2] :=
  pass_bank b355 valid_words (fuel:=5) (by decide +kernel)
private def b356 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 11, 1048590, 14, 21, 1048872, 1050220, 1049508, 1048884, 1050220, 1049508, 17, 19, 1050262, 1050430, 1050259, 1050433, 1050259, 24, 26, 1050262,
  1048902, 1050259, 1048902, 1050259]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state356 : Pass 7 [(4,9),(5,0),(6,3),(7,11)] [8,10,12,13,14,15,1,2] :=
  pass_bank b356 valid_words (fuel:=5) (by decide +kernel)
private def b357 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 8, 1048590, 13, 18, 1048884, 1050220, 11, 1049775, 1049008, 1049719, 16, 1050466, 1050439, 1050307, 1050312, 21, 1050466, 1048902, 1050307]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state357 : Pass 7 [(4,9),(5,0),(6,3),(7,12)] [8,10,11,13,14,15,1,2] :=
  pass_bank b357 valid_words (fuel:=5) (by decide +kernel)
private def b358 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048827, 1048590, 13, 15, 1049367, 1050220, 11, 1049571, 1050469, 1050211, 1050466, 1049802, 1050466]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state358 : Pass 7 [(4,9),(5,0),(6,3),(7,13)] [8,10,11,12,14,15,1,2] :=
  pass_bank b358 valid_words (fuel:=5) (by decide +kernel)
private def b359 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 13, 1048989, 1048590, 18, 20, 1049367, 1050220, 11, 1049571, 1050472, 1048773, 1050220, 16, 1049787, 1050412, 1049617, 1050466, 1049802, 1050466]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state359 : Pass 7 [(4,9),(5,0),(6,3),(7,14)] [8,10,11,12,13,15,1,2] :=
  pass_bank b359 valid_words (fuel:=5) (by decide +kernel)
private def b360 : Bank := ⟨words,covers,#[
  1050384]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state360 : Pass 7 [(4,9),(5,0),(6,3),(7,15)] [8,10,11,12,13,14,1,2] :=
  pass_bank b360 valid_words (fuel:=5) (by decide +kernel)
private def b361 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 15, 20, 22, 1048590, 24, 11, 13, 1050421, 1049571, 1050415, 1049571, 1050418, 1048773, 18, 1050421, 1049787, 1050424, 1048872, 1050421, 1048884, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state361 : Pass 7 [(4,9),(5,0),(6,3),(7,1)] [8,10,11,12,13,14,15,2] :=
  pass_bank b361 valid_words (fuel:=5) (by decide +kernel)
private def b362 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 15, 20, 22, 1048590, 24, 11, 13, 1050421, 1049571, 1050415, 1049571, 1050418, 1048773, 18, 1050421, 1049787, 1050424, 1048872, 1050421, 1048884, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state362 : Pass 7 [(4,9),(5,0),(6,3),(7,2)] [8,10,11,12,13,14,15,1] :=
  pass_bank b362 valid_words (fuel:=5) (by decide +kernel)
private def b365 : Bank := ⟨words,covers,#[
  1049130]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state365 : Pass 7 [(4,9),(5,1),(6,10),(7,11)] [8,12,13,14,15,0,2,3] :=
  pass_bank b365 valid_words (fuel:=5) (by decide +kernel)
private def b366 : Bank := ⟨words,covers,#[
  1, 1049715, 1048743, 8, 1048590, 1050175, 1050479, 14, 1049775, 1048939, 1050476, 12, 1049770, 1049837, 18, 20, 1048939, 1050476, 1048612, 1050482, 1049770, 1050485]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state366 : Pass 7 [(4,9),(5,1),(6,10),(7,12)] [8,11,13,14,15,0,2,3] :=
  pass_bank b366 valid_words (fuel:=5) (by decide +kernel)
private def b367 : Bank := ⟨words,covers,#[
  1, 8, 1048824, 1048827, 1048590, 1050175, 1050479, 18, 1049571, 12, 14, 16, 1049600, 1050489, 1049575, 1050192, 1049575, 1049600, 1049133, 22, 1050193, 1050476, 1048849, 1048856]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state367 : Pass 7 [(4,9),(5,1),(6,10),(7,13)] [8,11,12,14,15,0,2,3] :=
  pass_bank b367 valid_words (fuel:=5) (by decide +kernel)
private def b368 : Bank := ⟨words,covers,#[
  1, 8, 18, 1048989, 1048590, 1050175, 1050479, 24, 1049571, 12, 14, 16, 1049600, 1050489, 1049575, 1050198, 1049575, 1049600, 1049787, 1048978, 1049045, 22, 1049575, 1049852,
  1049145, 1050193, 1050476]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state368 : Pass 7 [(4,9),(5,1),(6,10),(7,14)] [8,11,12,13,15,0,2,3] :=
  pass_bank b368 valid_words (fuel:=5) (by decide +kernel)
private def b369 : Bank := ⟨words,covers,#[
  1, 8, 23, 29, 1048632, 1050202, 1050479, 35, 11, 15, 19, 13, 14, 2097308, 2097309, 17, 18, 2097310, 2097311, 21, 22, 2097312, 2097313, 1050201,
  1048993, 1049045, 27, 1049170, 1049852, 1049145, 1048993, 1050476, 33, 1049170, 1049159, 1049145, 1048993, 1050476]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state369 : Pass 7 [(4,9),(5,1),(6,10),(7,15)] [8,11,12,13,14,0,2,3] :=
  pass_bank b369 valid_words (fuel:=5) (by decide +kernel)
private def b370 : Bank := ⟨words,covers,#[
  1050205]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state370 : Pass 7 [(4,9),(5,1),(6,10),(7,0)] [8,11,12,13,14,15,2,3] :=
  pass_bank b370 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b371 : Bank := ⟨words,covers,#[
  1050491]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state371 : Pass 7 [(4,9),(5,1),(6,10),(7,2)] [8,11,12,13,14,15,0,3] :=
  pass_bank b371 valid_words (fuel:=5) (by decide +kernel)
private def b372 : Bank := ⟨words,covers,#[
  1, 8, 11, 17, 26, 1048590, 1050175, 1050479, 1049571, 1049583, 1049610, 15, 1049787, 1048978, 1049045, 1049821, 1049852, 21, 24, 1050193, 1050476, 1048788, 1049206, 1049159,
  1048615, 1048874, 29, 1050193, 1050476, 1048615, 1048886]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state372 : Pass 7 [(4,9),(5,1),(6,10),(7,3)] [8,11,12,13,14,15,0,2] :=
  pass_bank b372 valid_words (fuel:=5) (by decide +kernel)
private def b374 : Bank := ⟨words,covers,#[
  1049613]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state374 : Pass 7 [(4,9),(5,1),(6,11),(7,10)] [8,12,13,14,15,0,2,3] :=
  pass_bank b374 valid_words (fuel:=5) (by decide +kernel)
private def b375 : Bank := ⟨words,covers,#[
  1049616]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state375 : Pass 7 [(4,9),(5,1),(6,11),(7,12)] [8,10,13,14,15,0,2,3] :=
  pass_bank b375 valid_words (fuel:=5) (by decide +kernel)
private def b376 : Bank := ⟨words,covers,#[
  1, 1048626, 1048824, 1048827, 1048590, 8, 11, 14, 1050211, 1050494, 1048647, 1050497, 1050220, 1048662, 1050219, 1050220, 1050494]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state376 : Pass 7 [(4,9),(5,1),(6,11),(7,13)] [8,10,12,14,15,0,2,3] :=
  pass_bank b376 valid_words (fuel:=5) (by decide +kernel)
private def b377 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 14, 17, 20, 1048773, 1050220, 1049045, 12, 1048803, 1050192, 1049617, 1050494, 1048647, 1049624, 1050220, 1048662, 1050219, 1050220, 1050494]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state377 : Pass 7 [(4,9),(5,1),(6,11),(7,14)] [8,10,12,13,15,0,2,3] :=
  pass_bank b377 valid_words (fuel:=5) (by decide +kernel)
private def b378 : Bank := ⟨words,covers,#[
  1, 1048626, 1049631, 8, 1048632, 1050202, 1050503, 14, 1048872, 1048993, 1050494, 12, 1048876, 1050500, 18, 1049634, 1048993, 1050494, 1048897, 1050500]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state378 : Pass 7 [(4,9),(5,1),(6,11),(7,15)] [8,10,12,13,14,0,2,3] :=
  pass_bank b378 valid_words (fuel:=5) (by decide +kernel)
private def b379 : Bank := ⟨words,covers,#[
  1, 1049002, 1049005, 8, 11, 1048590, 14, 21, 1048783, 1050494, 1049664, 1049011, 1050494, 1049664, 17, 19, 1050511, 1048897, 1050505, 1048795, 1050509, 24, 26, 1050520,
  1048897, 1050514, 1048795, 1050517]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state379 : Pass 7 [(4,9),(5,1),(6,11),(7,0)] [8,10,12,13,14,15,2,3] :=
  pass_bank b379 valid_words (fuel:=5) (by decide +kernel)
private def b380 : Bank := ⟨words,covers,#[
  1, 1049057, 1049060, 8, 11, 1048590, 14, 21, 1048805, 1050220, 1049688, 1049063, 1050220, 1049688, 17, 19, 1050526, 1050247, 1050523, 1050250, 1050523, 24, 26, 1050526,
  1048919, 1050523, 1048817, 1050523]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state380 : Pass 7 [(4,9),(5,1),(6,11),(7,2)] [8,10,12,13,14,15,0,3] :=
  pass_bank b380 valid_words (fuel:=5) (by decide +kernel)
private def b381 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 20, 27, 1048773, 12, 1050220, 1049045, 1049683, 1050530, 1048872, 1050220, 1050494, 1048884, 1050220, 1050494, 23, 25, 1050520, 1050247,
  1050514, 1050250, 1050517, 30, 32, 1050511, 1050533, 1050505, 1050536, 1050256]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state381 : Pass 7 [(4,9),(5,1),(6,11),(7,3)] [8,10,12,13,14,15,0,2] :=
  pass_bank b381 valid_words (fuel:=5) (by decide +kernel)
private def b383 : Bank := ⟨words,covers,#[
  1, 1049217, 1049991, 8, 1048590, 1050271, 1050545, 14, 1049340, 1048939, 1050539, 12, 1049341, 1050542, 18, 20, 1048939, 1050539, 1048612, 1050542, 1049341, 1050542]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state383 : Pass 7 [(4,9),(5,1),(6,12),(7,10)] [8,11,13,14,15,0,2,3] :=
  pass_bank b383 valid_words (fuel:=5) (by decide +kernel)
private def b384 : Bank := ⟨words,covers,#[
  1050012]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state384 : Pass 7 [(4,9),(5,1),(6,12),(7,11)] [8,10,13,14,15,0,2,3] :=
  pass_bank b384 valid_words (fuel:=5) (by decide +kernel)
private def b385 : Bank := ⟨words,covers,#[
  1050015]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state385 : Pass 7 [(4,9),(5,1),(6,12),(7,13)] [8,10,11,14,15,0,2,3] :=
  pass_bank b385 valid_words (fuel:=5) (by decide +kernel)
private def b386 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 14, 17, 20, 1049367, 1050220, 1050548, 12, 1049248, 1049282, 1049617, 1050551, 1048647, 1050554, 1050220, 1048662, 23, 1050220, 1050551, 1049622,
  1048612, 1050539]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state386 : Pass 7 [(4,9),(5,1),(6,12),(7,14)] [8,10,11,13,15,0,2,3] :=
  pass_bank b386 valid_words (fuel:=5) (by decide +kernel)
private def b387 : Bank := ⟨words,covers,#[
  1, 1048626, 1050018, 8, 1048632, 1050202, 1050503, 15, 1048872, 1050220, 1050554, 12, 1050288, 1048876, 1050539, 19, 22, 1050220, 1050551, 1050288, 1048897, 1050539, 1048876, 1050539]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state387 : Pass 7 [(4,9),(5,1),(6,12),(7,15)] [8,10,11,13,14,0,2,3] :=
  pass_bank b387 valid_words (fuel:=5) (by decide +kernel)
private def b388 : Bank := ⟨words,covers,#[
  1, 1048626, 1049413, 1049416, 8, 1048590, 13, 18, 1049419, 1050551, 11, 1048876, 1049008, 1049419, 16, 1050511, 1049422, 1050557, 1049419, 21, 1050520, 1049422, 1050559]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state388 : Pass 7 [(4,9),(5,1),(6,12),(7,0)] [8,10,11,13,14,15,2,3] :=
  pass_bank b388 valid_words (fuel:=5) (by decide +kernel)
private def b389 : Bank := ⟨words,covers,#[
  1, 1048626, 1049474, 1049477, 8, 1048590, 13, 18, 1049480, 1050220, 11, 1049483, 1049008, 1050292, 16, 1050566, 1050295, 1050562, 1049480, 21, 1050220, 1049486, 1050562]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state389 : Pass 7 [(4,9),(5,1),(6,12),(7,2)] [8,10,11,13,14,15,0,3] :=
  pass_bank b389 valid_words (fuel:=5) (by decide +kernel)
private def b390 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 16, 19, 1048590, 22, 27, 12, 14, 1050220, 1050548, 1049683, 1049807, 1049683, 1049489, 1048872, 1050220, 1050554, 1048884, 1050220, 1050551, 1050292, 25,
  1050520, 1050295, 1050559, 1050554, 30, 1050511, 1050569, 1050301]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state390 : Pass 7 [(4,9),(5,1),(6,12),(7,3)] [8,10,11,13,14,15,0,2] :=
  pass_bank b390 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b392 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 1048587, 1048590, 1050271, 1050545, 19, 1050315, 1049787, 13, 15, 17, 1050572, 1050576, 1049575, 1050192, 1049575, 1050572, 1050315, 23, 1049229, 1049235, 1049341,
  1050578]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state392 : Pass 7 [(4,9),(5,1),(6,13),(7,10)] [8,11,12,14,15,0,2,3] :=
  pass_bank b392 valid_words (fuel:=5) (by decide +kernel)
private def b393 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 1050220, 1049837, 11, 1049763, 1048672, 1048694, 1050325, 1050551, 1048647, 1050581, 1050220, 1048662, 1050315, 1050220, 1050551]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state393 : Pass 7 [(4,9),(5,1),(6,13),(7,11)] [8,10,12,14,15,0,2,3] :=
  pass_bank b393 valid_words (fuel:=5) (by decide +kernel)
private def b394 : Bank := ⟨words,covers,#[
  1048620]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state394 : Pass 7 [(4,9),(5,1),(6,13),(7,12)] [8,10,11,14,15,0,2,3] :=
  pass_bank b394 valid_words (fuel:=5) (by decide +kernel)
private def b395 : Bank := ⟨words,covers,#[
  1048623]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state395 : Pass 7 [(4,9),(5,1),(6,13),(7,14)] [8,10,11,12,15,0,2,3] :=
  pass_bank b395 valid_words (fuel:=5) (by decide +kernel)
private def b396 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048629, 1048632, 1050202, 1050503, 14, 1049397, 1048636, 1050551, 12, 1049401, 1050578, 17, 1050220, 1050551, 1048702, 1048643]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state396 : Pass 7 [(4,9),(5,1),(6,13),(7,15)] [8,10,11,12,14,0,2,3] :=
  pass_bank b396 valid_words (fuel:=5) (by decide +kernel)
private def b397 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049815, 1049818, 1048590, 11, 13, 1049575, 1050551, 1049256, 1049575, 1050511, 1049575, 1050520]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state397 : Pass 7 [(4,9),(5,1),(6,13),(7,0)] [8,10,11,12,14,15,2,3] :=
  pass_bank b397 valid_words (fuel:=5) (by decide +kernel)
private def b398 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049867, 1049870, 1048590, 11, 13, 1049600, 1050220, 1049289, 1050325, 1050566, 1049861, 1050220]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state398 : Pass 7 [(4,9),(5,1),(6,13),(7,2)] [8,10,11,12,14,15,0,3] :=
  pass_bank b398 valid_words (fuel:=5) (by decide +kernel)
private def b399 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 20, 1048590, 22, 24, 11, 1050220, 1050551, 1049571, 1049431, 1049489, 17, 1050220, 1049852, 1049787, 1048702, 1048643, 1050220, 1049837, 1050325, 1050520,
  1050581, 1050511]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state399 : Pass 7 [(4,9),(5,1),(6,13),(7,3)] [8,10,11,12,14,15,0,2] :=
  pass_bank b399 valid_words (fuel:=5) (by decide +kernel)
private def b401 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 1048722, 1048590, 1050271, 1050545, 18, 1049787, 12, 14, 16, 1050584, 1050588, 1049575, 1050339, 1049575, 1050584, 1049220, 1049229, 1049235]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state401 : Pass 7 [(4,9),(5,1),(6,14),(7,10)] [8,11,12,13,15,0,2,3] :=
  pass_bank b401 valid_words (fuel:=5) (by decide +kernel)
private def b402 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 1050220, 1048805, 11, 1048788, 1050150, 1050192, 1050340, 1050551, 1048647, 1050590, 1050220, 1048662, 1049238, 1050220, 1050551]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state402 : Pass 7 [(4,9),(5,1),(6,14),(7,11)] [8,10,12,13,15,0,2,3] :=
  pass_bank b402 valid_words (fuel:=5) (by decide +kernel)
private def b403 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 1048590, 8, 11, 14, 1049719, 1050551, 1048647, 1050590, 1050220, 1048662, 17, 1050220, 1050551, 1049724, 1048612, 1050593]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state403 : Pass 7 [(4,9),(5,1),(6,14),(7,12)] [8,10,11,13,15,0,2,3] :=
  pass_bank b403 valid_words (fuel:=5) (by decide +kernel)
private def b404 : Bank := ⟨words,covers,#[
  1048767]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state404 : Pass 7 [(4,9),(5,1),(6,14),(7,13)] [8,10,11,12,15,0,2,3] :=
  pass_bank b404 valid_words (fuel:=5) (by decide +kernel)
private def b405 : Bank := ⟨words,covers,#[
  1048770]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state405 : Pass 7 [(4,9),(5,1),(6,14),(7,15)] [8,10,11,12,13,0,2,3] :=
  pass_bank b405 valid_words (fuel:=5) (by decide +kernel)
private def b406 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 1050100, 1050103, 16, 18, 1049575, 1050551, 1049256, 1049575, 1050551, 14, 1050097, 1049793, 1049575, 1050511, 1049575, 1050520]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state406 : Pass 7 [(4,9),(5,1),(6,14),(7,0)] [8,10,11,12,13,15,2,3] :=
  pass_bank b406 valid_words (fuel:=5) (by decide +kernel)
private def b407 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 1050131, 1050134, 16, 18, 1049600, 1050220, 1049289, 1049861, 1050220, 14, 1050128, 1049856, 1050340, 1050566, 1049861, 1050220]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state407 : Pass 7 [(4,9),(5,1),(6,14),(7,2)] [8,10,11,12,13,15,0,3] :=
  pass_bank b407 valid_words (fuel:=5) (by decide +kernel)
private def b408 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 19, 21, 11, 1050220, 1050551, 1049571, 1050349, 1048775, 1048773, 1050220, 1050551, 1050220, 1050590, 1050340, 1050520, 1050590, 1050511]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state408 : Pass 7 [(4,9),(5,1),(6,14),(7,3)] [8,10,11,12,13,15,0,2] :=
  pass_bank b408 valid_words (fuel:=5) (by decide +kernel)
private def b410 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 18, 28, 1050271, 1050599, 43, 1049301, 12, 14, 16, 1049312, 1050597, 1049224, 1050339, 1049224, 1049312, 1050357, 22, 24, 26, 1049456, 1050150,
  1049224, 1050339, 1049224, 1049456, 31, 35, 39, 33, 34, 2097314, 2097315, 37, 38, 2097316, 2097317, 41, 42, 2097318, 2097319, 1049301, 1049307, 1049235]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state410 : Pass 7 [(4,9),(5,1),(6,15),(7,10)] [8,11,12,13,14,0,2,3] :=
  pass_bank b410 valid_words (fuel:=5) (by decide +kernel)
private def b411 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 14, 1050367, 1050599, 20, 1048872, 1050361, 1050602, 12, 1048876, 1049456, 1048884, 1050361, 1050605, 18, 1048876, 1048910, 24, 1049301, 1050361, 1050602,
  1048897, 1048919]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state411 : Pass 7 [(4,9),(5,1),(6,15),(7,11)] [8,10,12,13,14,0,2,3] :=
  pass_bank b411 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b412 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 8, 1050367, 1050599, 14, 1048884, 1050220, 1050605, 12, 1048876, 1048910, 18, 21, 1050220, 1050551, 1049724, 1048897, 1048919, 1048876, 1048838]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state412 : Pass 7 [(4,9),(5,1),(6,15),(7,12)] [8,10,11,13,14,0,2,3] :=
  pass_bank b412 valid_words (fuel:=5) (by decide +kernel)
private def b413 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048827, 1050367, 1050599, 14, 1049367, 1050220, 1050488, 12, 1049374, 1049462, 17, 1050220, 1050551, 1050373, 1048838]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state413 : Pass 7 [(4,9),(5,1),(6,15),(7,13)] [8,10,11,12,14,0,2,3] :=
  pass_bank b413 valid_words (fuel:=5) (by decide +kernel)
private def b414 : Bank := ⟨words,covers,#[
  1048860]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state414 : Pass 7 [(4,9),(5,1),(6,15),(7,14)] [8,10,11,12,13,0,2,3] :=
  pass_bank b414 valid_words (fuel:=5) (by decide +kernel)
private def b415 : Bank := ⟨words,covers,#[
  1050376]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state415 : Pass 7 [(4,9),(5,1),(6,15),(7,0)] [8,10,11,12,13,14,2,3] :=
  pass_bank b415 valid_words (fuel:=5) (by decide +kernel)
private def b416 : Bank := ⟨words,covers,#[
  1050608]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state416 : Pass 7 [(4,9),(5,1),(6,15),(7,2)] [8,10,11,12,13,14,0,3] :=
  pass_bank b416 valid_words (fuel:=5) (by decide +kernel)
private def b417 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 16, 22, 25, 1050367, 1050599, 12, 14, 1050220, 1050488, 1050349, 1049462, 1050379, 1049462, 1048773, 20, 1050220, 1050551, 1048924, 1048778, 1048872, 1050220,
  1050551, 1048884, 1050220, 1050605]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state417 : Pass 7 [(4,9),(5,1),(6,15),(7,3)] [8,10,11,12,13,14,0,2] :=
  pass_bank b417 valid_words (fuel:=5) (by decide +kernel)
private def b419 : Bank := ⟨words,covers,#[
  1050205]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state419 : Pass 7 [(4,9),(5,1),(6,0),(7,10)] [8,11,12,13,14,15,2,3] :=
  pass_bank b419 valid_words (fuel:=5) (by decide +kernel)
private def b420 : Bank := ⟨words,covers,#[
  1, 1049002, 1049005, 8, 11, 1050385, 14, 21, 1048783, 1050551, 1049358, 1049011, 1050551, 1049358, 17, 19, 1050613, 1048897, 1050610, 1048795, 1050509, 24, 26, 1050616,
  1048897, 1050517, 1048795, 1050517]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state420 : Pass 7 [(4,9),(5,1),(6,0),(7,11)] [8,10,12,13,14,15,2,3] :=
  pass_bank b420 valid_words (fuel:=5) (by decide +kernel)
private def b421 : Bank := ⟨words,covers,#[
  1, 1050397, 1049413, 1049416, 8, 1050385, 13, 18, 1049419, 1050551, 11, 1048876, 1049008, 1049419, 16, 1050613, 1049422, 1050557, 1049419, 21, 1050551, 1049422, 1050559]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state421 : Pass 7 [(4,9),(5,1),(6,0),(7,12)] [8,10,11,13,14,15,2,3] :=
  pass_bank b421 valid_words (fuel:=5) (by decide +kernel)
private def b422 : Bank := ⟨words,covers,#[
  1, 1050397, 8, 1049815, 1049818, 1050385, 13, 15, 1049575, 1050551, 11, 1049809, 1050407, 1049575, 1050613, 1049575, 1050551]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state422 : Pass 7 [(4,9),(5,1),(6,0),(7,13)] [8,10,11,12,14,15,2,3] :=
  pass_bank b422 valid_words (fuel:=5) (by decide +kernel)
private def b423 : Bank := ⟨words,covers,#[
  1, 1050397, 8, 13, 1050100, 1050103, 18, 20, 1049575, 1050551, 11, 1050097, 1050410, 1049575, 1050551, 16, 1050097, 1050412, 1049575, 1050613, 1049575, 1050551]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state423 : Pass 7 [(4,9),(5,1),(6,0),(7,14)] [8,10,11,12,13,15,2,3] :=
  pass_bank b423 valid_words (fuel:=5) (by decide +kernel)
private def b424 : Bank := ⟨words,covers,#[
  1050376]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state424 : Pass 7 [(4,9),(5,1),(6,0),(7,15)] [8,10,11,12,13,14,2,3] :=
  pass_bank b424 valid_words (fuel:=5) (by decide +kernel)
private def b425 : Bank := ⟨words,covers,#[
  1, 1050397, 8, 15, 20, 22, 1050385, 24, 11, 13, 1050421, 1049824, 1050415, 1050379, 1050418, 1049821, 18, 1050421, 1048924, 1050424, 1050427, 1050421, 1049758, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state425 : Pass 7 [(4,9),(5,1),(6,0),(7,2)] [8,10,11,12,13,14,15,3] :=
  pass_bank b425 valid_words (fuel:=5) (by decide +kernel)
private def b426 : Bank := ⟨words,covers,#[
  1, 1050397, 8, 15, 20, 22, 1050385, 24, 11, 13, 1050421, 1049824, 1050415, 1050379, 1050418, 1049821, 18, 1050421, 1048924, 1050424, 1050427, 1050421, 1049758, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state426 : Pass 7 [(4,9),(5,1),(6,0),(7,3)] [8,10,11,12,13,14,15,2] :=
  pass_bank b426 valid_words (fuel:=5) (by decide +kernel)
private def b428 : Bank := ⟨words,covers,#[
  1050491]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state428 : Pass 7 [(4,9),(5,1),(6,2),(7,10)] [8,11,12,13,14,15,0,3] :=
  pass_bank b428 valid_words (fuel:=5) (by decide +kernel)
private def b429 : Bank := ⟨words,covers,#[
  1, 1049057, 1049060, 8, 11, 1050620, 14, 21, 1048805, 1050220, 1049508, 1049063, 1050220, 1049508, 17, 19, 1050526, 1050430, 1050523, 1050433, 1050523, 24, 26, 1050526,
  1048919, 1050523, 1048817, 1050523]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state429 : Pass 7 [(4,9),(5,1),(6,2),(7,11)] [8,10,12,13,14,15,0,3] :=
  pass_bank b429 valid_words (fuel:=5) (by decide +kernel)
private def b430 : Bank := ⟨words,covers,#[
  1, 1050623, 1049474, 1049477, 8, 1050620, 13, 18, 1049837, 1050220, 11, 1049483, 1049008, 1049719, 16, 1050625, 1050439, 1050562, 1049480, 21, 1050625, 1049486, 1050562]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state430 : Pass 7 [(4,9),(5,1),(6,2),(7,12)] [8,10,11,13,14,15,0,3] :=
  pass_bank b430 valid_words (fuel:=5) (by decide +kernel)
private def b431 : Bank := ⟨words,covers,#[
  1, 1050623, 8, 1049867, 1049870, 1050620, 13, 15, 1049600, 1050220, 11, 1049462, 1050628, 1050211, 1050625, 1049861, 1050625]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state431 : Pass 7 [(4,9),(5,1),(6,2),(7,13)] [8,10,11,12,14,15,0,3] :=
  pass_bank b431 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b432 : Bank := ⟨words,covers,#[
  1, 1050623, 8, 13, 1050131, 1050134, 18, 20, 1049600, 1050220, 11, 1050128, 1050631, 1049852, 1050220, 16, 1050128, 1050412, 1049617, 1050625, 1049861, 1050625]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state432 : Pass 7 [(4,9),(5,1),(6,2),(7,14)] [8,10,11,12,13,15,0,3] :=
  pass_bank b432 valid_words (fuel:=5) (by decide +kernel)
private def b433 : Bank := ⟨words,covers,#[
  1050608]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state433 : Pass 7 [(4,9),(5,1),(6,2),(7,15)] [8,10,11,12,13,14,0,3] :=
  pass_bank b433 valid_words (fuel:=5) (by decide +kernel)
private def b434 : Bank := ⟨words,covers,#[
  1, 1050623, 8, 15, 20, 22, 1050620, 24, 11, 13, 1050421, 1049912, 1050415, 1049462, 1050418, 1049852, 18, 1050421, 1050635, 1050424, 1050638, 1050421, 1049837, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state434 : Pass 7 [(4,9),(5,1),(6,2),(7,0)] [8,10,11,12,13,14,15,3] :=
  pass_bank b434 valid_words (fuel:=5) (by decide +kernel)
private def b435 : Bank := ⟨words,covers,#[
  1, 1050623, 8, 15, 20, 22, 1050620, 24, 11, 13, 1050421, 1049912, 1050415, 1049462, 1050418, 1049852, 18, 1050421, 1050635, 1050424, 1050638, 1050421, 1049837, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state435 : Pass 7 [(4,9),(5,1),(6,2),(7,3)] [8,10,11,12,13,14,15,0] :=
  pass_bank b435 valid_words (fuel:=5) (by decide +kernel)
private def b437 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 14, 20, 1048590, 1050271, 1050545, 12, 1049787, 1050060, 1049496, 1049497, 1049543, 1050357, 18, 1049346, 1049496, 1049224, 1048598, 1049340, 1049346, 1049496]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state437 : Pass 7 [(4,9),(5,1),(6,3),(7,10)] [8,11,12,13,14,15,0,2] :=
  pass_bank b437 valid_words (fuel:=5) (by decide +kernel)
private def b438 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 11, 1048590, 14, 21, 1048872, 1050220, 1050551, 1048884, 1050220, 1050551, 17, 19, 1050616, 1050430, 1050517, 1050433, 1050517, 24, 26, 1050613,
  1050641, 1050610, 1049243, 1050644]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state438 : Pass 7 [(4,9),(5,1),(6,3),(7,11)] [8,10,12,13,14,15,0,2] :=
  pass_bank b438 valid_words (fuel:=5) (by decide +kernel)
private def b439 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 8, 1048590, 11, 16, 1048884, 1050220, 1050551, 1049719, 14, 1050551, 1050439, 1050559, 1049732, 19, 1050613, 1050647, 1050650]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state439 : Pass 7 [(4,9),(5,1),(6,3),(7,12)] [8,10,11,13,14,15,0,2] :=
  pass_bank b439 valid_words (fuel:=5) (by decide +kernel)
private def b440 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048827, 1048590, 11, 13, 1049367, 1050220, 1050551, 1050211, 1050551, 1050497, 1050613]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state440 : Pass 7 [(4,9),(5,1),(6,3),(7,13)] [8,10,11,12,14,15,0,2] :=
  pass_bank b440 valid_words (fuel:=5) (by decide +kernel)
private def b441 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 1048989, 1048590, 14, 16, 1049367, 1050220, 1050551, 1048773, 1050220, 1050551, 1049617, 1050551, 1049624, 1050613]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state441 : Pass 7 [(4,9),(5,1),(6,3),(7,14)] [8,10,11,12,13,15,0,2] :=
  pass_bank b441 valid_words (fuel:=5) (by decide +kernel)
private def b442 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 20, 1048632, 1050202, 1050503, 12, 1049397, 1048636, 1050551, 1049104, 1050653, 1048773, 18, 1050220, 1050551, 1050154, 1050656, 1048872, 1050220, 1050551]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state442 : Pass 7 [(4,9),(5,1),(6,3),(7,15)] [8,10,11,12,13,14,0,2] :=
  pass_bank b442 valid_words (fuel:=5) (by decide +kernel)
private def b443 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 15, 20, 22, 1048590, 24, 11, 13, 1050421, 1049571, 1050415, 1049571, 1050418, 1048773, 18, 1050421, 1049787, 1050424, 1048872, 1050421, 1048884, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state443 : Pass 7 [(4,9),(5,1),(6,3),(7,0)] [8,10,11,12,13,14,15,2] :=
  pass_bank b443 valid_words (fuel:=5) (by decide +kernel)
private def b444 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 15, 20, 22, 1048590, 24, 11, 13, 1050421, 1049571, 1050415, 1049571, 1050418, 1048773, 18, 1050421, 1049787, 1050424, 1048872, 1050421, 1048884, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state444 : Pass 7 [(4,9),(5,1),(6,3),(7,2)] [8,10,11,12,13,14,15,0] :=
  pass_bank b444 valid_words (fuel:=5) (by decide +kernel)
private def b447 : Bank := ⟨words,covers,#[
  1049130]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state447 : Pass 7 [(4,9),(5,2),(6,10),(7,11)] [8,12,13,14,15,0,1,3] :=
  pass_bank b447 valid_words (fuel:=5) (by decide +kernel)
private def b448 : Bank := ⟨words,covers,#[
  1, 1049715, 1048743, 8, 1048590, 14, 1050479, 1050669, 1049775, 12, 1050476, 1050663, 1050658, 1050606, 18, 20, 1049923, 1049730, 1050664, 1049931, 1049926, 1049931]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state448 : Pass 7 [(4,9),(5,2),(6,10),(7,12)] [8,11,13,14,15,0,1,3] :=
  pass_bank b448 valid_words (fuel:=5) (by decide +kernel)
private def b449 : Bank := ⟨words,covers,#[
  1, 8, 1048824, 1048827, 1048590, 18, 1050479, 1050669, 1049571, 12, 14, 16, 1050670, 1050489, 1050670, 1049955, 1050489, 1049600, 1049133, 22, 1050476, 1050663, 1049926, 1049931]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state449 : Pass 7 [(4,9),(5,2),(6,10),(7,13)] [8,11,12,14,15,0,1,3] :=
  pass_bank b449 valid_words (fuel:=5) (by decide +kernel)
private def b450 : Bank := ⟨words,covers,#[
  1, 8, 18, 1048989, 1048590, 24, 1050479, 1050669, 1049571, 12, 14, 16, 1050673, 1050489, 1050673, 1050678, 1050489, 1049600, 1049787, 22, 1049045, 1050663, 1050679, 1050684,
  1049145, 1050476, 1050663]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state450 : Pass 7 [(4,9),(5,2),(6,10),(7,14)] [8,11,12,13,15,0,1,3] :=
  pass_bank b450 valid_words (fuel:=5) (by decide +kernel)
private def b451 : Bank := ⟨words,covers,#[
  1, 8, 23, 29, 1048632, 35, 1050479, 1050669, 11, 15, 19, 13, 14, 2097320, 2097321, 17, 18, 2097322, 2097323, 21, 22, 2097324, 2097325, 1050201,
  27, 1049045, 1050663, 1049852, 1049175, 1049145, 33, 1050476, 1050663, 1049159, 1049175, 1049145, 1050476, 1050663]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state451 : Pass 7 [(4,9),(5,2),(6,10),(7,15)] [8,11,12,13,14,0,1,3] :=
  pass_bank b451 valid_words (fuel:=5) (by decide +kernel)
private def b452 : Bank := ⟨words,covers,#[
  1, 8, 11, 17, 26, 1048590, 1049182, 1049190, 1049571, 1049743, 1049583, 15, 1049787, 1049593, 1049946, 1050664, 1048779, 21, 24, 1049593, 1049181, 1048788, 1050664, 1048794,
  1049926, 1048794, 29, 1049593, 1049181, 1050685, 1050690]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state452 : Pass 7 [(4,9),(5,2),(6,10),(7,0)] [8,11,12,13,14,15,1,3] :=
  pass_bank b452 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b453 : Bank := ⟨words,covers,#[
  1050491]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state453 : Pass 7 [(4,9),(5,2),(6,10),(7,1)] [8,11,12,13,14,15,0,3] :=
  pass_bank b453 valid_words (fuel:=5) (by decide +kernel)
private def b454 : Bank := ⟨words,covers,#[
  1050693]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state454 : Pass 7 [(4,9),(5,2),(6,10),(7,3)] [8,11,12,13,14,15,0,1] :=
  pass_bank b454 valid_words (fuel:=5) (by decide +kernel)
private def b456 : Bank := ⟨words,covers,#[
  1049613]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state456 : Pass 7 [(4,9),(5,2),(6,11),(7,10)] [8,12,13,14,15,0,1,3] :=
  pass_bank b456 valid_words (fuel:=5) (by decide +kernel)
private def b457 : Bank := ⟨words,covers,#[
  1049616]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state457 : Pass 7 [(4,9),(5,2),(6,11),(7,12)] [8,10,13,14,15,0,1,3] :=
  pass_bank b457 valid_words (fuel:=5) (by decide +kernel)
private def b458 : Bank := ⟨words,covers,#[
  1, 1048626, 1048824, 1048827, 1048590, 8, 11, 14, 1050219, 1048714, 1048647, 1050497, 1048714, 1050696, 1050219, 1048647, 1050494]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state458 : Pass 7 [(4,9),(5,2),(6,11),(7,13)] [8,10,12,14,15,0,1,3] :=
  pass_bank b458 valid_words (fuel:=5) (by decide +kernel)
private def b459 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 14, 17, 20, 1048773, 12, 1049045, 1050696, 1050697, 1048803, 1050219, 1048714, 1048647, 1049624, 1048714, 1050696, 1050219, 1048647, 1050494]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state459 : Pass 7 [(4,9),(5,2),(6,11),(7,14)] [8,10,12,13,15,0,1,3] :=
  pass_bank b459 valid_words (fuel:=5) (by decide +kernel)
private def b460 : Bank := ⟨words,covers,#[
  1, 1048626, 1049631, 8, 1048632, 14, 1050503, 1050705, 1048872, 12, 1050494, 1050696, 1050500, 1050702, 18, 1049634, 1049635, 1049643, 1049977, 1049640]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state460 : Pass 7 [(4,9),(5,2),(6,11),(7,15)] [8,10,12,13,14,0,1,3] :=
  pass_bank b460 valid_words (fuel:=5) (by decide +kernel)
private def b461 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 20, 27, 1048773, 12, 1049665, 1049664, 1050664, 1048779, 1048872, 1049665, 1049664, 1048884, 1049665, 1049664, 23, 25, 1050511, 1050706,
  1050505, 1050709, 1050713, 30, 32, 1050520, 1049640, 1050514, 1049640, 1050517]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state461 : Pass 7 [(4,9),(5,2),(6,11),(7,0)] [8,10,12,13,14,15,1,3] :=
  pass_bank b461 valid_words (fuel:=5) (by decide +kernel)
private def b462 : Bank := ⟨words,covers,#[
  1, 1049057, 1049060, 8, 11, 1048590, 14, 21, 1048805, 1049665, 1050696, 1049063, 1049665, 1050696, 17, 19, 1050526, 1050706, 1050523, 1050709, 1050523, 24, 26, 1050526,
  1048919, 1050523, 1048817, 1050523]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state462 : Pass 7 [(4,9),(5,2),(6,11),(7,1)] [8,10,12,13,14,15,0,3] :=
  pass_bank b462 valid_words (fuel:=5) (by decide +kernel)
private def b463 : Bank := ⟨words,covers,#[
  1, 1048626, 1050717, 8, 11, 1048590, 14, 21, 1048872, 1049664, 1050494, 1048884, 1049664, 1050494, 17, 19, 1050520, 1049640, 1050514, 1049640, 1050517, 24, 26, 1050511,
  1050533, 1050505, 1050536, 1050719]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state463 : Pass 7 [(4,9),(5,2),(6,11),(7,3)] [8,10,12,13,14,15,0,1] :=
  pass_bank b463 valid_words (fuel:=5) (by decide +kernel)
private def b465 : Bank := ⟨words,covers,#[
  1, 1049217, 1049991, 8, 1048590, 14, 1050545, 1050735, 1049340, 12, 1050539, 1050726, 1050679, 1050723, 18, 20, 1049992, 1050000, 1050727, 1049997, 1050727, 1050732]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state465 : Pass 7 [(4,9),(5,2),(6,12),(7,10)] [8,11,13,14,15,0,1,3] :=
  pass_bank b465 valid_words (fuel:=5) (by decide +kernel)
private def b466 : Bank := ⟨words,covers,#[
  1050012]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state466 : Pass 7 [(4,9),(5,2),(6,12),(7,11)] [8,10,13,14,15,0,1,3] :=
  pass_bank b466 valid_words (fuel:=5) (by decide +kernel)
private def b467 : Bank := ⟨words,covers,#[
  1050015]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state467 : Pass 7 [(4,9),(5,2),(6,12),(7,13)] [8,10,11,14,15,0,1,3] :=
  pass_bank b467 valid_words (fuel:=5) (by decide +kernel)
private def b468 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 14, 20, 23, 1049367, 12, 1050548, 1050738, 1049512, 1049463, 17, 1048714, 1048647, 1049622, 1050679, 1050741, 1050554, 1048714, 1050744, 1050747,
  1048647, 1050551]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state468 : Pass 7 [(4,9),(5,2),(6,12),(7,14)] [8,10,11,13,15,0,1,3] :=
  pass_bank b468 valid_words (fuel:=5) (by decide +kernel)
private def b469 : Bank := ⟨words,covers,#[
  1, 1048626, 1050018, 8, 1048632, 15, 1050503, 1050705, 1048872, 12, 1050554, 1050747, 1050288, 1050539, 1050726, 19, 22, 1048714, 1048647, 1050288, 1050748, 1049808, 1050751, 1050543]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state469 : Pass 7 [(4,9),(5,2),(6,12),(7,15)] [8,10,11,13,14,0,1,3] :=
  pass_bank b469 valid_words (fuel:=5) (by decide +kernel)
private def b470 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 16, 19, 1048590, 22, 27, 12, 14, 1049992, 1049256, 1049512, 1049463, 1050754, 1049463, 1048872, 1050727, 1049997, 1048884, 1050551, 1050744, 1050727, 25,
  1050511, 1050751, 1050758, 1049997, 30, 1050520, 1050762, 1050559]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state470 : Pass 7 [(4,9),(5,2),(6,12),(7,0)] [8,10,11,13,14,15,1,3] :=
  pass_bank b470 valid_words (fuel:=5) (by decide +kernel)
private def b471 : Bank := ⟨words,covers,#[
  1, 1048626, 1049474, 1049477, 8, 1048590, 13, 18, 1049480, 11, 1050744, 1050751, 1049008, 1050727, 16, 1050764, 1050751, 1050562, 1049480, 21, 1050767, 1049486, 1050562]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state471 : Pass 7 [(4,9),(5,2),(6,12),(7,1)] [8,10,11,13,14,15,0,3] :=
  pass_bank b471 valid_words (fuel:=5) (by decide +kernel)
private def b472 : Bank := ⟨words,covers,#[
  1, 1048626, 1050771, 1050774, 8, 1048590, 13, 18, 1048884, 11, 1050551, 1050777, 1049008, 1049997, 16, 1050520, 1050762, 1050559, 1050554, 21, 1050511, 1050569, 1050779]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state472 : Pass 7 [(4,9),(5,2),(6,12),(7,3)] [8,10,11,13,14,15,0,1] :=
  pass_bank b472 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b474 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 1048587, 1048590, 19, 1050545, 1050735, 1050315, 1049787, 13, 15, 17, 1050781, 1050576, 1050781, 1050786, 1050576, 1050572, 1050315, 23, 1049878, 1049229, 1050784,
  1050573]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state474 : Pass 7 [(4,9),(5,2),(6,13),(7,10)] [8,11,12,14,15,0,1,3] :=
  pass_bank b474 valid_words (fuel:=5) (by decide +kernel)
private def b475 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 11, 1049837, 1049892, 1049763, 1050787, 1050792, 1050315, 1049884, 1048647, 1050581, 1049884, 1050744, 1050315, 1048647, 1050551]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state475 : Pass 7 [(4,9),(5,2),(6,13),(7,11)] [8,10,12,14,15,0,1,3] :=
  pass_bank b475 valid_words (fuel:=5) (by decide +kernel)
private def b476 : Bank := ⟨words,covers,#[
  1048620]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state476 : Pass 7 [(4,9),(5,2),(6,13),(7,12)] [8,10,11,14,15,0,1,3] :=
  pass_bank b476 valid_words (fuel:=5) (by decide +kernel)
private def b477 : Bank := ⟨words,covers,#[
  1048623]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state477 : Pass 7 [(4,9),(5,2),(6,13),(7,14)] [8,10,11,12,15,0,1,3] :=
  pass_bank b477 valid_words (fuel:=5) (by decide +kernel)
private def b478 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048629, 1048632, 14, 1050503, 1050705, 1049397, 12, 1050551, 1050744, 1050784, 1050573, 17, 1048714, 1048647, 1050793, 1050579]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state478 : Pass 7 [(4,9),(5,2),(6,13),(7,15)] [8,10,11,12,14,0,1,3] :=
  pass_bank b478 valid_words (fuel:=5) (by decide +kernel)
private def b479 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 20, 1048590, 22, 24, 11, 1049902, 1049256, 1049571, 1050796, 1049583, 17, 1049852, 1050801, 1049787, 1050781, 1049946, 1049134, 1048599, 1048678, 1050511,
  1050804, 1050520]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state479 : Pass 7 [(4,9),(5,2),(6,13),(7,0)] [8,10,11,12,14,15,1,3] :=
  pass_bank b479 valid_words (fuel:=5) (by decide +kernel)
private def b480 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049867, 1049870, 1048590, 11, 13, 1049600, 1049902, 1050744, 1048678, 1050764, 1049861, 1050767]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state480 : Pass 7 [(4,9),(5,2),(6,13),(7,1)] [8,10,11,12,14,15,0,3] :=
  pass_bank b480 valid_words (fuel:=5) (by decide +kernel)
private def b481 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1050810, 1050813, 1048590, 11, 13, 1050807, 1049256, 1050551, 1050804, 1050520, 1050581, 1050511]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state481 : Pass 7 [(4,9),(5,2),(6,13),(7,3)] [8,10,11,12,14,15,0,1] :=
  pass_bank b481 valid_words (fuel:=5) (by decide +kernel)
private def b483 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 1048722, 1048590, 18, 1050545, 1050735, 1049787, 12, 14, 16, 1050814, 1050588, 1050814, 1050819, 1050588, 1050584, 1049220, 1049878, 1049229]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state483 : Pass 7 [(4,9),(5,2),(6,14),(7,10)] [8,11,12,13,15,0,1,3] :=
  pass_bank b483 valid_words (fuel:=5) (by decide +kernel)
private def b484 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 11, 1048805, 1050822, 1048788, 1050814, 1050150, 1049238, 1049884, 1048647, 1050590, 1049884, 1050744, 1049238, 1048647, 1050551]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state484 : Pass 7 [(4,9),(5,2),(6,14),(7,11)] [8,10,12,13,15,0,1,3] :=
  pass_bank b484 valid_words (fuel:=5) (by decide +kernel)
private def b485 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 1048590, 8, 14, 17, 11, 1048714, 1048647, 1049724, 1050814, 1050588, 1050590, 1048714, 1050744, 1050825, 1048647, 1050551]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state485 : Pass 7 [(4,9),(5,2),(6,14),(7,12)] [8,10,11,13,15,0,1,3] :=
  pass_bank b485 valid_words (fuel:=5) (by decide +kernel)
private def b486 : Bank := ⟨words,covers,#[
  1048767]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state486 : Pass 7 [(4,9),(5,2),(6,14),(7,13)] [8,10,11,12,15,0,1,3] :=
  pass_bank b486 valid_words (fuel:=5) (by decide +kernel)
private def b487 : Bank := ⟨words,covers,#[
  1048770]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state487 : Pass 7 [(4,9),(5,2),(6,14),(7,15)] [8,10,11,12,13,0,1,3] :=
  pass_bank b487 valid_words (fuel:=5) (by decide +kernel)
private def b488 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 19, 21, 11, 1049902, 1049256, 1049571, 1050814, 1049583, 1048773, 1050551, 1050744, 1048732, 1048731, 1048732, 1050511, 1048731, 1050520]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state488 : Pass 7 [(4,9),(5,2),(6,14),(7,0)] [8,10,11,12,13,15,1,3] :=
  pass_bank b488 valid_words (fuel:=5) (by decide +kernel)
private def b489 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 1050131, 1050134, 16, 18, 1049600, 1049902, 1050744, 1049861, 14, 1050744, 1050817, 1049856, 1048732, 1050764, 1049861, 1050767]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state489 : Pass 7 [(4,9),(5,2),(6,14),(7,1)] [8,10,11,12,13,15,0,3] :=
  pass_bank b489 valid_words (fuel:=5) (by decide +kernel)
private def b490 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 1050831, 1048590, 16, 18, 1049955, 1049256, 1050551, 1048773, 14, 1050551, 1049787, 1050826, 1048731, 1050520, 1050590, 1050511]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state490 : Pass 7 [(4,9),(5,2),(6,14),(7,3)] [8,10,11,12,13,15,0,1] :=
  pass_bank b490 valid_words (fuel:=5) (by decide +kernel)
private def b492 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 18, 28, 43, 1050599, 1050837, 1049301, 12, 14, 16, 1050832, 1050597, 1050832, 1049703, 1050597, 1049312, 1050357, 22, 24, 26, 1050832, 1050150,
  1050832, 1049703, 1050150, 1049456, 31, 35, 39, 33, 34, 2097326, 2097327, 37, 38, 2097328, 2097329, 41, 42, 2097330, 2097331, 1049301, 1049698, 1049307]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state492 : Pass 7 [(4,9),(5,2),(6,15),(7,10)] [8,11,12,13,14,0,1,3] :=
  pass_bank b492 valid_words (fuel:=5) (by decide +kernel)
private def b493 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 14, 20, 1050599, 1050837, 1048872, 12, 1050602, 1050744, 1050832, 1050150, 1048884, 18, 1050605, 1050843, 1048910, 1050840, 24, 1049301, 1049698, 1049307,
  1050832, 1050597]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state493 : Pass 7 [(4,9),(5,2),(6,15),(7,11)] [8,10,12,13,14,0,1,3] :=
  pass_bank b493 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b494 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 8, 14, 1050599, 1050837, 1048884, 12, 1050605, 1050846, 1048910, 1048932, 18, 21, 1048714, 1048647, 1049724, 1050832, 1050597, 1049725, 1049730]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state494 : Pass 7 [(4,9),(5,2),(6,15),(7,12)] [8,10,11,13,14,0,1,3] :=
  pass_bank b494 valid_words (fuel:=5) (by decide +kernel)
private def b495 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048827, 14, 1050599, 1050837, 1049367, 12, 1050488, 1050849, 1050832, 1050597, 17, 1048714, 1048647, 1049518, 1049523]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state495 : Pass 7 [(4,9),(5,2),(6,15),(7,13)] [8,10,11,12,14,0,1,3] :=
  pass_bank b495 valid_words (fuel:=5) (by decide +kernel)
private def b496 : Bank := ⟨words,covers,#[
  1048860]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state496 : Pass 7 [(4,9),(5,2),(6,15),(7,14)] [8,10,11,12,13,0,1,3] :=
  pass_bank b496 valid_words (fuel:=5) (by decide +kernel)
private def b497 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 16, 22, 25, 1048894, 1048905, 12, 14, 1049698, 1049256, 1050832, 1049583, 1049743, 1049583, 1048773, 20, 1050551, 1050744, 1049701, 1049946, 1048872, 1050551,
  1050744, 1048884, 1050605, 1050846]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state497 : Pass 7 [(4,9),(5,2),(6,15),(7,0)] [8,10,11,12,13,14,1,3] :=
  pass_bank b497 valid_words (fuel:=5) (by decide +kernel)
private def b498 : Bank := ⟨words,covers,#[
  1050608]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state498 : Pass 7 [(4,9),(5,2),(6,15),(7,1)] [8,10,11,12,13,14,0,3] :=
  pass_bank b498 valid_words (fuel:=5) (by decide +kernel)
private def b499 : Bank := ⟨words,covers,#[
  1050852]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state499 : Pass 7 [(4,9),(5,2),(6,15),(7,3)] [8,10,11,12,13,14,0,1] :=
  pass_bank b499 valid_words (fuel:=5) (by decide +kernel)
private def b501 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 14, 20, 1048590, 1049347, 1048956, 12, 1049787, 1049923, 1050060, 1050679, 1050723, 1050357, 18, 1049755, 1049346, 1050853, 1050858, 1049340, 1049755, 1049346]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state501 : Pass 7 [(4,9),(5,2),(6,0),(7,10)] [8,11,12,13,14,15,1,3] :=
  pass_bank b501 valid_words (fuel:=5) (by decide +kernel)
private def b502 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 11, 1048590, 14, 21, 1048872, 1049767, 1049358, 1048884, 1049767, 1049358, 17, 19, 1050613, 1050748, 1050610, 1050859, 1050713, 24, 26, 1050616,
  1049808, 1050517, 1049808, 1050517]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state502 : Pass 7 [(4,9),(5,2),(6,0),(7,11)] [8,10,12,13,14,15,1,3] :=
  pass_bank b502 valid_words (fuel:=5) (by decide +kernel)
private def b503 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 8, 1048590, 11, 16, 1048884, 1050551, 1050744, 1050076, 14, 1050613, 1050862, 1050758, 1050867, 19, 1050551, 1049808, 1050559]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state503 : Pass 7 [(4,9),(5,2),(6,0),(7,12)] [8,10,11,13,14,15,1,3] :=
  pass_bank b503 valid_words (fuel:=5) (by decide +kernel)
private def b504 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048827, 1048590, 11, 13, 1049367, 1050551, 1050744, 1049134, 1050613, 1048599, 1050551]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state504 : Pass 7 [(4,9),(5,2),(6,0),(7,13)] [8,10,11,12,14,15,1,3] :=
  pass_bank b504 valid_words (fuel:=5) (by decide +kernel)
private def b505 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 1048989, 1048590, 14, 16, 1049367, 1050551, 1050744, 1048773, 1050551, 1050744, 1049134, 1050613, 1048599, 1050551]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state505 : Pass 7 [(4,9),(5,2),(6,0),(7,14)] [8,10,11,12,13,15,1,3] :=
  pass_bank b505 valid_words (fuel:=5) (by decide +kernel)
private def b506 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 20, 1048632, 1048996, 1049001, 12, 1049397, 1050551, 1050744, 1050748, 1049808, 1048773, 18, 1050551, 1050744, 1049725, 1049808, 1048872, 1050551, 1050744]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state506 : Pass 7 [(4,9),(5,2),(6,0),(7,15)] [8,10,11,12,13,14,1,3] :=
  pass_bank b506 valid_words (fuel:=5) (by decide +kernel)
private def b507 : Bank := ⟨words,covers,#[
  1, 1049347, 8, 15, 20, 22, 1048996, 24, 11, 13, 1050421, 1050748, 1050415, 1050859, 1050418, 1050076, 18, 1050421, 1050862, 1050424, 1049134, 1050421, 1049134, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state507 : Pass 7 [(4,9),(5,2),(6,0),(7,1)] [8,10,11,12,13,14,15,3] :=
  pass_bank b507 valid_words (fuel:=5) (by decide +kernel)
private def b508 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 15, 20, 22, 1048590, 24, 11, 13, 1050421, 1049571, 1050415, 1049571, 1050418, 1048773, 18, 1050421, 1049787, 1050424, 1048872, 1050421, 1048884, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state508 : Pass 7 [(4,9),(5,2),(6,0),(7,3)] [8,10,11,12,13,14,15,1] :=
  pass_bank b508 valid_words (fuel:=5) (by decide +kernel)
private def b510 : Bank := ⟨words,covers,#[
  1050491]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state510 : Pass 7 [(4,9),(5,2),(6,1),(7,10)] [8,11,12,13,14,15,0,3] :=
  pass_bank b510 valid_words (fuel:=5) (by decide +kernel)
private def b511 : Bank := ⟨words,covers,#[
  1, 1049057, 1049060, 8, 11, 1050620, 14, 21, 1048805, 1049767, 1050744, 1049063, 1049767, 1050744, 17, 19, 1050526, 1050748, 1050523, 1050859, 1050523, 24, 26, 1050526,
  1048919, 1050523, 1048817, 1050523]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state511 : Pass 7 [(4,9),(5,2),(6,1),(7,11)] [8,10,12,13,14,15,0,3] :=
  pass_bank b511 valid_words (fuel:=5) (by decide +kernel)
private def b512 : Bank := ⟨words,covers,#[
  1, 1050623, 1049474, 1049477, 8, 1050620, 13, 18, 1049837, 11, 1050744, 1049483, 1049008, 1050076, 16, 1050625, 1050862, 1050562, 1049480, 21, 1050625, 1049486, 1050562]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state512 : Pass 7 [(4,9),(5,2),(6,1),(7,12)] [8,10,11,13,14,15,0,3] :=
  pass_bank b512 valid_words (fuel:=5) (by decide +kernel)
private def b513 : Bank := ⟨words,covers,#[
  1, 1050623, 8, 1049867, 1049870, 1050620, 13, 15, 1049600, 11, 1050744, 1049462, 1050628, 1049134, 1050625, 1049861, 1050625]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state513 : Pass 7 [(4,9),(5,2),(6,1),(7,13)] [8,10,11,12,14,15,0,3] :=
  pass_bank b513 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b514 : Bank := ⟨words,covers,#[
  1, 1050623, 8, 13, 1050131, 1050134, 18, 20, 1049600, 11, 1050744, 1050859, 1050631, 1049852, 16, 1050744, 1050868, 1050412, 1049134, 1050625, 1049861, 1050625]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state514 : Pass 7 [(4,9),(5,2),(6,1),(7,14)] [8,10,11,12,13,15,0,3] :=
  pass_bank b514 valid_words (fuel:=5) (by decide +kernel)
private def b515 : Bank := ⟨words,covers,#[
  1050608]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state515 : Pass 7 [(4,9),(5,2),(6,1),(7,15)] [8,10,11,12,13,14,0,3] :=
  pass_bank b515 valid_words (fuel:=5) (by decide +kernel)
private def b516 : Bank := ⟨words,covers,#[
  1, 1049347, 8, 15, 20, 22, 1048996, 24, 11, 13, 1050421, 1050748, 1050415, 1050859, 1050418, 1050076, 18, 1050421, 1050862, 1050424, 1049134, 1050421, 1049134, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state516 : Pass 7 [(4,9),(5,2),(6,1),(7,0)] [8,10,11,12,13,14,15,3] :=
  pass_bank b516 valid_words (fuel:=5) (by decide +kernel)
private def b517 : Bank := ⟨words,covers,#[
  1, 1050623, 8, 15, 20, 22, 1050620, 24, 11, 13, 1050421, 1049912, 1050415, 1049462, 1050418, 1049852, 18, 1050421, 1050635, 1050424, 1050638, 1050421, 1049837, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state517 : Pass 7 [(4,9),(5,2),(6,1),(7,3)] [8,10,11,12,13,14,15,0] :=
  pass_bank b517 valid_words (fuel:=5) (by decide +kernel)
private def b519 : Bank := ⟨words,covers,#[
  1050873]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state519 : Pass 7 [(4,9),(5,2),(6,3),(7,10)] [8,11,12,13,14,15,0,1] :=
  pass_bank b519 valid_words (fuel:=5) (by decide +kernel)
private def b520 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 11, 1048590, 14, 21, 1048872, 1049358, 1050551, 1048884, 1049358, 1050551, 17, 19, 1050616, 1049808, 1050517, 1049808, 1050517, 24, 26, 1050613,
  1050641, 1050610, 1049243, 1050874]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state520 : Pass 7 [(4,9),(5,2),(6,3),(7,11)] [8,10,12,13,14,15,0,1] :=
  pass_bank b520 valid_words (fuel:=5) (by decide +kernel)
private def b521 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 8, 1048590, 13, 18, 1048884, 11, 1050551, 1049775, 1049008, 1050867, 16, 1048714, 1049808, 1050559, 1049732, 21, 1050613, 1050647, 1050877]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state521 : Pass 7 [(4,9),(5,2),(6,3),(7,12)] [8,10,11,13,14,15,0,1] :=
  pass_bank b521 valid_words (fuel:=5) (by decide +kernel)
private def b522 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048827, 1048590, 13, 15, 1049367, 11, 1050551, 1049571, 1050880, 1048599, 1048714, 1050497, 1050613]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state522 : Pass 7 [(4,9),(5,2),(6,3),(7,13)] [8,10,11,12,14,15,0,1] :=
  pass_bank b522 valid_words (fuel:=5) (by decide +kernel)
private def b523 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 13, 1048989, 1048590, 18, 20, 1049367, 11, 1050551, 1049571, 1050883, 1048773, 16, 1050551, 1049787, 1050412, 1048599, 1048714, 1049624, 1050613]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state523 : Pass 7 [(4,9),(5,2),(6,3),(7,14)] [8,10,11,12,13,15,0,1] :=
  pass_bank b523 valid_words (fuel:=5) (by decide +kernel)
private def b524 : Bank := ⟨words,covers,#[
  1050888]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state524 : Pass 7 [(4,9),(5,2),(6,3),(7,15)] [8,10,11,12,13,14,0,1] :=
  pass_bank b524 valid_words (fuel:=5) (by decide +kernel)
private def b525 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 15, 20, 22, 1048590, 24, 11, 13, 1050421, 1049571, 1050415, 1049571, 1050418, 1048773, 18, 1050421, 1049787, 1050424, 1048872, 1050421, 1048884, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state525 : Pass 7 [(4,9),(5,2),(6,3),(7,0)] [8,10,11,12,13,14,15,1] :=
  pass_bank b525 valid_words (fuel:=5) (by decide +kernel)
private def b526 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 15, 20, 22, 1048590, 24, 11, 13, 1050421, 1049571, 1050415, 1049571, 1050418, 1048773, 18, 1050421, 1049787, 1050424, 1048872, 1050421, 1048884, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state526 : Pass 7 [(4,9),(5,2),(6,3),(7,1)] [8,10,11,12,13,14,15,0] :=
  pass_bank b526 valid_words (fuel:=5) (by decide +kernel)
private def b529 : Bank := ⟨words,covers,#[
  1049130]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state529 : Pass 7 [(4,9),(5,3),(6,10),(7,11)] [8,12,13,14,15,0,1,2] :=
  pass_bank b529 valid_words (fuel:=5) (by decide +kernel)
private def b530 : Bank := ⟨words,covers,#[
  1, 1049715, 1048743, 8, 1048590, 1050186, 14, 1050669, 1049775, 1050174, 12, 1050663, 1050658, 1050365, 18, 20, 1049923, 1049933, 1050664, 1049936, 1049926, 1049936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state530 : Pass 7 [(4,9),(5,3),(6,10),(7,12)] [8,11,13,14,15,0,1,2] :=
  pass_bank b530 valid_words (fuel:=5) (by decide +kernel)
private def b531 : Bank := ⟨words,covers,#[
  1, 8, 1048824, 1048827, 1048590, 1050186, 18, 1050669, 1049571, 12, 14, 16, 1050670, 1049955, 1050670, 1050188, 1049580, 1050188, 1049133, 22, 1050174, 1050663, 1049926, 1049936]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state531 : Pass 7 [(4,9),(5,3),(6,10),(7,13)] [8,11,12,14,15,0,1,2] :=
  pass_bank b531 valid_words (fuel:=5) (by decide +kernel)
private def b532 : Bank := ⟨words,covers,#[
  1, 8, 18, 1048989, 1048590, 1050186, 24, 1050669, 1049571, 12, 14, 16, 1050673, 1050678, 1050673, 1050188, 1049580, 1050188, 1049787, 1048986, 22, 1050663, 1050679, 1050890,
  1049145, 1050174, 1050663]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state532 : Pass 7 [(4,9),(5,3),(6,10),(7,14)] [8,11,12,13,15,0,1,2] :=
  pass_bank b532 valid_words (fuel:=5) (by decide +kernel)
private def b533 : Bank := ⟨words,covers,#[
  1, 8, 23, 29, 1048632, 1050186, 35, 1050669, 11, 15, 19, 13, 14, 2097332, 2097333, 17, 18, 2097334, 2097335, 21, 22, 2097336, 2097337, 1050201,
  1048986, 27, 1050663, 1049796, 1049175, 1049145, 1050174, 33, 1050663, 1049151, 1049175, 1049145, 1050174, 1050663]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state533 : Pass 7 [(4,9),(5,3),(6,10),(7,15)] [8,11,12,13,14,0,1,2] :=
  pass_bank b533 valid_words (fuel:=5) (by decide +kernel)
private def b534 : Bank := ⟨words,covers,#[
  1050210]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state534 : Pass 7 [(4,9),(5,3),(6,10),(7,0)] [8,11,12,13,14,15,1,2] :=
  pass_bank b534 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b535 : Bank := ⟨words,covers,#[
  1, 8, 11, 17, 26, 1048590, 1049182, 1049195, 1049571, 1049743, 1049597, 15, 1049787, 1049593, 1049951, 1050664, 1048799, 21, 24, 1049593, 1049192, 1048788, 1050664, 1048808,
  1049926, 1048808, 29, 1049593, 1049192, 1050685, 1050893]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state535 : Pass 7 [(4,9),(5,3),(6,10),(7,1)] [8,11,12,13,14,15,0,2] :=
  pass_bank b535 valid_words (fuel:=5) (by decide +kernel)
private def b536 : Bank := ⟨words,covers,#[
  1050693]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state536 : Pass 7 [(4,9),(5,3),(6,10),(7,2)] [8,11,12,13,14,15,0,1] :=
  pass_bank b536 valid_words (fuel:=5) (by decide +kernel)
private def b538 : Bank := ⟨words,covers,#[
  1049613]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state538 : Pass 7 [(4,9),(5,3),(6,11),(7,10)] [8,12,13,14,15,0,1,2] :=
  pass_bank b538 valid_words (fuel:=5) (by decide +kernel)
private def b539 : Bank := ⟨words,covers,#[
  1049616]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state539 : Pass 7 [(4,9),(5,3),(6,11),(7,12)] [8,10,13,14,15,0,1,2] :=
  pass_bank b539 valid_words (fuel:=5) (by decide +kernel)
private def b540 : Bank := ⟨words,covers,#[
  1, 1048626, 1048824, 1048827, 1048590, 8, 11, 14, 1050219, 1048714, 1050696, 1050219, 1048714, 1048682, 1050219, 1050216, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state540 : Pass 7 [(4,9),(5,3),(6,11),(7,13)] [8,10,12,14,15,0,1,2] :=
  pass_bank b540 valid_words (fuel:=5) (by decide +kernel)
private def b541 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 14, 17, 20, 1048773, 1048986, 12, 1050696, 1050697, 1049117, 1050219, 1048714, 1050696, 1050219, 1048714, 1048682, 1050219, 1050216, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state541 : Pass 7 [(4,9),(5,3),(6,11),(7,14)] [8,10,12,13,15,0,1,2] :=
  pass_bank b541 valid_words (fuel:=5) (by decide +kernel)
private def b542 : Bank := ⟨words,covers,#[
  1, 1048626, 1049631, 8, 1048632, 1050228, 14, 1050705, 1048872, 1050216, 12, 1050696, 1050225, 1050702, 18, 1049634, 1049635, 1049645, 1049977, 1049648]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state542 : Pass 7 [(4,9),(5,3),(6,11),(7,15)] [8,10,12,13,14,0,1,2] :=
  pass_bank b542 valid_words (fuel:=5) (by decide +kernel)
private def b543 : Bank := ⟨words,covers,#[
  1, 1048626, 1049028, 8, 11, 1048590, 14, 21, 1048872, 1049665, 1050696, 1048884, 1049665, 1050696, 17, 19, 1050262, 1050706, 1050259, 1050709, 1050259, 24, 26, 1050262,
  1048902, 1050259, 1048902, 1050259]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state543 : Pass 7 [(4,9),(5,3),(6,11),(7,0)] [8,10,12,13,14,15,1,2] :=
  pass_bank b543 valid_words (fuel:=5) (by decide +kernel)
private def b544 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 20, 27, 1048773, 12, 1049665, 1049678, 1050664, 1048799, 1048872, 1049665, 1049678, 1048884, 1049665, 1049678, 23, 25, 1050244, 1050706,
  1050238, 1050709, 1050242, 30, 32, 1050235, 1050896, 1050229, 1049648, 1050232]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state544 : Pass 7 [(4,9),(5,3),(6,11),(7,1)] [8,10,12,13,14,15,0,2] :=
  pass_bank b544 valid_words (fuel:=5) (by decide +kernel)
private def b545 : Bank := ⟨words,covers,#[
  1, 1048626, 1050717, 8, 11, 1048590, 14, 21, 1048872, 1050216, 1049678, 1048884, 1050216, 1049678, 17, 19, 1050244, 1050255, 1050238, 1050255, 1050242, 24, 26, 1050235,
  1050896, 1050229, 1049648, 1050232]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state545 : Pass 7 [(4,9),(5,3),(6,11),(7,2)] [8,10,12,13,14,15,0,1] :=
  pass_bank b545 valid_words (fuel:=5) (by decide +kernel)
private def b547 : Bank := ⟨words,covers,#[
  1, 1049217, 1049991, 8, 1048590, 1050276, 14, 1050735, 1049340, 1050270, 12, 1050726, 1050679, 1050890, 18, 20, 1049992, 1050002, 1050727, 1050005, 1050727, 1050896]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state547 : Pass 7 [(4,9),(5,3),(6,12),(7,10)] [8,11,13,14,15,0,1,2] :=
  pass_bank b547 valid_words (fuel:=5) (by decide +kernel)
private def b548 : Bank := ⟨words,covers,#[
  1050012]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state548 : Pass 7 [(4,9),(5,3),(6,12),(7,11)] [8,10,13,14,15,0,1,2] :=
  pass_bank b548 valid_words (fuel:=5) (by decide +kernel)
private def b549 : Bank := ⟨words,covers,#[
  1050015]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state549 : Pass 7 [(4,9),(5,3),(6,12),(7,13)] [8,10,11,14,15,0,1,2] :=
  pass_bank b549 valid_words (fuel:=5) (by decide +kernel)
private def b550 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048989, 1048590, 14, 17, 23, 1049367, 1050279, 12, 1050738, 1049512, 1049369, 1050285, 1048714, 1050744, 20, 1048714, 1048682, 1049622, 1050679, 1050890, 1050747,
  1050282, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state550 : Pass 7 [(4,9),(5,3),(6,12),(7,14)] [8,10,11,13,15,0,1,2] :=
  pass_bank b550 valid_words (fuel:=5) (by decide +kernel)
private def b551 : Bank := ⟨words,covers,#[
  1, 1048626, 1050018, 8, 1048632, 1050228, 15, 1050705, 1048872, 1050285, 12, 1050747, 1050288, 1050270, 1050726, 19, 22, 1048714, 1048682, 1050288, 1050748, 1049735, 1050751, 1050266]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state551 : Pass 7 [(4,9),(5,3),(6,12),(7,15)] [8,10,11,13,14,0,1,2] :=
  pass_bank b551 valid_words (fuel:=5) (by decide +kernel)
private def b552 : Bank := ⟨words,covers,#[
  1, 1048626, 1049448, 1049451, 8, 1048590, 13, 18, 1048884, 11, 1050744, 1050751, 1049008, 1050727, 16, 1048682, 1050751, 1050307, 1050312, 21, 1048682, 1048902, 1050307]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state552 : Pass 7 [(4,9),(5,3),(6,12),(7,0)] [8,10,11,13,14,15,1,2] :=
  pass_bank b552 valid_words (fuel:=5) (by decide +kernel)
private def b553 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 16, 19, 1048590, 22, 27, 12, 14, 1049992, 1049279, 1049512, 1049369, 1050754, 1049369, 1048872, 1050727, 1050005, 1048884, 1050282, 1050744, 1050727, 25,
  1050244, 1050751, 1050041, 1050005, 30, 1050235, 1050044, 1050289]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state553 : Pass 7 [(4,9),(5,3),(6,12),(7,1)] [8,10,11,13,14,15,0,2] :=
  pass_bank b553 valid_words (fuel:=5) (by decide +kernel)
private def b554 : Bank := ⟨words,covers,#[
  1, 1048626, 1050771, 1050774, 8, 1048590, 13, 18, 1048884, 1050282, 11, 1049552, 1049008, 1050285, 16, 1050244, 1050300, 1050041, 1050005, 21, 1050235, 1050044, 1050289]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state554 : Pass 7 [(4,9),(5,3),(6,12),(7,2)] [8,10,11,13,14,15,0,1] :=
  pass_bank b554 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b556 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 1048587, 1048590, 1050276, 19, 1050735, 1050315, 1049787, 13, 15, 17, 1050781, 1050786, 1050781, 1050317, 1050321, 1050317, 1050315, 23, 1049878, 1049915, 1050784,
  1050320]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state556 : Pass 7 [(4,9),(5,3),(6,13),(7,10)] [8,11,12,14,15,0,1,2] :=
  pass_bank b556 valid_words (fuel:=5) (by decide +kernel)
private def b557 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 1049766, 11, 1049892, 1049763, 1050787, 1050899, 1050315, 1049884, 1050744, 1050315, 1049884, 1048682, 1050315, 1050282, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state557 : Pass 7 [(4,9),(5,3),(6,13),(7,11)] [8,10,12,14,15,0,1,2] :=
  pass_bank b557 valid_words (fuel:=5) (by decide +kernel)
private def b558 : Bank := ⟨words,covers,#[
  1048620]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state558 : Pass 7 [(4,9),(5,3),(6,13),(7,12)] [8,10,11,14,15,0,1,2] :=
  pass_bank b558 valid_words (fuel:=5) (by decide +kernel)
private def b559 : Bank := ⟨words,covers,#[
  1048623]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state559 : Pass 7 [(4,9),(5,3),(6,13),(7,14)] [8,10,11,12,15,0,1,2] :=
  pass_bank b559 valid_words (fuel:=5) (by decide +kernel)
private def b560 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048629, 1048632, 1050228, 14, 1050705, 1049397, 1050282, 12, 1050744, 1050784, 1050320, 17, 1048714, 1048682, 1050793, 1050323]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state560 : Pass 7 [(4,9),(5,3),(6,13),(7,15)] [8,10,11,12,14,0,1,2] :=
  pass_bank b560 valid_words (fuel:=5) (by decide +kernel)
private def b561 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1049829, 1049832, 1048590, 11, 13, 1049580, 1049902, 1050744, 1048678, 1048682, 1049802, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state561 : Pass 7 [(4,9),(5,3),(6,13),(7,0)] [8,10,11,12,14,15,1,2] :=
  pass_bank b561 valid_words (fuel:=5) (by decide +kernel)
private def b562 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 20, 1048590, 22, 24, 11, 1049902, 1049279, 1049571, 1050796, 1049597, 17, 1049796, 1050801, 1049787, 1050781, 1049951, 1049134, 1048607, 1048678, 1050244,
  1048697, 1050235]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state562 : Pass 7 [(4,9),(5,3),(6,13),(7,1)] [8,10,11,12,14,15,0,2] :=
  pass_bank b562 valid_words (fuel:=5) (by decide +kernel)
private def b563 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1050810, 1050813, 1048590, 11, 13, 1050807, 1050282, 1049279, 1050330, 1050244, 1048697, 1050235]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state563 : Pass 7 [(4,9),(5,3),(6,13),(7,2)] [8,10,11,12,14,15,0,1] :=
  pass_bank b563 valid_words (fuel:=5) (by decide +kernel)
private def b565 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 1048722, 1048590, 1050276, 18, 1050735, 1049787, 12, 14, 16, 1050814, 1050819, 1050814, 1050332, 1050336, 1050332, 1049220, 1049878, 1049915]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state565 : Pass 7 [(4,9),(5,3),(6,14),(7,10)] [8,11,12,13,15,0,1,2] :=
  pass_bank b565 valid_words (fuel:=5) (by decide +kernel)
private def b566 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 1048590, 14, 17, 20, 1048944, 11, 1050822, 1048788, 1050814, 1050164, 1049238, 1049884, 1050744, 1049238, 1049884, 1048682, 1049238, 1050282, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state566 : Pass 7 [(4,9),(5,3),(6,14),(7,11)] [8,10,12,13,15,0,1,2] :=
  pass_bank b566 valid_words (fuel:=5) (by decide +kernel)
private def b567 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 1048590, 8, 11, 17, 1050348, 1048714, 1050744, 14, 1048714, 1048682, 1049724, 1050814, 1050332, 1050825, 1050282, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state567 : Pass 7 [(4,9),(5,3),(6,14),(7,12)] [8,10,11,13,15,0,1,2] :=
  pass_bank b567 valid_words (fuel:=5) (by decide +kernel)
private def b568 : Bank := ⟨words,covers,#[
  1048767]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state568 : Pass 7 [(4,9),(5,3),(6,14),(7,13)] [8,10,11,12,15,0,1,2] :=
  pass_bank b568 valid_words (fuel:=5) (by decide +kernel)
private def b569 : Bank := ⟨words,covers,#[
  1048770]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state569 : Pass 7 [(4,9),(5,3),(6,14),(7,15)] [8,10,11,12,13,0,1,2] :=
  pass_bank b569 valid_words (fuel:=5) (by decide +kernel)
private def b570 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 1050111, 1048590, 16, 18, 1049580, 1049902, 1050744, 1048773, 14, 1050744, 1050817, 1049789, 1048732, 1048682, 1049802, 1048682]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state570 : Pass 7 [(4,9),(5,3),(6,14),(7,0)] [8,10,11,12,13,15,1,2] :=
  pass_bank b570 valid_words (fuel:=5) (by decide +kernel)
private def b571 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 17, 1048590, 19, 21, 11, 1049902, 1049279, 1049571, 1050814, 1049597, 1048773, 1050282, 1050744, 1048732, 1048736, 1048732, 1050244, 1048736, 1050235]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state571 : Pass 7 [(4,9),(5,3),(6,14),(7,1)] [8,10,11,12,13,15,0,2] :=
  pass_bank b571 valid_words (fuel:=5) (by decide +kernel)
private def b572 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 1050831, 1048590, 16, 18, 1049955, 1050282, 1049279, 1048773, 1050282, 14, 1050335, 1050826, 1050348, 1050244, 1048736, 1050235]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state572 : Pass 7 [(4,9),(5,3),(6,14),(7,2)] [8,10,11,12,13,15,0,1] :=
  pass_bank b572 valid_words (fuel:=5) (by decide +kernel)
private def b574 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 18, 28, 1050360, 43, 1050837, 1049301, 12, 14, 16, 1050832, 1049703, 1050832, 1050353, 1049304, 1050353, 1050357, 22, 24, 26, 1050832, 1049703,
  1050832, 1050164, 1049355, 1050164, 31, 35, 39, 33, 34, 2097338, 2097339, 37, 38, 2097340, 2097341, 41, 42, 2097342, 2097343, 1049301, 1049698, 1049309]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state574 : Pass 7 [(4,9),(5,3),(6,15),(7,10)] [8,11,12,13,14,0,1,2] :=
  pass_bank b574 valid_words (fuel:=5) (by decide +kernel)
private def b575 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 14, 1050360, 20, 1050837, 1048872, 1050282, 12, 1050744, 1050832, 1050164, 1048884, 1050366, 18, 1050843, 1048890, 1050840, 24, 1049301, 1049698, 1049309,
  1050832, 1050353]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state575 : Pass 7 [(4,9),(5,3),(6,15),(7,11)] [8,10,12,13,14,0,1,2] :=
  pass_bank b575 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b576 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 8, 1050360, 14, 1050837, 1048884, 1050366, 12, 1050846, 1048890, 1048932, 18, 21, 1048714, 1048682, 1049724, 1050832, 1050353, 1049725, 1049735]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state576 : Pass 7 [(4,9),(5,3),(6,15),(7,12)] [8,10,11,13,14,0,1,2] :=
  pass_bank b576 valid_words (fuel:=5) (by decide +kernel)
private def b577 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048827, 1050360, 14, 1050837, 1049367, 1050189, 12, 1050849, 1050832, 1050353, 17, 1048714, 1048682, 1049518, 1049549]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state577 : Pass 7 [(4,9),(5,3),(6,15),(7,13)] [8,10,11,12,14,0,1,2] :=
  pass_bank b577 valid_words (fuel:=5) (by decide +kernel)
private def b578 : Bank := ⟨words,covers,#[
  1048860]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state578 : Pass 7 [(4,9),(5,3),(6,15),(7,14)] [8,10,11,12,13,0,1,2] :=
  pass_bank b578 valid_words (fuel:=5) (by decide +kernel)
private def b579 : Bank := ⟨words,covers,#[
  1050384]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state579 : Pass 7 [(4,9),(5,3),(6,15),(7,0)] [8,10,11,12,13,14,1,2] :=
  pass_bank b579 valid_words (fuel:=5) (by decide +kernel)
private def b580 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 16, 22, 25, 1048894, 1048916, 12, 14, 1049698, 1049279, 1050832, 1049597, 1049743, 1049597, 1048773, 20, 1050282, 1050744, 1049701, 1049951, 1048872, 1050282,
  1050744, 1048884, 1050366, 1050846]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state580 : Pass 7 [(4,9),(5,3),(6,15),(7,1)] [8,10,11,12,13,14,0,2] :=
  pass_bank b580 valid_words (fuel:=5) (by decide +kernel)
private def b581 : Bank := ⟨words,covers,#[
  1050852]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state581 : Pass 7 [(4,9),(5,3),(6,15),(7,2)] [8,10,11,12,13,14,0,1] :=
  pass_bank b581 valid_words (fuel:=5) (by decide +kernel)
private def b583 : Bank := ⟨words,covers,#[
  1050210]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state583 : Pass 7 [(4,9),(5,3),(6,0),(7,10)] [8,11,12,13,14,15,1,2] :=
  pass_bank b583 valid_words (fuel:=5) (by decide +kernel)
private def b584 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 11, 1048590, 14, 21, 1048872, 1049767, 1050744, 1048884, 1049767, 1050744, 17, 19, 1050262, 1050748, 1050259, 1050859, 1050259, 24, 26, 1050262,
  1048902, 1050259, 1048902, 1050259]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state584 : Pass 7 [(4,9),(5,3),(6,0),(7,11)] [8,10,12,13,14,15,1,2] :=
  pass_bank b584 valid_words (fuel:=5) (by decide +kernel)
private def b585 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 8, 1048590, 13, 18, 1048884, 11, 1050744, 1049775, 1049008, 1050076, 16, 1050466, 1050862, 1050307, 1050312, 21, 1050466, 1048902, 1050307]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state585 : Pass 7 [(4,9),(5,3),(6,0),(7,12)] [8,10,11,13,14,15,1,2] :=
  pass_bank b585 valid_words (fuel:=5) (by decide +kernel)
private def b586 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048827, 1048590, 13, 15, 1049367, 11, 1050744, 1049571, 1050469, 1049134, 1050466, 1049802, 1050466]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state586 : Pass 7 [(4,9),(5,3),(6,0),(7,13)] [8,10,11,12,14,15,1,2] :=
  pass_bank b586 valid_words (fuel:=5) (by decide +kernel)
private def b587 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 13, 1048989, 1048590, 18, 20, 1049367, 11, 1050744, 1050859, 1050472, 1048773, 16, 1050744, 1050868, 1050412, 1049134, 1050466, 1049802, 1050466]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state587 : Pass 7 [(4,9),(5,3),(6,0),(7,14)] [8,10,11,12,13,15,1,2] :=
  pass_bank b587 valid_words (fuel:=5) (by decide +kernel)
private def b588 : Bank := ⟨words,covers,#[
  1050384]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state588 : Pass 7 [(4,9),(5,3),(6,0),(7,15)] [8,10,11,12,13,14,1,2] :=
  pass_bank b588 valid_words (fuel:=5) (by decide +kernel)
private def b589 : Bank := ⟨words,covers,#[
  1, 1049347, 8, 15, 20, 22, 1048996, 24, 11, 13, 1050421, 1050748, 1050415, 1050859, 1050418, 1050076, 18, 1050421, 1050862, 1050424, 1049134, 1050421, 1049134, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state589 : Pass 7 [(4,9),(5,3),(6,0),(7,1)] [8,10,11,12,13,14,15,2] :=
  pass_bank b589 valid_words (fuel:=5) (by decide +kernel)
private def b590 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 15, 20, 22, 1048590, 24, 11, 13, 1050421, 1049571, 1050415, 1049571, 1050418, 1048773, 18, 1050421, 1049787, 1050424, 1048872, 1050421, 1048884, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state590 : Pass 7 [(4,9),(5,3),(6,0),(7,2)] [8,10,11,12,13,14,15,1] :=
  pass_bank b590 valid_words (fuel:=5) (by decide +kernel)
private def b592 : Bank := ⟨words,covers,#[
  1, 1049217, 8, 14, 20, 1048590, 1049347, 1049036, 12, 1049787, 1049923, 1049933, 1050679, 1050890, 1050357, 18, 1049755, 1049834, 1050853, 1050902, 1049340, 1049755, 1049834]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state592 : Pass 7 [(4,9),(5,3),(6,1),(7,10)] [8,11,12,13,14,15,0,2] :=
  pass_bank b592 valid_words (fuel:=5) (by decide +kernel)
private def b593 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 11, 1048590, 14, 21, 1048872, 1049767, 1049840, 1048884, 1049767, 1049840, 17, 19, 1050394, 1050748, 1050391, 1050859, 1050116, 24, 26, 1050388,
  1049735, 1050232, 1050461, 1050232]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state593 : Pass 7 [(4,9),(5,3),(6,1),(7,11)] [8,10,12,13,14,15,0,2] :=
  pass_bank b593 valid_words (fuel:=5) (by decide +kernel)
private def b594 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 8, 1048590, 11, 16, 1048884, 1050282, 1050744, 1050076, 14, 1050394, 1050862, 1050404, 1050122, 19, 1050905, 1050464, 1050289]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state594 : Pass 7 [(4,9),(5,3),(6,1),(7,12)] [8,10,11,13,14,15,0,2] :=
  pass_bank b594 valid_words (fuel:=5) (by decide +kernel)
private def b595 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048827, 1048590, 11, 13, 1049367, 1050282, 1050744, 1049134, 1050394, 1048607, 1050905]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state595 : Pass 7 [(4,9),(5,3),(6,1),(7,13)] [8,10,11,12,14,15,0,2] :=
  pass_bank b595 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
private def b596 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 11, 1048989, 1048590, 14, 16, 1049367, 1050282, 1050744, 1048773, 1050282, 1050744, 1049134, 1050394, 1048607, 1050905]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state596 : Pass 7 [(4,9),(5,3),(6,1),(7,14)] [8,10,11,12,13,15,0,2] :=
  pass_bank b596 valid_words (fuel:=5) (by decide +kernel)
private def b597 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 14, 20, 1048632, 1048996, 1049054, 12, 1049397, 1050282, 1050744, 1050748, 1049735, 1048773, 18, 1050282, 1050744, 1049725, 1049735, 1048872, 1050282, 1050744]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state597 : Pass 7 [(4,9),(5,3),(6,1),(7,15)] [8,10,11,12,13,14,0,2] :=
  pass_bank b597 valid_words (fuel:=5) (by decide +kernel)
private def b598 : Bank := ⟨words,covers,#[
  1, 1049347, 8, 15, 20, 22, 1048996, 24, 11, 13, 1050421, 1050748, 1050415, 1050859, 1050418, 1050076, 18, 1050421, 1050862, 1050424, 1049134, 1050421, 1049134, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state598 : Pass 7 [(4,9),(5,3),(6,1),(7,0)] [8,10,11,12,13,14,15,2] :=
  pass_bank b598 valid_words (fuel:=5) (by decide +kernel)
private def b599 : Bank := ⟨words,covers,#[
  1, 1049036, 8, 15, 20, 22, 1049054, 24, 11, 13, 1050421, 1049735, 1050415, 1050461, 1050418, 1050122, 18, 1050421, 1050464, 1050424, 1048607, 1050421, 1048607, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state599 : Pass 7 [(4,9),(5,3),(6,1),(7,2)] [8,10,11,12,13,14,15,0] :=
  pass_bank b599 valid_words (fuel:=5) (by decide +kernel)
private def b601 : Bank := ⟨words,covers,#[
  1050873]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state601 : Pass 7 [(4,9),(5,3),(6,2),(7,10)] [8,11,12,13,14,15,0,1] :=
  pass_bank b601 valid_words (fuel:=5) (by decide +kernel)
private def b602 : Bank := ⟨words,covers,#[
  1, 1048626, 1049706, 8, 11, 1048590, 14, 21, 1048872, 1050282, 1049840, 1048884, 1050282, 1049840, 17, 19, 1050394, 1050438, 1050391, 1050438, 1050874, 24, 26, 1050388,
  1049735, 1050232, 1050461, 1050232]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state602 : Pass 7 [(4,9),(5,3),(6,2),(7,11)] [8,10,12,13,14,15,0,1] :=
  pass_bank b602 valid_words (fuel:=5) (by decide +kernel)
private def b603 : Bank := ⟨words,covers,#[
  1, 1048626, 1049715, 1048743, 8, 1048590, 13, 18, 1048884, 1050282, 11, 1049775, 1049008, 1050447, 16, 1050394, 1050450, 1050877, 1050122, 21, 1048714, 1050464, 1050289]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state603 : Pass 7 [(4,9),(5,3),(6,2),(7,12)] [8,10,11,13,14,15,0,1] :=
  pass_bank b603 valid_words (fuel:=5) (by decide +kernel)
private def b604 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 1048824, 1048827, 1048590, 13, 15, 1049367, 1050282, 11, 1049571, 1050880, 1050453, 1050394, 1048607, 1048714]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state604 : Pass 7 [(4,9),(5,3),(6,2),(7,13)] [8,10,11,12,14,15,0,1] :=
  pass_bank b604 valid_words (fuel:=5) (by decide +kernel)
private def b605 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 13, 1048989, 1048590, 18, 20, 1049367, 1050282, 11, 1050461, 1050883, 1048773, 1050282, 16, 1050908, 1050412, 1050456, 1050394, 1048607, 1048714]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state605 : Pass 7 [(4,9),(5,3),(6,2),(7,14)] [8,10,11,12,13,15,0,1] :=
  pass_bank b605 valid_words (fuel:=5) (by decide +kernel)
private def b606 : Bank := ⟨words,covers,#[
  1050888]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state606 : Pass 7 [(4,9),(5,3),(6,2),(7,15)] [8,10,11,12,13,14,0,1] :=
  pass_bank b606 valid_words (fuel:=5) (by decide +kernel)
private def b607 : Bank := ⟨words,covers,#[
  1, 1048626, 8, 15, 20, 22, 1048590, 24, 11, 13, 1050421, 1049571, 1050415, 1049571, 1050418, 1048773, 18, 1050421, 1049787, 1050424, 1048872, 1050421, 1048884, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state607 : Pass 7 [(4,9),(5,3),(6,2),(7,0)] [8,10,11,12,13,14,15,1] :=
  pass_bank b607 valid_words (fuel:=5) (by decide +kernel)
private def b608 : Bank := ⟨words,covers,#[
  1, 1049036, 8, 15, 20, 22, 1049054, 24, 11, 13, 1050421, 1049735, 1050415, 1050461, 1050418, 1050122, 18, 1050421, 1050464, 1050424, 1048607, 1050421, 1048607, 1050421,
  26, 29, 28, 29, 4194304, 30]⟩
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem state608 : Pass 7 [(4,9),(5,3),(6,2),(7,1)] [8,10,11,12,13,14,15,0] :=
  pass_bank b608 valid_words (fuel:=5) (by decide +kernel)
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
namespace Size16
theorem state5 : Pass 7 [(4,9),(5,11),(6,13)] [7,8,10,12,14,15,0,1,2,3] := by
  apply pass_split (ys:=[10,12,14,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state6
  · exact state7
  · exact state8
  · exact state9
  · exact state10
  · exact state11
  · exact state12
  · exact state13
theorem state14 : Pass 7 [(4,9),(5,11),(6,14)] [7,8,10,12,13,15,0,1,2,3] := by
  apply pass_split (ys:=[10,12,13,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state15
  · exact state16
  · exact state17
  · exact state18
  · exact state19
  · exact state20
  · exact state21
  · exact state22
theorem state24 : Pass 7 [(4,9),(5,11),(6,15),(7,10)] [8,12,13,14,0,1,2,3] := by
  apply pass_split (ys:=[12,13,14,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state25
  · exact state26
  · exact state27
  · exact state28
  · exact state29
  · exact state30
  · exact state31
theorem state23 : Pass 7 [(4,9),(5,11),(6,15)] [7,8,10,12,13,14,0,1,2,3] := by
  apply pass_split (ys:=[10,12,13,14,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state24
  · exact state32
  · exact state33
  · exact state34
  · exact state35
  · exact state36
  · exact state37
  · exact state38
theorem state39 : Pass 7 [(4,9),(5,11),(6,0)] [7,8,10,12,13,14,15,1,2,3] := by
  apply pass_split (ys:=[10,12,13,14,15,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state40
  · exact state41
  · exact state42
  · exact state43
  · exact state44
  · exact state45
  · exact state46
  · exact state47
theorem state48 : Pass 7 [(4,9),(5,11),(6,1)] [7,8,10,12,13,14,15,0,2,3] := by
  apply pass_split (ys:=[10,12,13,14,15,0,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state49
  · exact state50
  · exact state51
  · exact state52
  · exact state53
  · exact state54
  · exact state55
  · exact state56
theorem state57 : Pass 7 [(4,9),(5,11),(6,2)] [7,8,10,12,13,14,15,0,1,3] := by
  apply pass_split (ys:=[10,12,13,14,15,0,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state58
  · exact state59
  · exact state60
  · exact state61
  · exact state62
  · exact state63
  · exact state64
  · exact state65
theorem state66 : Pass 7 [(4,9),(5,11),(6,3)] [7,8,10,12,13,14,15,0,1,2] := by
  apply pass_split (ys:=[10,12,13,14,15,0,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state67
  · exact state68
  · exact state69
  · exact state70
  · exact state71
  · exact state72
  · exact state73
  · exact state74
theorem state2 : Pass 7 [(4,9),(5,11)] [6,7,8,10,12,13,14,15,0,1,2,3] := by
  apply pass_split (ys:=[10,12,13,14,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state3
  · exact state4
  · exact state5
  · exact state14
  · exact state23
  · exact state39
  · exact state48
  · exact state57
  · exact state66
theorem state76 : Pass 7 [(4,9),(5,12),(6,10)] [7,8,11,13,14,15,0,1,2,3] := by
  apply pass_split (ys:=[11,13,14,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state77
  · exact state78
  · exact state79
  · exact state80
  · exact state81
  · exact state82
  · exact state83
  · exact state84
theorem state87 : Pass 7 [(4,9),(5,12),(6,14)] [7,8,10,11,13,15,0,1,2,3] := by
  apply pass_split (ys:=[10,11,13,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state88
  · exact state89
  · exact state90
  · exact state91
  · exact state92
  · exact state93
  · exact state94
  · exact state95
theorem state96 : Pass 7 [(4,9),(5,12),(6,15)] [7,8,10,11,13,14,0,1,2,3] := by
  apply pass_split (ys:=[10,11,13,14,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state97
  · exact state98
  · exact state99
  · exact state100
  · exact state101
  · exact state102
  · exact state103
  · exact state104
theorem state105 : Pass 7 [(4,9),(5,12),(6,0)] [7,8,10,11,13,14,15,1,2,3] := by
  apply pass_split (ys:=[10,11,13,14,15,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state106
  · exact state107
  · exact state108
  · exact state109
  · exact state110
  · exact state111
  · exact state112
  · exact state113
theorem state114 : Pass 7 [(4,9),(5,12),(6,1)] [7,8,10,11,13,14,15,0,2,3] := by
  apply pass_split (ys:=[10,11,13,14,15,0,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state115
  · exact state116
  · exact state117
  · exact state118
  · exact state119
  · exact state120
  · exact state121
  · exact state122
theorem state123 : Pass 7 [(4,9),(5,12),(6,2)] [7,8,10,11,13,14,15,0,1,3] := by
  apply pass_split (ys:=[10,11,13,14,15,0,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state124
  · exact state125
  · exact state126
  · exact state127
  · exact state128
  · exact state129
  · exact state130
  · exact state131
theorem state132 : Pass 7 [(4,9),(5,12),(6,3)] [7,8,10,11,13,14,15,0,1,2] := by
  apply pass_split (ys:=[10,11,13,14,15,0,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state133
  · exact state134
  · exact state135
  · exact state136
  · exact state137
  · exact state138
  · exact state139
  · exact state140
theorem state75 : Pass 7 [(4,9),(5,12)] [6,7,8,10,11,13,14,15,0,1,2,3] := by
  apply pass_split (ys:=[10,11,13,14,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state76
  · exact state85
  · exact state86
  · exact state87
  · exact state96
  · exact state105
  · exact state114
  · exact state123
  · exact state132
theorem state142 : Pass 7 [(4,9),(5,13),(6,10)] [7,8,11,12,14,15,0,1,2,3] := by
  apply pass_split (ys:=[11,12,14,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state143
  · exact state144
  · exact state145
  · exact state146
  · exact state147
  · exact state148
  · exact state149
  · exact state150
theorem state151 : Pass 7 [(4,9),(5,13),(6,11)] [7,8,10,12,14,15,0,1,2,3] := by
  apply pass_split (ys:=[10,12,14,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state152
  · exact state153
  · exact state154
  · exact state155
  · exact state156
  · exact state157
  · exact state158
  · exact state159
theorem state162 : Pass 7 [(4,9),(5,13),(6,15)] [7,8,10,11,12,14,0,1,2,3] := by
  apply pass_split (ys:=[10,11,12,14,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state163
  · exact state164
  · exact state165
  · exact state166
  · exact state167
  · exact state168
  · exact state169
  · exact state170
theorem state171 : Pass 7 [(4,9),(5,13),(6,0)] [7,8,10,11,12,14,15,1,2,3] := by
  apply pass_split (ys:=[10,11,12,14,15,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state172
  · exact state173
  · exact state174
  · exact state175
  · exact state176
  · exact state177
  · exact state178
  · exact state179
theorem state180 : Pass 7 [(4,9),(5,13),(6,1)] [7,8,10,11,12,14,15,0,2,3] := by
  apply pass_split (ys:=[10,11,12,14,15,0,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state181
  · exact state182
  · exact state183
  · exact state184
  · exact state185
  · exact state186
  · exact state187
  · exact state188
theorem state189 : Pass 7 [(4,9),(5,13),(6,2)] [7,8,10,11,12,14,15,0,1,3] := by
  apply pass_split (ys:=[10,11,12,14,15,0,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state190
  · exact state191
  · exact state192
  · exact state193
  · exact state194
  · exact state195
  · exact state196
  · exact state197
theorem state198 : Pass 7 [(4,9),(5,13),(6,3)] [7,8,10,11,12,14,15,0,1,2] := by
  apply pass_split (ys:=[10,11,12,14,15,0,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state199
  · exact state200
  · exact state201
  · exact state202
  · exact state203
  · exact state204
  · exact state205
  · exact state206
theorem state141 : Pass 7 [(4,9),(5,13)] [6,7,8,10,11,12,14,15,0,1,2,3] := by
  apply pass_split (ys:=[10,11,12,14,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state142
  · exact state151
  · exact state160
  · exact state161
  · exact state162
  · exact state171
  · exact state180
  · exact state189
  · exact state198
theorem state212 : Pass 7 [(4,9),(5,14),(6,10),(7,15)] [8,11,12,13,0,1,2,3] := by
  apply pass_split (ys:=[11,12,13,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state213
  · exact state214
  · exact state215
  · exact state216
  · exact state217
  · exact state218
  · exact state219
theorem state208 : Pass 7 [(4,9),(5,14),(6,10)] [7,8,11,12,13,15,0,1,2,3] := by
  apply pass_split (ys:=[11,12,13,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state209
  · exact state210
  · exact state211
  · exact state212
  · exact state220
  · exact state221
  · exact state222
  · exact state223
theorem state224 : Pass 7 [(4,9),(5,14),(6,11)] [7,8,10,12,13,15,0,1,2,3] := by
  apply pass_split (ys:=[10,12,13,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state225
  · exact state226
  · exact state227
  · exact state228
  · exact state229
  · exact state230
  · exact state231
  · exact state232
theorem state233 : Pass 7 [(4,9),(5,14),(6,12)] [7,8,10,11,13,15,0,1,2,3] := by
  apply pass_split (ys:=[10,11,13,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state234
  · exact state235
  · exact state236
  · exact state237
  · exact state238
  · exact state239
  · exact state240
  · exact state241
theorem state244 : Pass 7 [(4,9),(5,14),(6,0)] [7,8,10,11,12,13,15,1,2,3] := by
  apply pass_split (ys:=[10,11,12,13,15,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state245
  · exact state246
  · exact state247
  · exact state248
  · exact state249
  · exact state250
  · exact state251
  · exact state252
theorem state253 : Pass 7 [(4,9),(5,14),(6,1)] [7,8,10,11,12,13,15,0,2,3] := by
  apply pass_split (ys:=[10,11,12,13,15,0,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state254
  · exact state255
  · exact state256
  · exact state257
  · exact state258
  · exact state259
  · exact state260
  · exact state261
theorem state262 : Pass 7 [(4,9),(5,14),(6,2)] [7,8,10,11,12,13,15,0,1,3] := by
  apply pass_split (ys:=[10,11,12,13,15,0,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state263
  · exact state264
  · exact state265
  · exact state266
  · exact state267
  · exact state268
  · exact state269
  · exact state270
theorem state271 : Pass 7 [(4,9),(5,14),(6,3)] [7,8,10,11,12,13,15,0,1,2] := by
  apply pass_split (ys:=[10,11,12,13,15,0,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state272
  · exact state273
  · exact state274
  · exact state275
  · exact state276
  · exact state277
  · exact state278
  · exact state279
theorem state207 : Pass 7 [(4,9),(5,14)] [6,7,8,10,11,12,13,15,0,1,2,3] := by
  apply pass_split (ys:=[10,11,12,13,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state208
  · exact state224
  · exact state233
  · exact state242
  · exact state243
  · exact state244
  · exact state253
  · exact state262
  · exact state271
theorem state282 : Pass 7 [(4,9),(5,0),(6,10)] [7,8,11,12,13,14,15,1,2,3] := by
  apply pass_split (ys:=[11,12,13,14,15,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state283
  · exact state284
  · exact state285
  · exact state286
  · exact state287
  · exact state288
  · exact state289
  · exact state290
theorem state291 : Pass 7 [(4,9),(5,0),(6,11)] [7,8,10,12,13,14,15,1,2,3] := by
  apply pass_split (ys:=[10,12,13,14,15,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state292
  · exact state293
  · exact state294
  · exact state295
  · exact state296
  · exact state297
  · exact state298
  · exact state299
theorem state300 : Pass 7 [(4,9),(5,0),(6,12)] [7,8,10,11,13,14,15,1,2,3] := by
  apply pass_split (ys:=[10,11,13,14,15,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state301
  · exact state302
  · exact state303
  · exact state304
  · exact state305
  · exact state306
  · exact state307
  · exact state308
theorem state309 : Pass 7 [(4,9),(5,0),(6,13)] [7,8,10,11,12,14,15,1,2,3] := by
  apply pass_split (ys:=[10,11,12,14,15,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state310
  · exact state311
  · exact state312
  · exact state313
  · exact state314
  · exact state315
  · exact state316
  · exact state317
theorem state318 : Pass 7 [(4,9),(5,0),(6,14)] [7,8,10,11,12,13,15,1,2,3] := by
  apply pass_split (ys:=[10,11,12,13,15,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state319
  · exact state320
  · exact state321
  · exact state322
  · exact state323
  · exact state324
  · exact state325
  · exact state326
theorem state327 : Pass 7 [(4,9),(5,0),(6,15)] [7,8,10,11,12,13,14,1,2,3] := by
  apply pass_split (ys:=[10,11,12,13,14,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state328
  · exact state329
  · exact state330
  · exact state331
  · exact state332
  · exact state333
  · exact state334
  · exact state335
theorem state336 : Pass 7 [(4,9),(5,0),(6,1)] [7,8,10,11,12,13,14,15,2,3] := by
  apply pass_split (ys:=[10,11,12,13,14,15,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state337
  · exact state338
  · exact state339
  · exact state340
  · exact state341
  · exact state342
  · exact state343
  · exact state344
theorem state345 : Pass 7 [(4,9),(5,0),(6,2)] [7,8,10,11,12,13,14,15,1,3] := by
  apply pass_split (ys:=[10,11,12,13,14,15,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state346
  · exact state347
  · exact state348
  · exact state349
  · exact state350
  · exact state351
  · exact state352
  · exact state353
theorem state354 : Pass 7 [(4,9),(5,0),(6,3)] [7,8,10,11,12,13,14,15,1,2] := by
  apply pass_split (ys:=[10,11,12,13,14,15,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state355
  · exact state356
  · exact state357
  · exact state358
  · exact state359
  · exact state360
  · exact state361
  · exact state362
theorem state281 : Pass 7 [(4,9),(5,0)] [6,7,8,10,11,12,13,14,15,1,2,3] := by
  apply pass_split (ys:=[10,11,12,13,14,15,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state282
  · exact state291
  · exact state300
  · exact state309
  · exact state318
  · exact state327
  · exact state336
  · exact state345
  · exact state354
theorem state364 : Pass 7 [(4,9),(5,1),(6,10)] [7,8,11,12,13,14,15,0,2,3] := by
  apply pass_split (ys:=[11,12,13,14,15,0,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state365
  · exact state366
  · exact state367
  · exact state368
  · exact state369
  · exact state370
  · exact state371
  · exact state372
theorem state373 : Pass 7 [(4,9),(5,1),(6,11)] [7,8,10,12,13,14,15,0,2,3] := by
  apply pass_split (ys:=[10,12,13,14,15,0,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state374
  · exact state375
  · exact state376
  · exact state377
  · exact state378
  · exact state379
  · exact state380
  · exact state381
theorem state382 : Pass 7 [(4,9),(5,1),(6,12)] [7,8,10,11,13,14,15,0,2,3] := by
  apply pass_split (ys:=[10,11,13,14,15,0,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state383
  · exact state384
  · exact state385
  · exact state386
  · exact state387
  · exact state388
  · exact state389
  · exact state390
theorem state391 : Pass 7 [(4,9),(5,1),(6,13)] [7,8,10,11,12,14,15,0,2,3] := by
  apply pass_split (ys:=[10,11,12,14,15,0,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state392
  · exact state393
  · exact state394
  · exact state395
  · exact state396
  · exact state397
  · exact state398
  · exact state399
theorem state400 : Pass 7 [(4,9),(5,1),(6,14)] [7,8,10,11,12,13,15,0,2,3] := by
  apply pass_split (ys:=[10,11,12,13,15,0,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state401
  · exact state402
  · exact state403
  · exact state404
  · exact state405
  · exact state406
  · exact state407
  · exact state408
theorem state409 : Pass 7 [(4,9),(5,1),(6,15)] [7,8,10,11,12,13,14,0,2,3] := by
  apply pass_split (ys:=[10,11,12,13,14,0,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state410
  · exact state411
  · exact state412
  · exact state413
  · exact state414
  · exact state415
  · exact state416
  · exact state417
theorem state418 : Pass 7 [(4,9),(5,1),(6,0)] [7,8,10,11,12,13,14,15,2,3] := by
  apply pass_split (ys:=[10,11,12,13,14,15,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state419
  · exact state420
  · exact state421
  · exact state422
  · exact state423
  · exact state424
  · exact state425
  · exact state426
theorem state427 : Pass 7 [(4,9),(5,1),(6,2)] [7,8,10,11,12,13,14,15,0,3] := by
  apply pass_split (ys:=[10,11,12,13,14,15,0,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state428
  · exact state429
  · exact state430
  · exact state431
  · exact state432
  · exact state433
  · exact state434
  · exact state435
theorem state436 : Pass 7 [(4,9),(5,1),(6,3)] [7,8,10,11,12,13,14,15,0,2] := by
  apply pass_split (ys:=[10,11,12,13,14,15,0,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state437
  · exact state438
  · exact state439
  · exact state440
  · exact state441
  · exact state442
  · exact state443
  · exact state444
theorem state363 : Pass 7 [(4,9),(5,1)] [6,7,8,10,11,12,13,14,15,0,2,3] := by
  apply pass_split (ys:=[10,11,12,13,14,15,0,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state364
  · exact state373
  · exact state382
  · exact state391
  · exact state400
  · exact state409
  · exact state418
  · exact state427
  · exact state436
theorem state446 : Pass 7 [(4,9),(5,2),(6,10)] [7,8,11,12,13,14,15,0,1,3] := by
  apply pass_split (ys:=[11,12,13,14,15,0,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state447
  · exact state448
  · exact state449
  · exact state450
  · exact state451
  · exact state452
  · exact state453
  · exact state454
theorem state455 : Pass 7 [(4,9),(5,2),(6,11)] [7,8,10,12,13,14,15,0,1,3] := by
  apply pass_split (ys:=[10,12,13,14,15,0,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state456
  · exact state457
  · exact state458
  · exact state459
  · exact state460
  · exact state461
  · exact state462
  · exact state463
theorem state464 : Pass 7 [(4,9),(5,2),(6,12)] [7,8,10,11,13,14,15,0,1,3] := by
  apply pass_split (ys:=[10,11,13,14,15,0,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state465
  · exact state466
  · exact state467
  · exact state468
  · exact state469
  · exact state470
  · exact state471
  · exact state472
theorem state473 : Pass 7 [(4,9),(5,2),(6,13)] [7,8,10,11,12,14,15,0,1,3] := by
  apply pass_split (ys:=[10,11,12,14,15,0,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state474
  · exact state475
  · exact state476
  · exact state477
  · exact state478
  · exact state479
  · exact state480
  · exact state481
theorem state482 : Pass 7 [(4,9),(5,2),(6,14)] [7,8,10,11,12,13,15,0,1,3] := by
  apply pass_split (ys:=[10,11,12,13,15,0,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state483
  · exact state484
  · exact state485
  · exact state486
  · exact state487
  · exact state488
  · exact state489
  · exact state490
theorem state491 : Pass 7 [(4,9),(5,2),(6,15)] [7,8,10,11,12,13,14,0,1,3] := by
  apply pass_split (ys:=[10,11,12,13,14,0,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state492
  · exact state493
  · exact state494
  · exact state495
  · exact state496
  · exact state497
  · exact state498
  · exact state499
theorem state500 : Pass 7 [(4,9),(5,2),(6,0)] [7,8,10,11,12,13,14,15,1,3] := by
  apply pass_split (ys:=[10,11,12,13,14,15,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state501
  · exact state502
  · exact state503
  · exact state504
  · exact state505
  · exact state506
  · exact state507
  · exact state508
theorem state509 : Pass 7 [(4,9),(5,2),(6,1)] [7,8,10,11,12,13,14,15,0,3] := by
  apply pass_split (ys:=[10,11,12,13,14,15,0,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state510
  · exact state511
  · exact state512
  · exact state513
  · exact state514
  · exact state515
  · exact state516
  · exact state517
theorem state518 : Pass 7 [(4,9),(5,2),(6,3)] [7,8,10,11,12,13,14,15,0,1] := by
  apply pass_split (ys:=[10,11,12,13,14,15,0,1]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state519
  · exact state520
  · exact state521
  · exact state522
  · exact state523
  · exact state524
  · exact state525
  · exact state526
theorem state445 : Pass 7 [(4,9),(5,2)] [6,7,8,10,11,12,13,14,15,0,1,3] := by
  apply pass_split (ys:=[10,11,12,13,14,15,0,1,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state446
  · exact state455
  · exact state464
  · exact state473
  · exact state482
  · exact state491
  · exact state500
  · exact state509
  · exact state518
theorem state528 : Pass 7 [(4,9),(5,3),(6,10)] [7,8,11,12,13,14,15,0,1,2] := by
  apply pass_split (ys:=[11,12,13,14,15,0,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state529
  · exact state530
  · exact state531
  · exact state532
  · exact state533
  · exact state534
  · exact state535
  · exact state536
theorem state537 : Pass 7 [(4,9),(5,3),(6,11)] [7,8,10,12,13,14,15,0,1,2] := by
  apply pass_split (ys:=[10,12,13,14,15,0,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state538
  · exact state539
  · exact state540
  · exact state541
  · exact state542
  · exact state543
  · exact state544
  · exact state545
theorem state546 : Pass 7 [(4,9),(5,3),(6,12)] [7,8,10,11,13,14,15,0,1,2] := by
  apply pass_split (ys:=[10,11,13,14,15,0,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state547
  · exact state548
  · exact state549
  · exact state550
  · exact state551
  · exact state552
  · exact state553
  · exact state554
theorem state555 : Pass 7 [(4,9),(5,3),(6,13)] [7,8,10,11,12,14,15,0,1,2] := by
  apply pass_split (ys:=[10,11,12,14,15,0,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state556
  · exact state557
  · exact state558
  · exact state559
  · exact state560
  · exact state561
  · exact state562
  · exact state563
theorem state564 : Pass 7 [(4,9),(5,3),(6,14)] [7,8,10,11,12,13,15,0,1,2] := by
  apply pass_split (ys:=[10,11,12,13,15,0,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state565
  · exact state566
  · exact state567
  · exact state568
  · exact state569
  · exact state570
  · exact state571
  · exact state572
theorem state573 : Pass 7 [(4,9),(5,3),(6,15)] [7,8,10,11,12,13,14,0,1,2] := by
  apply pass_split (ys:=[10,11,12,13,14,0,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state574
  · exact state575
  · exact state576
  · exact state577
  · exact state578
  · exact state579
  · exact state580
  · exact state581
theorem state582 : Pass 7 [(4,9),(5,3),(6,0)] [7,8,10,11,12,13,14,15,1,2] := by
  apply pass_split (ys:=[10,11,12,13,14,15,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state583
  · exact state584
  · exact state585
  · exact state586
  · exact state587
  · exact state588
  · exact state589
  · exact state590
theorem state591 : Pass 7 [(4,9),(5,3),(6,1)] [7,8,10,11,12,13,14,15,0,2] := by
  apply pass_split (ys:=[10,11,12,13,14,15,0,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state592
  · exact state593
  · exact state594
  · exact state595
  · exact state596
  · exact state597
  · exact state598
  · exact state599
theorem state600 : Pass 7 [(4,9),(5,3),(6,2)] [7,8,10,11,12,13,14,15,0,1] := by
  apply pass_split (ys:=[10,11,12,13,14,15,0,1]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state601
  · exact state602
  · exact state603
  · exact state604
  · exact state605
  · exact state606
  · exact state607
  · exact state608
theorem state527 : Pass 7 [(4,9),(5,3)] [6,7,8,10,11,12,13,14,15,0,1,2] := by
  apply pass_split (ys:=[10,11,12,13,14,15,0,1,2]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state528
  · exact state537
  · exact state546
  · exact state555
  · exact state564
  · exact state573
  · exact state582
  · exact state591
  · exact state600
theorem state0 : Pass 7 [(4,9)] [5,6,7,8,10,11,12,13,14,15,0,1,2,3] := by
  apply pass_split (ys:=[10,11,12,13,14,15,0,1,2,3]) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact state1
  · exact state2
  · exact state75
  · exact state141
  · exact state207
  · exact state280
  · exact state281
  · exact state363
  · exact state445
  · exact state527
theorem verified : Pass 7 (top 7) (free 7) := state0
end Size16
end SquarePentagon
end

section
namespace SquarePentagon
theorem original : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 :=
  original_of Size14.verified Size16.verified
end SquarePentagon
end

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := SquarePentagon.original
