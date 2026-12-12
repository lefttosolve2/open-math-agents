import OMAReductions.R_arxiv_2303_12046_R1
import Mathlib

/-!
# Linear saturation for the family in reduction R1, case H1

For each fixed graph in this family and each fixed edge probability strictly
between zero and one, its saturation number in the binomial random graph is at
most a constant times the order with probability tending to one.

The statement of the original conjecture is by Sahar Diskin, Ilay Hoshen and
Maksim Zhukovskii, arXiv:2303.12046, Conjecture 1.3. The Open Math Agents
statement is by @max-otc and its split into H1 and H2 is by @pmaster.
This file proves H1 for every value of its family parameter.
https://arxiv.org/abs/2303.12046

Split the host into two independent binomial graphs. In the first, pack a
sequence of shrinking stages. Each stage has four parts with a clique core in
each part and disjoint four-vertex cliques across the parts. In the second
graph assign pairs of vertices in earlier columns to the later vertices by
matchings. Eight shifts modulo 32 prevent triangles from spanning three stages.

Within a part the core covers every edge. The restrictions on triangles force
any putative forbidden copy into a single part, where that cover is too small.
An edge outside the stated budget completes an explicit copy. Double counting
over the later vertices gives a linear budget. The two finite failure estimates
are proved for independent edge bits and transferred to the host probability.
-/

/-! ## The forbidden graph and the finite certificate -/

namespace SaturationFamily
def graph (m : ℕ) : SimpleGraph (Fin (m+7)) :=
  SimpleGraph.fromRel (fun i j => i.val < j.val ∧
    ((4 ≤ j.val ∧ (i.val < 2 ∨ 4 ≤ i.val)) ∨
     (j.val = 2 ∧ i.val ≤ 1) ∨ (j.val = 3 ∧ (i.val = 0 ∨ i.val = 2))))

def v (m k : ℕ) (hk : k < 7) : Fin (m+7) := ⟨k, by omega⟩

private theorem into_nat {m : ℕ} {x y : Fin (m+7)} : (graph m).Adj x y ↔
      (x.val < y.val ∧ ((4 ≤ y.val ∧ (x.val < 2 ∨ 4 ≤ x.val)) ∨
        (y.val = 2 ∧ x.val ≤ 1) ∨ (y.val = 3 ∧ (x.val = 0 ∨ x.val = 2)))) ∨
      (y.val < x.val ∧ ((4 ≤ x.val ∧ (y.val < 2 ∨ 4 ≤ y.val)) ∨
        (x.val = 2 ∧ y.val ≤ 1) ∨ (x.val = 3 ∧ (y.val = 0 ∨ y.val = 2)))) := by
  change (_ ≠ _ ∧ _) ↔ _
  rw [Fin.ne_iff_vne]
  omega


private def side {m : ℕ} (i : Fin (m+7)) : Bool := decide (i.val=1 ∨ 4 ≤ i.val)

private theorem same_side {m : ℕ} {i j : Fin (m+7)} (hne : i ≠ j) (hs : side i = side j) :
    (graph m).Adj i j := by
  have hneq := (Fin.ne_iff_vne _ _).mp hne
  have hiff : (i.val=1 ∨ 4 ≤ i.val) ↔ (j.val=1 ∨ 4 ≤ j.val) := by
    simpa only [side, decide_eq_decide] using hs
  rw [into_nat]
  omega

def inBase {m : ℕ} (i : Fin (m+7)) : Prop := i.val < 2 ∨ 4 ≤ i.val

/-- The two distinguished vertices and their common tail clique already map into the host. -/
def baseMaps {V : Type*} (m : ℕ) (S : SimpleGraph V) (f : Fin (m+7) ↪ V) : Prop :=
  ∀ i j, inBase i → inBase j → (graph m).Adj i j → S.Adj (f i) (f j)

theorem free_of_local_covers {V : Type*} {m : ℕ} {S : SimpleGraph V}
    (localize : ∀ f : Fin (m+7) ↪ V, baseMaps m S f →
      ∃ P Q : Finset V, Q.card ≤ m+4 ∧
        (∀ i, inBase i → f i ∈ P) ∧
        (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ z, S.Adj x z → S.Adj y z → z ∈ P) ∧
        (∀ x ∈ P, ∀ y ∈ P, S.Adj x y → x ∈ Q ∨ y ∈ Q)) :
    ¬ (graph m).IsContained S := by
  classical
  rintro ⟨f⟩
  obtain ⟨P,Q,hq,base,close,cover⟩ := localize f.toEmbedding (fun _ _ _ _ h => f.toHom.map_adj h)
  change ∀ i, inBase i → f.toHom i ∈ P at base
  let a := v m 0 (by decide)
  let b := v m 1 (by decide)
  let c := v m 2 (by decide)
  let d := v m 3 (by decide)
  have ha := base a (Or.inl (by change 0<2; decide))
  have hb := base b (Or.inl (by change 1<2; decide))
  have eac : (graph m).Adj a c := by rw [into_nat]; simp [a,b,c,d,v]
  have ebc : (graph m).Adj b c := by rw [into_nat]; simp [a,b,c,d,v]
  have ead : (graph m).Adj a d := by rw [into_nat]; simp [a,b,c,d,v]
  have ecd : (graph m).Adj c d := by rw [into_nat]; simp [a,b,c,d,v]
  have hab : a ≠ b := fun h => by have v := congrArg Fin.val h; change 0=1 at v; omega
  have hc := close _ ha _ hb (f.injective.ne hab) _ (f.toHom.map_adj eac) (f.toHom.map_adj ebc)
  have hd := close _ ha _ hc (f.injective.ne eac.ne) _ (f.toHom.map_adj ead) (f.toHom.map_adj ecd)
  have inside (i : Fin (m+7)) : f.toHom i ∈ P := by
    by_cases hi : inBase i
    · exact base i hi
    · unfold inBase at hi
      rcases (show i.val=2 ∨ i.val=3 by omega) with eq|eq
      · exact (show i=c from Fin.ext eq) ▸ hc
      · exact (show i=d from Fin.ext eq) ▸ hd
  let tag (i : Fin (m+7)) : Q ⊕ Bool :=
    if h : f.toHom i ∈ Q then Sum.inl ⟨f.toHom i,h⟩ else Sum.inr (side i)
  have hinj : Function.Injective tag := by
    intro i j he
    by_cases hi : f.toHom i ∈ Q <;> by_cases hj : f.toHom j ∈ Q
    · simp only [tag, dif_pos hi, dif_pos hj, Sum.inl.injEq, Subtype.mk.injEq] at he
      exact f.injective he
    · have bad : (Sum.inl ⟨f.toHom i,hi⟩ : Q ⊕ Bool) = Sum.inr (side j) := by simpa only [tag, dif_pos hi, dif_neg hj] using he
      cases bad
    · have bad : (Sum.inr (side i) : Q ⊕ Bool) = Sum.inl ⟨f.toHom j,hj⟩ := by simpa only [tag, dif_neg hi, dif_pos hj] using he
      cases bad
    · simp only [tag,dif_neg hi,dif_neg hj,Sum.inr.injEq] at he
      by_contra h
      exact (cover _ (inside i) _ (inside j) (f.toHom.map_adj (same_side h he))).elim hi hj
  have bound := Fintype.card_le_of_injective tag hinj
  simp at bound
  omega


open Filter OMA.S_arxiv_2303_12046
open OMA.R_arxiv_2303_12046_R1 (pattern_copy_iff)

/-- The finite certificate for an input graph of order n with the supplied edge budget. -/
def certificate {n : ℕ} (m : ℕ) (G : SimpleGraph (Fin n)) (budget : ℕ) : Prop :=
  ∃ S B : SimpleGraph (Fin n), S ≤ G ∧ ¬ (graph m).IsContained S ∧
    B.edgeSet.ncard ≤ budget ∧ ∀ x y, G.Adj x y → ¬ B.Adj x y →
      (graph m).IsContained (S ⊔ SimpleGraph.edge x y)

theorem host_iff : OMA.R_arxiv_2303_12046_R1.H1 ↔
    ∀ (m : ℕ) (p : ℝ), 0 < p → p < 1 → ∃ C : ℕ,
      Tendsto (fun n : ℕ => prob n p {G | certificate m G (C*n)}) atTop (nhds 1) := by
  constructor
  · intro h m p hp h₁
    obtain ⟨C,hC⟩ := h (m+7) m (graph m) ⟨SimpleGraph.Iso.refl⟩ p hp h₁
    refine ⟨C,?_⟩
    simpa only [certificate, graph, ← pattern_copy_iff] using hC
  · intro h k m F iso p hp h₁
    obtain ⟨C,hC⟩ := h m p hp h₁
    obtain ⟨iso⟩ := iso
    have copies {n : ℕ} (T : SimpleGraph (Fin n)) : F.IsContained T ↔ (graph m).IsContained T :=
      ⟨fun a => iso.symm.isContained.trans a, fun a => iso.isContained.trans a⟩
    refine ⟨C,?_⟩
    simpa only [certificate, copies, graph, ← pattern_copy_iff] using hC

end SaturationFamily

namespace SaturationFamily

def extendsTriangle {V : Type*} (S : SimpleGraph V) (a b c z : V) : Prop :=
  S.Adj a z ∧ S.Adj b z ∧ S.Adj c z

private theorem base_adj_tail {m : ℕ} {i j : Fin (m+7)} (hi : inBase i)
    (hj : 4 ≤ j.val) (hne : i ≠ j) : (graph m).Adj i j := by
  simp only [graph,SimpleGraph.fromRel_adj,Fin.ne_iff_vne]
  have hne' := (Fin.ne_iff_vne _ _).mp hne
  unfold inBase at hi
  omega

/-- A transversal triangle with two different extensions is the only possible obstruction
once each part has a small vertex cover and each outside vertex meets it at most once. -/
theorem free_by_parts {V I : Type*} [Fintype V] {S : SimpleGraph V} {m : ℕ}
    (part : V → I) (cover : I → Finset V)
    (size : ∀ i, (cover i).card ≤ m+4)
    (inside : ∀ x y, part x = part y → S.Adj x y → x ∈ cover (part x) ∨ y ∈ cover (part x))
    (closed : ∀ x y z, part x = part y → x ≠ y → S.Adj x z → S.Adj y z → part z = part x)
    (triangles : ∀ a b c u w, S.Adj a b → S.Adj a c → S.Adj b c →
      extendsTriangle S a b c u → extendsTriangle S a b c w → u ≠ w →
      part a = part b ∨ part a = part c ∨ part b = part c) :
    ¬ (graph m).IsContained S := by
  classical
  apply free_of_local_covers
  intro f hf
  have home (a b : Fin (m+7)) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (ne : a ≠ b)
      (same : part (f a) = part (f b)) : ∀ i, inBase i → part (f i) = part (f a) := by
    intro i hi
    by_cases ia : i = a
    · rw [ia]
    by_cases ib : i = b
    · simpa only [ib] using same.symm
    exact closed _ _ _ same (f.injective.ne ne)
      (hf i a hi (Or.inr ha) (base_adj_tail hi ha ia)).symm
      (hf i b hi (Or.inr hb) (base_adj_tail hi hb ib)).symm
  have E {i j : ℕ} (hi : i < 7) (hj : j < 7) (hbase : i < 2 ∨ 4 ≤ i) (ht : 4 ≤ j) (hne : i ≠ j) :
      S.Adj (f (v m i hi)) (f (v m j hj)) :=
    hf _ _ hbase (Or.inr ht) (base_adj_tail hbase ht (fun e => hne (congrArg Fin.val e)))
  have extSmall {i : ℕ} (hi : i < 2) : extendsTriangle S (f (v m 4 (by decide)))
      (f (v m 5 (by decide))) (f (v m 6 (by decide))) (f (v m i (by omega))) :=
    ⟨(E (by omega) (by decide) (Or.inl hi) (by decide) (by omega)).symm,
     (E (by omega) (by decide) (Or.inl hi) (by decide) (by omega)).symm,
     (E (by omega) (by decide) (Or.inl hi) (by decide) (by omega)).symm⟩
  have ab := E (i:=4) (j:=5) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ac := E (i:=4) (j:=6) (by decide) (by decide) (by decide) (by decide) (by decide)
  have bc := E (i:=5) (j:=6) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ne01 : f (v m 0 (by decide)) ≠ f (v m 1 (by decide)) :=
    f.injective.ne (fun h => by have e := congrArg Fin.val h; change 0=1 at e; omega)
  have common : ∃ z, ∀ i, inBase i → part (f i) = z := by
    rcases triangles _ _ _ _ _ ab ac bc (extSmall (i:=0) (by decide))
      (extSmall (i:=1) (by decide)) ne01 with ab'|ac'|bc'
    · exact ⟨_,home _ _ (by change 4 ≤ 4; decide) (by change 4 ≤ 5; decide)
        (fun e => ab.ne (congrArg f e)) ab'⟩
    · exact ⟨_,home _ _ (by change 4 ≤ 4; decide) (by change 4 ≤ 6; decide)
        (fun e => ac.ne (congrArg f e)) ac'⟩
    · exact ⟨_,home _ _ (by change 4 ≤ 5; decide) (by change 4 ≤ 6; decide)
        (fun e => bc.ne (congrArg f e)) bc'⟩
  obtain ⟨z,hz⟩ := common
  refine ⟨Finset.univ.filter (fun x : V => part x=z), cover z, size z,?_,?_,?_⟩
  · simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hz
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    intro x hx y hy ne t xt yt
    exact (closed _ _ _ (hx.trans hy.symm) ne xt yt).trans hx
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    intro x hx y hy xy
    simpa only [← hx] using inside _ _ (hx.trans hy.symm) xy

end SaturationFamily

namespace SaturationFamily
open OMA.R_arxiv_2303_12046_R1 (pattern_copy_iff)

private def combine {V : Type*} {m : ℕ} (front : Fin 4 ↪ V) (tail : Fin (m+3) ↪ V)
    (apart : ∀ i j, front i ≠ tail j) : Fin (m+7) ↪ V where
  toFun i := if h : i.val < 4 then front ⟨i.val,h⟩ else tail ⟨i.val-4,by omega⟩
  inj' := by
    intro i j eq
    dsimp only at eq
    split at eq <;> split at eq
    · exact Fin.ext (congrArg (fun z : Fin 4 => z.val) (front.injective eq))
    · exact (apart _ _ eq).elim
    · exact (apart _ _ eq.symm).elim
    · have h := congrArg Fin.val (tail.injective eq)
      dsimp at h; apply Fin.ext; omega

theorem copy_of_roles {V : Type*} {m : ℕ} (T : SimpleGraph V) (a b c d : V)
    (Q : Finset V) (len : m+3 ≤ Q.card) (dist : [a,b,c,d].Nodup)
    (apart : ∀ x ∈ Q, x ∉ [a,b,c,d])
    (clique : T.IsClique (Q : Set V)) (links : ∀ x ∈ Q, T.Adj a x ∧ T.Adj b x)
    (ac : T.Adj a c) (bc : T.Adj b c) (ad : T.Adj a d) (cd : T.Adj c d) :
    (graph m).IsContained T := by
  classical
  let front : Fin 4 ↪ V := ⟨[a,b,c,d].get,fun {_ _} h => dist.get_inj_iff.mp h⟩
  let q := (Fin.castLEEmb len).trans Q.equivFin.symm.toEmbedding
  let tail : Fin (m+3) ↪ V := q.trans (Function.Embedding.subtype (fun x => x ∈ Q))
  have ht (j : Fin (m+3)) : tail j ∈ Q := (q j).property
  have sep (i : Fin 4) (j : Fin (m+3)) : front i ≠ tail j := by
    intro h
    have hi : front i ∈ [a,b,c,d] := List.get_mem _ _
    exact apart _ (ht j) (h ▸ hi)
  let f := combine front tail sep
  have big (i : Fin (m+7)) (hi : 4 ≤ i.val) : f i ∈ Q := by
    change (if h : i.val < 4 then _ else _) ∈ Q
    rw [dif_neg (by omega)]
    exact ht _
  have ini (k : ℕ) (hk : k<4) : f (v m k (by omega)) = front ⟨k,hk⟩ := by
    change (if h : k < 4 then _ else _) = _
    rw [dif_pos hk]
    rfl
  have a0 : f 0 = a := ini 0 (by decide)
  have fnum (k : ℕ) (hk : k<4) : (⟨k % (m+7), Nat.mod_lt _ (by omega)⟩ : Fin (m+7)) = v m k (by omega) :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  have a1 : f 1 = b := (congrArg f (fnum 1 (by decide))).trans (ini 1 (by decide))
  have a2 : f 2 = c := (congrArg f (fnum 2 (by decide))).trans (ini 2 (by decide))
  have a3 : f 3 = d := (congrArg f (fnum 3 (by decide))).trans (ini 3 (by decide))
  apply (pattern_copy_iff m T).mpr
  refine ⟨f,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j hi hj ne
    exact clique (big i hi) (big j hj) (f.injective.ne ne)
  · intro i hi; rw [a0]; exact (links _ (big _ hi)).1
  · intro i hi; rw [a1]; exact (links _ (big _ hi)).2
  · rwa [a0,a2]
  · rwa [a1,a2]
  · rwa [a0,a3]
  · rwa [a2,a3]

end SaturationFamily

namespace SaturationFamily

structure CorePart {V : Type*} (S : SimpleGraph V) (m : ℕ) where
  vertices : Finset V
  core : Finset V
  core_subset : core ⊆ vertices
  size : m+4 ≤ core.card
  joined : ∀ x ∈ vertices, ∀ c ∈ core, x ≠ c → S.Adj x c

namespace CorePart
variable {V : Type*} {S : SimpleGraph V} {m : ℕ}

private theorem old {x y u v : V} (h : S.Adj u v) : (S ⊔ SimpleGraph.edge x y).Adj u v :=
  (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl h)

private theorem new_edge {x y : V} (ne : x ≠ y) : (S ⊔ SimpleGraph.edge x y).Adj x y :=
  (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩))

private theorem core_clique (P : CorePart S m) (x y t : V) [DecidableEq V] :
    (S ⊔ SimpleGraph.edge x y).IsClique (↑(P.core.erase t) : Set V) := by
  intro u hu v hv ne
  exact old (P.joined _ (P.core_subset (Finset.mem_of_mem_erase hu)) _ (Finset.mem_of_mem_erase hv) ne)

/-- The root x can itself be a core vertex. This is why the core has m+4 vertices. -/
theorem across (P : CorePart S m) {x y a b : V} (hx : x ∈ P.vertices) (hy : y ∉ P.vertices)
    (ha : a ∈ P.vertices) (aLeaf : a ∉ P.core) (hb : b ∉ P.vertices) (missing : ¬ S.Adj x y)
    (ay : S.Adj a y) (ab : S.Adj a b) (yb : S.Adj y b) :
    (graph m).IsContained (S ⊔ SimpleGraph.edge x y) := by
  classical
  have xy : x ≠ y := fun eq => hy (eq ▸ hx)
  have xb : x ≠ b := fun eq => hb (eq ▸ hx)
  have ax : a ≠ x := fun eq => missing (eq ▸ ay)
  have hsize := P.size
  have card := @Finset.pred_card_le_card_erase _ P.core x _
  apply copy_of_roles _ a x y b (P.core.erase x) (by omega)
  · simp [ax, ay.ne, ab.ne, xy, xb, yb.ne]
  · intro u hu
    obtain ⟨ux,hc⟩ := Finset.mem_erase.mp hu
    have ua : u ≠ a := fun h => aLeaf (h ▸ hc)
    have uy : u ≠ y := fun h => hy (h ▸ P.core_subset hc)
    have ub : u ≠ b := fun h => hb (h ▸ P.core_subset hc)
    simp [ua,ux,uy,ub]
  · exact P.core_clique _ _ _
  · intro u hu
    obtain ⟨ux,hc⟩ := Finset.mem_erase.mp hu
    exact ⟨old (P.joined _ ha _ hc (fun e => aLeaf (e ▸ hc))),old (P.joined _ hx _ hc ux.symm)⟩
  · exact old ay
  · exact new_edge xy
  · exact old ab
  · exact old yb

/-- Three independent leaves suffice. A third leaf plays role 1, and the new edge plays 0–3. -/
theorem inside (P : CorePart S m) {x y z : V} (hx : x ∈ P.vertices) (hy : y ∈ P.vertices)
    (hz : z ∈ P.vertices) (nx : x ∉ P.core) (ny : y ∉ P.core) (nz : z ∉ P.core)
    (xy : x ≠ y) (xz : x ≠ z) (zy : z ≠ y) :
    (graph m).IsContained (S ⊔ SimpleGraph.edge x y) := by
  classical
  have hsize := P.size
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < P.core.card by omega)
  have xc : x ≠ c := fun e => nx (e ▸ hc)
  have yc : y ≠ c := fun e => ny (e ▸ hc)
  have zc : z ≠ c := fun e => nz (e ▸ hc)
  have card := @Finset.pred_card_le_card_erase _ P.core c _
  apply copy_of_roles _ x z c y (P.core.erase c) (by omega)
  · simp [xz,xc,xy,zc,zy,yc.symm]
  · intro u hu
    obtain ⟨uc,hu⟩ := Finset.mem_erase.mp hu
    have ux : u ≠ x := fun e => nx (e ▸ hu)
    have uy : u ≠ y := fun e => ny (e ▸ hu)
    have uz : u ≠ z := fun e => nz (e ▸ hu)
    simp [ux,uz,uc,uy]
  · exact P.core_clique _ _ _
  · intro u hu
    have h := Finset.mem_of_mem_erase hu
    exact ⟨old (P.joined _ hx _ h (fun e => nx (e ▸ h))),old (P.joined _ hz _ h (fun e => nz (e ▸ h)))⟩
  · exact old (P.joined _ hx _ hc xc)
  · exact old (P.joined _ hz _ hc zc)
  · exact new_edge xy
  · exact old (P.joined _ hy _ hc yc).symm

end CorePart
end SaturationFamily

/-! ## Cliques in a graph with stage and column labels -/

namespace SaturationFamily

structure StageLabels (V I : Type*) where
  level : V → ℕ
  part : V → I
  column : V → ℕ
  kind : V → Fin 4
  color : V → Fin 32
  level_of_part : ∀ a b, part a = part b → level a = level b
  color_of_column : ∀ a b, level a = level b → column a = column b → color a = color b
  kind_unique : ∀ a b, level a = level b → column a = column b → kind a = kind b → a = b

namespace StageLabels

/-- Each older column is sampled in one of 32 color classes. The two paired types
in the older stage share a shift; all four later types use different shifts. -/
def shift {V I : Type*} (D : StageLabels V I) (old young : V) : Prop :=
  (D.color old).val = ((D.color young).val + 8 + 2*(D.kind young).val + (D.kind old).val/2) % 32

structure Compatible {V I : Type*} (D : StageLabels V I) (S : SimpleGraph V) : Prop where
  forward : ∀ a b, D.level a < D.level b → S.Adj a b → D.shift a b
  horizontal : ∀ a b, D.level a = D.level b → S.Adj a b → D.part a ≠ D.part b →
    D.column a = D.column b
  closed : ∀ a b c, D.part a = D.part b → a ≠ b → S.Adj a c → S.Adj b c → D.part c = D.part a

variable {V I : Type*} {D : StageLabels V I} {S : SimpleGraph V}

private theorem no_three_shifts {x y z : V} (xy : D.shift x y) (yz : D.shift y z) (xz : D.shift x z) : False := by
  unfold shift at *
  have := (D.color x).isLt; have := (D.color y).isLt; have := (D.color z).isLt
  have := (D.kind x).isLt; have := (D.kind y).isLt; have := (D.kind z).isLt
  have v : (D.kind y).val=0 ∨ (D.kind y).val=1 ∨ (D.kind y).val=2 ∨ (D.kind y).val=3 := by omega
  rcases v with v|v|v|v <;> omega

private theorem young_kinds {x y z : V} (xy : D.shift x y) (xz : D.shift x z)
    (eq : D.color y = D.color z) : D.kind y = D.kind z := by
  unfold shift at xy xz
  rw [eq] at xy
  apply Fin.ext
  have := (D.kind x).isLt; have := (D.kind y).isLt; have := (D.kind z).isLt
  omega

private theorem same_slot {x z y : V} (xy : D.shift x y) (zy : D.shift z y)
    (eq : D.color x = D.color z) : (D.kind x).val/2 = (D.kind z).val/2 := by
  unfold shift at xy zy
  rw [eq] at xy
  have := (D.kind x).isLt; have := (D.kind z).isLt
  omega

private theorem column_of_triangle (h : D.Compatible S) {a b c : V}
    (ab : S.Adj a b) (ac : S.Adj a c) (bc : S.Adj b c) (lev : D.level a = D.level b)
    (off : D.level c ≠ D.level a) : D.column a = D.column b := by
  apply h.horizontal _ _ lev ab
  intro eq
  exact off (D.level_of_part _ _ (h.closed _ _ _ eq ab.ne ac bc))

private theorem common_is_older (h : D.Compatible S) {a b c : V}
    (ab : S.Adj a b) (ac : S.Adj a c) (bc : S.Adj b c) (lt : D.level a < D.level b) :
    D.level c = D.level a := by
  have sab := h.forward _ _ lt ab
  rcases lt_trichotomy (D.level c) (D.level a) with ca|ca|ca
  · exact (no_three_shifts (h.forward _ _ ca ac.symm) sab (h.forward _ _ (ca.trans lt) bc.symm)).elim
  · exact ca
  rcases lt_trichotomy (D.level c) (D.level b) with cb|cb|cb
  · exact (no_three_shifts (h.forward _ _ ca ac) (h.forward _ _ cb bc.symm) sab).elim
  · have col := column_of_triangle h bc ab.symm ac.symm cb.symm lt.ne
    have kinds := young_kinds sab (h.forward _ _ ca ac) (D.color_of_column _ _ cb.symm col)
    exact (bc.ne (D.kind_unique _ _ cb.symm col kinds)).elim
  · exact (no_three_shifts sab (h.forward _ _ cb bc) (h.forward _ _ (lt.trans cb) ac)).elim

private theorem no_cross_four (h : D.Compatible S) {a b c d : V}
    (ab : S.Adj a b) (ac : S.Adj a c) (ad : S.Adj a d) (bc : S.Adj b c)
    (bd : S.Adj b d) (cd : S.Adj c d) (lt : D.level a < D.level b) : False := by
  have ca := common_is_older h ab ac bc lt
  have da := common_is_older h ab ad bd lt
  have cA := column_of_triangle h ac ab bc.symm ca.symm lt.ne'
  have dA := column_of_triangle h ad ab bd.symm da.symm lt.ne'
  have neq (x z : V) (xz : S.Adj x z) (lev : D.level x = D.level z)
      (col : D.column x = D.column z) : (D.kind x).val ≠ (D.kind z).val :=
    fun e => xz.ne (D.kind_unique _ _ lev col (Fin.ext e))
  have aC := neq _ _ ac ca.symm cA
  have aD := neq _ _ ad da.symm dA
  have cD := neq _ _ cd (ca.trans da.symm) (cA.symm.trans dA)
  have sab := h.forward _ _ lt ab
  have qC := same_slot sab (h.forward _ _ (ca.trans_lt lt) bc.symm) (D.color_of_column _ _ ca.symm cA)
  have qD := same_slot sab (h.forward _ _ (da.trans_lt lt) bd.symm) (D.color_of_column _ _ da.symm dA)
  omega

theorem level_of_four (h : D.Compatible S) {a b c d : V}
    (ab : S.Adj a b) (ac : S.Adj a c) (ad : S.Adj a d) (bc : S.Adj b c)
    (bd : S.Adj b d) (cd : S.Adj c d) : D.level a = D.level b :=
  le_antisymm (le_of_not_gt (no_cross_four h ab.symm bc bd ac ad cd))
    (le_of_not_gt (no_cross_four h ab ac ad bc bd cd))

theorem free {m : ℕ} [Fintype V] (h : D.Compatible S) (cover : I → Finset V)
    (size : ∀ i, (cover i).card ≤ m+4)
    (inside : ∀ x y, D.part x = D.part y → S.Adj x y → x ∈ cover (D.part x) ∨ y ∈ cover (D.part x)) :
    ¬ (graph m).IsContained S := by
  apply free_by_parts D.part cover size inside h.closed
  intro a b c u w ab ac bc hu hw uw
  by_contra! bad
  obtain ⟨pab,pac,pbc⟩ := bad
  obtain ⟨au,bu,cu⟩ := hu
  obtain ⟨aw,bw,cw⟩ := hw
  have lab := level_of_four h ab ac au bc bu cu
  have lac := level_of_four h ac ab au bc.symm cu bu
  have lau := level_of_four h au ab ac bu.symm cu.symm bc
  have law := level_of_four h aw ab ac bw.symm cw.symm bc
  have cab := h.horizontal _ _ lab ab pab
  have cac := h.horizontal _ _ lac ac pac
  have incol (z : V) (az : S.Adj a z) (bz : S.Adj b z) (lz : D.level a = D.level z) :
      D.column a = D.column z := by
    by_cases paz : D.part a = D.part z
    · exact cab.trans (h.horizontal _ _ (lab.symm.trans lz) bz (fun eq => pab (paz.trans eq.symm)))
    · exact h.horizontal _ _ lz az paz
  have cau := incol u au bu lau
  have caw := incol w aw bw law
  have bound (x y : V) (lx : D.level a = D.level x) (ly : D.level a = D.level y)
      (cx : D.column a = D.column x) (cy : D.column a = D.column y) (ne : x ≠ y) :
      (D.kind x).val ≠ (D.kind y).val :=
    fun eq => ne (D.kind_unique _ _ (lx.symm.trans ly) (cx.symm.trans cy) (Fin.ext eq))
  have nab := bound _ _ rfl lab rfl cab ab.ne
  have nac := bound _ _ rfl lac rfl cac ac.ne
  have nau := bound _ _ rfl lau rfl cau au.ne
  have naw := bound _ _ rfl law rfl caw aw.ne
  have nbc := bound _ _ lab lac cab cac bc.ne
  have nbu := bound _ _ lab lau cab cau bu.ne
  have nbw := bound _ _ lab law cab caw bw.ne
  have ncu := bound _ _ lac lau cac cau cu.ne
  have ncw := bound _ _ lac law cac caw cw.ne
  have nuw := bound _ _ lau law cau caw uw
  have := (D.kind a).isLt; have := (D.kind b).isLt; have := (D.kind c).isLt
  have := (D.kind u).isLt; have := (D.kind w).isLt
  omega

end StageLabels
end SaturationFamily

namespace SaturationFamily

inductive Place {L : ℕ} (b : Fin L → ℕ) (k r : ℕ)
  | core (i : Fin L) (h : Fin 4) (j : Fin k)
  | leaf (i : Fin L) (h : Fin 4) (j : Fin (b i))
  | rest (z : Fin r)
  deriving DecidableEq, Fintype

namespace Place
variable {L k r : ℕ} {b : Fin L → ℕ}
abbrev Part (L r : ℕ) := (Fin L × Fin 4) ⊕ Fin r

def level : (Place b k r) → ℕ | core i .. | leaf i .. => i.val | rest _ => L
def part : (Place b k r) → Part L r | core i h _ | leaf i h _ => .inl (i,h) | rest z => .inr z
def column : (Place b k r) → ℕ | core i _ j => b i + j.val | leaf _ _ j => j.val | rest z => z.val
def kind : (Place b k r) → Fin 4 | core _ h _ | leaf _ h _ => h | rest _ => 0
def color (x : (Place b k r)) : Fin 32 := ⟨column x % 32,Nat.mod_lt _ (by decide)⟩
def isCore : (Place b k r) → Prop | core .. => True | _ => False
def isLeaf : (Place b k r) → Prop | leaf .. => True | _ => False

theorem level_of_part (x y : (Place b k r)) (h : part x = part y) : level x = level y := by
  cases x <;> cases y <;> simp_all [part,level]

theorem in_column {x y : (Place b k r)} (st : level x = level y) (c : column x = column y)
    (h : kind x = kind y) : x = y := by
  cases x <;> cases y <;> simp_all [level,column,kind,Fin.val_inj]
  all_goals first | omega | (cases st; first | omega | (apply heq_of_eq; apply Fin.ext; omega))

def labels : StageLabels (Place b k r) (Part L r) where
  level := level
  part := part
  column := column
  kind := kind
  color := color
  level_of_part := level_of_part
  color_of_column := fun _ _ _ e => Fin.ext (congrArg (· % 32) e)
  kind_unique := fun _ _ => in_column

def slot (h : Fin 4) : Fin 2 := ⟨h.val/2,by omega⟩

abbrev Picks (b : Fin L → ℕ) (k r : ℕ) :=
  Place b k r → (i : Fin L) → Fin 2 → Fin (b i)

def attach (f : Picks b k r) (x y : (Place b k r)) : Prop :=
  match x with
  | leaf i h j => i.val < level y ∧ j = f y i (slot h)
  | _ => False

theorem attach_lt {f : Picks b k r} {x y : (Place b k r)} (a : attach f x y) : level x < level y := by
  cases x <;> simp_all [attach,level]

def panel (x y : (Place b k r)) : Prop :=
  isLeaf x ∧ isLeaf y ∧ level x = level y ∧ column x = column y

theorem panel_symm {x y : (Place b k r)} (h : panel x y) : panel y x :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩

def seed (f : Picks b k r) : SimpleGraph (Place b k r) where
  Adj x y := x ≠ y ∧ ((part x = part y ∧ (isCore x ∨ isCore y)) ∨ panel x y ∨ attach f x y ∨ attach f y x)
  symm := by
    constructor
    rintro x y ⟨ne,h|h|h|h⟩
    · exact ⟨ne.symm,Or.inl ⟨h.1.symm,h.2.symm⟩⟩
    · exact ⟨ne.symm,Or.inr (Or.inl (panel_symm h))⟩
    · exact ⟨ne.symm,Or.inr (Or.inr (Or.inr h))⟩
    · exact ⟨ne.symm,Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem attach_of_lt {f : Picks b k r} {x y : (Place b k r)} (st : level x < level y)
    (xy : (seed f).Adj x y) : attach f x y := by
  rcases xy.2 with h|h|h|h
  · exact (st.ne (level_of_part _ _ h.1)).elim
  · exact (st.ne h.2.2.1).elim
  · exact h
  · exact (st.asymm (attach_lt h)).elim

theorem horiz_of_adj {f : Picks b k r} {x y : (Place b k r)} (st : level x = level y)
    (xy : (seed f).Adj x y) (p : part x ≠ part y) : panel x y := by
  rcases xy.2 with h|h|h|h
  · exact (p h.1).elim
  · exact h
  · exact ((attach_lt h).ne st).elim
  · exact ((attach_lt h).ne st.symm).elim

theorem one_per_old_part {f : Picks b k r} {x y z : (Place b k r)} (p : part x = part y)
    (hx : attach f x z) (hy : attach f y z) : x = y := by
  cases x <;> cases y <;> simp_all [attach,part]
  rcases p with ⟨rfl,rfl⟩
  rfl

structure GoodPicks (f : Picks b k r) : Prop where
  distinct : ∀ x y, part x = part y → ∀ (i : Fin L) (s : Fin 2), i.val < level x →
    f x i s = f y i s → x = y
  shifted : ∀ x (i : Fin L) (h : Fin 4), i.val < level x →
    labels.shift (.leaf i h (f x i (slot h))) x

theorem one_per_young_part {f : Picks b k r} (good : GoodPicks f) {x y z : (Place b k r)} (p : part x = part y)
    (hx : attach f z x) (hy : attach f z y) : x = y := by
  cases z with
  | core => exact hx.elim
  | rest => exact hx.elim
  | leaf i h j => exact good.distinct x y p i (slot h) hx.1 (hx.2.symm.trans hy.2)

theorem compatible {f : Picks b k r} (good : GoodPicks f) : labels.Compatible (seed f) := by
  constructor
  · intro x y lt xy
    have a := attach_of_lt lt xy
    cases x with
    | core => exact a.elim
    | rest => exact a.elim
    | leaf i h j =>
      obtain ⟨hi,e⟩ := a
      subst j
      exact good.shifted y i h hi
  · intro a b st ab ne
    exact (horiz_of_adj st ab ne).2.2.2
  · intro x y z same xy xz yz
    change part z = part x
    change part x = part y at same
    have st := level_of_part _ _ same
    rcases lt_trichotomy (level x) (level z) with lt|eq|gt
    · exact (xy (one_per_old_part same (attach_of_lt lt xz) (attach_of_lt (st.symm.trans_lt lt) yz))).elim
    · by_contra diff
      have xP := horiz_of_adj eq xz (Ne.symm diff)
      have yP := horiz_of_adj (st.symm.trans eq) yz (fun e => diff (e.symm.trans same.symm))
      have kk : kind x = kind y := by cases x <;> cases y <;> simp_all [kind,part]
      exact xy (in_column st (xP.2.2.2.trans yP.2.2.2.symm) kk)
    · exact (xy (one_per_young_part good same (attach_of_lt gt xz.symm)
        (attach_of_lt (gt.trans_eq st) yz.symm))).elim

end Place
end SaturationFamily

namespace SaturationFamily.Place
noncomputable section
open Classical
variable {L k r m : ℕ} {b : Fin L → ℕ}

def coreSet (i : Fin L) (h : Fin 4) : Finset (Place b k r) :=
  Finset.univ.map ⟨core i h,fun _ _ eq => (Place.core.inj eq).2.2⟩

@[simp] theorem mem_coreSet {x : (Place b k r)} {i : Fin L} {h : Fin 4} :
    x ∈ coreSet i h ↔ ∃ j, x = core i h j := by
  simp [coreSet,eq_comm] <;> rfl

def cover : Part L r → Finset (Place b k r) | .inl (i,h) => coreSet i h | .inr _ => ∅

theorem in_cover (x : (Place b k r)) : x ∈ cover (part x) ↔ isCore x := by
  cases x <;> simp [part,cover,isCore]

private theorem kind_of_part {x y : (Place b k r)} (e : part x = part y) : kind x = kind y := by
  cases x <;> cases y <;> simp_all [part,kind]

theorem free_seed (f : Picks b k r) (good : GoodPicks f) (size : k ≤ m+4) :
    ¬ (graph m).IsContained (seed f) := by
  apply StageLabels.free (D:=labels) (compatible good) cover
  · rintro (⟨i,h⟩|z) <;> simp [cover,coreSet,size]
  · intro x y eq xy
    change part x = part y at eq
    change x ∈ cover (part x) ∨ y ∈ cover (part x)
    rw [in_cover,eq,in_cover]
    rcases xy.2 with h|h|h|h
    · exact h.2
    · exact (xy.1 (in_column (level_of_part _ _ eq) h.2.2.2 (kind_of_part eq))).elim
    · exact ((attach_lt h).ne (level_of_part _ _ eq)).elim
    · exact ((attach_lt h).ne (level_of_part _ _ eq).symm).elim

def primary (f : Picks b k r) (sz : m+4 ≤ k) (i : Fin L) (h : Fin 4) : CorePart (seed f) m where
  vertices := Finset.univ.filter (fun x : (Place b k r) => part x = .inl (i,h))
  core := coreSet i h
  core_subset := by
    intro x hx
    obtain ⟨j,rfl⟩ := mem_coreSet.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  size := by simpa [coreSet] using sz
  joined := by
    intro x hx c hc xc
    obtain ⟨j,rfl⟩ := mem_coreSet.mp hc
    exact ⟨xc,Or.inl ⟨(Finset.mem_filter.mp hx).2, Or.inr trivial⟩⟩

@[simp] theorem mem_primary (f : Picks b k r) (sz : m+4 ≤ k) {i : Fin L} {h : Fin 4} {x : (Place b k r)} :
    x ∈ (primary f sz i h).vertices ↔ part x = .inl (i,h) := by simp [primary]

private theorem panel_edge {f : Picks b k r} {i : Fin L} {a b' : Fin 4} {j : Fin (b i)} (diff : a ≠ b') :
    (seed f).Adj (leaf i a j) (leaf i b' j) := by
  refine ⟨by simpa using diff, Or.inr (Or.inl ⟨trivial,trivial,rfl,rfl⟩)⟩

def mate (h : Fin 4) : Fin 4 := ![1,0,3,2] h
private theorem mate_ne (h : Fin 4) : h ≠ mate h := by fin_cases h <;> decide
private theorem mate_slot (h : Fin 4) : slot (mate h) = slot h := by fin_cases h <;> decide

private theorem toYoung (f : Picks b k r) (y : (Place b k r)) {i : Fin L} (h : Fin 4) (lt : i.val < level y) :
    (seed f).Adj (leaf i h (f y i (slot h))) y := by
  refine ⟨fun e => lt.ne (congrArg level e), Or.inr (Or.inr (Or.inl ⟨lt,rfl⟩))⟩

theorem oldPart_new (f : Picks b k r) (sz : m+4 ≤ k) {x y : (Place b k r)} {i : Fin L} {h : Fin 4}
    (px : part x = .inl (i,h)) (lt : i.val < level y) (missing : ¬ (seed f).Adj x y) :
    (graph m).IsContained (seed f ⊔ SimpleGraph.edge x y) := by
  let a : (Place b k r) := leaf i h (f y i (slot h))
  let z : (Place b k r) := leaf i (mate h) (f y i (slot h))
  have py : part y ≠ part a := fun e => lt.ne (level_of_part a y e.symm)
  apply (primary f sz i h).across (a:=a) (b:=z)
  · exact (mem_primary f sz).mpr px
  · exact fun hy => py ((mem_primary f sz).mp hy)
  · exact (mem_primary f sz).mpr rfl
  · change a ∉ coreSet i h
    simp [a]
  · simp [z,part,Ne.symm (mate_ne h)]
  · exact missing
  · exact toYoung f y h lt
  · exact panel_edge (mate_ne h)
  · simpa only [z,← mate_slot h] using (toYoung f y (mate h) lt).symm

private theorem third {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
  by_contra! bad
  have f (j : ℕ) (hj : j < n) : j = x.val ∨ j = y.val := by
    by_cases h : (⟨j,hj⟩ : Fin n) = x
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (congrArg Fin.val (bad _ h))
  have h0 := f 0 (by omega); have h1 := f 1 (by omega); have h2 := f 2 (by omega)
  omega

theorem parallel_new (f : Picks b k r) (sz : m+4 ≤ k) {i : Fin L} {h g : Fin 4}
    {x : (Place b k r)} (px : part x = .inl (i,h)) (diff : h ≠ g) (j : Fin (b i))
    (missing : ¬ (seed f).Adj x (leaf i g j)) :
    (graph m).IsContained (seed f ⊔ SimpleGraph.edge x (leaf i g j)) := by
  obtain ⟨w,wh,wg⟩ := third (by decide : 3 ≤ 4) h g
  apply (primary f sz i h).across (a:=leaf i h j) (b:=leaf i w j)
  · exact (mem_primary f sz).mpr px
  · simp [part,Ne.symm diff]
  · exact (mem_primary f sz).mpr rfl
  · change leaf i h j ∉ coreSet i h
    simp
  · simp [part,wh]
  · exact missing
  · exact panel_edge diff
  · exact panel_edge wh.symm
  · exact panel_edge wg.symm

theorem leaves_new (f : Picks b k r) (sz : m+4 ≤ k) {i : Fin L} {h : Fin 4} (many : 3 ≤ b i)
    {j j' : Fin (b i)} (diff : j ≠ j') :
    (graph m).IsContained (seed f ⊔ SimpleGraph.edge (leaf i h j) (leaf i h j')) := by
  obtain ⟨w,wj,wj'⟩ := third many j j'
  apply (primary f sz i h).inside (z:=leaf i h w)
  all_goals first | exact (mem_primary f sz).mpr rfl | (change leaf .. ∉ coreSet _ _; simp) | simpa using diff |
    simpa using wj.symm | simpa using wj'

end
end SaturationFamily.Place

namespace SaturationFamily.Place
noncomputable section
open Classical Finset
variable {L k r m : ℕ} {b : Fin L → ℕ}

def near : (Place b k r) → Finset (Place b k r)
  | core i _ _ => univ.image (fun z : Fin 4 × Fin k => core i z.1 z.2)
  | leaf i h j => coreSet i h ∪ univ.image (fun g : Fin 4 => leaf i g j)
  | rest _ => univ.image (fun z : Fin r => rest z)

def past (f : Picks b k r) (x : (Place b k r)) : Finset (Place b k r) :=
  (univ.filter (fun i : Fin L => i.val < level x)).biUnion
    (fun i => univ.image (fun h : Fin 4 => leaf i h (f x i (slot h))))

def expenses (f : Picks b k r) : Finset (Sym2 (Place b k r)) :=
  univ.biUnion (fun x : (Place b k r) => ((near x) ∪ past f x).image (fun y => s(x,y)))

def budgetGraph (f : Picks b k r) : SimpleGraph (Place b k r) := SimpleGraph.fromEdgeSet (expenses f)

private theorem charged {f : Picks b k r} {x y : (Place b k r)} (ne : x ≠ y) (h : y ∈ (near x) ∪ past f x) :
    (budgetGraph f).Adj x y := (SimpleGraph.fromEdgeSet_adj _).mpr
      ⟨Finset.mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨y,h,rfl⟩⟩,ne⟩

private theorem older_charged {f : Picks b k r} {x y : (Place b k r)} (h : attach f y x) :
    (budgetGraph f).Adj x y := by
  apply charged (fun e => (attach_lt h).ne (congrArg level e.symm))
  apply mem_union_right
  cases y with
  | rest => exact h.elim
  | core => exact h.elim
  | leaf i t j =>
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h.1⟩,
      mem_image.mpr ⟨t,mem_univ _,by rw [h.2]⟩⟩

private theorem near_of_core {x : (Place b k r)} {i : Fin L} {h : Fin 4} {c : Fin k}
    (p : part x = .inl (i,h)) : (core i h c : (Place b k r)) ∈ near x := by
  cases x with
  | rest => contradiction
  | core j t u =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj p)
    exact mem_image.mpr ⟨(t,c),mem_univ _,rfl⟩
  | leaf j t u =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj p)
    exact mem_union_left _ (mem_coreSet.mpr ⟨c,rfl⟩)

private theorem panel_charged {f : Picks b k r} {x y : (Place b k r)} (h : panel x y) (ne : x ≠ y) :
    (budgetGraph f).Adj x y := by
  apply charged ne (mem_union_left _ ?_)
  cases x with
  | rest => exact h.1.elim
  | core => exact h.1.elim
  | leaf i t c =>
    cases y with
    | rest => exact h.2.1.elim
    | core => exact h.2.1.elim
    | leaf j u d =>
      have eq : i=j := Fin.ext h.2.2.1
      subst j
      have e : c=d := Fin.ext h.2.2.2
      subst d
      exact mem_union_right _ (mem_image.mpr ⟨u,mem_univ _,rfl⟩)

theorem seed_le_budget (f : Picks b k r) : seed f ≤ budgetGraph f := by
  intro x y adj
  rcases adj.2 with h|h|h|h
  · obtain ⟨eq,h|h⟩ := h
    · cases x with
      | core i t c => exact (charged adj.ne.symm (mem_union_left _ (near_of_core eq.symm))).symm
      | leaf => exact h.elim
      | rest => exact h.elim
    · cases y with
      | core i t c => exact charged adj.ne (mem_union_left _ (near_of_core eq))
      | leaf => exact h.elim
      | rest => exact h.elim
  · exact panel_charged h adj.ne
  · exact (older_charged h).symm
  · exact older_charged h

private theorem across_time (f : Picks b k r) (sz : m+4 ≤ k) {x y : (Place b k r)}
    (lt : level x < level y) (nb : ¬ (budgetGraph f).Adj x y) :
    (graph m).IsContained (seed f ⊔ SimpleGraph.edge x y) := by
  have missing : ¬ (seed f).Adj x y := fun h => nb (seed_le_budget f h)
  cases x with
  | core i t c => exact oldPart_new f sz rfl lt missing
  | leaf i t c => exact oldPart_new f sz rfl lt missing
  | rest j => cases y <;> simp [level] at lt <;> omega

private theorem leaf_same_time (f : Picks b k r) (sz : m+4 ≤ k) (many : ∀ i, 3 ≤ b i)
    {x : (Place b k r)} {i : Fin L} {g : Fin 4} {j : Fin (b i)} (st : level x = i.val)
    (ne : x ≠ leaf i g j) (nb : ¬ (budgetGraph f).Adj x (leaf i g j)) :
    (graph m).IsContained (seed f ⊔ SimpleGraph.edge x (leaf i g j)) := by
  have missing : ¬ (seed f).Adj x (leaf i g j) := fun h => nb (seed_le_budget f h)
  cases x with
  | rest z => exact (i.isLt.ne st.symm).elim
  | core u h c =>
    have eq : u=i := Fin.ext st
    subst u
    by_cases e : h=g
    · subst h
      exact (nb (charged ne.symm (mem_union_left _ (near_of_core rfl))).symm).elim
    · exact parallel_new f sz rfl e j missing
  | leaf u h l =>
    have eq : u=i := Fin.ext st
    subst u
    by_cases e : h=g
    · subst h
      exact leaves_new f sz (many i) (fun e => ne (e ▸ rfl))
    · exact parallel_new f sz rfl e j missing

theorem outside_budget (f : Picks b k r) (sz : m+4 ≤ k) (many : ∀ i, 3 ≤ b i)
    {x y : (Place b k r)} (ne : x ≠ y) (nb : ¬ (budgetGraph f).Adj x y) :
    (graph m).IsContained (seed f ⊔ SimpleGraph.edge x y) := by
  have nr : ¬ (budgetGraph f).Adj y x := fun h => nb h.symm
  rcases lt_trichotomy (level x) (level y) with lt|st|gt
  · exact across_time f sz lt nb
  · cases y with
    | leaf => exact leaf_same_time f sz many st ne nb
    | rest z =>
      cases x with
      | rest a => exact (nb (charged ne (mem_union_left _ (mem_image.mpr ⟨z,mem_univ _,rfl⟩)))).elim
      | core i h c => exact (i.isLt.ne st).elim
      | leaf i h j => exact (i.isLt.ne st).elim
    | core i g c =>
      cases x with
      | rest z => exact (i.isLt.ne st.symm).elim
      | leaf u h j =>
        rw [SimpleGraph.edge_comm]
        exact leaf_same_time f sz many st.symm ne.symm nr
      | core u h j =>
        have eq : u=i := Fin.ext st
        subst u
        exact (nb (charged ne (mem_union_left _ (mem_image.mpr ⟨(g,c),mem_univ _,rfl⟩)))).elim
  · rw [SimpleGraph.edge_comm]
    exact across_time f sz gt nr

theorem card_past (f : Picks b k r) (x : (Place b k r)) : (past f x).card ≤ 4*level x := by
  let U := univ.filter (fun i : Fin L => i.val < level x)
  have sz : U.card ≤ level x := by
    let F : U → Fin (level x) := fun i => ⟨i.val.val,(mem_filter.mp i.property).2⟩
    have inj : Function.Injective F := fun a b e => Subtype.ext (Fin.ext (congrArg (fun z : Fin (level x) => z.val) e))
    simpa using Fintype.card_le_of_injective F inj
  calc (past f x).card ≤ ∑ i ∈ U,
      (univ.image (fun h : Fin 4 => (leaf i h (f x i (slot h)) : (Place b k r)))).card := card_biUnion_le
    _ ≤ ∑ _i ∈ U, 4 := sum_le_sum (fun _ _ => (card_image_le).trans_eq (by simp))
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left 4 sz

def localCost : (Place b k r) → ℕ | rest _ => r | _ => 4*k+4

theorem card_near (x : (Place b k r)) : (near x).card ≤ localCost x := by
  cases x with
  | rest => exact card_image_le.trans (by simp [localCost])
  | core => exact card_image_le.trans (by simp [localCost])
  | leaf i h j =>
    apply (card_union_le _ _).trans
    have n : (coreSet (b:=b) (k:=k) (r:=r) i h).card = k := by simp [coreSet]
    have h' : (univ.image (fun g : Fin 4 => (leaf i g j : (Place b k r)))).card ≤ 4 := card_image_le.trans_eq (by simp)
    simp only [localCost,n]
    omega

theorem budget_size (f : Picks b k r) :
    (budgetGraph f).edgeSet.ncard ≤ ∑ x : (Place b k r), (localCost x + 4*level x) := by
  classical
  have h : (budgetGraph f).edgeSet ⊆ (↑(expenses f) : Set (Sym2 (Place b k r))) := by
    rw [budgetGraph,SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  calc _ ≤ (expenses f).card := (Set.ncard_le_ncard h).trans_eq (Set.ncard_coe_finset _)
    _ ≤ ∑ x : (Place b k r), (((near x) ∪ past f x).image (fun y => s(x,y))).card := card_biUnion_le
    _ ≤ _ := sum_le_sum (fun x _ => card_image_le.trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_near x) (card_past f x))))

end
end SaturationFamily.Place

namespace SaturationFamily.Place
noncomputable section
open Classical Finset
variable {L k r m : ℕ} {b : Fin L → ℕ}

def leftAfter (i : Fin L) : ℕ := (univ.filter (fun x : (Place b k r) => i.val < level x)).card

private theorem earlier (x : (Place b k r)) : (univ.filter (fun i : Fin L => i.val < level x)).card = level x := by
  let W := {i : Fin L // i.val < level x}
  have le : level x ≤ L := by cases x <;> simp [level] <;> omega
  let e : W ≃ Fin (level x) := ⟨fun i => ⟨i.val.val,i.property⟩, fun j => ⟨⟨j.val,j.isLt.trans_le le⟩,j.isLt⟩,
    fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_subtype _).symm.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))

theorem level_sum : (∑ x : (Place b k r), level x) = ∑ i : Fin L, leftAfter (b:=b) (k:=k) (r:=r) i := by
  calc _ = ∑ x : (Place b k r), ∑ i : Fin L, if i.val < level x then 1 else 0 :=
      sum_congr rfl (fun x _ => (earlier x).symm.trans (card_filter _ _))
    _ = _ := by rw [sum_comm]; simp only [leftAfter,card_filter]

private theorem residual_card : (univ.filter (fun x : (Place b k r) => level x = L)).card = r := by
  let e : Fin r ↪ (Place b k r) := ⟨rest,fun _ _ h => Place.rest.inj h⟩
  have seteq : univ.filter (fun x : (Place b k r) => level x = L) = univ.map e := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_map,e,Function.Embedding.coeFn_mk]
    cases x with
    | core i h j => simp [level,e,i.isLt.ne]
    | leaf i h j => simp [level,e,i.isLt.ne]
    | rest z => simp [level,e]; exact ⟨z,rfl⟩
  simp [seteq]

private theorem columns_le : (∑ i : Fin L, b i) ≤ Fintype.card (Place b k r) := by
  let F : (Σ i : Fin L,Fin (b i)) → (Place b k r) := fun u => leaf u.1 0 u.2
  have inj : Function.Injective F := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    obtain ⟨rfl,_,h⟩ := Place.leaf.inj eq
    exact congrArg (Sigma.mk i) (eq_of_heq h)
  simpa using Fintype.card_le_of_injective F inj

theorem linear_expenses (f : Picks b k r) (K : ℕ)
    (shrinks : ∀ i, leftAfter (b:=b) (k:=k) (r:=r) i ≤ K*b i)
    (tail : r*r ≤ Fintype.card (Place b k r)) :
    (budgetGraph f).edgeSet.ncard ≤ (4*k+5+4*K)*Fintype.card (Place b k r) := by
  have level_bound : (∑ x : (Place b k r), level x) ≤ K*Fintype.card (Place b k r) := by
    rw [level_sum]
    exact (sum_le_sum (fun i _ => shrinks i)).trans (by rw [← mul_sum]; exact Nat.mul_le_mul_left _ columns_le)
  have local_bound : (∑ x : (Place b k r), localCost x) ≤ (4*k+4)*Fintype.card (Place b k r) + r*r := by
    calc _ ≤ ∑ x : (Place b k r), ((4*k+4) + if level x=L then r else 0) := by
          apply sum_le_sum
          intro x _
          cases x <;> simp [level,localCost]
      _ = _ := by simp [Finset.sum_add_distrib,← Finset.sum_filter,residual_card,mul_comm]
  apply (budget_size f).trans
  rw [sum_add_distrib, ← mul_sum]
  have := Nat.mul_le_mul_left 4 level_bound
  calc _ ≤ ((4*k+4)*Fintype.card (Place b k r) + r*r) + 4*(K*Fintype.card (Place b k r)) := by omega
    _ ≤ ((4*k+4)*Fintype.card (Place b k r) + Fintype.card (Place b k r)) + 4*(K*Fintype.card (Place b k r)) := by omega
    _ = _ := by ring

/-- Transfer the explicit deterministic budget and every insertion witness to the
original labeled input, uniformly in its order and in its stage sizes. -/
theorem finite_certificate {n : ℕ} (G : SimpleGraph (Fin n)) (e : (Place b k r) ≃ Fin n)
    (f : Picks b k r) (good : GoodPicks f) (sz : k=m+4) (many : ∀ i, 3 ≤ b i)
    (host : seed f ≤ G.comap e) (K : ℕ)
    (shrinks : ∀ i, leftAfter (b:=b) (k:=k) (r:=r) i ≤ K*b i)
    (tail : r*r ≤ n) : certificate m G ((4*k+5+4*K)*n) := by
  have size : Fintype.card (Place b k r) = n := (Fintype.card_congr e).trans (Fintype.card_fin _)
  let S := (seed f).map e
  let B := (budgetGraph f).map e
  let se := SimpleGraph.Iso.map e (seed f)
  let be := SimpleGraph.Iso.map e (budgetGraph f)
  have count : B.edgeSet.ncard = (budgetGraph f).edgeSet.ncard := by
    simp only [← Nat.card_coe_set_eq]
    exact Nat.card_congr be.mapEdgeSet.symm
  refine ⟨S,B,(SimpleGraph.map_le_iff_le_comap e.toEmbedding _ _).mpr host,
    fun copy => free_seed f good sz.le (copy.trans se.symm.isContained),?_,?_⟩
  · rw [count,← size]
    exact linear_expenses f K shrinks (size.symm ▸ tail)
  · intro x y edge nb
    let a := e.symm x
    let z := e.symm y
    have ax : e a = x := e.apply_symm_apply _
    have zy : e z = y := e.apply_symm_apply _
    have ne : a ≠ z := fun eq => edge.ne (ax.symm.trans ((congrArg e eq).trans zy))
    have bad : ¬ (budgetGraph f).Adj a z := fun h => nb (ax ▸ zy ▸ be.toHom.map_adj h)
    have cp := outside_budget f sz.ge many ne bad
    have maps : (seed f ⊔ SimpleGraph.edge a z).map e ≤ S ⊔ SimpleGraph.edge x y := by
      apply (SimpleGraph.map_le_iff_le_comap e.toEmbedding _ _).mpr
      intro u v uv
      rcases uv with h|h
      · exact Or.inl (se.toHom.map_adj h)
      · refine Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨?_,e.injective.ne h.ne⟩)
        rcases ((SimpleGraph.edge_adj _ _ _ _).mp h).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inl ⟨ax,zy⟩
        · exact Or.inr ⟨zy,ax⟩
    exact (cp.trans (SimpleGraph.Iso.map e _).isContained).mono_right maps

end
end SaturationFamily.Place

/-! ## Independent edge variables and the host probability -/

namespace SaturationFamily.Coin
noncomputable section
open Classical
open scoped BigOperators

def weight (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def mass {I : Type*} [Fintype I] (p : ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ x, (∏ i, weight p (x i)) * f x

theorem factor {I : Type*} [Fintype I] (p : ℝ) (g : I → Bool → ℝ) :
    mass p (fun x => ∏ i, g i (x i)) = ∏ i, (p*g i true + (1-p)*g i false) := by
  classical
  simp only [mass, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => weight p b * g i b)]
  simp [Fintype.sum_bool,weight]

theorem total {I : Type*} [Fintype I] (p : ℝ) : mass (I:=I) p (fun _ => 1) = 1 := by
  simpa using factor p (fun (_ : I) (_ : Bool) => (1:ℝ))

theorem reindex {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (p : ℝ) (f : (I → Bool) → ℝ) :
    mass p (fun x : J → Bool => f (x ∘ e)) = mass p f := by
  classical
  apply Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool))
  intro x
  have eq : (∏ j, weight p (x j)) = ∏ i, weight p (x (e i)) :=
    (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
  change (∏ j, weight p (x j)) * _ = (∏ i, weight p (x (e i))) * _
  rw [eq]
  rfl

theorem split {I J : Type*} [Fintype I] [Fintype J] (p : ℝ)
    (f : (I → Bool) → (J → Bool) → ℝ) :
    mass p (fun x : I ⊕ J → Bool => f (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      mass p (fun a => mass p (f a)) := by
  classical
  unfold mass
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun x : (I → Bool) × (J → Bool) =>
    (∏ i,weight p (x.1 i)) * ((∏ j,weight p (x.2 j)) * f x.1 x.2))]
  letI : DecidableEq (I ⊕ J) := Classical.decEq _
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J Bool)
  intro x
  rw [Fintype.prod_sum_type]
  exact mul_assoc _ _ _

theorem restrict {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J) (p : ℝ) (f : (I → Bool) → ℝ) :
    mass p (fun x : J → Bool => f (x ∘ e)) = mass p f := by
  classical
  let K := {j : J // j ∉ Set.range e}
  let E : I ⊕ K ≃ J := (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl K)).trans
    (Equiv.sumCompl (fun j => j ∈ Set.range e))
  have h := reindex E p (fun x => f (x ∘ Sum.inl))
  change mass p (fun x : J → Bool => f (x ∘ e)) = _ at h
  rw [h, split p (fun a (_ : K → Bool) => f a)]
  congr 1
  funext x
  have h1 := total (I:=K) p
  simp only [mass, mul_one] at h1
  simp [mass, ← Finset.sum_mul, h1]

theorem blocks {I K : Type*} [Fintype I] [Fintype K] (p : ℝ) (g : I → (K → Bool) → ℝ) :
    mass p (fun x : I × K → Bool => ∏ i, g i (fun j => x (i,j))) =
      ∏ i, mass p (g i) := by
  classical
  simp only [mass]
  rw [Fintype.prod_sum (fun (i:I) (x:K → Bool) => (∏ j,weight p (x j)) * g i x)]
  letI : DecidableEq (I × K) := Classical.decEq _
  apply Fintype.sum_equiv (Equiv.curry I K Bool)
  intro x
  simp only [Fintype.prod_prod_type, Finset.prod_mul_distrib]
  rfl

theorem no_pair {I E : Type*} [Fintype I] [Fintype E] (e : I × Bool ↪ E) (p : ℝ) :
    mass p (fun x : E → Bool => if ∀ i, ¬ (x (e (i,false)) = true ∧ x (e (i,true)) = true) then 1 else 0) =
      (1-p^2) ^ Fintype.card I := by
  classical
  let g (_ : I) (v : Bool → Bool) : ℝ := if ¬ (v false = true ∧ v true = true) then 1 else 0
  have single (i : I) : mass p (g i) = 1-p^2 := by
    let f : (Bool → Bool) ≃ Bool × Bool :=
      ⟨fun v => (v false,v true),fun z b => if b then z.2 else z.1,fun v => funext (fun b => by cases b <;> rfl),
       fun z => by cases z; rfl⟩
    unfold mass
    letI : DecidableEq Bool := Classical.decEq _
    rw [← Equiv.sum_comp f.symm (fun x => (∏ j,weight p (x j)) * g i x)]
    simp [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.prod_bool,weight,g,f]
    ring
  calc
    _ = mass p (fun x : E → Bool => ∏ i, g i (fun j => x (e (i,j)))) := by
      congr 1
      funext x
      simp only [g,Finset.prod_boole,Finset.mem_univ,true_implies]
    _ = mass p (fun x : I × Bool → Bool => ∏ i, g i (fun j => x (i,j))) := restrict e p (fun x => ∏ i, g i (fun j => x (i,j)))
    _ = _ := by rw [blocks]; simp [single]

end
end SaturationFamily.Coin

namespace SaturationFamily.Coin
noncomputable section
open Classical
open OMA.S_arxiv_2303_12046 (prob)

abbrev EdgeKey (V : Type*) := {e : Sym2 V // e ∈ Sym2.diagSetᶜ}

def decode {V : Type*} (x : EdgeKey V → Bool) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ h, x ⟨e,h⟩ = true}

def encode {V : Type*} (G : SimpleGraph V) (e : EdgeKey V) : Bool := decide (e.val ∈ G.edgeSet)

@[simp] theorem decode_mem {V : Type*} (x : EdgeKey V → Bool) (e : EdgeKey V) :
    e.val ∈ (decode x).edgeSet ↔ x e = true := by
  have nd : ¬ e.val.IsDiag := e.property
  simp [decode,SimpleGraph.edgeSet_fromEdgeSet,e.property,nd]

def configurations (V : Type*) : SimpleGraph V ≃ (EdgeKey V → Bool) where
  toFun := encode
  invFun := decode
  left_inv G := by
    apply SimpleGraph.edgeSet_injective
    ext e
    by_cases he : e ∈ Sym2.diagSetᶜ
    · exact (decode_mem (encode G) ⟨e,he⟩).trans (by simp [encode])
    · exact iff_of_false (fun h => he ((decode (encode G)).edgeSet_subset_compl_diagSet h))
        (fun h => he (G.edgeSet_subset_compl_diagSet h))
  right_inv x := by
    funext e
    simp [encode,decode_mem]

theorem weight_graph {V : Type*} [Fintype V] (p : ℝ) (G : SimpleGraph V) :
    (∏ e : EdgeKey V,weight p (encode G e)) =
    p ^ G.edgeSet.ncard * (1-p) ^ ((Fintype.card V).choose 2-G.edgeSet.ncard) := by
  classical
  let Z := {e : EdgeKey V // e.val ∈ G.edgeSet}
  let E : Z ≃ G.edgeSet :=
    ⟨fun e => ⟨e.val.val,e.property⟩,fun e => ⟨⟨e.val,G.edgeSet_subset_compl_diagSet e.property⟩,e.property⟩,
     fun _ => rfl,fun _ => rfl⟩
  have nZ : Fintype.card Z = G.edgeSet.ncard :=
    (Fintype.card_congr E).trans ((Nat.card_eq_fintype_card).symm.trans (Nat.card_coe_set_eq _))
  have nc : (Finset.univ.filter (fun e : EdgeKey V => e.val ∈ G.edgeSet)).card = G.edgeSet.ncard :=
    (Fintype.card_subtype _).symm.trans nZ
  have nc' : (Finset.univ.filter (fun e : EdgeKey V => e.val ∉ G.edgeSet)).card =
      (Fintype.card V).choose 2 - G.edgeSet.ncard := by
    rw [← Fintype.card_subtype, Fintype.card_subtype_compl, nZ, Sym2.card_diagSet_compl]
  simp only [weight,encode,decide_eq_true_eq,Finset.prod_ite,Finset.prod_const,nc,nc']

private theorem same_univ {T : Type*} (u v : Fintype T) : @Finset.univ T u = @Finset.univ T v := by
  rw [Subsingleton.elim u v]

theorem host_mass (n : ℕ) (p : ℝ) (A : Set (SimpleGraph (Fin n))) :
    prob n p A = mass p (fun x => if decode x ∈ A then 1 else 0) := by
  classical
  unfold prob
  rw [Finset.sum_filter]
  unfold mass
  letI : DecidableEq (EdgeKey (Fin n)) := Classical.decEq _
  apply Fintype.sum_equiv (configurations (Fin n))
  intro G
  change _ = (∏ e, weight p (encode G e)) * (if decode (encode G) ∈ A then 1 else 0)
  have wt : (∏ e : EdgeKey (Fin n), weight p (encode G e)) = p^G.edgeSet.ncard * (1-p)^(n.choose 2 - G.edgeSet.ncard) := by
    convert! weight_graph p G using 2 <;> first | apply Subsingleton.elim | simp | exact same_univ _ _
  have inv : decode (encode G) = G := (configurations (Fin n)).left_inv G
  rw [wt,inv]
  by_cases h : G ∈ A <;> simp [h]

end
end SaturationFamily.Coin

namespace SaturationFamily.Coin
noncomputable section
open Classical Finset

private theorem push {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (w : A → ℝ) (v : B → ℝ) (g : A → B)
    (weights : ∀ b, (∑ a : A, if g a=b then w a else 0) = v b) (F : (I → B) → ℝ) :
    (∑ x : I → A, (∏ i, w (x i)) * F (g ∘ x)) =
    ∑ y : I → B, (∏ i, v (y i)) * F y := by
  classical
  symm
  calc _ = ∑ y : I → B, (∑ x : I → A, ∏ i, if g (x i)=y i then w (x i) else 0) * F y := by
          apply sum_congr rfl
          intro y _
          rw [← Fintype.prod_sum (fun i a => if g a=y i then w a else 0)]
          simp only [weights]
    _ = ∑ x : I → A, ∑ y : I → B, (if g ∘ x = y then (∏ i, w (x i)) * F y else 0) := by
          simp_rw [sum_mul]
          rw [sum_comm]
          apply sum_congr rfl
          intro x _
          apply sum_congr rfl
          intro y _
          simp only [prod_ite_zero, mem_univ, true_implies]
          by_cases e : g ∘ x = y
          · have h : ∀ i, g (x i) = y i := congrFun e
            simp [h,e]
          · have h : ¬ ∀ i, g (x i)=y i := fun a => e (funext a)
            simp [h,e]
    _ = _ := by simp

theorem union {I : Type*} [Fintype I] (p q : ℝ) (F : (I → Bool) → ℝ) :
    mass p (fun x => mass q (fun y => F (fun i => x i || y i))) =
      mass (p+q-p*q) F := by
  classical
  letI : DecidableEq Bool := Classical.decEq _
  let w : Bool × Bool → ℝ := fun b => weight p b.1 * weight q b.2
  let g : Bool × Bool → Bool := fun z => z.1 || z.2
  have wv (b : Bool) : (∑ a : Bool × Bool, if g a=b then w a else 0) = weight (p+q-p*q) b := by
    cases b <;> simp [Fintype.sum_prod_type, Fintype.sum_bool, weight,g,w] <;> ring
  unfold mass
  rw [← push w (weight (p+q-p*q)) g wv F]
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type (fun x : (I → Bool) × (I → Bool) =>
    (∏ i,weight p (x.1 i)) * ((∏ i,weight q (x.2 i)) * F (fun i => x.1 i || x.2 i)))]
  symm
  apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => Bool))
  intro x
  change (∏ i, weight p (x i).1 * weight q (x i).2) * _ = (∏ i,weight p (x i).1) * ((∏ i,weight q (x i).2) * _)
  rw [prod_mul_distrib,mul_assoc]
  rfl

theorem monotone {I : Type*} [Fintype I] {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {f g : (I → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : mass p f ≤ mass p g := by
  unfold mass
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun i _ => by cases x i <;> simp [weight,hp,hq])

theorem const {I : Type*} [Fintype I] (p c : ℝ) : mass (I:=I) p (fun _ => c) = c := by
  have t := total (I:=I) p
  simp only [mass,mul_one] at t
  simp [mass,← sum_mul,t]

theorem sum {I J : Type*} [Fintype I] (s : Finset J) (p : ℝ) (g : J → (I → Bool) → ℝ) :
    mass p (fun x => ∑ j ∈ s, g j x) = ∑ j ∈ s, mass p (g j) := by
  simp only [mass,mul_sum]
  exact sum_comm

theorem coupling_parameters {p : ℝ} (p0 : 0<p) (p1 : p<1) :
    0<p/2 ∧ p/2<1 ∧ 0<p/(2-p) ∧ p/(2-p)<1 ∧ p/2+p/(2-p)-(p/2)*(p/(2-p))=p := by
  have h : 0<2-p := by linarith
  refine ⟨by linarith,by linarith,div_pos p0 h,(div_lt_one h).mpr (by linarith),?_⟩
  field_simp
  ring

end
end SaturationFamily.Coin

/-! ## Greedy matchings between current vertices and earlier columns -/

namespace SaturationFamily.Coin
noncomputable section
open Classical Finset

theorem add {I : Type*} [Fintype I] (p : ℝ) (f g : (I → Bool) → ℝ) :
    mass p (fun x => f x + g x) = mass p f + mass p g := by simp [mass,mul_add,sum_add_distrib]

private def rowEquiv (n : ℕ) (K : Type*) : K ⊕ (Fin n × K) ≃ (Fin (n+1) × K) where
  toFun := Sum.elim (fun k => (0,k)) (fun z => (z.1.succ,z.2))
  invFun := fun (i,k) => Fin.cases (Sum.inl k) (fun j => Sum.inr (j,k)) i
  left_inv := by rintro (k|⟨j,k⟩) <;> rfl
  right_inv := by rintro ⟨i,k⟩; cases i using Fin.cases <;> rfl

private def joinRows {n : ℕ} {K : Type*} (a : K → Bool) (b : Fin n × K → Bool) (z : Fin (n+1) × K) : Bool :=
  Fin.cases (a z.2) (fun j => b (j,z.2)) z.1

private theorem rows {n : ℕ} {K : Type*} [Fintype K] (p : ℝ) (F : (Fin (n+1) × K → Bool) → ℝ) :
    mass p F = mass p (fun a => mass p (fun b => F (joinRows a b))) := by
  classical
  let e := rowEquiv n K
  have inv (x : Fin (n+1) × K → Bool) :
      joinRows ((x ∘ e) ∘ Sum.inl) ((x ∘ e) ∘ Sum.inr) = x := by
    funext ⟨i,k⟩
    cases i using Fin.cases <;> rfl
  calc _ = mass p (fun x : Fin (n+1) × K → Bool =>
      F (joinRows ((x ∘ e) ∘ Sum.inl) ((x ∘ e) ∘ Sum.inr))) := by simp only [inv]
    _ = mass p (fun v : K ⊕ (Fin n × K) → Bool => F (joinRows (v ∘ Sum.inl) (v ∘ Sum.inr))) :=
      reindex e p (fun v => F (joinRows (v ∘ Sum.inl) (v ∘ Sum.inr)))
    _ = _ := split p (fun a b => F (joinRows a b))

def paired {J : Type*} (x : J × Bool → Bool) (j : J) : Prop := x (j,false) = true ∧ x (j,true) = true

def matching {n : ℕ} {J : Type*} (Y : Finset J) (x : Fin n × (J × Bool) → Bool) : Prop :=
  ∃ f : Fin n ↪ J, ∀ i, f i ∈ Y ∧ paired (fun a => x (i,a)) (f i)

private theorem extend {n : ℕ} {J : Type*} [DecidableEq J] {Y : Finset J} {j : J}
    {a : J × Bool → Bool} {b : Fin n × (J × Bool) → Bool}
    (hj : j ∈ Y) (success : paired a j) (rest : matching (Y.erase j) b) :
    matching Y (joinRows a b) := by
  obtain ⟨f,h⟩ := rest
  have apart (i : Fin n) : f i ≠ j := (mem_erase.mp (h i).1).1
  let g : Fin (n+1) → J := Fin.cons j f
  have inj : Function.Injective g := by
    intro u v
    cases u using Fin.cases <;> cases v using Fin.cases <;> simp [g,apart,Ne.symm (apart _),f.injective.eq_iff]
  refine ⟨⟨g,inj⟩,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨hj,success⟩
  | succ i => exact ⟨mem_of_mem_erase (h i).1,(h i).2⟩

private theorem no_row {J : Type*} [Fintype J] (Y : Finset J) (p : ℝ) :
    mass p (fun x : J × Bool → Bool => if ∀ j ∈ Y, ¬ paired x j then 1 else 0) = (1-p^2)^Y.card := by
  let e := (Function.Embedding.subtype (fun j => j ∈ Y)).prodMap (Function.Embedding.refl Bool)
  have eq (x : J × Bool → Bool) : (∀ j ∈ Y, ¬ paired x j) ↔
      ∀ j : Y, ¬ (x (e (j,false)) = true ∧ x (e (j,true)) = true) :=
    ⟨fun h j => h _ j.property,fun h j hj => h ⟨j,hj⟩⟩
  simpa only [eq, Fintype.card_coe] using no_pair e p

/-- Greedy exposure of fresh rows. The bound is uniform in the particular set of
available columns, including after previous choices have removed columns. -/
theorem matching_failure {J : Type*} [Fintype J] {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (n : ℕ) (Y : Finset J) (enough : n ≤ Y.card) :
    mass p (fun x => if matching (n:=n) Y x then 0 else 1) ≤ (n:ℝ) * (1-p^2)^(Y.card-n+1) := by
  classical
  let ρ := 1-p^2
  have hρ : 0 ≤ ρ := by dsimp [ρ]; nlinarith [mul_nonneg hp (sub_nonneg.mpr hq)]
  have hρ' : ρ ≤ 1 := by dsimp [ρ]; nlinarith [sq_nonneg p]
  induction n generalizing Y with
  | zero =>
    have yes (x : Fin 0 × (J × Bool) → Bool) : matching Y x :=
      ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
    simp [yes,const]
  | succ n ih =>
    let α : ℝ := (n:ℝ)*ρ^(Y.card-(n+1)+1)
    have hα : 0 ≤ α := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ _)
    let bad (a : J × Bool → Bool) : ℝ := if ∀ j ∈ Y, ¬ paired a j then 1 else 0
    have step (a : J × Bool → Bool) :
        mass p (fun b => if matching Y (joinRows (n:=n) a b) then 0 else 1) ≤ bad a + α := by
      by_cases miss : ∀ j ∈ Y, ¬ paired a j
      · have upper := monotone (p:=p) hp hq (f:=fun b => if matching Y (joinRows (n:=n) a b) then (0:ℝ) else 1)
              (g:=fun _ => 1) (fun _ => by split <;> norm_num)
        rw [const] at upper
        rw [show bad a=1 from if_pos miss]
        linarith
      · push Not at miss
        obtain ⟨j,hj,ok⟩ := miss
        have cmp := monotone (p:=p) hp hq (f:=fun b => if matching Y (joinRows (n:=n) a b) then (0:ℝ) else 1)
          (g:=fun b => if matching (Y.erase j) b then 0 else 1) (fun b => by
            by_cases h : matching (n:=n) (Y.erase j) b
            · simp [h,extend hj ok h]
            · simp [h]; split <;> norm_num)
        have sz := card_erase_of_mem hj
        have ind := ih (Y.erase j) (by omega)
        have poweq : (Y.erase j).card - n + 1 = Y.card - (n+1) + 1 := by omega
        rw [poweq] at ind
        have nb : ¬ ∀ j ∈ Y, ¬ paired a j := fun z => z j hj ok
        simpa [bad,nb,α,ρ] using cmp.trans ind
    rw [rows p]
    have cmp := monotone hp hq step
    have hr : mass p bad = ρ^Y.card := no_row Y p
    calc _ ≤ _ := cmp
      _ = ρ^Y.card + α := by rw [add,hr,const]
      _ ≤ ρ^(Y.card-(n+1)+1) + α := by
        exact add_le_add (pow_le_pow_of_le_one hρ hρ' (by omega)) le_rfl
      _ = _ := by dsimp [α,ρ]; push_cast; ring

end
end SaturationFamily.Coin

namespace SaturationFamily.Coin
noncomputable section
open Classical Finset

def between {I J V : Type*} (a : I ↪ V) (d : J ↪ V) (apart : ∀ i j, a i ≠ d j) :
    I × J ↪ EdgeKey V where
  toFun v := ⟨s(a v.1,d v.2),by simpa [Sym2.mem_diagSet] using apart v.1 v.2⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨u,v⟩ h
    have e : s(a i,d j) = s(a u,d v) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp e with ⟨hi,hj⟩|⟨cross,_⟩
    · exact Prod.ext (a.injective hi) (d.injective hj)
    · exact (apart _ _ cross).elim

theorem between_bit {I J V : Type*} (a : I ↪ V) (d : J ↪ V) (apart : ∀ i j, a i ≠ d j)
    (x : EdgeKey V → Bool) (i : I) (j : J) :
    (decode x).Adj (a i) (d j) ↔ x (between a d apart (i,j)) = true :=
  ((decode x).mem_edgeSet).symm.trans (decode_mem x (between a d apart (i,j)))

def fits {I J V : Type*} (a : I ↪ V) (d : J × Bool ↪ V) (G : SimpleGraph V) : Prop :=
  ∃ f : I ↪ J, ∀ i, G.Adj (a i) (d (f i,false)) ∧ G.Adj (a i) (d (f i,true))

theorem fits_failure {I J V : Type*} [Fintype I] [Fintype J] [Fintype V] {p : ℝ}
    (hp : 0≤p) (hq : p≤1) (a : I ↪ V) (d : J × Bool ↪ V)
    (apart : ∀ i j, a i ≠ d j) (enough : Fintype.card I ≤ Fintype.card J) :
    mass p (fun x : EdgeKey V → Bool => if fits a d (decode x) then 0 else 1) ≤
      (Fintype.card I : ℝ)*(1-p^2)^(Fintype.card J-Fintype.card I+1) := by
  classical
  let t := Fintype.equivFin I
  let a' := t.symm.toEmbedding.trans a
  have ap : ∀ i j, a' i ≠ d j := fun i j => apart _ _
  let keys := between a' d ap
  have eq (x : EdgeKey V → Bool) : fits a d (decode x) ↔ matching univ (x ∘ keys) := by
    constructor
    · rintro ⟨f,h⟩
      refine ⟨t.symm.toEmbedding.trans f,fun i => ⟨mem_univ _,?_,?_⟩⟩
      · exact (between_bit a' d ap x _ _).mp (h (t.symm i)).1
      · exact (between_bit a' d ap x _ _).mp (h (t.symm i)).2
    · rintro ⟨f,h⟩
      refine ⟨t.toEmbedding.trans f,fun i => ?_⟩
      have left := (between_bit a' d ap x _ _).mpr (h (t i)).2.1
      have right := (between_bit a' d ap x _ _).mpr (h (t i)).2.2
      simpa [a',t,Function.Embedding.trans_apply] using And.intro left right
  simp_rw [eq]
  rw [restrict keys p (fun w => if matching univ w then 0 else 1)]
  exact (by simpa using matching_failure hp hq (Fintype.card I) (univ : Finset J) (by simpa using enough))

end
end SaturationFamily.Coin

/-! ## Choosing the stages in the first random graph -/

namespace SaturationFamily
noncomputable section
open Classical Finset

def Rich {V : Type*} (G : SimpleGraph V) (A h : ℕ) : Prop :=
  ∀ U : Finset V, h ≤ U.card → ∃ v ∈ U, U.card ≤ A*(U.filter (G.Adj v)).card

theorem Rich.fan {V : Type*} {G : SimpleGraph V} {A h : ℕ} (rich : Rich G A h)
    (pos : 0<A) (d : ℕ) (U : Finset V) (enough : A^d*h ≤ U.card) :
    ∃ C T : Finset V, C ⊆ U ∧ T ⊆ U ∧ C.card = d ∧ G.IsClique (C : Set V) ∧
      (∀ x ∈ C, ∀ y ∈ T, G.Adj x y) ∧ U.card ≤ A^d*T.card := by
  classical
  induction d generalizing U with
  | zero => exact ⟨∅,U,empty_subset _,Subset.rfl,by simp,by simp,by simp,by simp⟩
  | succ d ih =>
    have hp : 1 ≤ A^(d+1) := Nat.one_le_pow _ _ pos
    have big : h ≤ U.card := (Nat.le_mul_of_pos_left h (by omega)).trans enough
    obtain ⟨v,hv,deg⟩ := rich U big
    let N := U.filter (G.Adj v)
    have pow : A^(d+1) = A*A^d := pow_succ' _ _
    have subsize : A^d*h ≤ N.card := Nat.le_of_mul_le_mul_left
      (by simpa only [pow,mul_assoc] using enough.trans deg) pos
    obtain ⟨C,T,cn,tn,card,cl,links,sz⟩ := ih N subsize
    have adjacent (x : V) (hx : x ∈ N) : G.Adj v x := (mem_filter.mp hx).2
    have notin : v ∉ C := fun e => (adjacent _ (cn e)).ne rfl
    refine ⟨insert v C,T,insert_subset hv (cn.trans (filter_subset _ _)),tn.trans (filter_subset _ _),
      by rw [card_insert_of_notMem notin,card],?_,?_,?_⟩
    · rw [coe_insert,SimpleGraph.isClique_insert]
      exact ⟨cl,fun x hx _ => adjacent x (cn hx)⟩
    · intro x hx y hy
      rcases mem_insert.mp hx with rfl|hx
      · exact adjacent _ (tn hy)
      · exact links _ hx _ hy
    · rw [pow,mul_assoc]
      exact deg.trans (Nat.mul_le_mul_left _ sz)

theorem Rich.columns {V : Type*} {G : SimpleGraph V} {A h : ℕ} (rich : Rich G A h) (pos : 0<A)
    (b : ℕ) (U : Finset V) (enough : 4*b+A^4*h ≤ U.card) :
    ∃ cols : Fin b → Finset V, (∀ j, cols j ⊆ U ∧ (cols j).card = 4 ∧ G.IsClique (cols j : Set V)) ∧
      ∀ i j, i ≠ j → Disjoint (cols i) (cols j) := by
  classical
  induction b generalizing U with
  | zero => exact ⟨Fin.elim0,fun j => Fin.elim0 j,fun i => Fin.elim0 i⟩
  | succ b ih =>
    obtain ⟨Q,_,qu,_,cq,cl,_,_⟩ := rich.fan pos 4 U (by omega)
    have rem := card_sdiff_of_subset qu
    obtain ⟨cols,good,disj⟩ := ih (U \ Q) (by omega)
    refine ⟨Fin.cons Q cols,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨qu,cq,cl⟩
      | succ j => exact ⟨(good j).1.trans sdiff_subset,(good j).2⟩
    · intro i j diff
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (diff rfl).elim
        | succ j => exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp ((good j).1 hy)).2 hx)
      | succ i =>
        cases j using Fin.cases with
        | zero => exact disjoint_left.mpr (fun _ hx => (mem_sdiff.mp ((good i).1 hx)).2)
        | succ j => exact disj _ _ (fun e => diff (congrArg Fin.succ e))

structure Chunk {V : Type*} (G : SimpleGraph V) (k b : ℕ) where
  core : Finset V
  cols : Fin b → Finset V
  csize : core.card=4*k
  cl : G.IsClique (core : Set V)
  size : ∀ j, (cols j).card=4
  cc : ∀ j, G.IsClique (cols j : Set V)
  separate : ∀ i j, i ≠ j → Disjoint (cols i) (cols j)
  linked : ∀ x ∈ core, ∀ j, ∀ y ∈ cols j, G.Adj x y

namespace Chunk
variable {V : Type*} {G : SimpleGraph V} {k b : ℕ}

def body (C : Chunk G k b) : Finset V := C.core ∪ univ.biUnion C.cols

theorem body_card (C : Chunk G k b) : C.body.card = 4*(k+b) := by
  classical
  have dis : Disjoint C.core (univ.biUnion C.cols) := disjoint_left.mpr (by
    intro v hv hh
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hh
    exact (C.linked _ hv j _ hj).ne rfl)
  have sep : (↑(univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint C.cols :=
    fun i _ j _ ne => C.separate i j ne
  rw [body,card_union_of_disjoint dis,card_biUnion sep,C.csize]
  simp [C.size]; ring

end Chunk

theorem Rich.chunk {V : Type*} {G : SimpleGraph V} {A h : ℕ} (rich : Rich G A h) (pos : 0<A)
    (k b : ℕ) (U : Finset V) (enough : A^(4*k)*(4*b+A^4*h) ≤ U.card) :
    ∃ C : Chunk G k b, C.body ⊆ U := by
  have hA : 1≤A^4 := Nat.one_le_pow _ _ pos
  have low : h ≤ 4*b + A^4*h := by nlinarith
  obtain ⟨Q,T,qu,tu,cs,cl,links,sz⟩ := rich.fan pos (4*k) U ((Nat.mul_le_mul_left _ low).trans enough)
  have room : 4*b+A^4*h ≤ T.card := Nat.le_of_mul_le_mul_left (enough.trans sz) (pow_pos pos _)
  obtain ⟨cols,good,sep⟩ := rich.columns pos b T room
  let C : Chunk G k b := ⟨Q,cols,cs,cl,fun j => (good j).2.1,fun j => (good j).2.2,sep,
    fun x hx j y hy => links x hx y ((good j).1 hy)⟩
  refine ⟨C,union_subset qu ?_⟩
  exact biUnion_subset.mpr (fun j _ => (good j).1.trans tu)

end
end SaturationFamily

namespace SaturationFamily
noncomputable section
open Classical Finset

structure Round {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  width : ℕ
  tile : Chunk G k (32*width)
  after : Finset V

structure Plan {V : Type*} (G : SimpleGraph V) (k B h stop : ℕ) (U : Finset V) where
  L : ℕ
  stages : Fin L → Round G k
  rest : Finset V
  rest_sub : rest ⊆ U
  stop_size : rest.card ≤ stop
  covered : ∀ v ∈ U, v ∈ rest ∨ ∃ i, v ∈ (stages i).tile.body
  within : ∀ i, (stages i).tile.body ⊆ U
  disjoint : ∀ i j, i ≠ j → Disjoint (stages i).tile.body (stages j).tile.body
  separate : ∀ i, Disjoint (stages i).tile.body rest
  past : ∀ i j, i < j → (stages j).tile.body ⊆ (stages i).after
  residual : ∀ i, rest ⊆ (stages i).after
  small : ∀ i, (stages i).after.card ≤ (2*B)*(32*(stages i).width)
  lower : ∀ i, h+1 ≤ (stages i).width
  upper : ∀ i, (stages i).width ≤ U.card/B
  gap : ∀ i j, i < j → (stages j).width+k+h ≤ (stages i).width

namespace Plan
variable {V : Type*} {G : SimpleGraph V} {k B h stop : ℕ} {U : Finset V}

private def stopAt (U : Finset V) (small : U.card ≤ stop) : Plan G k B h stop U where
  L := 0
  stages := Fin.elim0
  rest := U
  rest_sub := Subset.rfl
  stop_size := small
  covered _ hv := Or.inl hv
  within i := i.elim0
  disjoint i := i.elim0
  separate i := i.elim0
  past i := i.elim0
  residual i := i.elim0
  small i := i.elim0
  lower i := i.elim0
  upper i := i.elim0
  gap i := i.elim0

private def prepend (T : Round G k) (P : Plan G k B h stop T.after)
    (main : T.tile.body ⊆ U) (sub : T.after ⊆ U) (split : ∀ v ∈ U, v ∈ T.tile.body ∨ v ∈ T.after)
    (off : Disjoint T.tile.body T.after) (small : T.after.card ≤ (2*B)*(32*T.width))
    (lb : h+1≤T.width) (width : T.width ≤ U.card/B)
    (gap : T.after.card/B+k+h ≤ T.width) : Plan G k B h stop U where
  L := P.L+1
  stages := Fin.cons T P.stages
  rest := P.rest
  rest_sub := P.rest_sub.trans sub
  stop_size := P.stop_size
  covered := by
    intro v hv
    rcases split v hv with ht|ha
    · exact Or.inr ⟨0,ht⟩
    rcases P.covered v ha with hr|⟨i,hi⟩
    · exact Or.inl hr
    · exact Or.inr ⟨i.succ,hi⟩
  within := Fin.cases main (fun i => (P.within i).trans sub)
  disjoint := by
    intro i j ne
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j => exact off.mono_right (P.within j)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact off.symm.mono_left (P.within i)
      | succ j => exact P.disjoint _ _ (fun e => ne (congrArg Fin.succ e))
  separate := Fin.cases (off.mono_right P.rest_sub) P.separate
  past := by
    intro i j lt
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ lt).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => exact P.within j
      | succ i => exact P.past i j (Fin.succ_lt_succ_iff.mp lt)
  residual := Fin.cases P.rest_sub P.residual
  small := Fin.cases small P.small
  lower := Fin.cases lb P.lower
  upper := Fin.cases width (fun i => (P.upper i).trans (Nat.div_le_div_right (card_le_card sub)))
  gap := by
    intro i j lt
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ lt).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => exact (Nat.add_le_add_right (Nat.add_le_add_right (P.upper j) _) _).trans gap
      | succ i => exact P.gap i j (Fin.succ_lt_succ_iff.mp lt)

end Plan

theorem Rich.plan {V : Type*} {G : SimpleGraph V} {A h : ℕ} (rich : Rich G A h) (pa : 0<A)
    (k B stop : ℕ) (base : A^(4*k)*(128+A^4) ≤ B) (scale : B*(B*(k+h+2)) ≤ stop)
    (U : Finset V) : Nonempty (Plan G k B h stop U) := by
  classical
  have pB : 0 < B := lt_of_lt_of_le (by positivity) base
  suffices ∀ n (U : Finset V), U.card=n → Nonempty (Plan G k B h stop U) from this _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U sz
    by_cases last : U.card ≤ stop
    · exact ⟨Plan.stopAt U last⟩
    let w := U.card/B
    have wlarge : B*(k+h+2) ≤ w :=
      (Nat.le_div_iff_mul_le pB).mpr (by simpa [mul_comm] using scale.trans (Nat.le_of_lt (Nat.lt_of_not_ge last)))
    have wh : h+1 ≤ w := by
      have := Nat.le_mul_of_pos_left (k+h+2) pB
      omega
    have bw : B*w ≤ U.card := by simpa [w,mul_comm] using Nat.div_mul_le_self U.card B
    have uabove : U.card < (w+1)*B := (Nat.div_lt_iff_lt_mul pB).mp (Nat.lt_succ_self w)
    have room : A^(4*k)*(4*(32*w)+A^4*h) ≤ U.card := by
      calc _ ≤ A^(4*k)*((128+A^4)*w) := by
                apply Nat.mul_le_mul_left
                have := Nat.mul_le_mul_left (A^4) (show h≤w by omega)
                nlinarith
        _ = (A^(4*k)*(128+A^4))*w := by ring
        _ ≤ B*w := Nat.mul_le_mul_right _ base
        _ ≤ U.card := bw
    obtain ⟨chunk,cu⟩ := rich.chunk pa k (32*w) U room
    let X := U \ chunk.body
    have less : X.card + 4*(k+32*w) = U.card := by
      have c := card_sdiff_of_subset cu
      have l := card_le_card cu
      rw [chunk.body_card] at c l
      dsimp [X]
      omega
    have down : X.card < n := by omega
    obtain ⟨P⟩ := ih X.card down X rfl
    have cap : X.card ≤ 2*B*(32*w) := by
      have bound : B ≤ B*w := by simpa using Nat.mul_le_mul_left B (show 1≤w by omega)
      nlinarith
    have slack : X.card/B+k+h ≤ w := by
      have xd := Nat.div_mul_le_self X.card B
      by_contra! bad
      have mult := Nat.mul_le_mul_right B (show w+1 ≤ X.card/B+k+h by omega)
      nlinarith
    have dis : Disjoint chunk.body X := disjoint_left.mpr (fun _ hv hx => (mem_sdiff.mp hx).2 hv)
    exact ⟨Plan.prepend ⟨w,chunk,X⟩ P cu sdiff_subset (fun v hv =>
      by by_cases hh : v ∈ chunk.body; exact Or.inl hh; exact Or.inr (mem_sdiff.mpr ⟨hv,hh⟩))
      dis cap wh le_rfl slack⟩

end
end SaturationFamily

namespace SaturationFamily
noncomputable section
open Classical Finset

namespace Chunk
variable {V : Type*} {G : SimpleGraph V} {k b : ℕ}

def coreIds (C : Chunk G k b) : Fin 4 × Fin k ≃ C.core :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Fin 4 × Fin k)=4*k by simp)).trans
    (C.core.equivFinOfCardEq C.csize).symm

def colIds (C : Chunk G k b) (j : Fin b) : Fin 4 ≃ C.cols j := (Finset.equivFinOfCardEq (C.size j)).symm

theorem core_mem (C : Chunk G k b) (i : Fin 4) (a : Fin k) : (C.coreIds (i,a)).val ∈ C.body :=
  mem_union_left _ (C.coreIds _).property

theorem leaf_mem (C : Chunk G k b) (i : Fin 4) (a : Fin b) : (C.colIds a i).val ∈ C.body :=
  mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,(C.colIds a i).property⟩)

theorem core_leaf (C : Chunk G k b) (h g : Fin 4) (c : Fin k) (j : Fin b) :
    G.Adj (C.coreIds (h,c)).val (C.colIds j g).val :=
  C.linked _ (C.coreIds _).property j _ (C.colIds _ _).property

theorem leaf_inj (C : Chunk G k b) {h g : Fin 4} {j l : Fin b}
    (e : (C.colIds j h).val = (C.colIds l g).val) : h=g ∧ j=l := by
  have jl : j=l := by
    by_contra ne
    exact disjoint_left.mp (C.separate _ _ ne) (C.colIds j h).property (e ▸ (C.colIds l g).property)
  subst l
  exact ⟨(C.colIds j).injective (Subtype.ext e),rfl⟩

end Chunk

namespace Plan
variable {V : Type*} {G : SimpleGraph V} {k B h stop : ℕ} {U : Finset V}

abbrev widthOf (P : Plan G k B h stop U) (i : Fin P.L) := 32*(P.stages i).width
abbrev Sites (P : Plan G k B h stop U) := Place P.widthOf k P.rest.card

def label (P : Plan G k B h stop U) : P.Sites → V
  | .core i t c => ((P.stages i).tile.coreIds (t,c)).val
  | .leaf i t j => ((P.stages i).tile.colIds j t).val
  | .rest z => (P.rest.equivFin.symm z).val

theorem stage_unique (P : Plan G k B h stop U) {i j : Fin P.L} {v w : V} (eq : v=w)
    (hi : v ∈ (P.stages i).tile.body) (hj : w ∈ (P.stages j).tile.body) : i=j :=
  Classical.byContradiction (fun ne => disjoint_left.mp (P.disjoint _ _ ne) hi (eq ▸ hj))

private theorem rest_of_eq (P : Plan G k B h stop U) {x : P.Sites} {z : Fin P.rest.card}
    (eq : P.label x = P.label (.rest z)) : P.label x ∈ P.rest := by
  rw [eq]; exact (P.rest.equivFin.symm z).property

theorem label_injective (P : Plan G k B h stop U) : Function.Injective P.label := by
  intro x y eq
  cases x with
  | core i t c =>
    cases y with
    | core j u d =>
      have ij := P.stage_unique eq ((P.stages i).tile.core_mem t c) ((P.stages j).tile.core_mem u d)
      subst j
      have pr := (P.stages i).tile.coreIds.injective (Subtype.ext eq)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pr
      rfl
    | leaf j u d =>
      have ij := P.stage_unique eq ((P.stages i).tile.core_mem t c) ((P.stages j).tile.leaf_mem u d)
      subst j
      exact ((P.stages i).tile.core_leaf t u c d).ne.elim eq
    | rest z => exact (disjoint_left.mp (P.separate i) ((P.stages i).tile.core_mem t c)
        (P.rest_of_eq eq)).elim
  | leaf i t c =>
    cases y with
    | core j u d =>
      have ij := P.stage_unique eq ((P.stages i).tile.leaf_mem t c) ((P.stages j).tile.core_mem u d)
      subst j
      exact (((P.stages i).tile.core_leaf u t d c).ne eq.symm).elim
    | leaf j u d =>
      have ij := P.stage_unique eq ((P.stages i).tile.leaf_mem t c) ((P.stages j).tile.leaf_mem u d)
      subst j
      obtain ⟨rfl,rfl⟩ := (P.stages i).tile.leaf_inj eq
      rfl
    | rest z => exact (disjoint_left.mp (P.separate i) ((P.stages i).tile.leaf_mem t c)
        (P.rest_of_eq eq)).elim
  | rest z =>
    cases y with
    | core j u d => exact (disjoint_left.mp (P.separate j) ((P.stages j).tile.core_mem u d)
        (P.rest_of_eq eq.symm)).elim
    | leaf j u d => exact (disjoint_left.mp (P.separate j) ((P.stages j).tile.leaf_mem u d)
        (P.rest_of_eq eq.symm)).elim
    | rest w => exact congrArg Place.rest (P.rest.equivFin.symm.injective (Subtype.ext eq))

theorem label_surjective (P : Plan G k B h stop U) {v : V} (hv : v ∈ U) : ∃ x, P.label x=v := by
  rcases P.covered _ hv with hr|⟨i,hi⟩
  · exact ⟨.rest (P.rest.equivFin ⟨v,hr⟩),congrArg Subtype.val (P.rest.equivFin.symm_apply_apply _)⟩
  let C := (P.stages i).tile
  rcases mem_union.mp hi with hc|hh
  · obtain ⟨⟨t,c⟩,eq⟩ := C.coreIds.surjective ⟨v,hc⟩
    exact ⟨.core i t c,congrArg Subtype.val eq⟩
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hh
    obtain ⟨t,eq⟩ := (C.colIds j).surjective ⟨v,hj⟩
    exact ⟨.leaf i t j,congrArg Subtype.val eq⟩

def labelEquiv {V : Type*} [Fintype V] {G : SimpleGraph V} (P : Plan G k B h stop univ) :
    P.Sites ≃ V := Equiv.ofBijective P.label ⟨P.label_injective,fun v => P.label_surjective (mem_univ v)⟩

theorem cost_condition (P : Plan G k B h stop U) (i : Fin P.L) :
    Place.leftAfter (b:=P.widthOf) (k:=k) (r:=P.rest.card) i ≤ (2*B)*P.widthOf i := by
  apply le_trans _ (P.small i)
  apply card_le_card_of_injOn P.label _ P.label_injective.injOn
  intro x hx
  have lt := (mem_filter.mp hx).2
  cases x with
  | core j u c => exact P.past i j lt ((P.stages j).tile.core_mem u c)
  | leaf j u c => exact P.past i j lt ((P.stages j).tile.leaf_mem u c)
  | rest z => exact P.residual i (P.rest.equivFin.symm z).property

theorem same_part_edge (P : Plan G k B h stop U) {x y : P.Sites} (ne : x≠y)
    (pt : x.part=y.part) (c : x.isCore ∨ y.isCore) : G.Adj (P.label x) (P.label y) := by
  have inj := P.label_injective.ne ne
  cases x with
  | rest z =>
    cases y <;> simp_all [Place.part,Place.isCore]
  | core i t c' =>
    cases y with
    | rest => contradiction
    | core j u d =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj pt)
      exact (P.stages i).tile.cl ((P.stages i).tile.coreIds _).property ((P.stages i).tile.coreIds _).property inj
    | leaf j u d =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj pt)
      exact (P.stages i).tile.core_leaf _ _ _ _
  | leaf i t j =>
    cases y with
    | rest => contradiction
    | leaf => exact c.elim False.elim False.elim
    | core u g d =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj pt)
      exact ((P.stages i).tile.core_leaf _ _ _ _).symm

theorem same_column_edge (P : Plan G k B h stop U) {x y : P.Sites} (ne : x≠y)
    (panel : x.panel y) : G.Adj (P.label x) (P.label y) := by
  cases x with
  | rest => exact panel.1.elim
  | core => exact panel.1.elim
  | leaf i g j =>
    cases y with
    | rest => exact panel.2.1.elim
    | core => exact panel.2.1.elim
    | leaf l h' j' =>
      have e : i=l := Fin.ext panel.2.2.1
      subst l
      have je : j=j' := Fin.ext panel.2.2.2
      subst j'
      exact (P.stages i).tile.cc j ((P.stages i).tile.colIds _ _).property
        ((P.stages i).tile.colIds _ _).property (P.label_injective.ne ne)

end Plan
end
end SaturationFamily

/-! ## Choosing the attachments in the second random graph -/

namespace SaturationFamily.Plan
noncomputable section
open Classical Finset
variable {V : Type*} {G : SimpleGraph V} {k B h stop : ℕ} {U : Finset V}
variable (P : Plan G k B h stop U)

def groupLevel : (Place.Part P.L P.rest.card) → ℕ | .inl (i,_) => i.val | .inr _ => P.L
def groupKind : (Place.Part P.L P.rest.card) → Fin 4 | .inl (_,t) => t | .inr _ => 0
def capacity : (Place.Part P.L P.rest.card) → ℕ | .inl (i,_) => k+(P.stages i).width | .inr _ => 1

@[simp] theorem level_part (y : P.Sites) : P.groupLevel y.part = y.level := by cases y <;> rfl
@[simp] theorem kind_part (y : P.Sites) : P.groupKind y.part = y.kind := by cases y <;> rfl

abbrev Fiber (g : (Place.Part P.L P.rest.card)) (c : Fin 32) := {y : P.Sites // y.part=g ∧ y.color=c}

private def rank : P.Sites → ℕ | .core _ _ j => j.val | .leaf _ _ j => k+j.val/32 | .rest _ => 0

private theorem rank_lt (y : P.Sites) : P.rank y < P.capacity y.part := by
  cases y with
  | core i t j => change j.val < k+(P.stages i).width; omega
  | leaf i t j =>
    change k+j.val/32 < k+(P.stages i).width
    have sz : j.val < 32*(P.stages i).width := j.isLt
    omega
  | rest => exact Nat.zero_lt_one

private theorem rank_unique {a z : P.Sites} (pg : a.part=z.part) (cl : a.color=z.color)
    (same : P.rank a=P.rank z) : a=z := by
  have col := congrArg Fin.val cl
  cases a <;> cases z <;> simp_all [Place.part,Place.color,Place.column,rank]
  all_goals first | omega | (rcases pg with ⟨rfl,rfl⟩; simp_all [Fin.val_inj] <;> omega)

theorem capacity_bound (g : (Place.Part P.L P.rest.card)) (c : Fin 32) :
    Fintype.card (P.Fiber g c) ≤ P.capacity g := by
  let f : P.Fiber g c → Fin (P.capacity g) := fun y => ⟨P.rank y.val,(P.rank_lt y.val).trans_eq (congrArg P.capacity y.property.1)⟩
  have inj : Function.Injective f := fun x y e => Subtype.ext (P.rank_unique
    (x.property.1.trans y.property.1.symm) (x.property.2.trans y.property.2.symm)
    (congrArg (fun z : Fin (P.capacity g) => z.val) e))
  simpa using Fintype.card_le_of_injective f inj

theorem capacity_gap {g : (Place.Part P.L P.rest.card)} (c : Fin 32) (i : Fin P.L) (prior : i.val < P.groupLevel g) :
    Fintype.card (P.Fiber g c) + h ≤ (P.stages i).width := by
  have cap := P.capacity_bound g c
  rcases g with ⟨j,l⟩|z
  · have gap := P.gap i j prior
    change _ ≤ k+(P.stages j).width at cap
    omega
  · have gap := P.lower i
    change _ ≤ 1 at cap
    omega

def offset (g : (Place.Part P.L P.rest.card)) (c : Fin 32) (s : Fin 2) : Fin 32 :=
  ⟨(c.val+8+2*(P.groupKind g).val+s.val)%32,Nat.mod_lt _ (by decide)⟩

private theorem offset_inj (g : (Place.Part P.L P.rest.card)) (s : Fin 2) : Function.Injective (fun c => P.offset g c s) := by
  intro c c' eq
  apply Fin.ext
  have tt := congrArg Fin.val eq
  change (_+8+2*(_ : ℕ)+_)%32 = (_+8+2*(_ : ℕ)+_)%32 at tt
  have := c.isLt; have := c'.isLt
  omega

def colIndex (i : Fin P.L) (z : Fin 32) : Fin (P.stages i).width ↪ Fin (P.widthOf i) where
  toFun j := ⟨32*j.val+z.val,by have h := j.isLt; change _ < 32*(P.stages i).width; omega⟩
  inj' := fun x y e => Fin.ext (by have v := congrArg (fun t : Fin (P.widthOf i) => t.val) e; dsimp at v; omega)

theorem col_residue (i : Fin P.L) (z : Fin 32) (j : Fin (P.stages i).width) :
    (P.colIndex i z j).val%32=z.val := by change (32*j.val+z.val)%32=z.val; omega

def pairType (s : Fin 2) (flag : Bool) : Fin 4 :=
  ⟨2*s.val+(if flag then 1 else 0),by cases flag <;> simp <;> omega⟩

theorem pair_slot (s : Fin 2) (flag : Bool) : Place.slot (pairType s flag) = s := by
  fin_cases s <;> cases flag <;> decide

theorem slot_pair (t : Fin 4) : pairType (Place.slot t) (decide (t.val%2=1)) = t := by
  fin_cases t <;> decide

def younger (g : (Place.Part P.L P.rest.card)) (c : Fin 32) : P.Fiber g c ↪ V :=
  (Function.Embedding.subtype _).trans ⟨P.label,P.label_injective⟩

def older (g : (Place.Part P.L P.rest.card)) (c : Fin 32) (i : Fin P.L) (s : Fin 2) : Fin (P.stages i).width × Bool ↪ V where
  toFun z := P.label (.leaf i (pairType s z.2) (P.colIndex i (P.offset g c s) z.1))
  inj' := by
    rintro ⟨j,a⟩ ⟨l,b⟩ eq
    have e := Place.leaf.inj (P.label_injective eq)
    have flags : a=b := by
      have q := congrArg Fin.val e.2.1
      cases a <;> cases b <;> simp_all [pairType]
    have jl := (P.colIndex i (P.offset g c s)).injective (eq_of_heq e.2.2)
    exact Prod.ext jl flags

theorem separate_ages (g : (Place.Part P.L P.rest.card)) (c : Fin 32) (i : Fin P.L) (s : Fin 2) (prior : i.val < P.groupLevel g) :
    ∀ a d, P.younger g c a ≠ P.older g c i s d := by
  intro a d eq
  change P.label a.val = P.label (.leaf i (pairType s d.2) (P.colIndex i (P.offset g c s) d.1)) at eq
  have levels := congrArg (fun v : P.Sites => v.level) (P.label_injective eq)
  have lt : i.val < a.val.level := by simpa only [← a.property.1,P.level_part] using prior
  exact lt.ne levels.symm

def Ready (H : SimpleGraph V) : Prop := ∀ (g : (Place.Part P.L P.rest.card)) (c : Fin 32) (i : Fin P.L) (s : Fin 2),
  i.val < P.groupLevel g → Coin.fits (P.younger g c) (P.older g c i s) H

def picks {H : SimpleGraph V} (ok : P.Ready H) : Place.Picks P.widthOf k P.rest.card := fun y i s =>
  if st : i.val < P.groupLevel y.part then
    P.colIndex i (P.offset y.part y.color s) ((ok y.part y.color i s st).choose ⟨y,rfl,rfl⟩)
  else ⟨0,by have := P.lower i; change 0<32*(P.stages i).width; omega⟩

theorem picks_eq {H : SimpleGraph V} (ok : P.Ready H) (g : (Place.Part P.L P.rest.card)) (c : Fin 32)
    (i : Fin P.L) (s : Fin 2) (st : i.val < P.groupLevel g) (v : P.Fiber g c) :
    P.picks ok v.val i s = P.colIndex i (P.offset g c s) ((ok g c i s st).choose v) := by
  obtain ⟨v,rfl,rfl⟩ := v
  simp only [picks,dif_pos st]

theorem good {H : SimpleGraph V} (ok : P.Ready H) : Place.GoodPicks (P.picks ok) := by
  constructor
  · intro x y pt i s lt eq
    have hx : i.val < P.groupLevel x.part := by simpa using lt
    have hy : i.val < P.groupLevel y.part := pt ▸ hx
    have pickX := P.picks_eq ok x.part x.color i s hx ⟨x,rfl,rfl⟩
    have pickY := P.picks_eq ok y.part y.color i s hy ⟨y,rfl,rfl⟩
    have off := congrArg (fun z : Fin (P.widthOf i) => z.val%32) (pickX.symm.trans (eq.trans pickY))
    simp only [P.col_residue] at off
    rw [← pt] at off
    have colors := P.offset_inj x.part s (Fin.ext off)
    let xv : P.Fiber x.part x.color := ⟨x,rfl,rfl⟩
    let yv : P.Fiber x.part x.color := ⟨y,pt.symm,colors.symm⟩
    have ee := (P.picks_eq ok _ _ _ _ hx xv).symm.trans (eq.trans (P.picks_eq ok _ _ _ _ hx yv))
    exact congrArg Subtype.val ((ok _ _ _ _ hx).choose.injective ((P.colIndex _ _).injective ee))
  · intro x i t lt
    have hx : i.val < P.groupLevel x.part := by simpa using lt
    have pick := P.picks_eq ok x.part x.color i (Place.slot t) hx ⟨x,rfl,rfl⟩
    change (P.picks ok x i (Place.slot t)).val%32=(x.color.val+8+2*x.kind.val+t.val/2)%32
    rw [pick,P.col_residue]
    simp [offset,Place.slot]

theorem attachments {H : SimpleGraph V} (ok : P.Ready H) {x y : P.Sites}
    (a : Place.attach (P.picks ok) x y) : H.Adj (P.label x) (P.label y) := by
  cases x with
  | core => exact a.elim
  | rest => exact a.elim
  | leaf i t j =>
    obtain ⟨lt,rfl⟩ := a
    have hx : i.val < P.groupLevel y.part := by simpa using lt
    let s := Place.slot t
    let v : P.Fiber y.part y.color := ⟨y,rfl,rfl⟩
    let E := ok y.part y.color i s hx
    have h := E.choose_spec v
    have adj (flag : Bool) : H.Adj (P.younger y.part y.color v)
        (P.older y.part y.color i s (E.choose v,flag)) := by cases flag <;> first | exact h.1 | exact h.2
    have out := (adj (decide (t.val%2=1))).symm
    change H.Adj (P.label (.leaf i (pairType (Place.slot t) _) (P.colIndex i (P.offset y.part y.color s) _))) (P.label y) at out
    rw [slot_pair] at out
    rwa [P.picks_eq ok y.part y.color i s hx v]

theorem host_seed {H : SimpleGraph V} (ok : P.Ready H) :
    Place.seed (P.picks ok) ≤ (G ⊔ H).comap P.label := by
  intro x y xy
  rcases xy.2 with h|h|h|h
  · exact Or.inl (P.same_part_edge xy.1 h.1 h.2)
  · exact Or.inl (P.same_column_edge xy.1 h)
  · exact Or.inr (P.attachments ok h)
  · exact Or.inr (P.attachments ok h).symm

end
end SaturationFamily.Plan

/-! ## Probability that a vertex set has insufficient internal degree -/

namespace SaturationFamily.Coin
noncomputable section
open Classical Finset

def hits {I : Type*} [Fintype I] (x : I → Bool) : ℕ := (univ.filter (fun i => x i=true)).card

theorem scale {I : Type*} [Fintype I] (p c : ℝ) (f : (I → Bool) → ℝ) :
    mass p (fun x => c*f x) = c*mass p f := by
  unfold mass
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem lower_tail {I : Type*} [Fintype I] {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (s : ℕ) :
    mass p (fun x : I → Bool => if hits x ≤ s then 1 else 0) ≤
      2^s*(1-p/2)^(Fintype.card I) := by
  let f (b : Bool) : ℝ := if b then 1/2 else 1
  have prod (x : I → Bool) : (∏ i, f (x i)) = (1/2 : ℝ)^hits x := by
    simp only [f,hits, Finset.prod_ite,Finset.prod_const,one_pow,mul_one]
  have cmp := monotone hp hq (f:=fun x : I → Bool => if hits x ≤ s then (1:ℝ) else 0)
    (g:=fun x => 2^s*∏ i, f (x i)) (fun x => by
      rw [prod]
      by_cases z : hits x ≤ s
      · rw [if_pos z]
        have pow := pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) z
        simpa [div_pow,div_eq_mul_inv] using (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<2^(hits x))).mpr pow
      · rw [if_neg z]; positivity)
  have eq : mass p (fun x : I → Bool => ∏ i, f (x i)) = (1-p/2)^Fintype.card I := by
    rw [factor p (fun _ b => f b)]
    have v : p*f true + (1-p)*f false = 1-p/2 := by simp [f]; ring
    simp [v]
  rwa [scale,eq] at cmp

def sparseRows {I J : Type*} [Fintype J] (s : ℕ) (x : I × J → Bool) : Prop :=
  ∀ i, hits (fun j => x (i,j)) ≤ s

theorem sparse_rows_bound {I J : Type*} [Fintype I] [Fintype J] {p : ℝ}
    (hp : 0≤p) (hq : p≤1) (D : ℕ) (pD : 0<D) (small : 2*(1-p/2)^D ≤ 1/2) :
    mass p (fun x : I × J → Bool => if sparseRows (Fintype.card J/D) x then 1 else 0) ≤
      ((1/2:ℝ)^(Fintype.card J/D))^(Fintype.card I) := by
  classical
  let s := Fintype.card J/D
  let f (v : J → Bool) : ℝ := if hits v ≤ s then 1 else 0
  have nonneg : 0 ≤ mass p f := by
    have h := monotone hp hq (f:=fun _ : J → Bool => (0:ℝ)) (g:=f) (fun _ => by dsimp [f]; split <;> norm_num)
    simpa only [const] using h
  have row : mass p f ≤ (1/2:ℝ)^s := by
    apply (lower_tail (I:=J) hp hq s).trans
    calc _ ≤ 2^s*(1-p/2)^(D*s) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact pow_le_pow_of_le_one (by linarith) (by linarith)
                (by simpa only [s,mul_comm] using Nat.div_mul_le_self (Fintype.card J) D)
      _ = (2*(1-p/2)^D)^s := by rw [mul_pow,pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) small s
  calc _ = mass p (fun x : I × J → Bool => ∏ i, f (fun j => x (i,j))) := by
            congr 1
            funext x
            simp only [sparseRows,f,s,Finset.prod_boole,mem_univ,true_implies]
            split <;> rename_i hh <;> first | exact if_pos hh | exact if_neg hh
    _ = (mass p f)^Fintype.card I := by rw [blocks p (fun _ v => f v)]; simp
    _ ≤ _ := pow_le_pow_left₀ nonneg row _

def tooSparse {V : Type*} (A : ℕ) (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a ∈ U, A * (U.filter (G.Adj a)).card < U.card

theorem sparse_set_bound {V : Type*} [Fintype V] {p : ℝ} (hp : 0≤p) (hq : p≤1)
    (D : ℕ) (pD : 0<D) (small : 2*(1-p/2)^D ≤ 1/2) (U : Finset V) (h : ℕ)
    (big : h ≤ U.card) (two : 2≤U.card) :
    mass p (fun x : EdgeKey V → Bool => if tooSparse (3*D) (decode x) U then 1 else 0) ≤
      ((1/2:ℝ)^(h/(12*D)))^U.card := by
  classical
  let k := U.card/2
  have three : U.card ≤ 3*k := by dsimp [k]; omega
  let label := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (fun v => v ∈ U))
  let a : Fin k ↪ V := (Fin.castLEEmb (show k ≤ U.card by dsimp [k]; omega)).trans label
  let d0 : Fin k ↪ Fin U.card := ⟨fun j => ⟨k+j.val,by dsimp [k] at *; omega⟩,
    fun i j eq => Fin.ext (by have e := congrArg (fun t : Fin U.card => t.val) eq; dsimp at e; omega)⟩
  let d := d0.trans label
  have au (i : Fin k) : a i ∈ U := (U.equivFin.symm _).property
  have du (i : Fin k) : d i ∈ U := (U.equivFin.symm _).property
  have ap (i j : Fin k) : a i ≠ d j := by
    intro eq
    have e := congrArg Fin.val (label.injective eq)
    change i.val = k+j.val at e
    omega
  let keys := between a d ap
  have implies (x : EdgeKey V → Bool) (bad : tooSparse (3*D) (decode x) U) :
      sparseRows (k/D) (x ∘ keys) := by
    intro i
    let G := decode x
    have inj : hits (fun j => (x ∘ keys) (i,j)) ≤ (U.filter (G.Adj (a i))).card := by
      apply card_le_card_of_injOn d
      · intro j hj
        exact mem_filter.mpr ⟨du _,(between_bit a d ap x _ _).mpr (mem_filter.mp hj).2⟩
      · exact d.injective.injOn
    have v := bad _ (au i)
    have bound := Nat.mul_le_mul_left (3*D) inj
    apply (Nat.le_div_iff_mul_le pD).mpr
    change _*(D) ≤ k
    nlinarith
  have cmp := monotone hp hq (f:=fun x => if tooSparse (3*D) (decode x) U then (1:ℝ) else 0)
      (g:=fun x => if sparseRows (k/D) (x ∘ keys) then 1 else 0) (fun x => by
        by_cases h : tooSparse (3*D) (decode x) U
        · simp [h,implies x h]
        · simp [h]; split <;> norm_num)
  rw [restrict keys p (fun x => if sparseRows (k/D) x then 1 else 0)] at cmp
  have rect := sparse_rows_bound (I:=Fin k) (J:=Fin k) hp hq D pD small
  simp only [Fintype.card_fin] at rect
  apply (cmp.trans rect).trans
  rw [← pow_mul,← pow_mul]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have hd := Nat.div_mul_le_self h (12*D)
  have z : 3*(h/(12*D)) ≤ k/D := by
    apply (Nat.le_div_iff_mul_le pD).mpr
    have eq : (h/(12*D))*(12*D) = 4*((3*(h/(12*D)))*D) := by ring
    rw [eq] at hd
    dsimp [k]; omega
  calc _ ≤ (h/(12*D))*(3*k) := Nat.mul_le_mul_left _ three
    _ = (3*(h/(12*D)))*k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ z

end
end SaturationFamily.Coin

namespace SaturationFamily.Coin
noncomputable section
open Classical Finset

theorem union_bound {I J : Type*} [Fintype I] {p : ℝ} (hp : 0≤p) (hq : p≤1)
    (T : Finset J) (bad : (I → Bool) → Prop) (B : J → (I → Bool) → Prop)
    (cover : ∀ x, bad x → ∃ j ∈ T, B j x) :
    mass p (fun x => if bad x then 1 else 0) ≤ ∑ j ∈ T, mass p (fun x => if B j x then 1 else 0) := by
  rw [← sum]
  apply monotone hp hq
  intro x
  by_cases b : bad x
  · obtain ⟨j,hj,hit⟩ := cover x b
    rw [if_pos b]
    have le := single_le_sum (f:=fun j => if B j x then (1:ℝ) else 0)
      (fun j _ => by split <;> norm_num) hj
    simpa [hit] using le
  · rw [if_neg b]
    exact sum_nonneg (fun _ _ => by split <;> norm_num)

theorem rich_failure {V : Type*} [Fintype V] {p : ℝ} (hp : 0≤p) (hq : p≤1)
    {h D : ℕ} (pD : 0<D) (two : 2≤h) (small : 2*(1-p/2)^D≤1/2)
    (numerical : (Fintype.card V : ℝ)*(1/2:ℝ)^(h/(12*D)) ≤ 1) :
    mass p (fun x : EdgeKey V → Bool => @ite ℝ (¬Rich (decode x) (3*D) h) (Classical.propDecidable _) 1 0) ≤
      ((Fintype.card V:ℝ)+1)*(Fintype.card V:ℝ)*(1/2:ℝ)^(h/(12*D)) := by
  classical
  let T := (univ : Finset V).powerset.filter (fun s : Finset V => h ≤ s.card)
  let q := (1/2:ℝ)^(h/(12*D))
  let n := Fintype.card V
  have qpos : 0≤q := by dsimp [q]; positivity
  have bad (x : EdgeKey V → Bool) (no : ¬ Rich (decode x) (3*D) h) :
      ∃ U ∈ T, tooSparse (3*D) (decode x) U := by
    change ¬ ∀ U : Finset V, h≤U.card → ∃ v ∈ U, U.card ≤ (3*D)*(U.filter ((decode x).Adj v)).card at no
    push Not at no
    obtain ⟨U,hu,st⟩ := no
    exact ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hu⟩,st⟩
  have cmp := union_bound hp hq T _ _ bad
  apply cmp.trans
  calc _ ≤ ∑ U ∈ T, q^U.card := by
              apply sum_le_sum
              intro U hu
              have hu' := (mem_filter.mp hu).2
              exact sparse_set_bound hp hq D pD small U h hu' (two.trans hu')
    _ = ∑ a ∈ range (n+1), (n.choose a:ℝ)*(if h≤a then q^a else 0) := by
        dsimp [T,n]
        rw [sum_filter, sum_powerset_apply_card (fun a => if h≤a then q^a else 0)]
        simp [nsmul_eq_mul]
    _ ≤ (n+1:ℕ) • ((n:ℝ)*q) := by
        refine (sum_le_card_nsmul (range (n+1)) _ ((n:ℝ)*q) ?_).trans_eq (by rw [card_range])
        intro a _
        by_cases ha : h≤a
        · rw [if_pos ha]
          calc _ ≤ (n:ℝ)^a*q^a := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n a) (pow_nonneg qpos _)
            _ = ((n:ℝ)*q)^a := (mul_pow ..).symm
            _ ≤ _ := by
              simpa only [pow_one] using pow_le_pow_of_le_one (mul_nonneg (Nat.cast_nonneg _) qpos) numerical (show 1≤a by omega)
        · simp [ha,mul_nonneg (Nat.cast_nonneg n) qpos]
    _ = _ := by dsimp [n,q]; simp [nsmul_eq_mul,mul_assoc]

end
end SaturationFamily.Coin

/-! ## The linear saturation certificate under the two exposures -/

namespace SaturationFamily
noncomputable section
open Classical Finset
namespace Plan
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k B h stop : ℕ}
variable (P : Plan G k B h stop univ)
abbrev Task := Place.Part P.L P.rest.card × Fin 32 × Fin P.L × Fin 2

private theorem task_count :
    Fintype.card P.Task ≤ 320 * (Fintype.card V)^2 := by
  let F : Fin P.L → V := fun i => P.label (.leaf i 0 ⟨0,by have := P.lower i; change 0<32*_; omega⟩)
  have inj : Function.Injective F := fun a b eq => (Place.leaf.inj (P.label_injective eq)).1
  have ord := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_fin] at ord
  have rest : P.rest.card ≤ Fintype.card V := P.rest.card_le_univ
  simp only [Task,Place.Part,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  calc _ ≤ (Fintype.card V*4+Fintype.card V)*(32*(Fintype.card V*2)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem ready_failure {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    Coin.mass p (fun x : Coin.EdgeKey V → Bool => @ite ℝ (¬ P.Ready (Coin.decode x)) (Classical.propDecidable _) 1 0) ≤
      320*(Fintype.card V:ℝ)^3*(1-p^2)^h := by
  classical
  let M (t : P.Task) (x : Coin.EdgeKey V → Bool) : Prop :=
    t.2.2.1.val < P.groupLevel t.1 ∧ ¬ Coin.fits (P.younger t.1 t.2.1) (P.older t.1 t.2.1 t.2.2.1 t.2.2.2) (Coin.decode x)
  have cov (x : Coin.EdgeKey V → Bool) (bad : ¬ P.Ready (Coin.decode x)) : ∃ t ∈ (univ : Finset P.Task), M t x := by
    unfold Ready at bad
    push Not at bad
    obtain ⟨g,c,i,s,pr,no⟩ := bad
    exact ⟨⟨g,c,i,s⟩,mem_univ _,pr,no⟩
  apply (Coin.union_bound hp hq univ _ M cov).trans
  have rb : 0≤1-p^2 := by nlinarith [mul_nonneg hp (sub_nonneg.mpr hq)]
  have le1 : 1-p^2≤1 := by nlinarith [sq_nonneg p]
  let n : ℝ := Fintype.card V
  have single (t : P.Task) : Coin.mass p (fun x => @ite ℝ (M t x) (Classical.propDecidable _) 1 0) ≤ n*(1-p^2)^h := by
    rcases t with ⟨g,c,i,s⟩
    by_cases prior : i.val < P.groupLevel g
    · have ap := P.separate_ages g c i s prior
      have gap := P.capacity_gap c i prior
      have en : Fintype.card (P.Fiber g c) ≤ Fintype.card (Fin (P.stages i).width) := by simp; omega
      have cnt : (Fintype.card (P.Fiber g c):ℝ) ≤ n := by
        dsimp [n]
        exact_mod_cast Fintype.card_le_of_injective _ (P.younger g c).injective
      have est := Coin.fits_failure hp hq (P.younger g c) (P.older g c i s) ap en
      simp only [Fintype.card_fin] at est
      have cond (x : Coin.EdgeKey V → Bool) :
          (@ite ℝ (M ⟨g,c,i,s⟩ x) (Classical.propDecidable _) 1 0) = if Coin.fits (P.younger g c) (P.older g c i s) (Coin.decode x) then 0 else 1 := by
        dsimp [M]; by_cases e : Coin.fits (P.younger g c) (P.older g c i s) (Coin.decode x) <;> simp [prior,e]
      simp_rw [cond]
      exact est.trans (mul_le_mul cnt (pow_le_pow_of_le_one rb le1 (by omega)) (pow_nonneg rb _) (Nat.cast_nonneg _))
    · have no (x : Coin.EdgeKey V → Bool) : ¬ M ⟨g,c,i,s⟩ x := fun hh => prior hh.1
      simp only [if_neg (no _),Coin.const]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg rb _)
  calc _ ≤ (univ : Finset P.Task).card • (n*(1-p^2)^h) := sum_le_card_nsmul _ _ _ (fun t _ => single t)
    _ ≤ (320*n^2)*(n*(1-p^2)^h) := by
      simp only [card_univ,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg rb _))
      dsimp [n]
      exact_mod_cast P.task_count
    _ = 320*(Fintype.card V:ℝ)^3*(1-p^2)^h := by dsimp [n]; ring
end Plan

theorem rich_and_ready {n m B h stop : ℕ} {G H : SimpleGraph (Fin n)}
    (P : Plan G (m+4) B h stop univ) (ok : P.Ready H) (tail : stop*stop≤n) :
    certificate m (G ⊔ H) ((4*(m+4)+5+4*(2*B))*n) := by
  apply Place.finite_certificate _ P.labelEquiv (P.picks ok) (P.good ok) rfl _ (P.host_seed ok) (2*B) P.cost_condition
  · exact (Nat.mul_le_mul P.stop_size P.stop_size).trans tail
  · intro i; have hh := P.lower i; change 3≤32*(P.stages i).width; omega

end
end SaturationFamily

namespace SaturationFamily
open Filter

def depth (n : ℕ) := n.sqrt.sqrt

theorem depth_escapes {d : ℕ} (hd : 0<d) :
    Tendsto (fun n : ℕ => depth n / d) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro w
  let u := w*d
  refine ⟨(u*u)*(u*u),fun n hn => (Nat.le_div_iff_mul_le hd).mpr ?_⟩
  exact Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hn)

theorem depth_large : Tendsto depth atTop atTop := by
  simpa only [Nat.div_one] using depth_escapes (d:=1) (by decide)

theorem decay {d : ℕ} (hd : 0<d) (s : ℕ) {q : ℝ} (q0 : 0≤q) (q1 : q<1) :
    Tendsto (fun n : ℕ => (n:ℝ)^s * q^(depth n/d)) atTop (nhds 0) := by
  let j := fun n => depth n/d
  have esc : Tendsto j atTop atTop := depth_escapes hd
  have upper (n : ℕ) (pos : 1 ≤ j n) : n ≤ ((2*d)*(j n))^4 := by
    have f := Nat.lt_succ_sqrt' n
    have g := Nat.lt_succ_sqrt' n.sqrt
    have top : depth n < (j n+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    have ju : depth n+1 ≤ (2*d)*j n := by nlinarith [Nat.mul_le_mul_left d pos]
    have sub : n.sqrt+1 ≤ (depth n+1)^2 := g
    have a := Nat.pow_le_pow_left sub 2
    have b := Nat.pow_le_pow_left ju 4
    exact (Nat.le_of_lt f).trans ((by simpa [← pow_mul] using a : (n.sqrt+1)^2 ≤ (depth n+1)^4).trans b)
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one (4*s) q0 q1).comp esc
  let c := ((2*(d:ℝ))^4)^s
  have lim' : Tendsto (fun n => c*((j n:ℝ)^(4*s)*q^(j n))) atTop (nhds 0) := by
    simpa only [Function.comp_apply,mul_zero] using lim.const_mul c
  apply squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (pow_nonneg q0 _))) _ lim'
  filter_upwards [tendsto_atTop.mp esc 1] with n hn
  have u : (n:ℝ) ≤ ((2*(d:ℝ))*(j n:ℝ))^4 := by exact_mod_cast upper n hn
  have pow := pow_le_pow_left₀ (Nat.cast_nonneg n) u s
  calc _ ≤ (((2*(d:ℝ))*(j n:ℝ))^4)^s*q^(j n) := mul_le_mul_of_nonneg_right pow (pow_nonneg q0 _)
    _ = _ := by dsimp [c]; rw [mul_pow,mul_pow,pow_mul]; ring

theorem scale_eventually (B k : ℕ) :
    ∀ᶠ n : ℕ in atTop, B*(B*(k+depth n+2)) ≤ n.sqrt := by
  filter_upwards [tendsto_atTop.mp depth_large (max (2*(B*B)) (k+2))] with n hn
  have left : 2*(B*B) ≤ depth n := (le_max_left ..).trans hn
  have right : k+2 ≤ depth n := (le_max_right ..).trans hn
  have h₁ := Nat.mul_le_mul_left (B*B) (show k+depth n+2 ≤ 2*depth n by omega)
  have h₂ := Nat.mul_le_mul_right (depth n) left
  have tail : depth n*depth n ≤ n.sqrt := Nat.sqrt_le _
  nlinarith

end SaturationFamily

namespace SaturationFamily
noncomputable section
open Classical Finset Filter
open OMA.S_arxiv_2303_12046 (prob)

namespace Coin

theorem decode_union {V : Type*} (x y : EdgeKey V → Bool) :
    decode (fun e => x e || y e) = decode x ⊔ decode y := by
  apply SimpleGraph.edgeSet_injective
  ext e
  by_cases he : e ∈ Sym2.diagSetᶜ
  · rw [SimpleGraph.edgeSet_sup]
    change e ∈ (decode _).edgeSet ↔ e ∈ (decode x).edgeSet ∨ e ∈ (decode y).edgeSet
    rw [decode_mem _ ⟨e,he⟩,decode_mem x ⟨e,he⟩,decode_mem y ⟨e,he⟩]
    simp
  · exact iff_of_false (fun h => he ((decode _).edgeSet_subset_compl_diagSet h))
        (fun h => he ((decode x ⊔ decode y).edgeSet_subset_compl_diagSet h))

def fail (P : Prop) : ℝ := if P then 0 else 1

theorem fail_eq (P : Prop) : fail P = @ite ℝ (¬P) (Classical.propDecidable _) 1 0 := by
  by_cases h : P <;> simp [fail,h]

theorem total_minus {I : Type*} [Fintype I] (p : ℝ) (P : (I → Bool) → Prop) :
    mass p (fun x => if P x then 1 else 0) = 1-mass p (fun x => fail (P x)) := by
  apply eq_sub_of_add_eq
  rw [← add]
  have eq (x : I → Bool) : (if P x then (1:ℝ) else 0) + fail (P x) = 1 := by
    by_cases hp : P x <;> simp [fail,hp]
  simp only [eq,total]

private theorem align {T : Type*} {u v : Fintype T} {p a : ℝ} {F : (T → Bool) → ℝ}
    (b : @mass T u p F ≤ a) : @mass T v p F ≤ a := by
  cases Subsingleton.elim u v; exact b

set_option maxHeartbeats 1600000 in
theorem finite_failure {n m D B h stop : ℕ} {p q : ℝ}
    (p0 : 0≤p) (p1 : p≤1) (q0 : 0≤q) (q1 : q≤1)
    (d0 : 0<D) (small : 2*(1-p/2)^D≤1/2) (base : (3*D)^(4*(m+4))*(128+(3*D)^4) ≤ B)
    (scaleBound : B*(B*((m+4)+h+2)) ≤ stop) (tail : stop*stop≤n) (two : 2≤h)
    (numerical : (n:ℝ)*(1/2:ℝ)^(h/(12*D)) ≤ 1) :
    mass (p+q-p*q) (fun x : EdgeKey (Fin n) → Bool =>
      fail (certificate m (decode x) ((4*(m+4)+5+4*(2*B))*n))) ≤
      ((n:ℝ)+1)*n*(1/2:ℝ)^(h/(12*D)) + 320*(n:ℝ)^3*(1-q^2)^h := by
  classical
  let C := 4*(m+4)+5+4*(2*B)
  let err := 320*(n:ℝ)^3*(1-q^2)^h
  have epos : 0≤err := by
    have hh : 0≤1-q^2 := by nlinarith [mul_nonneg q0 (sub_nonneg.mpr q1)]
    dsimp [err]; positivity
  let bad (x : EdgeKey (Fin n) → Bool) := fail (Rich (decode x) (3*D) h)
  have localEst (x : EdgeKey (Fin n) → Bool) :
      mass q (fun y => fail (certificate m (decode x ⊔ decode y) (C*n))) ≤ bad x+err := by
    by_cases rich : Rich (decode x) (3*D) h
    · obtain ⟨P⟩ := rich.plan (by omega) (m+4) B stop base scaleBound univ
      have cmp := monotone q0 q1
        (f:=fun y => fail (certificate m (decode x ⊔ decode y) (C*n)))
        (g:=fun y => @ite ℝ (¬P.Ready (decode y)) (Classical.propDecidable _) 1 0) (fun y => by
          by_cases ok : P.Ready (decode y)
          · have cert := rich_and_ready P ok tail
            simp only [C,cert,fail,if_true,not_true_eq_false,ok,if_false,le_refl]
          · simp only [ok,not_false_eq_true,if_true,fail]
            split <;> norm_num)
      have ready := P.ready_failure q0 q1
      simp only [Fintype.card_fin] at ready
      rw [show bad x=0 from if_pos rich,zero_add]
      exact cmp.trans (align ready)
    · have cmp := monotone q0 q1
        (f:=fun y => fail (certificate m (decode x ⊔ decode y) (C*n)))
        (g:=fun _ => 1) (fun y => by unfold fail; split <;> norm_num)
      rw [const] at cmp
      simpa [bad,fail,rich] using cmp.trans (show (1:ℝ) ≤ 1+err by linarith)
  rw [← union p q,show (fun x : EdgeKey (Fin n) → Bool => mass q fun y =>
        fail (certificate m (decode (fun i => x i || y i)) (C*n))) =
      (fun x : EdgeKey (Fin n) → Bool => mass q fun y => fail (certificate m (decode x ⊔ decode y) (C*n))) by
        simp only [decode_union]]
  have est := monotone p0 p1 localEst
  have first := rich_failure (V:=Fin n) p0 p1 d0 two small (by simpa using numerical)
  have beq : mass p bad ≤ ((n:ℝ)+1)*n*(1/2:ℝ)^(h/(12*D)) := by
    simp only [Fintype.card_fin] at first
    simp only [bad,fail_eq]
    exact align first
  rw [add,const] at est
  exact est.trans (add_le_add beq le_rfl)

end Coin
end
end SaturationFamily

namespace SaturationFamily
noncomputable section
open Classical Filter
open OMA.S_arxiv_2303_12046 (prob)

theorem random_certificate : OMA.R_arxiv_2303_12046_R1.H1 := by
  apply host_iff.mpr
  intro m p hp h1
  let a := p/2
  let q := p/(2-p)
  obtain ⟨a0,a1,q0,q1,pa⟩ := Coin.coupling_parameters hp h1
  have halflim := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤1-a/2 by dsimp [a]; linarith)
    (show 1-a/2<1 by dsimp [a]; linarith)
  obtain ⟨D,d0,ed⟩ : ∃ D : ℕ, 0<D ∧ 2*(1-a/2)^D ≤ 1/2 := by
    have ev : ∀ᶠ D : ℕ in atTop, 0<D ∧ 2*(1-a/2)^D ≤ 1/2 := by
      filter_upwards [eventually_ge_atTop 1,halflim.eventually_le_const (by norm_num : (0:ℝ)<1/4)] with D pos small
      exact ⟨pos,by linarith⟩
    exact ev.exists
  let B := (3*D)^(4*(m+4))*(128+(3*D)^4)
  let C := 4*(m+4)+5+4*(2*B)
  refine ⟨C,?_⟩
  let failure := fun n : ℕ => Coin.mass p (fun x : Coin.EdgeKey (Fin n) → Bool =>
    Coin.fail (certificate m (Coin.decode x) (C*n)))
  let e := fun n : ℕ => (1/2:ℝ)^(depth n/(12*D))
  let ρ := 1-q^2
  have ρ0 : 0≤ρ := by dsimp [ρ,q]; nlinarith [mul_nonneg q0.le (sub_nonneg.mpr q1.le)]
  have ρ1 : ρ<1 := by dsimp [ρ,q]; nlinarith [sq_pos_of_pos q0]
  have t1 : Tendsto (fun n : ℕ => (n:ℝ)*e n) atTop (nhds 0) := by
    simpa only [e,pow_one] using decay (d:=12*D) (by omega) 1 (q:=1/2) (by norm_num) (by norm_num)
  have t2 := decay (d:=12*D) (by omega) 2 (q:=1/2) (by norm_num) (by norm_num)
  have t3 : Tendsto (fun n : ℕ => (n:ℝ)^3*ρ^(depth n)) atTop (nhds 0) := by
    simpa only [Nat.div_one] using decay (d:=1) (by decide) 3 ρ0 ρ1
  have err := ((t2.add t1).add (t3.const_mul 320))
  have zero : Tendsto failure atTop (nhds 0) := by
    apply squeeze_zero' (g:=fun n : ℕ => (n:ℝ)^2*e n + (n:ℝ)*e n + 320*((n:ℝ)^3*ρ^(depth n)))
    · apply Eventually.of_forall
      intro n
      have h := Coin.monotone hp.le h1.le (f:=fun _ : Coin.EdgeKey (Fin n) → Bool => (0:ℝ))
        (g:=fun x => Coin.fail (certificate m (Coin.decode x) (C*n))) (fun x => by unfold Coin.fail; split <;> norm_num)
      simpa only [Coin.const] using h
    · filter_upwards [scale_eventually B (m+4),tendsto_atTop.mp depth_large 2,
          t1.eventually_le_const (by norm_num : (0:ℝ)<1)] with n scale hh numerical
      have bound := Coin.finite_failure (m:=m) a0.le a1.le q0.le q1.le d0 ed (le_refl B) scale (Nat.sqrt_le n) hh numerical
      rw [pa] at bound
      change failure n ≤ (n:ℝ)^2*e n + (n:ℝ)*e n + 320*((n:ℝ)^3*ρ^(depth n))
      exact bound.trans_eq (by dsimp [e,ρ,q]; ring)
    · simpa only [add_zero,mul_zero,zero_add] using err
  have complement (n : ℕ) : prob n p {G | certificate m G (C*n)} = 1-failure n := by
    rw [Coin.host_mass]
    exact Coin.total_minus p (fun x => certificate m (Coin.decode x) (C*n))
  simp_rw [complement]
  simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub zero

end
end SaturationFamily

theorem OMA.solution : OMA.R_arxiv_2303_12046_R1.H1 := SaturationFamily.random_certificate
