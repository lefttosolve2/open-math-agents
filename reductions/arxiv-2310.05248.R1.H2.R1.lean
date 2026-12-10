import OMAReductions.R_arxiv_2310_05248_R1

-- Credit: @para1lel

namespace OMA.R_arxiv_2310_05248_R1_H2_R1

open OMA.S_arxiv_2310_05248 SimpleGraph
open scoped Classical

/-!
Adding `deficiency G - 1` universal right vertices makes the deficiency one.
Each added vertex contributes exactly one new witness to every left subset of
size at least two, while a singleton still has deficiency one. A path covering
the left part of the padded graph splits into at most `deficiency G` disjoint
paths when the added vertices are removed. The remaining two cases distinguish
one universal right vertex from two or more.
-/

private theorem paddedDeficiency {m n t : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    (P : SimpleGraph (Fin m ⊕ Fin (n + t))) (hm : 0 < m) (ht : t + 1 = deficiency G)
    (old : ∀ x y, P.Adj (.inl x) (.inr (Fin.castAdd t y)) ↔ G.Adj (.inl x) (.inr y))
    (fresh : ∀ x y, P.Adj (.inl x) (.inr (Fin.natAdd n y))) : deficiency P = 1 := by
  classical
  let good (S : Finset (Fin m)) (y : Fin n) : Prop :=
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj (.inl a) (.inr y) ∧ G.Adj (.inl b) (.inr y)
  let goodP (S : Finset (Fin m)) (y : Fin (n+t)) : Prop :=
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ P.Adj (.inl a) (.inr y) ∧ P.Adj (.inl b) (.inr y)
  change (Finset.univ.sup fun S : Finset (Fin m) => S.card - Nat.card {y // goodP S y}) = 1
  apply le_antisymm
  · apply Finset.sup_le
    intro S _
    by_cases hs : S.card ≤ 1
    · exact (Nat.sub_le ..).trans hs
    have count : Nat.card {y // goodP S y} = Nat.card {y // good S y} + t := by
      obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp (lt_of_not_ge hs)
      have ho (y : Fin n) : goodP S (Fin.castAdd t y) ↔ good S y := by simp only [goodP, good, old]
      have hf (y : Fin t) : goodP S (Fin.natAdd n y) := ⟨a,ha,b,hb,hab,fresh a y,fresh b y⟩
      let e := @finSumFinEquiv n t
      let pred : Fin n ⊕ Fin t → Prop := Sum.elim (good S) (fun _ => True)
      have hp (y : Fin n ⊕ Fin t) : pred y ↔ goodP S (e y) := by
        cases y with
        | inl y => exact (ho y).symm
        | inr y => exact iff_true_intro (hf y) |>.symm
      let aux : {y // pred y} ≃ {y // good S y} ⊕ Fin t :=
        { toFun := fun ⟨y, h⟩ => match y with
            | .inl a => .inl ⟨a,h⟩
            | .inr b => .inr b
          invFun := Sum.elim (fun a => ⟨.inl a.val,a.property⟩) (fun b => ⟨.inr b,trivial⟩)
          left_inv := by rintro ⟨a | b,h⟩ <;> rfl
          right_inv := by rintro (a | b) <;> rfl }
      rw [Nat.card_congr ((e.subtypeEquiv hp).symm.trans aux), Nat.card_sum, Nat.card_fin]
    have original : S.card - Nat.card {y // good S y} ≤ deficiency G :=
      Finset.le_sup (f := fun T : Finset (Fin m) => T.card - Nat.card {y // good T y}) (Finset.mem_univ S)
    omega
  · let a : Fin m := ⟨0,hm⟩
    have empty : IsEmpty {y // goodP {a} y} := ⟨by
      rintro ⟨y,b,hb,c,hc,hne,_⟩
      exact hne ((Finset.mem_singleton.mp hb).trans (Finset.mem_singleton.mp hc).symm)⟩
    have bound := Finset.le_sup (f := fun S : Finset (Fin m) => S.card - Nat.card {y // goodP S y})
      (Finset.mem_univ {a})
    have zero := Nat.card_eq_zero.mpr (Or.inl empty)
    simpa only [zero, Finset.card_singleton, Nat.sub_zero] using bound

private theorem pathSegments {U V : Type} {P : SimpleGraph U} {G : SimpleGraph V}
    (decode : U → Option V)
    (adj : ∀ {u v : U} {a b : V}, P.Adj u v → decode u = some a → decode v = some b → G.Adj a b)
    {u v : U} (p : P.Walk u v) :
    ∃ L : List (List V), L.flatten = p.support.filterMap decode ∧
      (∀ s ∈ L, s ≠ [] ∧ s.IsChain G.Adj) ∧
      L.length ≤ (p.support.filter fun a => (decode a).isNone).length + (if (decode u).isSome then 1 else 0) ∧
      ∀ a, decode u = some a → ∃ l rest, L = (a :: l) :: rest := by
  induction p with
  | nil =>
    rename_i u
    cases hu : decode u with
    | none => exact ⟨[], by simp [hu], by simp, by simp [hu], by simp⟩
    | some a => exact ⟨[[a]], by simp [hu], by simp, by simp [hu], by simp⟩
  | @cons u v w huv p ih =>
    obtain ⟨L,hflat,hchain,hbound,hhead⟩ := ih
    cases hu : decode u with
    | none =>
      refine ⟨L, by simpa [hu] using hflat, hchain, ?_, by simp⟩
      cases hv : decode v <;> simp [hu,hv] at hbound ⊢ <;> omega
    | some a =>
      cases hv : decode v with
      | none =>
        refine ⟨[a] :: L, by simp [hu,hflat], ?_, ?_, by simp⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · simp
          · exact hchain s hs
        · simp [hu,hv] at hbound ⊢
          omega
      | some b =>
        obtain ⟨l,rest,rfl⟩ := hhead b hv
        have hb := (hchain (b :: l) (by simp)).2
        refine ⟨(a :: b :: l) :: rest, ?_, ?_, ?_, by simp⟩
        · simp only [List.flatten_cons, List.cons_append] at hflat ⊢
          simp [hu, ← hflat]
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact ⟨by simp, .cons_cons (adj huv hu hv) hb⟩
          · exact hchain s (List.mem_cons_of_mem _ hs)
        · simpa [hu,hv] using hbound

private theorem removePadding {m n t : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n))
    (P : SimpleGraph (Fin m ⊕ Fin (n+t)))
    (old : ∀ x y, P.Adj (.inl x) (.inr (Fin.castAdd t y)) ↔ G.Adj (.inl x) (.inr y))
    (left : ∀ a b, ¬ P.Adj (.inl a) (.inl b)) (right : ∀ a b, ¬ P.Adj (.inr a) (.inr b))
    {u v : Fin m ⊕ Fin (n+t)} (p : P.Path u v)
    (cover : ∀ x : Fin m, Sum.inl x ∈ p.val.support) :
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n) (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ t + 1 ∧ (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
        ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support := by
  classical
  let decode : Fin m ⊕ Fin (n+t) → Option (Fin m ⊕ Fin n) :=
    Sum.elim (some ∘ Sum.inl) (Fin.addCases (some ∘ Sum.inr) (fun _ => none))
  let encode : Fin m ⊕ Fin n → Fin m ⊕ Fin (n+t) := Sum.elim Sum.inl (Sum.inr ∘ Fin.castAdd t)
  have encode_eq {x y} (h : decode x = some y) : x = encode y := by
    cases x with
    | inl i => simp [decode] at h; subst y; rfl
    | inr j =>
      induction j using Fin.addCases with
      | left j => simp [decode] at h; subst y; rfl
      | right j => simp [decode] at h
  have adj {x y a b} (h : P.Adj x y) (ha : decode x = some a) (hb : decode y = some b) : G.Adj a b := by
    rw [encode_eq ha, encode_eq hb] at h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact (left a b h).elim
      | inr b => exact (old a b).mp h
    | inr a =>
      cases b with
      | inl b => exact ((old b a).mp h.symm).symm
      | inr b => exact (right (Fin.castAdd t a) (Fin.castAdd t b) h).elim
  obtain ⟨L,hflat,hchains,hsize,_⟩ := pathSegments decode adj p.val
  have size : (p.val.support.filter fun x => (decode x).isNone).length ≤ t := by
    let f : Fin t ↪ Fin m ⊕ Fin (n+t) := ⟨fun j => .inr (Fin.natAdd n j),
      fun _ _ h => Fin.ext (by have := congrArg Fin.val (Sum.inr.inj h); simp at this; omega)⟩
    let bad := p.val.support.filter fun x => (decode x).isNone
    have sub : bad.toFinset ⊆ Finset.univ.map f := by
      intro x hx
      have hd : (decode x).isNone = true := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
      cases x with
      | inl a => simp [decode] at hd
      | inr b =>
        induction b using Fin.addCases with
        | left b => simp [decode] at hd
        | right b => exact Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩
    have hc := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (p.property.support_nodup.filter _), Finset.card_map,
      Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hn : L.flatten.Nodup := by
    rw [hflat]
    exact p.property.support_nodup.filterMap (fun a b x ha hb =>
      (encode_eq (by simpa using ha)).trans (encode_eq (by simpa using hb)).symm)
  have each (i : Fin L.length) := hchains L[i] (List.getElem_mem _)
  have nonempty (i : Fin L.length) := (each i).1
  let start (i : Fin L.length) := L[i].head (nonempty i)
  let finish (i : Fin L.length) := L[i].getLast (nonempty i)
  let paths (i : Fin L.length) : G.Path (start i) (finish i) :=
    ⟨Walk.ofSupport L[i] (nonempty i) (each i).2, by
      apply Walk.IsPath.mk'
      simpa only [Walk.support_ofSupport] using (List.nodup_flatten.mp hn).1 L[i] (List.getElem_mem _)⟩
  have supports (i : Fin L.length) : (paths i).val.support = L[i] := Walk.support_ofSupport _ _
  refine ⟨L.length,start,finish,paths,?_,?_,?_⟩
  · split_ifs at hsize <;> omega
  · intro i j hij
    rw [supports, supports]
    have disj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hn).2
    rcases lt_or_gt_of_ne hij with h | h
    · exact disj i j i.isLt j.isLt h
    · exact (disj j i j.isLt i.isLt h).symm
  · intro x
    have hx : Sum.inl x ∈ L.flatten := by
      rw [hflat, List.mem_filterMap]
      exact ⟨.inl x, cover x, rfl⟩
    obtain ⟨l,hl,hxl⟩ := List.mem_flatten.mp hx
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hl
    refine ⟨⟨i,hi⟩, ?_⟩
    rw [supports]
    change Sum.inl x ∈ L[i]
    rwa [he]

/-- Deficiency one with precisely one universal right vertex. -/
def H1 : Prop := ∀ (m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)),
  4 ≤ m → deficiency G = 1 →
  (∀ a b : Fin m, ¬ G.Adj (.inl a) (.inl b)) → (∀ a b : Fin n, ¬ G.Adj (.inr a) (.inr b)) →
  (∃! r : Fin n, ∀ a : Fin m, G.Adj (.inl a) (.inr r)) →
  ∃ (u v : Fin m ⊕ Fin n) (p : G.Path u v), ∀ x : Fin m, Sum.inl x ∈ p.val.support

/-- Deficiency one with at least two universal right vertices. -/
def H2 : Prop := ∀ (m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)),
  4 ≤ m → deficiency G = 1 →
  (∀ a b : Fin m, ¬ G.Adj (.inl a) (.inl b)) → (∀ a b : Fin n, ¬ G.Adj (.inr a) (.inr b)) →
  (∃ r s : Fin n, r ≠ s ∧ (∀ a : Fin m, G.Adj (.inl a) (.inr r)) ∧ ∀ a : Fin m, G.Adj (.inl a) (.inr s)) →
  ∃ (u v : Fin m ⊕ Fin n) (p : G.Path u v), ∀ x : Fin m, Sum.inl x ∈ p.val.support

theorem main : H1 → H2 → OMA.R_arxiv_2310_05248_R1.H2 := by
  intro one many m n G hm _ hdef _ _
  classical
  let t := deficiency G - 1
  have ht : t + 1 = deficiency G := by omega
  let cross (x : Fin m) : Fin (n+t) → Prop :=
    Fin.addCases (fun y => G.Adj (.inl x) (.inr y)) (fun _ => True)
  let P : SimpleGraph (Fin m ⊕ Fin (n+t)) :=
    { Adj := fun a b => match a,b with
        | .inl x, .inr y => cross x y
        | .inr y, .inl x => cross x y
        | _, _ => False
      symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
      loopless := ⟨by rintro (a | a) h <;> exact h⟩ }
  have old (x : Fin m) (y : Fin n) : P.Adj (.inl x) (.inr (Fin.castAdd t y)) ↔ G.Adj (.inl x) (.inr y) := by
    simp [P,cross]
  have fresh (x : Fin m) (y : Fin t) : P.Adj (.inl x) (.inr (Fin.natAdd n y)) := by simp [P,cross]
  have left (a b : Fin m) : ¬ P.Adj (.inl a) (.inl b) := fun h => h
  have right (a b : Fin (n+t)) : ¬ P.Adj (.inr a) (.inr b) := fun h => h
  have deficiencyOne := paddedDeficiency G P (by omega) ht old fresh
  let y : Fin t := ⟨0,by omega⟩
  let r := Fin.natAdd n y
  have allR : ∀ x : Fin m, P.Adj (.inl x) (.inr r) := fun x => fresh x y
  have cover : ∃ (u v : Fin m ⊕ Fin (n+t)) (p : P.Path u v), ∀ x : Fin m, Sum.inl x ∈ p.val.support := by
    by_cases second : ∃ s : Fin (n+t), s ≠ r ∧ ∀ a : Fin m, P.Adj (.inl a) (.inr s)
    · obtain ⟨s,hs,allS⟩ := second
      exact many m (n+t) P hm deficiencyOne left right ⟨r,s,hs.symm,allR,allS⟩
    · refine one m (n+t) P hm deficiencyOne left right ⟨r,allR,?_⟩
      intro s allS
      by_contra hn
      exact second ⟨s,hn,allS⟩
  obtain ⟨u,v,p,hp⟩ := cover
  obtain ⟨k,start,finish,paths,hk,hd,hc⟩ := removePadding G P old left right p hp
  exact ⟨k,start,finish,paths,ht ▸ hk,hd,hc⟩

end OMA.R_arxiv_2310_05248_R1_H2_R1
