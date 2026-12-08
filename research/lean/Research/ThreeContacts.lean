import Research.ChronologicalContacts

/-!
# Three-contact probabilities after removing the direct contact

For a loopless directed relation with no source-to-target edge, a successful
three-mark word contains either a two-edge path or a three-edge path. Each
two-edge path occurs in exactly three choices of positions, with two repeated
labels to deduct. The resulting formula proves coefficientwise clique
domination at order three under the single endpoint-degree inequality.
-/

open OMA.S_mo_264127
namespace ThreeContacts
open scoped BigOperators
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
private abbrev A (R : V → V → Prop) (i j : V) := {a // R i a ∧ R a j}
private abbrev B (R : V → V → Prop) (i j : V) := {p : V × V // R i p.1 ∧ R p.1 p.2 ∧ R p.2 j}
private abbrev Mid (R : V → V → Prop) (i j : V) :=
  (a : A R i j) × {e : V × V // e ≠ (i,a.val) ∧ e ≠ (a.val,j)}
private abbrev Code (R : V → V → Prop) (i j : V) :=
  ((A R i j × (V × V)) ⊕ (A R i j × (V × V))) ⊕ (Mid R i j ⊕ B R i j)

private def encode {R : V → V → Prop} {i j : V} :
    Code R i j → (Fin 3 → V × V)
  | .inl (.inl (a,e)) => ![(i,a.val),(a.val,j),e]
  | .inl (.inr (a,e)) => ![e,(i,a.val),(a.val,j)]
  | .inr (.inl ⟨a,e⟩) => ![(i,a.val),e.val,(a.val,j)]
  | .inr (.inr p) => ![(i,p.val.1),p.val,(p.val.2,j)]

omit [Fintype V] [DecidableEq V] in
private theorem valid {R : V → V → Prop} {i j : V} (c : Code R i j) :
    hit R i j 3 (encode c) := by
  rcases c with (⟨a,e⟩ | ⟨a,e⟩) | (⟨a,e⟩ | p)
  · exact Or.inr ⟨rfl,a.2.1,Or.inr ⟨rfl,a.2.2,Or.inl rfl⟩⟩
  · exact Or.inl (Or.inr ⟨rfl,a.2.1,Or.inr ⟨rfl,a.2.2,rfl⟩⟩)
  · exact Or.inr ⟨rfl,a.2.1,Or.inl (Or.inr ⟨rfl,a.2.2,rfl⟩)⟩
  · exact Or.inr ⟨rfl,p.2.1,Or.inr ⟨rfl,p.2.2.1,Or.inr ⟨rfl,p.2.2.2,rfl⟩⟩⟩

omit [Fintype V] [DecidableEq V] in
private theorem onto {R : V → V → Prop} {i j : V} (ne : i ≠ j) (n : ¬R i j)
    (w : Fin 3 → V × V) (h : hit R i j 3 w) : ∃ c : Code R i j, encode c = w := by
  let a := w 0; let b := w 1; let d := w 2
  have hw : w = ![a,b,d] := by funext k; fin_cases k <;> rfl
  rw [hw] at h ⊢
  rcases a with ⟨a,b₀⟩; rcases b with ⟨c,d₀⟩; rcases d with ⟨e,f⟩
  simp only [hit, Fin.tail, Fin.succ_zero_eq_one] at h
  change ((((i=j ∨ i=e ∧ R e f ∧ f=j) ∨ i=c ∧ R c d₀ ∧ (d₀=j ∨ d₀=e ∧ R e f ∧ f=j))) ∨
    i=a ∧ R a b₀ ∧ ((b₀=j ∨ b₀=e ∧ R e f ∧ f=j) ∨ b₀=c ∧ R c d₀ ∧ (d₀=j ∨ d₀=e ∧ R e f ∧ f=j))) at h
  rcases h with ((h | ⟨rfl,h,rfl⟩) | ⟨rfl,h,rfl | ⟨rfl,h',rfl⟩⟩) |
    ⟨rfl,h,(rfl | ⟨rfl,h',rfl⟩) | ⟨rfl,h',rfl | ⟨rfl,h'',rfl⟩⟩⟩
  · exact (ne h).elim
  · exact (n h).elim
  · exact (n h).elim
  · exact ⟨.inl (.inr (⟨_,h,h'⟩,_)),rfl⟩
  · exact (n h).elim
  · by_cases h₀ : (c,d₀) = (i,b₀)
    · cases h₀; exact ⟨.inl (.inr (⟨_,h,h'⟩,_)),rfl⟩
    · by_cases h₁ : (c,d₀) = (b₀,f)
      · cases h₁; exact ⟨.inl (.inl (⟨_,h,h'⟩,_)),rfl⟩
      · exact ⟨.inr (.inl ⟨⟨_,h,h'⟩,⟨(c,d₀),h₀,h₁⟩⟩),rfl⟩
  · exact ⟨.inl (.inl (⟨_,h,h'⟩,_)),rfl⟩
  · exact ⟨.inr (.inr ⟨(b₀,d₀),h,h',h''⟩),rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem inj {R : V → V → Prop} {i j : V} (irr : ∀ v, ¬ R v v)
    (n : ¬R i j) : Function.Injective (encode (R:=R) (i:=i) (j:=j)) := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  clear h
  rcases u with (⟨⟨a,ha⟩,e,f⟩ | ⟨⟨a,ha⟩,e,f⟩) | (⟨⟨a,ha⟩,⟨⟨e,f⟩,hh⟩⟩ | ⟨⟨e,f⟩,hh⟩) <;>
    rcases v with (⟨⟨a',ha'⟩,e',f'⟩ | ⟨⟨a',ha'⟩,e',f'⟩) | (⟨⟨a',ha'⟩,⟨⟨e',f'⟩,hh'⟩⟩ | ⟨⟨e',f'⟩,hh'⟩) <;>
    simp [encode] at h0 h1 h2 <;> grind

/-- Exact count, with the second summand counting the three-edge paths. -/
theorem count_three (R : V → V → Prop) [DecidableRel R] (i j : V)
    (irr : ∀ v, ¬ R v v) (ne : i ≠ j) (n : ¬R i j) :
    successes R i j 3 =
      (3 * (Fintype.card V)^2 - 2) * (Finset.univ.filter fun a => R i a ∧ R a j).card +
      (Finset.univ.filter fun p : V × V => R i p.1 ∧ R p.1 p.2 ∧ R p.2 j).card := by
  classical
  let T := {w : Fin 3 → V × V // hit R i j 3 w}
  let f : Code R i j → T := fun c => ⟨encode c,valid c⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v h; exact inj irr n (congrArg Subtype.val h)
    · intro w; obtain ⟨c,hc⟩ := onto ne n w.val w.property; exact ⟨c,Subtype.ext hc⟩
  have card := Fintype.card_congr (Equiv.ofBijective f hf)
  have ca := Fintype.card_subtype (fun a => R i a ∧ R a j)
  have cb := Fintype.card_subtype (fun p : V × V => R i p.1 ∧ R p.1 p.2 ∧ R p.2 j)
  have ct := Fintype.card_subtype (fun w : Fin 3 → V × V => hit R i j 3 w)
  have cm (a : A R i j) : Fintype.card {e : V × V // e ≠ (i,a.val) ∧ e ≠ (a.val,j)} =
      (Fintype.card V)^2 - 2 := by
    rw [Fintype.card_subtype]
    have eq : (Finset.univ.filter fun e : V × V => e ≠ (i,a.val) ∧ e ≠ (a.val,j)) =
        ((Finset.univ : Finset (V × V)).erase (i,a.val)).erase (a.val,j) := by
      ext e; simp [and_comm]
    have neq : (a.val,j) ≠ (i,a.val) := by
      intro h; exact ne ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h).symm)
    rw [eq, Finset.card_erase_of_mem (by simp [neq]), Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [sq, Nat.sub_sub]
  change Fintype.card (((A R i j × (V × V)) ⊕ (A R i j × (V × V))) ⊕ (Mid R i j ⊕ B R i j)) = Fintype.card T at card
  simp only [Fintype.card_sum, Fintype.card_prod, Mid, Fintype.card_sigma, cm,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, A, B, ca, cb, T, ct] at card
  change _ = _ at card
  rw [successes, ← card]
  have hV : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨i,j,ne⟩
  have hN : 2 ≤ (Fintype.card V)^2 := by nlinarith
  set z := (Finset.univ.filter fun a => R i a ∧ R a j).card
  have gap : 3 * Fintype.card V ^ 2 - 2 = 2 * Fintype.card V ^ 2 + (Fintype.card V ^ 2 - 2) := by omega
  rw [gap]
  ring

/-- The direct-edge-deleted process is dominated at length three even when
some length-three paths leave the source neighborhood. -/
theorem clique_three (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V)
    (hij : G.Adj i j) (deg : G.degree j ≤ G.degree i) :
    successes (fun x y => G.Adj x y ∧ (x,y) ≠ (i,j)) i j 3 ≤
      successes (fun x y => clique G.Adj i x y ∧ (x,y) ≠ (i,j)) i j 3 := by
  classical
  let R : V → V → Prop := fun x y => G.Adj x y ∧ (x,y) ≠ (i,j)
  let T : V → V → Prop := fun x y => clique G.Adj i x y ∧ (x,y) ≠ (i,j)
  let X := (G.neighborFinset i).erase j
  let Y := (G.neighborFinset j).erase i
  let common := X ∩ Y
  let paths := Finset.univ.filter fun p : V × V => R i p.1 ∧ R p.1 p.2 ∧ R p.2 j
  have rx (a : V) : R i a ↔ a ∈ X := by simp [R,X, and_comm]
  have ry (a : V) : R a j ↔ a ∈ Y := by
    simp only [R,Y,Finset.mem_erase,SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h,n⟩
      exact ⟨fun eq => n (Prod.ext eq rfl),h.symm⟩
    · rintro ⟨n,h⟩
      exact ⟨h.symm,fun h => n (congrArg Prod.fst h)⟩
  have tx (a : V) : T i a ↔ a ∈ X := by
    simp only [T,X,clique,Finset.mem_erase,SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨n,_,h | h⟩,m⟩
      · exact (n h.symm).elim
      · exact ⟨fun eq => m (Prod.ext rfl eq),h⟩
    · rintro ⟨n,h⟩
      exact ⟨⟨h.ne,Or.inl trivial,Or.inr h⟩, fun eq => n (congrArg Prod.snd eq)⟩
  have ty (a : V) : T a j ↔ a ∈ X := by
    simp only [T,X,clique,Finset.mem_erase,SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨n,h | h,_⟩,m⟩
      · exact (m (Prod.ext h rfl)).elim
      · exact ⟨n,h⟩
    · rintro ⟨n,h⟩
      exact ⟨⟨n,Or.inr h,Or.inr hij⟩, fun eq => h.ne (congrArg Prod.fst eq).symm⟩
  have hC : (Finset.univ.filter fun a => R i a ∧ R a j) = common := by ext a; simp [rx,ry,common]
  have hD : (Finset.univ.filter fun a => T i a ∧ T a j) = X := by ext a; simp [tx,ty]
  have hP : (Finset.univ.filter fun p : V × V => T i p.1 ∧ T p.1 p.2 ∧ T p.2 j) = X.offDiag := by
    ext ⟨a,b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
    rw [tx,ty]
    constructor
    · rintro ⟨ha,⟨⟨ne,_,_⟩,_⟩,hb⟩; exact ⟨ha,hb,ne⟩
    · rintro ⟨ha,hb,ne⟩
      obtain ⟨na,ga⟩ := (Finset.mem_erase.mp ha)
      obtain ⟨nb,gb⟩ := (Finset.mem_erase.mp hb)
      have hia := (G.mem_neighborFinset _ _).mp ga
      have hib := (G.mem_neighborFinset _ _).mp gb
      exact ⟨ha,⟨⟨ne,Or.inr hia,Or.inr hib⟩,fun eq => hia.ne (congrArg Prod.fst eq).symm⟩,hb⟩
  have incl : paths ∪ common.diag ⊆ X ×ˢ Y := by
    intro ⟨a,b⟩ h
    rcases Finset.mem_union.mp h with hp | hc
    · obtain ⟨_,ha,_,hb⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨(rx a).mp ha,(ry b).mp hb⟩
    · obtain ⟨ha,e⟩ := Finset.mem_diag.mp hc
      exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp ha).1,e ▸ (Finset.mem_inter.mp ha).2⟩
  have dj : Disjoint paths common.diag := by
    apply Finset.disjoint_left.mpr
    intro ⟨a,b⟩ hp hc
    exact (Finset.mem_filter.mp hp).2.2.1.1.ne (Finset.mem_diag.mp hc).2
  have bound := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint dj, Finset.diag_card, Finset.card_product] at bound
  have xy : Y.card ≤ X.card := by
    have hi : i ∈ G.neighborFinset j := (G.mem_neighborFinset _ _).mpr hij.symm
    have hj : j ∈ G.neighborFinset i := (G.mem_neighborFinset _ _).mpr hij
    simpa only [X,Y,Finset.card_erase_of_mem hi,Finset.card_erase_of_mem hj,
      SimpleGraph.card_neighborFinset_eq_degree] using Nat.sub_le_sub_right deg 1
  have b := bound.trans (Nat.mul_le_mul_left X.card xy)
  have c : common.card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
  have hv : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨i,j,hij.ne⟩
  have cardSq : 4 ≤ (Fintype.card V)^2 := by simpa [sq] using Nat.mul_le_mul hv hv
  have coeff : 1 ≤ 3*(Fintype.card V)^2-2 := by omega
  have loss := Nat.mul_le_mul_left (3*(Fintype.card V)^2-2-1) c
  have hxc : X.card ≤ X.card * X.card := Nat.le_mul_self _
  change successes R i j 3 ≤ successes T i j 3
  rw [count_three R i j (fun v h => h.1.ne rfl) hij.ne (fun h => h.2 rfl),
    count_three T i j (fun v h => h.1.1 rfl) hij.ne (fun h => h.2 rfl), hC,hD,hP,Finset.offDiag_card]
  change _ * common.card + paths.card ≤ _
  let m := 3*(Fintype.card V)^2-2-1
  have e : 3*(Fintype.card V)^2-2 = m+1 := by dsimp [m]; omega
  rw [e, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
  change m * common.card ≤ m * X.card at loss
  omega

end
end ThreeContacts

#print axioms ThreeContacts.count_three
#print axioms ThreeContacts.clique_three
