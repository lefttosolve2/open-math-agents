import OMAReductions.R_wpc_evasiveness_conjecture_R1

-- Credit: @Deldor14
namespace OMA.R_wpc_evasiveness_conjecture_R1_H2_R1

/- The cardinality constraint on the remaining possible edges is preserved along an adversarial
branch until only one edge remains. The ordinary bit-threshold argument is described, for
example, in J. Erickson, "Evasive Properties", CS 497 lecture 5, the threshold-function exercise. -/
namespace EvasiveAdjacentLayers
open OMA.S_wpc_evasiveness_conjecture
open scoped Classical

private noncomputable def edgeChoices {n : ℕ} (G : SimpleGraph (Fin n)) := G.edgeFinset

private def bits {n : ℕ} (X : Finset (Sym2 (Fin n))) : DTree n → Bool
  | .leaf b => b
  | .node e l r => if e ∈ X then bits X r else bits X l

private theorem restricted {n k : ℕ} (t : DTree n) (A B : Finset (Sym2 (Fin n)))
    (ab : A ⊆ B) (lo : A.card < k) (hi : k ≤ B.card)
    (correct : ∀ X, A ⊆ X → X ⊆ B → (X.card+1=k → bits X t=false) ∧ (X.card=k → bits X t=true)) :
    B.card-A.card ≤ t.depth := by
  induction t generalizing A B with
  | leaf b =>
    obtain ⟨X,ax,xb,cx⟩ := Finset.exists_subsuperset_card_eq ab (show A.card ≤ k-1 by omega) (by omega)
    obtain ⟨Y,ay,yb,cy⟩ := Finset.exists_subsuperset_card_eq ab lo.le hi
    have no := (correct X ax xb).1 (by omega)
    have yes := (correct Y ay yb).2 cy
    change b=false at no
    change b=true at yes
    simp [no] at yes
  | node e l r left right =>
    change B.card-A.card ≤ max l.depth r.depth + 1
    by_cases inA : e ∈ A
    · have h := right A B ab lo hi (by
        intro X ax xb
        simpa [bits,ax inA] using correct X ax xb)
      omega
    by_cases inB : e ∈ B
    · have sizeB := Finset.card_erase_of_mem inB
      have sizeA := Finset.card_insert_of_notMem inA
      by_cases last : B.card ≤ A.card+1
      · omega
      by_cases canLeft : k ≤ (B.erase e).card
      · have ae : A ⊆ B.erase e := by
          intro v hv
          exact Finset.mem_erase.mpr ⟨by rintro rfl; exact inA hv,ab hv⟩
        have h := left A (B.erase e) ae lo canLeft (by
          intro X ax xb
          have out : e ∉ X := fun he => Finset.notMem_erase e B (xb he)
          simpa [bits,out] using correct X ax (xb.trans (Finset.erase_subset _ _)))
        omega
      · have ins : insert e A ⊆ B := Finset.insert_subset inB ab
        have h := right (insert e A) B ins (by omega) hi (by
          intro X ax xb
          have yes : e ∈ X := ax (Finset.mem_insert_self _ _)
          simpa [bits,yes] using correct X ((Finset.subset_insert _ _).trans ax) xb)
        omega
    · have h := left A B ab lo hi (by
        intro X ax xb
        have out : e ∉ X := fun he => inB (xb he)
        simpa [bits,out] using correct X ax xb)
      omega

private theorem eval_bits {n : ℕ} (G : SimpleGraph (Fin n)) (t : DTree n) :
    t.eval G = bits (edgeChoices G) t := by
  classical
  induction t with
  | leaf b => rfl
  | node e l r ihl ihr => simp only [DTree.eval,bits,edgeChoices,SimpleGraph.mem_edgeFinset,ihl,ihr]

/-- Distinguishing any two adjacent complete edge-count layers requires all possible edge queries.
No condition is imposed on the answers at the other cardinalities. -/
theorem adjacent_layers {n k : ℕ} (positive : 0 < k) (maximum : k ≤ n.choose 2) (t : DTree n)
    (correct : ∀ G : SimpleGraph (Fin n), ((edgeChoices G).card+1=k → t.eval G=false) ∧
       ((edgeChoices G).card=k → t.eval G=true)) :
    n.choose 2 ≤ t.depth := by
  classical
  let U := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have card : U.card = n.choose 2 := by
    simpa only [Fintype.card_fin] using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  have h := restricted t ∅ U (Finset.empty_subset _) (by simpa using positive) (by omega : k ≤ U.card) (by
    intro X _ xu
    let G : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (X : Set (Sym2 (Fin n)))
    have eq : (edgeChoices G) = X := by
      ext e
      simp only [edgeChoices,SimpleGraph.mem_edgeFinset,G,SimpleGraph.edgeSet_fromEdgeSet,Set.mem_sdiff,Finset.mem_coe]
      exact ⟨And.left,fun hx => ⟨hx,SimpleGraph.not_isDiag_of_mem_edgeFinset (G := (⊤ : SimpleGraph (Fin n))) (xu hx)⟩⟩
    rw [←eq]
    simpa only [eval_bits] using correct G)
  simpa [card] using h

/-- Every nonconstant threshold is a special case, at any vertex count. -/
theorem threshold {n k : ℕ} (positive : 0 < k) (maximum : k ≤ n.choose 2) (t : DTree n)
    (correct : ∀ G : SimpleGraph (Fin n), t.eval G = true ↔ k ≤ G.edgeFinset.card) :
    n.choose 2 ≤ t.depth := by
  apply adjacent_layers positive maximum t
  intro G
  have same : edgeChoices G = G.edgeFinset := by
    ext e
    simp only [edgeChoices,SimpleGraph.mem_edgeFinset]
  have count := congrArg Finset.card same
  constructor
  · intro h
    cases v : t.eval G with
    | false => rfl
    | true => have c := (correct G).mp v; omega
  · intro h
    exact (correct G).mpr (by omega)

end EvasiveAdjacentLayers

namespace EvasiveComplement
open OMA.S_wpc_evasiveness_conjecture
open scoped Classical

/-- Swap yes/no answers on true edge coordinates. A diagonal query is always false, even on the complement. -/
private def dualTree {n : ℕ} : DTree n → DTree n
  | .leaf b => .leaf (!b)
  | .node e l r => if e.IsDiag then dualTree l else .node e (dualTree r) (dualTree l)

theorem dual_depth {n : ℕ} (t : DTree n) : (dualTree t).depth ≤ t.depth := by
  induction t with
  | leaf => simp [dualTree,DTree.depth]
  | node e l r il ir =>
    by_cases h : e.IsDiag
    · simp only [dualTree,if_pos h,DTree.depth]; omega
    · simp only [dualTree,if_neg h,DTree.depth]; omega

private theorem complementary {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (hd : ¬e.IsDiag) :
    e ∈ Gᶜ.edgeSet ↔ e ∉ G.edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
    have ne : u≠v := fun h => hd (Sym2.mk_isDiag_iff.mpr h)
    simp [SimpleGraph.mem_edgeSet,SimpleGraph.compl_adj,ne]

theorem dual_eval {n : ℕ} (t : DTree n) (G : SimpleGraph (Fin n)) :
    (dualTree t).eval G = !(t.eval Gᶜ) := by
  induction t with
  | leaf => rfl
  | node e l r il ir =>
    by_cases diag : e.IsDiag
    · have h : e ∉ Gᶜ.edgeSet := fun hm => (SimpleGraph.not_isDiag_of_mem_edgeSet _ hm) diag
      simp only [dualTree,if_pos diag,DTree.eval,if_neg h,il]
    · have h := complementary G e diag
      by_cases existsEdge : e ∈ G.edgeSet <;> simp [dualTree,diag,DTree.eval,h,existsEdge,ir,il]

/-- Every counterexample decision tree gives one for the monotone dual, of no greater depth. -/
theorem dual_computes {n : ℕ} {P : SimpleGraph (Fin n) → Prop} (t : DTree n)
    (correct : ∀ G, t.eval G = true ↔ P G) :
    ∀ G, (dualTree t).eval G = true ↔ ¬P Gᶜ := by
  intro G
  rw [dual_eval,←correct Gᶜ]
  cases t.eval Gᶜ <;> decide

/-- The order dual of a monotone graph property. -/
private def dualProp {n : ℕ} (P : SimpleGraph (Fin n) → Prop) (G : SimpleGraph (Fin n)) := ¬ P Gᶜ

theorem dual_nontrivial {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (h : NontrivialMonotoneProperty n P) : NontrivialMonotoneProperty n (dualProp P) := by
  obtain ⟨invariant,mono,⟨good,hgood⟩,⟨bad,hbad⟩⟩ := h
  refine ⟨?_,?_,⟨badᶜ,?_⟩,⟨goodᶜ,?_⟩⟩
  · intro G H eq
    obtain ⟨iso⟩ := eq
    let flipped : Gᶜ ≃g Hᶜ := ⟨iso.toEquiv,by simp [iso.map_adj_iff]⟩
    exact not_congr (invariant _ _ ⟨flipped⟩)
  · intro G H le hg hp
    exact hg (mono _ _ (compl_le_compl le) hp)
  · simpa [dualProp] using hbad
  · simpa [dualProp] using hgood

theorem complementary_counts {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = n.choose 2 := by
  classical
  have d : Disjoint G.edgeFinset Gᶜ.edgeFinset := SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right
  have un : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e
    simp only [Finset.mem_union,SimpleGraph.mem_edgeFinset]
    have top : G ⊔ Gᶜ = ⊤ := sup_compl_eq_top
    rw [←top,SimpleGraph.edgeSet_sup]
    rfl
  rw [←Finset.card_union_of_disjoint d,un]
  simpa only [Fintype.card_fin] using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)

end EvasiveComplement
namespace EvasiveLayerReduction
open OMA.S_wpc_evasiveness_conjecture
open scoped Classical

/-- Two labeled graphs at the same edge count receive opposite answers. -/
private def mixed {n : ℕ} (P : SimpleGraph (Fin n) → Prop) (k : ℕ) : Prop :=
  ∃ G H : SimpleGraph (Fin n), G.edgeFinset.card=k ∧ H.edgeFinset.card=k ∧ P G ∧ ¬P H

/-- A non-evasive monotone property already varies on the first layer where it is ever true. -/
theorem first_mixed {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (hP : NontrivialMonotoneProperty n P) (t : DTree n) (correct : ∀ G, t.eval G=true ↔ P G)
    (shallow : t.depth < n.choose 2) :
    ∃ k, mixed P k ∧ (∀ G : SimpleGraph (Fin n), G.edgeFinset.card < k → ¬P G) := by
  classical
  obtain ⟨_,mono,⟨good,hgood⟩,⟨bad,hbad⟩⟩ := hP
  let existsGood : ∃ k : ℕ, ∃ G : SimpleGraph (Fin n), G.edgeFinset.card=k ∧ P G :=
    ⟨_,good,rfl,hgood⟩
  let k := Nat.find existsGood
  obtain ⟨G,card,hg⟩ := Nat.find_spec existsGood
  change G.edgeFinset.card = k at card
  have below (A : SimpleGraph (Fin n)) (small : A.edgeFinset.card < k) : ¬P A := by
    intro ha
    exact (Nat.not_le_of_lt small) (Nat.find_min' existsGood ⟨A,rfl,ha⟩)
  have notBot : ¬P ⊥ := fun h => hbad (mono _ _ bot_le h)
  have pos : 0 < k := by
    by_contra! h
    have e : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
    have b : G = ⊥ := SimpleGraph.edgeFinset_inj.mp (e.trans SimpleGraph.edgeFinset_bot.symm)
    exact notBot (b ▸ hg)
  have bound : k ≤ n.choose 2 := by
    rw [←card]
    simpa only [Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two
  refine ⟨k,?_,below⟩
  by_contra no
  apply shallow.not_ge
  apply EvasiveAdjacentLayers.adjacent_layers pos bound t
  intro A
  change (A.edgeFinset.card+1=k → t.eval A=false) ∧ (A.edgeFinset.card=k → t.eval A=true)
  constructor
  · intro h
    cases eq : t.eval A with
    | false => rfl
    | true => exact False.elim (below A (by omega) ((correct A).mp eq))
  · intro ca
    apply (correct A).mpr
    by_contra ha
    exact no ⟨G,A,card,ca,hg,ha⟩

/-- Complementing both witnesses moves a mixed layer across the midpoint and reverses the answers. -/
theorem mixed_complement {n k : ℕ} {P : SimpleGraph (Fin n) → Prop} (h : mixed P k) :
    mixed (EvasiveComplement.dualProp P) (n.choose 2-k) := by
  classical
  obtain ⟨G,H,cg,ch,hg,hh⟩ := h
  have countG := EvasiveComplement.complementary_counts G
  have countH := EvasiveComplement.complementary_counts H
  refine ⟨Hᶜ,Gᶜ,?_,?_,by simpa [EvasiveComplement.dualProp] using hh,
    by simpa [EvasiveComplement.dualProp] using hg⟩ <;>
    simp only [SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card] at cg ch countG countH ⊢ <;> omega

/-- A counterexample or its monotone dual has a mixed layer using at most half the possible edges. -/
theorem counterexample_sparse_layer {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (hP : NontrivialMonotoneProperty n P) (t : DTree n) (correct : ∀ G, t.eval G=true ↔ P G)
    (shallow : t.depth < n.choose 2) :
    ∃ Q : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n Q ∧
      (∃ u : DTree n, (∀ G, u.eval G=true ↔ Q G) ∧ u.depth < n.choose 2) ∧
      ∃ k ≤ n.choose 2/2, mixed Q k := by
  classical
  obtain ⟨k,h,_⟩ := first_mixed hP t correct shallow
  by_cases small : k ≤ n.choose 2/2
  · exact ⟨P,hP,⟨t,correct,shallow⟩,k,small,h⟩
  · refine ⟨EvasiveComplement.dualProp P,EvasiveComplement.dual_nontrivial hP,
      ⟨EvasiveComplement.dualTree t,EvasiveComplement.dual_computes t correct,
        (EvasiveComplement.dual_depth t).trans_lt shallow⟩,n.choose 2-k,by omega,mixed_complement h⟩

end EvasiveLayerReduction
namespace EvasiveSwap
open OMA.S_wpc_evasiveness_conjecture
open scoped Classical

private theorem exchange {α : Type*} [DecidableEq α] (Q : Finset α → Prop) (U B : Finset α)
    (k : ℕ) (bu : B ⊆ U) (cb : B.card=k) (no : ¬Q B) (A : Finset α)
    (au : A ⊆ U) (ca : A.card=k) (yes : Q A) :
    ∃ (C : Finset α) (e f : α), C ⊆ U ∧ e ∈ U ∧ f ∈ U ∧ e ≠ f ∧ e ∉ C ∧ f ∉ C ∧
      C.card+1=k ∧ Q (insert e C) ∧ ¬ Q (insert f C) := by
  classical
  have neq : A ≠ B := fun eq => no (eq ▸ yes)
  have nab : ¬A ⊆ B := fun sub => neq (Finset.eq_of_subset_of_card_le sub (by omega))
  have nba : ¬B ⊆ A := fun sub => neq (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  obtain ⟨e,ea,eb⟩ := Finset.not_subset.mp nab
  obtain ⟨f,fb,fa⟩ := Finset.not_subset.mp nba
  let C := A.erase e
  let D := insert f C
  have fC : f ∉ C := fun hf => fa (Finset.mem_of_mem_erase hf)
  have eC : e ∉ C := Finset.notMem_erase _ _
  have cu : C ⊆ U := (Finset.erase_subset _ _).trans au
  have du : D ⊆ U := Finset.insert_subset (bu fb) cu
  have cut : C.card+1=k := by
    have := Finset.card_erase_add_one ea
    change (A.erase e).card+1=k
    omega
  have cd : D.card=k := (Finset.card_insert_of_notMem fC).trans cut
  by_cases qd : Q D
  · have decrease : (D \ B).card < (A \ B).card := by
      have diff : D \ B=(A \ B).erase e := by
        ext x
        simp only [D,C,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
        grind
      rw [diff]
      exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨ea,eb⟩)
    exact exchange Q U B k bu cb no D du cd qd
  · exact ⟨C,e,f,cu,au ea,bu fb,fun h => eb (h ▸ fb),eC,fC,cut,
      by simpa only [C,Finset.insert_erase ea] using yes,qd⟩
termination_by (A \ B).card

/-- Two possible edges, on a common background of k-1 edges, give opposite answers.
The flag distinguishes an exchange sharing a vertex from one using disjoint endpoints. -/
private def witness {n : ℕ} (P : SimpleGraph (Fin n) → Prop) (k : ℕ) (incident : Prop) : Prop :=
  let U := (⊤ : SimpleGraph (Fin n)).edgeFinset
  ∃ (C : Finset (Sym2 (Fin n))) (e f : Sym2 (Fin n)), C ⊆ U ∧ e ∈ U ∧ f ∈ U ∧
    e ≠ f ∧ e ∉ C ∧ f ∉ C ∧ C.card+1=k ∧
    (incident ↔ ∃ v : Fin n, v ∈ e ∧ v ∈ f) ∧
    P (SimpleGraph.fromEdgeSet (insert e C : Finset (Sym2 (Fin n)))) ∧
    ¬ P (SimpleGraph.fromEdgeSet (insert f C : Finset (Sym2 (Fin n))))

theorem mixed_witness {n k : ℕ} {P : SimpleGraph (Fin n) → Prop} (h : EvasiveLayerReduction.mixed P k) :
    witness P k True ∨ witness P k False := by
  classical
  obtain ⟨G,H,cg,ch,hg,hh⟩ := h
  let qa : Finset (Sym2 (Fin n)) → Prop := fun X => P (SimpleGraph.fromEdgeSet X)
  let U := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have eq (A : SimpleGraph (Fin n)) : qa A.edgeFinset ↔ P A := by
    simp [qa,SimpleGraph.fromEdgeSet_edgeSet]
  have sub (A : SimpleGraph (Fin n)) : A.edgeFinset ⊆ U := SimpleGraph.edgeFinset_mono le_top
  obtain ⟨C,e,f,cu,eu,fu,ef,ec,fc,cc,yes,no⟩ := exchange qa U H.edgeFinset k (sub H) ch
    (fun qh => hh ((eq H).mp qh)) G.edgeFinset (sub G) cg ((eq G).mpr hg)
  by_cases inc : ∃ v : Fin n, v ∈ e ∧ v ∈ f
  · exact Or.inl ⟨C,e,f,cu,eu,fu,ef,ec,fc,cc,by simp [inc],yes,no⟩
  · exact Or.inr ⟨C,e,f,cu,eu,fu,ef,ec,fc,cc,by simp [inc],yes,no⟩
end EvasiveSwap
namespace EvasiveIncident
open OMA.S_wpc_evasiveness_conjecture
open scoped Classical

private def shares {n : ℕ} (e f : Sym2 (Fin n)) := ∃ v : Fin n, v ∈ e ∧ v ∈ f

private theorem connector {n : ℕ} (e f : Sym2 (Fin n)) (apart : ¬ shares e f) :
    ∃ h ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, e ≠ h ∧ h ≠ f ∧ shares e h ∧ shares h f := by
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      have ac : a ≠ c := by
        rintro rfl
        exact apart ⟨a,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩
      have eh : s(a,b) ≠ s(a,c) := by
        intro eq
        exact apart ⟨c,eq ▸ Sym2.mem_mk_right _ _,Sym2.mem_mk_left _ _⟩
      have hf : s(a,c) ≠ s(c,d) := by
        intro eq
        exact apart ⟨a,Sym2.mem_mk_left _ _,eq ▸ Sym2.mem_mk_left a c⟩
      exact ⟨s(a,c),by simpa only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.top_adj] using ac,
        eh,hf,⟨a,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩,⟨c,Sym2.mem_mk_right _ _,Sym2.mem_mk_left _ _⟩⟩

/-- A disjoint exchange can be replaced by an incident exchange in the same layer,
whether or not the connecting edge was present in the common background. -/
theorem incident_of_disjoint {n k : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (wit : EvasiveSwap.witness P k False) : EvasiveSwap.witness P k True := by
  classical
  obtain ⟨C,e,f,cu,eu,fu,ef,ec,fc,cc,split,yes,no⟩ := wit
  have apart : ¬shares e f := fun common => split.mpr common
  obtain ⟨h,hu,eh,hf,sh1,sh2⟩ := connector e f apart
  let Q := fun A : Finset (Sym2 (Fin n)) => P (SimpleGraph.fromEdgeSet A)
  change Q (insert e C) at yes
  change ¬ Q (insert f C) at no
  by_cases present : h ∈ C
  · let A := C.erase h
    let B := insert e A
    let D := insert f A
    have huA : h ∉ A := Finset.notMem_erase _ _
    have euA : e ∉ A := fun x => ec (Finset.mem_of_mem_erase x)
    have fuA : f ∉ A := fun x => fc (Finset.mem_of_mem_erase x)
    have au := (Finset.erase_subset h C).trans cu
    have cb : B.card+1=k := by
      have one : A.card+1=C.card := Finset.card_erase_add_one present
      change (insert e (C.erase h)).card+1=k
      rw [Finset.card_insert_of_notMem euA];omega
    have cd : D.card+1=k := by
      have one : A.card+1=C.card := Finset.card_erase_add_one present
      change (insert f (C.erase h)).card+1=k
      rw [Finset.card_insert_of_notMem fuA];omega
    have eB : insert h B=insert e C := by
      change insert h (insert e (C.erase h))=_
      rw [Finset.insert_comm,Finset.insert_erase present]
    have fD : insert h D=insert f C := by
      change insert h (insert f (C.erase h))=_
      rw [Finset.insert_comm,Finset.insert_erase present]
    have efD : insert e D=insert f B := Finset.insert_comm _ _ _
    by_cases q : Q (insert f B)
    · refine ⟨D,e,h,Finset.insert_subset fu au,eu,hu,eh,?_,?_,cd,iff_of_true trivial sh1,?_,?_⟩
      · simpa only [D,Finset.mem_insert,not_or] using And.intro ef euA
      · simpa only [D,Finset.mem_insert,not_or] using And.intro hf huA
      · change Q (insert e D); rwa [efD]
      · change ¬Q (insert h D); rwa [fD]
    · refine ⟨B,h,f,Finset.insert_subset eu au,hu,fu,hf,?_,?_,cb,iff_of_true trivial sh2,?_,q⟩
      · simpa only [B,Finset.mem_insert,not_or] using And.intro eh.symm huA
      · simpa only [B,Finset.mem_insert,not_or] using And.intro ef.symm fuA
      · change Q (insert h B); rwa [eB]
  · by_cases mid : Q (insert h C)
    · exact ⟨C,h,f,cu,hu,fu,hf,present,fc,cc,iff_of_true trivial sh2,mid,no⟩
    · exact ⟨C,e,h,cu,eu,hu,eh,ec,present,cc,iff_of_true trivial sh1,yes,mid⟩

theorem mixed_incident {n k : ℕ} {P : SimpleGraph (Fin n) → Prop} (mix : EvasiveLayerReduction.mixed P k) :
    EvasiveSwap.witness P k True :=
  (EvasiveSwap.mixed_witness mix).elim id incident_of_disjoint

end EvasiveIncident

open OMA.S_wpc_evasiveness_conjecture
open scoped Classical

/-- A forest background with a sparse pair of incident edges giving opposite answers. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬IsPrimePow n → ∀ P : SimpleGraph (Fin n) → Prop,
  NontrivialMonotoneProperty n P → ∀ (C : Finset (Sym2 (Fin n))) (e f : Sym2 (Fin n)),
    let U := (⊤ : SimpleGraph (Fin n)).edgeFinset
    C ⊆ U → e ∈ U → f ∈ U → e ≠ f → e ∉ C → f ∉ C → (∃ v : Fin n, v ∈ e ∧ v ∈ f) →
    C.card+1 ≤ n.choose 2/2 → (SimpleGraph.fromEdgeSet (C : Set (Sym2 (Fin n)))).IsAcyclic →
    P (SimpleGraph.fromEdgeSet (insert e C : Finset (Sym2 (Fin n)))) →
    ¬P (SimpleGraph.fromEdgeSet (insert f C : Finset (Sym2 (Fin n)))) →
    ∀ t : DTree n, (∀ G, t.eval G=true ↔ P G) → n.choose 2 ≤ t.depth

/-- A background containing a cycle with a sparse pair of incident edges giving opposite answers. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬IsPrimePow n → ∀ P : SimpleGraph (Fin n) → Prop,
  NontrivialMonotoneProperty n P → ∀ (C : Finset (Sym2 (Fin n))) (e f : Sym2 (Fin n)),
    let U := (⊤ : SimpleGraph (Fin n)).edgeFinset
    C ⊆ U → e ∈ U → f ∈ U → e ≠ f → e ∉ C → f ∉ C → (∃ v : Fin n, v ∈ e ∧ v ∈ f) →
    C.card+1 ≤ n.choose 2/2 → ¬(SimpleGraph.fromEdgeSet (C : Set (Sym2 (Fin n)))).IsAcyclic →
    P (SimpleGraph.fromEdgeSet (insert e C : Finset (Sym2 (Fin n)))) →
    ¬P (SimpleGraph.fromEdgeSet (insert f C : Finset (Sym2 (Fin n)))) →
    ∀ t : DTree n, (∀ G, t.eval G=true ↔ P G) → n.choose 2 ≤ t.depth

theorem main : H1 → H2 → OMA.R_wpc_evasiveness_conjecture_R1.H2 := by
  intro forest cyclic n positive odd composite P property t correct
  by_contra! shallow
  obtain ⟨Q,hQ,⟨u,compute,short⟩,k,half,mix⟩ :=
    EvasiveLayerReduction.counterexample_sparse_layer property t correct shallow
  obtain ⟨C,e,f,cu,eu,fu,ef,ec,fc,cc,sh,good,bad⟩ := EvasiveIncident.mixed_incident mix
  by_cases tree : (SimpleGraph.fromEdgeSet (C : Set (Sym2 (Fin n)))).IsAcyclic
  · exact short.not_ge (forest n positive odd composite Q hQ C e f cu eu fu ef ec fc
      (sh.mp trivial) (cc.trans_le half) tree good bad u compute)
  · exact short.not_ge (cyclic n positive odd composite Q hQ C e f cu eu fu ef ec fc
      (sh.mp trivial) (cc.trans_le half) tree good bad u compute)

end OMA.R_wpc_evasiveness_conjecture_R1_H2_R1
