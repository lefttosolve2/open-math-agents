import FormalConjectures.Wikipedia.UnionClosed
import Mathlib

/-!
The 12-element case of Frankl's conjecture (2017), Theorem 2 and Corollary 3.
For a minimal separating counterexample on a larger ground set, the incidence
estimate gives at least four times the number of coordinates minus one sets.
-/

section

namespace OMA.FamilyBound
open Finset UnionClosed
open scoped Classical

def H1 : Prop := ∀ m : ℕ, 0 < m → m ≤ 12 → ∀ F : Finset (Finset (Fin m)),
  F ≠ {∅} → IsUnionClosed F → (∃ i, F.card ≤ 2 * (F.filter (i ∈ ·)).card)

def H2 : Prop := ∀ m n : ℕ, 12 < m → ∀ F : Finset (Finset (Fin m)),
  (∀ i, ∃ X ∈ F, i ∈ X) → (Function.Injective (fun i : Fin m => F.filter (i ∈ ·))) → IsUnionClosed F → F.card = 2*n+1 →
  (∀ i, (F.filter (i ∈ ·)).card ≤ n) → (∃ i, (F.filter (i ∈ ·)).card = n) →
  (∀ B ⊆ F, B.card < F.card → B ≠ {∅} → IsUnionClosed B → (∃ i, B.card ≤ 2 * (B.filter (i ∈ ·)).card)) →
  ∃ x : Fin m, (F.filter (x ∈ ·)).card = n ∧ ∃ C ⊆ F, m ≤ n ∧
    ((F.filter (x ∉ ·)) ∩ C).card ≤ 1 ∧ ∀ y, ((F \ C).filter (y ∈ ·)).card ≤ n-m

lemma normalize {α : Type*} [DecidableEq α] [Nonempty α]
    (F : Finset (Finset α)) (hnt : F ≠ {∅}) (hc : IsUnionClosed F)
    (go : ∀ m : ℕ, 0 < m → ∀ B : Finset (Finset (Fin m)),
      B.card = F.card → B ≠ {∅} → IsUnionClosed B → (∀ i, ∃ X ∈ B, i ∈ X) → (Function.Injective (fun i : Fin m => B.filter (i ∈ ·))) → (∃ i, B.card ≤ 2 * (B.filter (i ∈ ·)).card)) :
    (∃ i, F.card ≤ 2 * (F.filter (i ∈ ·)).card) := by
  classical
  by_cases zero : F = ∅
  · subst F; exact ⟨Classical.arbitrary α,by simp⟩
  have someSet : ∃ S ∈ F, S.Nonempty := by
    by_contra! empty
    apply hnt
    apply (Finset.nonempty_iff_ne_empty.mpr zero).subset_singleton_iff.mp
    intro S hS
    exact mem_singleton.mpr (empty S hS)
  let T := F.biUnion id
  let col (i : α) := F.filter (i ∈ ·)
  let P := T.image col
  let m := P.card
  let e : Fin m ≃ ↥P := (Fintype.equivFinOfCardEq (by simp [m])).symm
  have rep (i : Fin m) : ∃ a ∈ T, col a = (e i).val := mem_image.mp (e i).property
  choose f fmem feq using rep
  have same (i : Fin m) (a : α) (h : col a = (e i).val)
      (X : Finset α) (hx : X ∈ F) : a ∈ X ↔ f i ∈ X := by
    have t : X ∈ col a ↔ X ∈ col (f i) := by rw [h,feq]
    simpa [col,hx] using t
  let pull (X : Finset α) := univ.filter (fun i : Fin m => f i ∈ X)
  let B := F.image pull
  have pmem (X : Finset α) (i : Fin m) : i ∈ pull X ↔ f i ∈ X := by simp [pull]
  have sub (X : Finset α) (hx : X ∈ F) : X ⊆ T :=
    fun _ ha => mem_biUnion.mpr ⟨X,hx,ha⟩
  have inj : Set.InjOn pull (F : Set (Finset α)) := by
    intro X hx Y hy eq
    ext a
    by_cases ha : a ∈ T
    · let p : ↥P := ⟨col a,mem_image_of_mem _ ha⟩
      let i := e.symm p
      have h : col a = (e i).val := by simp [i,p]
      rw [same i a h X hx,same i a h Y hy,← pmem X,← pmem Y,eq]
    · have nx : a ∉ X := fun h => ha (sub X hx h)
      have ny : a ∉ Y := fun h => ha (sub Y hy h)
      simp [nx,ny]
  have bc : B.card = F.card := card_image_of_injOn inj
  have bclosed : IsUnionClosed B := by
    intro U hu V hv
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hu
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨X∪Y,hc _ hX _ hY,?_⟩
    ext; simp [pull]
  have ba : (∀ i, ∃ X ∈ B, i ∈ X) := by
    intro i
    obtain ⟨X,hX,hi⟩ := mem_biUnion.mp (fmem i)
    exact ⟨pull X,mem_image_of_mem _ hX,(pmem _ _).mpr hi⟩
  obtain ⟨X,hX,a,ha⟩ := someSet
  have hm : 0 < m := Finset.card_pos.mpr ⟨col a,mem_image_of_mem _ (sub X hX ha)⟩
  have bn : B ≠ {∅} := by
    intro h
    obtain ⟨U,hu,hi⟩ := ba ⟨0,hm⟩
    have := mem_singleton.mp (h ▸ hu)
    subst U; simp at hi
  have bs : (Function.Injective (fun i : Fin m => B.filter (i ∈ ·))) := by
    intro i j eq
    change B.filter (i ∈ ·) = B.filter (j ∈ ·) at eq
    apply e.injective
    apply Subtype.ext
    rw [← feq i,← feq j]
    ext X
    by_cases hx : X ∈ F
    · have hb : pull X ∈ B := mem_image_of_mem _ hx
      have t : pull X ∈ B.filter (i ∈ ·) ↔ pull X ∈ B.filter (j ∈ ·) := by rw [eq]
      simpa [col,hx,hb,pmem] using t
    · simp [col,hx]
  obtain ⟨i,hi⟩ := go m hm B bc bn bclosed ba bs
  have eqf : B.filter (i ∈ ·) = (F.filter (f i ∈ ·)).image pull := by
    ext U
    constructor
    · intro hU
      obtain ⟨hU,u⟩ := mem_filter.mp hU
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hU
      exact mem_image.mpr ⟨X,mem_filter.mpr ⟨hX,(pmem _ _).mp u⟩,rfl⟩
    · intro hU
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hU
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hX).1,(pmem _ _).mpr (mem_filter.mp hX).2⟩
  have fi : Set.InjOn pull (↑(F.filter (f i ∈ ·)) : Set (Finset α)) :=
    inj.mono (fun _ hs => (mem_filter.mp hs).1)
  have ff : (B.filter (i ∈ ·)).card = (F.filter (f i ∈ ·)).card := by simp only [eqf,card_image_of_injOn fi]
  exact ⟨f i,by rwa [← bc,← ff]⟩

lemma minimalErase {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hc : IsUnionClosed F) (hn : F.Nonempty) :
    ∃ S ∈ F, F.erase S ≠ {∅} ∧ IsUnionClosed (F.erase S) := by
  classical
  obtain ⟨S,hs,minimal⟩ := F.exists_min_image Finset.card hn
  refine ⟨S,hs,?_,?_⟩
  · intro h
    have he : ∅ ∈ F.erase S := by rw [h]; simp
    have hz := minimal ∅ (mem_erase.mp he).2
    have seq : S = ∅ := card_eq_zero.mp (by simpa using hz)
    exact (mem_erase.mp he).1 seq.symm
  · intro X hx Y hy
    refine mem_erase.mpr ⟨?_,hc X (mem_erase.mp hx).2 Y (mem_erase.mp hy).2⟩
    intro h
    have le : X ⊆ S := h ▸ subset_union_left
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨le,(mem_erase.mp hx).1⟩)
    exact (Nat.not_lt_of_ge (minimal X (mem_erase.mp hx).2)) lt

lemma finiteCase (small : H1) (structureBound : H2) (k : ℕ) :
    ∀ m : ℕ, 0 < m → ∀ F : Finset (Finset (Fin m)), F.card = k → k ≤ 50 →
      F ≠ {∅} → IsUnionClosed F → (∃ i, F.card ≤ 2 * (F.filter (i ∈ ·)).card) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro d hd F fcard limit nontrivial closed
    let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    apply normalize F nontrivial closed
    intro m hm A size nt hc ha hs
    have sk : A.card = k := size.trans fcard
    by_cases ground : m ≤ 12
    · exact small m hm ground A nt hc
    have recurse (B : Finset (Finset (Fin m))) (_ : B ⊆ A)
        (hlt : B.card < A.card) (hb : B ≠ {∅}) (hbc : IsUnionClosed B) : (∃ i, B.card ≤ 2 * (B.filter (i ∈ ·)).card) :=
      ih B.card (by omega) m hm B rfl (by omega) hb hbc
    by_contra counter
    have strict (i : Fin m) : 2 * (A.filter (i ∈ ·)).card < A.card :=
      lt_of_not_ge (fun h => counter ⟨i,h⟩)
    have ne : A.Nonempty := card_pos.mp (by have := strict ⟨0,hm⟩; omega)
    obtain ⟨S,hS,ent,ec⟩ := minimalErase hc ne
    have eraseCard := card_erase_of_mem hS
    obtain ⟨z,hz⟩ := recurse (A.erase S) (erase_subset _ _) (card_erase_lt_of_mem hS) ent ec
    have mono : ((A.erase S).filter (z ∈ ·)).card ≤ (A.filter (z ∈ ·)).card :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    let n := (A.filter (z ∈ ·)).card
    have count : A.card = 2*n+1 := by have := strict z; dsimp [n]; omega
    have maxFreq (i : Fin m) : (A.filter (i ∈ ·)).card ≤ n := by have := strict i; omega
    obtain ⟨x,hx,C,_hC,hwidth,excep,residual⟩ :=
      structureBound m n (by omega) A ha hs hc count maxFreq ⟨z,rfl⟩ recurse
    let D := A.filter (x ∉ ·)
    have parts := card_filter_add_card_filter_not (s := A) (p := fun X => x ∈ X)
    have dcount : D.card = n+1 := by
      change (A.filter (x ∈ ·)).card + D.card = A.card at parts
      omega
    have dnt : D ≠ {∅} := by
      intro eq
      have h1 : D.card = 1 := by rw [eq,card_singleton]
      omega
    have dc : IsUnionClosed D := by
      intro X hX Y hY
      obtain ⟨hX,xX⟩ := mem_filter.mp hX
      obtain ⟨hY,xY⟩ := mem_filter.mp hY
      exact mem_filter.mpr ⟨hc X hX Y hY,by simpa using And.intro xX xY⟩
    obtain ⟨y,hy⟩ := recurse D (filter_subset ..) (by omega) dnt dc
    have cover : D.filter (y ∈ ·) ⊆ ((A \ C).filter (y ∈ ·)) ∪ (D ∩ C) := by
      intro X hX
      obtain ⟨hD,hyX⟩ := mem_filter.mp hX
      by_cases h : X ∈ C
      · exact mem_union_right _ (mem_inter.mpr ⟨hD,h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hD).1,h⟩,hyX⟩)
    have upper : (D.filter (y ∈ ·)).card ≤ ((A \ C).filter (y ∈ ·)).card + (D ∩ C).card :=
      (card_le_card cover).trans (card_union_le ..)
    change (D ∩ C).card ≤ 1 at excep
    have := residual y
    omega

theorem main : H1 → H2 → type_of% @UnionClosed.union_closed.variants.family_card := by
  intro small structureBound α de A neα nontrivial closed bound
  have good := normalize A nontrivial closed (fun m hm B size nt hc _ _ =>
    finiteCase small structureBound A.card m hm B size bound nt hc)
  obtain ⟨i,hi⟩ := good
  refine ⟨i,?_⟩
  change A.card ≤ 2 * (A.filter (i ∈ ·)).card at hi
  have cast : (A.card : ℚ) ≤ 2*((A.filter (i ∈ ·)).card : ℚ) := by exact_mod_cast hi
  linarith

end OMA.FamilyBound

namespace OMA.UnionClosed50Structure
open Finset UnionClosed
open OMA.FamilyBound
open scoped Classical

def freq {α : Type*} (F : Finset (Finset α)) [DecidableEq α] (i : α) : ℕ :=
  (F.filter (i ∈ ·)).card

private theorem unionMember {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hc : IsUnionClosed F) (B : Finset (Finset α)) (sub : B ⊆ F) (hn : B.Nonempty) :
    B.biUnion id ∈ F := by
  induction B using Finset.induction_on with
  | empty => simp at hn
  | @insert X B _ ih =>
    have hx : X ∈ F := sub (mem_insert_self ..)
    by_cases nonempty : B.Nonempty
    · rw [biUnion_insert]
      exact hc _ hx _ (ih (fun _ h => sub (mem_insert_of_mem h)) nonempty)
    · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
      simpa using hx

/-- Choose a union-irreducible set having a prescribed coordinate, and contained
in a prescribed upper set. If it splits as a union, one factor still qualifies. -/
private theorem basisBelow {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hc : IsUnionClosed F) {U : Finset α} (hU : U ∈ F) {x : α} (hx : x ∈ U) :
    ∃ B ∈ F, x ∈ B ∧ B ⊆ U ∧ IsUnionClosed (F.erase B) := by
  classical
  let K := F.filter (fun B => x ∈ B ∧ B ⊆ U)
  have hK : K.Nonempty := ⟨U,mem_filter.mpr ⟨hU,hx,Subset.rfl⟩⟩
  obtain ⟨B,hB,least⟩ := K.exists_min_image Finset.card hK
  obtain ⟨bF,xb,bu⟩ := mem_filter.mp hB
  refine ⟨B,bF,xb,bu,?_⟩
  intro V hV W hW
  refine mem_erase.mpr ⟨?_,hc _ (mem_erase.mp hV).2 _ (mem_erase.mp hW).2⟩
  intro eq
  have proper (T : Finset α) (hT : T ∈ F.erase B) (tB : T ⊆ B) (xt : x ∈ T) : False := by
    have lc := least T (mem_filter.mpr ⟨(mem_erase.mp hT).2,xt,tB.trans bu⟩)
    exact (mem_erase.mp hT).1 (eq_of_subset_of_card_le tB lc)
  have xvw := mem_union.mp (eq.symm ▸ xb : x ∈ V ∪ W)
  rcases xvw with xv | xw
  · exact proper V hV (eq ▸ subset_union_left) xv
  · exact proper W hW (eq ▸ subset_union_right) xw

private theorem freqErase {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    {B : Finset α} (hb : B ∈ F) {x : α} (hx : x ∈ B) :
    freq (F.erase B) x = freq F x - 1 := by
  classical
  have h : (F.erase B).filter (x ∈ ·) = (F.filter (x ∈ ·)).erase B := by
    ext; simp [and_assoc]
  exact (congrArg Finset.card h).trans (card_erase_of_mem (mem_filter.mpr ⟨hb,hx⟩))

private theorem freqMono {α : Type*} [DecidableEq α] {B F : Finset (Finset α)} (sub : B ⊆ F)
    (x : α) : freq B x ≤ freq F x := card_le_card (filter_subset_filter _ sub)

lemma structural : H2 := by
  classical
  intro m n hm F active sep hc count cap heavy minimal
  change ∀ i, freq F i ≤ n at cap
  change ∃ i, freq F i = n at heavy
  let M (i : Fin m) := (F.filter (i ∉ ·)).biUnion id
  have avoid (i : Fin m) : i ∉ M i := by
    intro hi
    obtain ⟨X,hX,hix⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hX).2 hix
  have inside (i : Fin m) (X : Finset (Fin m)) (hX : X ∈ F) (hi : i ∉ X) : X ⊆ M i :=
    fun _ hy => mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨hX,hi⟩,hy⟩
  have maximal (i : Fin m) : M i ∈ F := by
    apply unionMember hc _ (filter_subset ..)
    apply card_pos.mp
    have parts := card_filter_add_card_filter_not (s := F) (p := fun X => i ∈ X)
    change freq F i + (F.filter (i ∉ ·)).card = F.card at parts
    have := cap i
    omega
  have inj : Function.Injective M := by
    intro i j eq
    apply sep
    ext X
    simp only [mem_filter]
    by_cases hX : X ∈ F
    · simp only [hX,true_and]
      constructor
      · intro hi
        by_contra hj
        exact avoid i (eq.symm ▸ inside j X hX hj hi)
      · intro hj
        by_contra hi
        exact avoid j (eq ▸ inside i X hX hi hj)
    · simp [hX]
  have ground : (univ : Finset (Fin m)) ∈ F := by
    have hn : F.Nonempty := card_pos.mp (by omega)
    have h := unionMember hc F (fun _ h => h) hn
    have eq : F.biUnion id = univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨X,hX,hi⟩ := active i
      exact mem_biUnion.mpr ⟨X,hX,hi⟩
    rwa [eq] at h
  let G := univ.image M
  let C : Finset (Finset (Fin m)) := insert univ G
  have gc : G.card = m := by simp [G,card_image_of_injective _ inj]
  have topNot : univ ∉ G := by
    intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact avoid i (eq.symm ▸ mem_univ i)
  have sub : C ⊆ F := by
    intro U hu
    rcases mem_insert.mp hu with rfl | h
    · exact ground
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact maximal i
  have cb : C.card = m+1 := by change (insert univ G).card = _; rw [card_insert_of_notMem topNot,gc]
  have enough : 2 ≤ n := by have := card_le_card sub; omega
  have other (z i : Fin m) (hz : freq F z = n) (diff : z ≠ i) : z ∈ M i := by
    by_contra missing
    have dominated : F.filter (z ∈ ·) ⊆ F.filter (i ∈ ·) := by
      intro X hX
      have ⟨hX,hzX⟩ := mem_filter.mp hX
      refine mem_filter.mpr ⟨hX,?_⟩
      by_contra hi
      exact missing (inside i X hX hi hzX)
    have equal := eq_of_subset_of_card_le dominated (show freq F i ≤ freq F z by rw [hz]; exact cap i)
    exact diff (sep equal)
  have cannotErase (i : Fin m) : ¬ IsUnionClosed (F.erase (M i)) := by
    intro eraseClosed
    let E := F.erase (M i)
    have Ecard : E.card = 2*n := by change (F.erase (M i)).card = _; rw [card_erase_of_mem (maximal i),count]; omega
    have Esub : E ⊆ F := erase_subset .. 
    have Eproper : E.card < F.card := by omega
    by_cases hi : freq F i = n
    · obtain ⟨U,hU,iu⟩ := active i
      obtain ⟨B,bF,ib,_,bc⟩ := basisBelow hc hU iu
      have diff : B ≠ M i := fun eq => avoid i (eq ▸ ib)
      have bE : B ∈ E := mem_erase.mpr ⟨diff,bF⟩
      let V := E.erase B
      have vc : IsUnionClosed V := by
        intro X hx Y hy
        have ⟨nx,hxE⟩ := mem_erase.mp hx
        have ⟨ny,hyE⟩ := mem_erase.mp hy
        have v1 := eraseClosed X hxE Y hyE
        have v2 := bc X (mem_erase.mpr ⟨nx,Esub hxE⟩) Y (mem_erase.mpr ⟨ny,Esub hyE⟩)
        exact mem_erase.mpr ⟨(mem_erase.mp v2).1,v1⟩
      have vcard : V.card = 2*n-1 := by change (E.erase B).card = _; rw [card_erase_of_mem bE,Ecard]
      have nt : V ≠ {∅} := by
        intro eq
        have : V.card = 1 := by rw [eq,card_singleton]
        omega
      obtain ⟨z,hz⟩ := minimal V ((erase_subset B E).trans Esub) (by omega) nt vc
      change V.card ≤ 2*freq V z at hz
      have vb : freq V z ≤ freq E z := freqMono (erase_subset ..) z
      have ef : freq E z ≤ freq F z := freqMono Esub z
      have zfull : freq F z = n := by have := cap z; omega
      by_cases iz : z = i
      · subst z
        have h : freq V i = freq E i-1 := freqErase E bE ib
        omega
      · have h : freq E z = freq F z-1 := freqErase F (maximal i) (other z i zfull iz)
        omega
    · have nt : E ≠ {∅} := by
        intro eq
        have : E.card = 1 := by rw [eq,card_singleton]
        omega
      obtain ⟨z,hz⟩ := minimal E Esub Eproper nt eraseClosed
      change E.card ≤ 2*freq E z at hz
      have ef : freq E z ≤ freq F z := freqMono Esub z
      have zfull : freq F z = n := by have := cap z; omega
      have diff : z ≠ i := fun eq => hi (eq ▸ zfull)
      have h : freq E z = freq F z-1 := freqErase F (maximal i) (other z i zfull diff)
      omega
  let D := F \ C
  obtain ⟨y,_,highest⟩ := univ.exists_max_image (freq D) (show (univ : Finset (Fin m)).Nonempty from ⟨⟨0,by omega⟩,mem_univ _⟩)
  have alldiff (i : Fin m) (diff : y ≠ i) : y ∈ M i := by
    by_contra absent
    have dom (X : Finset (Fin m)) (hX : X ∈ F) (hy : y ∈ X) : i ∈ X := by
      by_contra hi
      exact absent (inside i X hX hi hy)
    have strictCol : ∃ U ∈ F, i ∈ U ∧ y ∉ U := by
      by_contra! no
      apply diff
      apply sep
      ext U
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1,dom U h.1 h.2⟩,fun h => ⟨h.1,no U h.1 h.2⟩⟩
    obtain ⟨U,hU,iu,ny⟩ := strictCol
    obtain ⟨B,bF,ib,bu,bc⟩ := basisBelow hc hU iu
    have yb : y ∉ B := fun hy => ny (bu hy)
    have bd : B ∈ D := by
      apply mem_sdiff.mpr
      refine ⟨bF,?_⟩
      intro h
      rcases mem_insert.mp h with eq | hG
      · exact yb (eq.symm ▸ mem_univ y)
      · obtain ⟨j,_,eq⟩ := mem_image.mp hG
        exact cannotErase j (eq.symm ▸ bc)
    have inc : D.filter (y ∈ ·) ⊆ D.filter (i ∈ ·) := by
      intro X hX
      obtain ⟨hD,hy⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨hD,dom X (mem_sdiff.mp hD).1 hy⟩
    have same := eq_of_subset_of_card_le inc (highest i (mem_univ _))
    have h : B ∈ D.filter (y ∈ ·) := same.symm ▸ (mem_filter.mpr ⟨bd,ib⟩ : B ∈ D.filter (i ∈ ·))
    exact yb (mem_filter.mp h).2
  have counted : m ≤ freq C y := by
    let J := (univ.erase y).image M
    have jsub : J ⊆ G := image_subset_image (erase_subset ..)
    have jcount : J.card = m-1 := by
      change ((univ.erase y).image M).card = _
      rw [card_image_of_injective _ inj,card_erase_of_mem (mem_univ y),card_univ,Fintype.card_fin]
    have cov : insert univ J ⊆ C.filter (y ∈ ·) := by
      intro X hX
      rcases mem_insert.mp hX with rfl | hj
      · exact mem_filter.mpr ⟨mem_insert_self ..,mem_univ _⟩
      · obtain ⟨i,hi,eq⟩ := mem_image.mp hj
        exact mem_filter.mpr ⟨mem_insert_of_mem (jsub hj),eq ▸ alldiff i (mem_erase.mp hi).1.symm⟩
    have hcard := card_le_card cov
    have nj : univ ∉ J := fun h => topNot (jsub h)
    rw [card_insert_of_notMem nj,jcount] at hcard
    change m ≤ (C.filter (y ∈ ·)).card
    omega
  have decomposition : freq D y + freq C y = freq F y := by
    have eq : D.filter (y ∈ ·) = (F.filter (y ∈ ·)) \ (C.filter (y ∈ ·)) := by
      ext; simp [D]; tauto
    exact (congrArg (· + freq C y) (congrArg Finset.card eq)).trans
      (card_sdiff_add_card_eq_card (filter_subset_filter _ sub))
  have bound := cap y
  obtain ⟨x,hx⟩ := heavy
  refine ⟨x,hx,C,sub,by omega,?_,?_⟩
  · have single : (F.filter (x ∉ ·)) ∩ C ⊆ {M x} := by
      intro X hX
      obtain ⟨hno,hC⟩ := mem_inter.mp hX
      have miss := (mem_filter.mp hno).2
      rcases mem_insert.mp hC with rfl | hG
      · exact (miss (mem_univ _)).elim
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hG
        by_cases eq : x = i
        · simp [eq]
        · exact (miss (other x i hx eq)).elim
    simpa using card_le_card single
  · intro z
    have h := highest z (mem_univ _)
    change freq D z ≤ n-m
    omega

end OMA.UnionClosed50Structure



namespace OMA.Twelve
open Finset UnionClosed
open scoped Classical
def H1:Prop:=∀ F:Finset (Finset (Fin 12)),IsUnionClosed F->∅∈F->univ∈F->
 (∃ S∈F,S.card=3)->(∀ S∈F,S.Nonempty->3≤ S.card)->
 ∃ w:Fin 12->ℕ,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i)
def H2:Prop:=∀ F:Finset (Finset (Fin 12)),IsUnionClosed F->∅∈F->univ∈F->
 (∃ S∈F,S.card=4)->(∀ S∈F,S.Nonempty->4≤ S.card)->
 ∃ w:Fin 12->ℕ,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i)
def H3:Prop:=∀ F:Finset (Finset (Fin 12)),IsUnionClosed F->∅∈F->univ∈F->
 (∃ S∈F,∃ T∈F,S≠T∧S.card=5∧T.card=5)->(∀ S∈F,S.Nonempty->5≤ S.card)->
 ∃ w:Fin 12->ℕ,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i)
lemma incidence (F:Finset (Finset (Fin 12))) (w:Fin 12->ℕ):
 (∑ S∈F,∑ i∈S,w i)=∑ i,w i*(F.filter (i∈·)).card:=by
 calc
  _=∑ S∈F,∑ i:Fin 12,if i∈S then w i else 0:=by simp
  _=∑ i:Fin 12,∑ S∈F,if i∈S then w i else 0:=sum_comm
  _=_:=by
   apply sum_congr rfl;intro i _;rw[←sum_filter];simp[Nat.mul_comm]
lemma witness (F:Finset (Finset (Fin 12))) (w:Fin 12->ℕ) (wp:0 < ∑ i,w i)
 (hw:F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i)):
 ∃ i,F.card≤ 2*(F.filter (i∈·)).card:=by
 by_contra! fail;have h:=sum_le_sum (s:=univ) (fun (i:Fin 12) _=>
  Nat.mul_le_mul_left (w i) (show 2*(F.filter (i∈·)).card+1≤ F.card from fail i))
 simp only[mul_add,mul_one,sum_add_distrib,←sum_mul] at h;rw[incidence] at hw;have v0:(∑ i,w i*(2*(F.filter (i∈·)).card))=
  2*(∑ i,w i*(F.filter (i∈·)).card):=by rw[mul_sum];apply sum_congr rfl;intros;ring
 rw[v0,mul_comm (∑ i,w i) F.card] at h;omega
lemma small_member (F:Finset (Finset (Fin 12))) (closed:IsUnionClosed F)
 (a b:Fin 12) (pair:{a,b}∈F):∃ i,F.card≤ 2*(F.filter (i∈·)).card:=by
 let A:=F.filter (a∈·);let B:=F.filter (b∈·);let none:=F \ (A∪B)
 have v0 {X:Finset (Fin 12)} (hX:X∈none):X∈F∧a∉X∧b∉X:=by
  have h:=mem_sdiff.mp hX;simpa[A,B,h.1] using h
 have inj:none.card≤ (A∩B).card:=by
  apply card_le_card_of_injOn (fun X=>X∪{a,b})
  · intro X hX;obtain ⟨xf,_,_⟩:=v0 hX;have u:=closed _ xf _ pair;exact mem_inter.mpr ⟨mem_filter.mpr ⟨u,by simp⟩,mem_filter.mpr ⟨u,by simp⟩⟩
  · intro X hX Y hY eq
    have x:=v0 hX;have y:=v0 hY;ext i;by_cases ia:i=a
    · simp[ia,x.2.1,y.2.1]
    by_cases ib:i=b
    · simp[ib,x.2.2,y.2.2]
    simpa[ia,ib] using Finset.ext_iff.mp eq i
 have sub:A∪B⊆F:=union_subset (filter_subset _ _) (filter_subset _ _);have v1:=card_sdiff_add_card_eq_card sub;have overlap:=card_union_add_card_inter A B;change none.card+(A∪B).card=F.card at v1;by_cases h:F.card≤ 2*A.card
 · exact ⟨a,h⟩
 · exact ⟨b,by change F.card≤ 2*B.card;omega⟩
lemma large_members (F:Finset (Finset (Fin 12))) (empty:∅∈F) (full:univ∈F)
 (hl:∀ S∈F,S.Nonempty->6≤ S.card):∃ i,F.card≤ 2*(F.filter (i∈·)).card:=by
 let M:=(F.erase ∅).erase univ;have ef:(univ:Finset (Fin 12))≠∅:=univ_nonempty.ne_empty;have nu:univ∉M:=notMem_erase _ _;have ne:∅∉M:=fun h=>(notMem_erase ∅ F) (mem_of_mem_erase h)
 have v0:F=insert ∅ (insert univ M):=by
  dsimp[M];rw[insert_erase (mem_erase.mpr ⟨ef,full⟩),insert_erase empty]
 have sum:6*M.card≤ ∑ S∈M,S.card:=by
  have h:=sum_le_sum (s:=M) (f:=fun _=>6) (g:=Finset.card) (fun S hS=>
   hl S (mem_of_mem_erase (mem_of_mem_erase hS)) (nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_of_mem_erase hS)).1))
  simpa[Nat.mul_comm] using h
 apply witness F (fun _=>1) (by simp);simp only[sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin,mul_one]
 have n0:(∅:Finset (Fin 12))∉insert univ M:=by simp[ef.symm,ne]
 rw[v0,card_insert_of_notMem n0,card_insert_of_notMem nu,sum_insert n0,sum_insert nu];simp only[card_empty,card_univ,Fintype.card_fin,zero_add];omega
lemma unique_five (F:Finset (Finset (Fin 12))) (closed:IsUnionClosed F)
 (empty:∅∈F) (full:univ∈F) (low:∀ X∈F,X.Nonempty->5≤ X.card)
 (S:Finset (Fin 12)) (sf:S∈F) (sc:S.card=5)
 (only:∀ X∈F,X.card=5->X=S):∃ i,F.card≤ 2*(F.filter (i∈·)).card:=by
 have se:S≠∅:=by intro h;simp[h] at sc
 have su:S≠univ:=by intro h;simp[h] at sc
 have ue:(univ:Finset (Fin 12))≠∅:=univ_nonempty.ne_empty;by_cases big:∃ Y∈F,Y≠univ∧7≤Y.card
 · obtain ⟨Y,yf,yu,yc⟩:=big
   have ye:Y≠∅:=by intro e;simp[e] at yc
   have ys:Y≠S:=by intro e;rw[e,sc] at yc;omega
   let P:=(((F.erase ∅).erase univ).erase S).erase Y;have sm:S∈(F.erase ∅).erase univ:=mem_erase.mpr ⟨su,mem_erase.mpr ⟨se,sf⟩⟩;have ym:Y∈((F.erase ∅).erase univ).erase S:=mem_erase.mpr ⟨ys,mem_erase.mpr ⟨yu,mem_erase.mpr ⟨ye,yf⟩⟩⟩
   have allp:6*P.card≤ ∑ X∈P,X.card:=by
    have bound (X) (h:X∈P):6≤ X.card:=by
     simp only[P,mem_erase] at h;have l:=low X h.2.2.2.2 (nonempty_iff_ne_empty.mpr h.2.2.2.1);have ne:=h.2.1
     by_contra! no;exact ne (only X h.2.2.2.2 (by omega))
    have:=sum_le_sum (s:=P) (f:=fun _=>6) (g:=Finset.card) bound;simpa[Nat.mul_comm] using this
   have pe:∅∉P:=by simp[P]
   have pu:univ∉P:=by simp[P]
   have ps:S∉P:=by simp[P]
   have py:Y∉P:=notMem_erase _ _
   have split:F=insert ∅ (insert univ (insert S (insert Y P))):=by
    dsimp[P];rw[insert_erase ym,insert_erase sm,insert_erase (mem_erase.mpr ⟨ue,full⟩),insert_erase empty]
   apply witness F (fun _=>1) (by simp);simp only[sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin,mul_one];rw[split];simp[pe,pu,ps,py,se.symm,su.symm,ue.symm,ye.symm,yu.symm,ys.symm,sc];omega
 · have all (X) (hX:X∈F) (ne:X.Nonempty):S⊆X:=by
    by_cases whole:X=univ
    · simp[whole]
    by_cases five:X.card=5
    · rw[only X hX five]
    have c:=low X hX ne
    have upper:X.card<7:=by by_contra! no;exact big ⟨X,hX,whole,no⟩
    have six:X.card=6:=by omega
    by_contra no;have sub:X ⊂ X∪S:=Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,fun eq=>by
      have h:S⊆X∪S:=subset_union_right;rw[←eq] at h;exact no h⟩
    have high:=card_lt_card sub;have v2:=card_union_le X S
    have v1:X∪S≠univ:=by intro eq;rw[eq] at v2;simp[six,sc] at v2
    exact big ⟨X∪S,closed _ hX _ sf,v1,by omega⟩
   obtain ⟨i,hi⟩:=nonempty_iff_ne_empty.mpr se
   have v0:F.erase ∅⊆F.filter (i∈·):=by
    intro X hX;exact mem_filter.mpr ⟨mem_of_mem_erase hX,all X (mem_of_mem_erase hX) (nonempty_iff_ne_empty.mpr (mem_erase.mp hX).1) hi⟩
   have h:=card_le_card v0;have p:0 < (F.erase ∅).card:=card_pos.mpr ⟨S,mem_erase.mpr ⟨se,sf⟩⟩;have eq:=card_erase_add_one empty;exact ⟨i,by omega⟩
lemma twelve (h₃:H1) (h₄:H2) (h₅:H3) (F:Finset (Finset (Fin 12)))
 (closed:IsUnionClosed F) (empty:∅∈F) (full:univ∈F):∃ i,F.card≤ 2*(F.filter (i∈·)).card:=by
 by_cases small:∃ S∈F,S.Nonempty∧S.card≤ 2
 · obtain ⟨S,hS,ne,le⟩:=small
   by_cases one:S.card=1
   · obtain ⟨a,rfl⟩:=card_eq_one.mp one;exact small_member F closed a a (by simpa using hS)
   · obtain ⟨a,b,_,rfl⟩:=card_eq_two.mp (show S.card=2 by have:=card_pos.mpr ne;omega);exact small_member F closed a b hS
 have v2 (S) (hS:S∈F) (ne:S.Nonempty):3≤ S.card:=by
   by_contra! no;exact small ⟨S,hS,ne,by omega⟩
 have v0 (k:ℕ) (bound:∀ S∈F,S.Nonempty->k≤ S.card)
    (no:¬ ∃ S∈F,S.card=k) (S) (hS:S∈F) (hne:S.Nonempty):k+1≤ S.card:=by
   have:=bound S hS hne;have diff:S.card≠k:=fun eq=>no ⟨S,hS,eq⟩;omega
 by_cases three:∃ S∈F,S.card=3
 · obtain ⟨w,p,b⟩:=h₃ F closed empty full three v2;exact witness F w p b
 have v3:=v0 3 v2 three;by_cases four:∃ S∈F,S.card=4
 · obtain ⟨w,p,b⟩:=h₄ F closed empty full four v3;exact witness F w p b
 have v1:=v0 4 v3 four;by_cases five:∃ S∈F,S.card=5
 · obtain ⟨S,sf,sc⟩:=five
   by_cases another:∃ T∈F,T.card=5∧T≠S
   · obtain ⟨T,tf,tc,ts⟩:=another;obtain ⟨w,p,b⟩:=h₅ F closed empty full ⟨S,sf,T,tf,ts.symm,sc,tc⟩ v1;exact witness F w p b
   · exact unique_five F closed empty full v1 S sf sc (fun X hX c=>by
      by_contra h;exact another ⟨X,hX,c,h⟩)
 exact large_members F empty full (v0 5 v1 five)
lemma support_mem {α:Type*} [DecidableEq α] {F:Finset (Finset α)} (h:IsUnionClosed F)
 (e:∅∈F) (B:Finset (Finset α)) (sub:B⊆F):B.biUnion id∈F:=by
 induction B using Finset.induction_on with
 | empty=>simpa using e
 | @insert X B _ ih=>
  rw[biUnion_insert];exact h _ (sub (mem_insert_self ..)) _ (ih (fun _ hB=>sub (mem_insert_of_mem hB)))
lemma clones {α:Type*} [Fintype α] [DecidableEq α] (T:Finset α) (n:T.Nonempty)
 (bound:Fintype.card α≤ 12):∃ f:Fin 12->α,(∀ i,f i∈T)∧∀ t∈T,∃ i,f i=t:=by
 obtain ⟨z,hz⟩:=n;let e:=Fintype.equivFin ↥T
 have size:Fintype.card ↥T≤ 12:=by simpa using (T.card_le_univ.trans bound)
 let f (i:Fin 12):α:=if hi:i.val < Fintype.card ↥T then (e.symm ⟨i.val,hi⟩).val else z;refine ⟨f,?_,?_⟩
 · intro i;dsimp[f];split_ifs;exact Subtype.property _;exact hz
 · intro t ht;let j:=e ⟨t,ht⟩;refine ⟨⟨j.val,j.isLt.trans_le size⟩,?_⟩;change (if hi:j.val < Fintype.card ↥T then (e.symm ⟨j.val,hi⟩).val else z)=t;rw[dif_pos j.isLt];exact congrArg Subtype.val (e.symm_apply_apply ⟨t,ht⟩)
theorem main:H1->H2->H3->OMA.FamilyBound.H1:=by
 intro h₃ h₄ h₅ m hm bound A nontrivial closed;let:Nonempty (Fin m):=⟨⟨0,hm⟩⟩;have fbound:Fintype.card (Fin m)≤ 12:=by simpa using bound
 by_cases zero:A=∅
 · subst A;exact ⟨⟨0,hm⟩,by simp⟩
 have v3:∃ S∈A,S.Nonempty:=by
   by_contra! empty;apply nontrivial;apply (Finset.nonempty_iff_ne_empty.mpr zero).subset_singleton_iff.mp;intro S hS;exact mem_singleton.mpr (empty S hS)
 let F:=insert ∅ A
 have v1:IsUnionClosed F:=by
   intro X hx Y hy
   rcases mem_insert.mp hx with rfl|x<;>rcases mem_insert.mp hy with rfl|y
   · simp[F]
   · simpa[F] using (mem_insert_of_mem y:Y∈F)
   · simpa[F] using (mem_insert_of_mem x:X∈F)
   · exact mem_insert_of_mem (closed X x Y y)
 let T:=F.biUnion id;have en:∅∈F:=mem_insert_self ..;have top:T∈F:=support_mem v1 en F (by rfl);have sub (S:Finset (Fin m)) (hS:S∈F):S⊆T:=fun i hi=>mem_biUnion.mpr ⟨S,hS,hi⟩;obtain ⟨S,sA,t,ht⟩:=v3;obtain ⟨f,inside,surj⟩:=clones T ⟨t,sub S (mem_insert_of_mem sA) ht⟩ fbound;let v0 (S:Finset (Fin m)):=univ.filter (fun i:Fin 12=>f i∈S);let B:=F.image v0
 have v2 (S:Finset (Fin m)) (i:Fin 12):i∈v0 S↔f i∈S:=by simp[v0]
 have inj:Set.InjOn v0 (F:Set (Finset (Fin m))):=by
   intro X hx Y hy eq;ext i;by_cases ti:i∈T
   · obtain ⟨u,rfl⟩:=surj i ti;rw[←v2 X,←v2 Y,eq]
   · have nx:i∉X:=fun h=>ti (sub X hx h);have ny:i∉Y:=fun h=>ti (sub Y hy h);simp[nx,ny]
 have v4:IsUnionClosed B:=by
   intro U hu V hv;obtain ⟨X,hX,rfl⟩:=mem_image.mp hu;obtain ⟨Y,hY,rfl⟩:=mem_image.mp hv;refine mem_image.mpr ⟨X∪Y,v1 _ hX _ hY,?_⟩;ext i;simp[v0]
 have be:∅∈B:=mem_image.mpr ⟨∅,en,by simp[v0]⟩;have bt:univ∈B:=mem_image.mpr ⟨T,top,by ext i;simp[v0,inside]⟩;obtain ⟨i,hi⟩:=twelve h₃ h₄ h₅ B v4 be bt
 have v7:B.filter (i∈·)=(F.filter (f i∈·)).image v0:=by
   ext U;constructor
   · intro hU;obtain ⟨hU,u⟩:=mem_filter.mp hU;obtain ⟨X,hX,rfl⟩:=mem_image.mp hU;exact mem_image.mpr ⟨X,mem_filter.mpr ⟨hX,(v2 _ _).mp u⟩,rfl⟩
   · intro hU;obtain ⟨X,hX,rfl⟩:=mem_image.mp hU;exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hX).1,(v2 _ _).mpr (mem_filter.mp hX).2⟩
 have v6:F.filter (f i∈·)=A.filter (f i∈·):=by ext X;simp[F];aesop
 have bc:B.card=F.card:=card_image_of_injOn inj
 have fi:Set.InjOn v0 (↑(F.filter (f i∈·)):Set (Finset (Fin m))):=
   inj.mono (fun _ hs=>(mem_filter.mp hs).1)
 have v5:(B.filter (i∈·)).card=(A.filter (f i∈·)).card:=by rw[v7,card_image_of_injOn fi,v6]
 rw[bc,v5] at hi;exact ⟨f i,(card_le_card (subset_insert ∅ A)).trans hi⟩
end OMA.Twelve
namespace UC
open Finset
open List (not_mem_nil nodup_cons mem_append map_congr_left all_append nodup_nil mem_of_getElem? getD_eq_getElem?_getD getElem_mem mem_of_getElem contains_eq_mem getElem_map Perm Subperm)
open Bool (or_eq_false_iff eq_false_iff false_ne_true)
open Nat (shiftLeft shiftRight ble_eq beq_eq testBit_lor testBit_shiftRight testBit_shiftLeft testBit_two_pow bitwise_lt_two_pow eq_of_testBit_eq two_pow_pos zero_le shiftLeft_eq pow_le_pow_right lor_assoc testBit_succ beq ble land lor testBit_zero zero_testBit lor_comm shiftRight_eq_div_pow testBit_eq_false_of_lt pow_lt_pow_right mod_two_eq_zero_or_one mod_lt and_one_is_mod div_lt_of_lt_mul pow_one pow_add mul_le_mul_left testBit_land div_add_mod mul_le_mul_right)
open Option (getD_some isSome_iff_exists)
abbrev SS:=Finset (Finset (Fin 12))
abbrev SF:=Finset (Fin 12)
abbrev ff:=false
abbrev tt:=true
abbrev iUC {α:Type*} [DecidableEq α]:=@UnionClosed.IsUnionClosed α _
abbrev LN:=List Nat
abbrev LF:=List (Fin 12)
abbrev WF:=Fin 12->ℕ
lemma qF {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α}:a∈s.filter p↔a∈s∧p a:=Finset.mem_filter
lemma qC {α:Type*} {a b:α} {l:List α}:a∈b :: l↔a=b∨a∈l:=List.mem_cons
lemma qP {α:Type*} {s t:Finset α} {n:ℕ}:s∈t.powersetCard n↔s⊆t∧s.card=n:=Finset.mem_powersetCard
lemma qD {p:Prop} [Decidable p]:(decide p=true)=p:=decide_eq_true_eq
lemma qT {α:Type*} [DecidableEq α] {l:List α} (h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma qI {α β:Type*} [DecidableEq β] {f:α->β} {s:Finset α} {b:β}:b∈s.image f↔∃ a∈s,f a=b:=Finset.mem_image
lemma qL {α:Type*} {s t:Finset α} (h:s⊆t):s.card≤ t.card:=Finset.card_le_card h
lemma qU {α:Type*} [DecidableEq α] {s t:Finset α}:s⊆s∪t:=Finset.subset_union_left
lemma qUr {α:Type*} [DecidableEq α] {s t:Finset α}:t⊆s∪t:=Finset.subset_union_right
lemma qN {α:Type*} {l:List α}:l.Nodup↔Function.Injective (fun i:Fin l.length=>l[i.val]):=List.nodup_iff_injective_getElem
lemma qE {α:Type*} {l:List α} {p:α->Bool}:l.all p=true↔∀ x∈l,p x=true:=List.all_eq_true
lemma qM {α:Type*} [DecidableEq α] {a:α} {l:List α}:a∈l.toFinset↔a∈l:=List.mem_toFinset
lemma qA (a b:Bool):((a&&b)=true)=(a=true∧b=true):=Bool.and_eq_true a b
lemma qOr {a b:Bool}:((a||b)=true)=(a=true∨b=true):=Bool.or_eq_true a b
lemma qFl:(false=true)=False:=Bool.false_eq_true
lemma qS {α:Type*} {s t:Finset α} (h1:s⊆t) (h2:t.card≤ s.card):s=t:=Finset.eq_of_subset_of_card_le h1 h2
lemma qK {α β:Type*} [DecidableEq β] (s:Finset α) {f:α->β} (h:Function.Injective f):(s.image f).card=s.card:=Finset.card_image_of_injective s h
lemma qO {α:Type*} {a:α} (b:α) {l:List α} (h:a∈l):a∈b :: l:=List.mem_cons_of_mem b h
lemma qG {α:Type*} {a:α} {l:List α}:a∈a :: l:=List.mem_cons_self
lemma qB {α:Type*} {p:α->Bool} {a:α} {l:List α}:a∈l.filter p↔a∈l∧p a=true:=List.mem_filter
lemma qR {m n:ℕ}:m∈List.range n↔m < n:=List.mem_range
lemma qMr {m n:ℕ}:m∈Finset.range n↔m < n:=Finset.mem_range
lemma qSd {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s \ t↔a∈s∧a∉t:=Finset.mem_sdiff
lemma qY (n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma qW (a n:ℕ):a ^ (n+1)=a ^ n*a:=Nat.pow_succ a n
lemma qZ (n:ℕ):1*n=n:=Nat.one_mul n
lemma q0:((0:ℕ):ℤ)=0:=Nat.cast_zero
lemma q1:((1:ℕ):ℤ)=1:=Nat.cast_one
lemma qBi {α:Type*} [BEq α] [LawfulBEq α] {a b:α}:((a==b)=true)↔a=b:=beq_iff_eq
lemma qBs {α:Type*} [BEq α] [LawfulBEq α] (a:α):(a==a)=true:=beq_self_eq_true a
lemma qJ {α:Type*} {R:α->α->Prop} {a:α} {l:List α}:(a :: l).Pairwise R↔(∀ a'∈l,R a a')∧l.Pairwise R:=List.pairwise_cons
lemma qV {α:Type*} {l1 l2:List α}:(l1++l2).Nodup↔l1.Nodup∧l2.Nodup∧∀ a∈l1,∀ b∈l2,a≠b:=List.nodup_append
lemma qNt:(!true)=false:=Bool.not_true
lemma qNf:(!false)=true:=Bool.not_false
lemma q2 {n:ℕ} [n.AtLeastTwo]:((no_index (OfNat.ofNat n):ℕ):ℤ)=OfNat.ofNat n:=Nat.cast_ofNat
abbrev qEm:=@Finset.eq_empty_iff_forall_notMem
abbrev qCf:=@Fintype.card_fin
abbrev qPl:=@Nat.pow_le_pow_right
abbrev qEf:=@Bool.eq_false_iff
abbrev qSl:=@Nat.shiftLeft_eq
abbrev qSr:=@Nat.shiftRight_eq_div_pow
abbrev qCu:=@Finset.card_union_of_disjoint
abbrev qCa:=@Finset.card_union_add_card_inter
abbrev qNe:=@Finset.nonempty_iff_ne_empty
abbrev qLt:=@lt_of_lt_of_le
abbrev qNm:=@List.not_mem_nil
abbrev qCm:=@List.contains_eq_mem
abbrev qC1:=@Finset.card_eq_one
abbrev qMe:=@Finset.mem_of_mem_erase
abbrev qSu:=@Finset.sdiff_union_inter
abbrev qSg:=@Finset.sum_range_succ
abbrev qCp:=@Finset.card_powersetCard
abbrev qMs:=@Finset.mem_singleton_self
abbrev qUs:=@Finset.union_subset
abbrev qAm:=@Nat.and_two_pow_sub_one_eq_mod
abbrev qFs:=@Finset.filter_subset
abbrev q3:=@Finset.length_toList
abbrev q4:=@List.nodup_cons
abbrev q5:=@Nat.bitwise_lt_two_pow
abbrev q7:=@Finset.mem_powerset
abbrev q8:=@Nat.eq_of_testBit_eq
abbrev qa:=@Finset.card_eq_zero
abbrev qb:=@Finset.mem_singleton
abbrev qc:=@Option.isSome_iff_exists
abbrev qd:=@List.getElem_mem
abbrev qe:=@Finset.card_sdiff_of_subset
abbrev qf:=@Finset.singleton_subset_iff
abbrev qg:=@Nat.testBit_eq_false_of_lt
abbrev qh:=@Finset.sum_congr
abbrev qi:=@Finset.sdiff_eq_empty_iff_subset
abbrev qj:=@Finset.sum_fiberwise_of_maps_to
abbrev qk:=@Nat.testBit_two_pow
abbrev ql:=@List.getElem_map
abbrev qm:=@Nat.testBit_succ
abbrev qn:=@Nat.mod_two_eq_zero_or_one
abbrev qo:=@Finset.mem_insert
abbrev qp:=@Finset.mem_toList
abbrev qq:=@Finset.union_inter_distrib_right
abbrev qr:=@Finset.card_pos
abbrev qs:=@or_false
abbrev qt:=@Option.getD_some
abbrev qu:=@Finset.card_compl
abbrev qv:=@Finset.nodup_toList
abbrev qw:=@Finset.card_singleton
abbrev sl:=Nat.shiftLeft
abbrev sr:=Nat.shiftRight
def Z3L:LF->Nat->SF
 | [],_=>∅
 | a :: as,x=>if x % 2=1 then insert a (Z3L as (x/2)) else Z3L as (x/2)
def Z3k:∀ {r:Nat},(Fin r->Bool)->Nat
 | 0,_=>0
 | _+1,f=>(if f 0 then 1 else 0)+2*Z3k (fun i=>f i.succ)
noncomputable def Z3M (ms:LF) (A:SF):Nat:=
 Z3k (fun i:Fin ms.length=>decide (ms.get i∈A))
def Z5o:Nat->Nat->Nat
 | 0,_=>0
 | n+1,x=>(x % 2)+Z5o n (x/2)
def Z5f:LN->Nat->Nat
 | [],_=>0
 | w :: ws,x=>(if x % 2=1 then w else 0)+Z5f ws (x/2)
def or7 (a b:Nat):Nat:=a|||b
def Z5p (a b:Nat):Nat:=a|||b
def bT (m u:Nat):Bool:=
 beq (m >>> u &&& 1) 1
def Z5r (_ a b:Nat):Nat:=a &&& b
def Z4X (_ a b:Nat):Nat:=a ^^^ (a &&& b)
lemma bTe (m u:Nat):bT m u=m.testBit u:=by
 dsimp[bT];rw[Nat.testBit,Nat.land_comm 1]
 cases h:(m >>> u &&& 1) with
 | zero=>rfl
 | succ k=>
  have hk:k=0:=by have:=Nat.and_lt_two_pow (m >>> u) (by omega:1 < 2 ^ 1);omega
  subst hk;simp
lemma ZF:∀ (u G a:Nat),G.testBit u=false->
 (G+2 ^ u).testBit a=(decide (a=u)||G.testBit a)
 | 0,G,a,hG=>by
  have hm:G % 2=0:=by
   rw[testBit_zero] at hG;cases h:G % 2 with
   | zero=>rfl
   | succ _=>
    have:G % 2=1:=by have:=mod_lt G (by omega:0 < 2);omega
    simp[this] at hG
  cases a with
  | zero=>simp[testBit_zero];omega
  | succ a=>
   simp only[qm,Nat.pow_zero]
   have v0:(G+1)/2=G/2:=by omega
   rw[v0];simp
 | u+1,G,a,hG=>by
  rw[qm] at hG;have ih:=ZF u (G/2);cases a with
  | zero=>
   simp only[testBit_zero,qW,qY _ 2]
   have:(G+2*2 ^ u)% 2=G % 2:=by omega
   simp[this]
  | succ a=>
   simp only[qm,qW,qY _ 2]
   have v0:(G+2*2 ^ u)/2=G/2+2 ^ u:=by omega
   rw[v0,ih (a:=a) hG];simp
lemma Z3m {a b:Nat} (_ha:a < 256) (_hb:b < 256):or7 a b=a|||b:=rfl
lemma Z1I {a b:Nat} (_ha:a < 4096) (_hb:b < 4096):Z5p a b=a|||b:=rfl
lemma Q1:∀ {r:Nat} (f:Fin r->Bool),Z3k f < 2 ^ r
 | 0,_=>by simp[Z3k]
 | n+1,f=>by
  have ih:=Q1 (fun i:Fin n=>f i.succ);dsimp[Z3k]
  split_ifs<;>simp[qW]<;>omega
lemma ZZ:∀ {r:Nat} (f:Fin r->Bool) (j:Fin r),
 (Z3k f).testBit j.val=f j
 | 0,_,j=>Fin.elim0 j
 | _+1,f,j=>by
  refine Fin.cases ?_ ?_ j
  · dsimp[Z3k]
    cases f 0<;>simp[testBit_zero]
  · intro i
    dsimp[Z3k];have ih:=ZZ (fun t=>f t.succ) i;cases h0:f 0
    · simp only[qFl,↓reduceIte];rw[qm,show (0+2*Z3k fun i=>f i.succ)/2=
       Z3k (fun i=>f i.succ) by omega]
      exact ih
    · simp only[↓reduceIte];rw[qm,show (1+2*Z3k fun i=>f i.succ)/2=
       Z3k (fun i=>f i.succ) by omega]
      exact ih
lemma Zt:∀ {r:Nat} (x:Nat),x < 2 ^ r->
 Z3k (fun i:Fin r=>x.testBit i.val)=x
 | 0,x,hx=>by simp at hx;simp[Z3k,hx]
 | n+1,x,hx=>by
  have v2:x/2 < 2 ^ n:=by
   rw[qW,qY] at hx;exact div_lt_of_lt_mul hx
  have ih:=Zt (x/2) v2;have v1:(fun i:Fin n=>x.testBit (i.val+1))=
   (fun i:Fin n=>(x/2).testBit i.val):=by
   funext i;exact qm x i.val
  have v0:Z3k (fun i:Fin n=>x.testBit (i.val+1))=x/2:=by rw[v1,ih]
  have hd:Z3k (fun i:Fin (n+1)=>x.testBit i.val)=
   (if x.testBit 0 then 1 else 0)+
    2*Z3k (fun i:Fin n=>x.testBit (i.val+1)):=rfl
  rw[hd,v0,testBit_zero];cases qn x with
  | inl h=>simp[h];omega
  | inr h=>simp[h];omega
lemma Yg:∀ (ms:LF) (x:Nat),Z3L ms x⊆ms.toFinset
 | [],_=>by simp[Z3L]
 | a :: as,x=>by
  intro b hb;dsimp[Z3L] at hb;split_ifs at hb
  · rcases qo.mp hb with rfl|hb'
    · exact qM.mpr qG
    · exact qM.mpr (qO a (qM.mp (Yg as (x/2) hb')))
  · exact qM.mpr (qO a (qM.mp (Yg as (x/2) hb)))
lemma Y8:∀ (ms:LF) (x:Nat) (b:Fin 12),
 b∈Z3L ms x↔∃ i:Fin ms.length,x.testBit i.val=true∧ms.get i=b
 | [],_,b=>by simp[Z3L]
 | a :: as,x,b=>by
  dsimp[Z3L]
  have hbit0:x.testBit 0=true↔x % 2=1:=by
   rw[testBit_zero];cases qn x with
   | inl h=>simp[h]
   | inr h=>simp[h]
  constructor
  · intro hb
    split_ifs at hb with hx
    · rcases qo.mp hb with rfl|hb'
      · exact ⟨⟨0,by simp⟩,hbit0.mpr hx,rfl⟩
      · obtain ⟨i,hi,heq⟩:=(Y8 as (x/2) b).mp hb';exact ⟨i.succ,(qm x i.val).symm ▸ hi,heq⟩
    · obtain ⟨i,hi,heq⟩:=(Y8 as (x/2) b).mp hb;exact ⟨i.succ,(qm x i.val).symm ▸ hi,heq⟩
  · rintro ⟨i,hi,rfl⟩
    refine Fin.cases ?_ ?_ i hi
    · intro h0;have hx:x % 2=1:=hbit0.mp h0;simp[hx]
    · intro j hj
      have v1:(x/2).testBit j.val=true:=(qm x j.val)▸ hj;have v0:as.get j∈Z3L as (x/2):=
       (Y8 as (x/2) (as.get j)).mpr ⟨j,v1,rfl⟩
      split_ifs
      · exact mem_insert_of_mem v0
      · exact v0
lemma Y9 (ms:LF) (hn:ms.Nodup) (x:Nat) (i:Fin ms.length):
 ms.get i∈Z3L ms x↔x.testBit i.val=true:=by
 rw[Y8];constructor
 · rintro ⟨j,hj,heq⟩
   have v0:j=i:=hn.get_inj_iff.mp heq;rwa[← v0]
 · intro hi;exact ⟨i,hi,rfl⟩
lemma ZH (ms:LF) (hn:ms.Nodup) {A:SF}
 (hA:A⊆ms.toFinset):Z3L ms (Z3M ms A)=A:=by
 ext a;constructor
 · intro ha;obtain ⟨i,hi,rfl⟩:=(Y8 ms _ a).mp ha;dsimp[Z3M] at hi;rw[ZZ] at hi;exact of_decide_eq_true hi
 · intro ha;have v0:a∈ms:=qM.mp (hA ha);obtain ⟨i,rfl⟩:=List.mem_iff_get.mp v0;rw[Y9 ms hn];dsimp[Z3M];rw[ZZ];exact decide_eq_true ha
lemma VK (ms:LF) (A:SF):
 Z3M ms A < 2 ^ ms.length:=
 Q1 _
lemma ZI (ms:LF) (hn:ms.Nodup) {x:Nat} (hx:x < 2 ^ ms.length):
 Z3M ms (Z3L ms x)=x:=by
 have v0:(fun i:Fin ms.length=>decide (ms.get i∈Z3L ms x))=
  (fun i:Fin ms.length=>x.testBit i.val):=by
  funext i;cases hb:x.testBit i.val
  · rw[decide_eq_false (mt (Y9 ms hn x i).mp (by simp[hb]))]
  · rw[decide_eq_true ((Y9 ms hn x i).mpr hb)]
 simpa[Z3M,List.get_eq_getElem] using congrArg Z3k v0|>.trans (Zt x hx)
lemma Q2 (ms:LF) (hn:ms.Nodup) {x y:Nat}
 (hx:x < 2 ^ ms.length) (hy:y < 2 ^ ms.length):
 Z3L ms x=Z3L ms y->x=y:=by
 intro h;have:=congrArg (Z3M ms) h;rwa[ZI ms hn hx,ZI ms hn hy] at this
lemma Q3 (ms:LF) (x y:Nat):
 Z3L ms (x|||y)=Z3L ms x∪Z3L ms y:=by
 ext a;simp only[mem_union,Y8,Nat.testBit_or,qOr];constructor
 · rintro ⟨i,hi|hi,rfl⟩
   · left;exact ⟨i,hi,rfl⟩
   · right;exact ⟨i,hi,rfl⟩
 · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
   · exact ⟨i,Or.inl hi,rfl⟩
   · exact ⟨i,Or.inr hi,rfl⟩
lemma Xr (ms:LF):Z3L ms 0=∅:=by ext a;simp[Y8]
lemma Xs:∀ (ms:LF),ms.Nodup->∀ (x:Nat),
 (Z3L ms x).card=Z5o ms.length x
 | [],_,_=>by simp[Z3L,Z5o]
 | a :: as,hn,x=>by
  rw[q4] at hn;have ih:=Xs as hn.2 (x/2);have v0:a∉Z3L as (x/2):=fun h=>
   hn.1 (qM.mp (Yg as (x/2) h))
  dsimp[Z3L,Z5o]
  split_ifs with hx
  · rw[card_insert_of_notMem v0,ih,hx];omega
  · have h0:x % 2=0:=by omega
    rw[ih,h0,zero_add]
lemma Q4 (wf:WF):∀ (ms:LF),ms.Nodup->∀ (x:Nat),
 (∑ i∈Z3L ms x,wf i)=Z5f (ms.map wf) x:=by
 intro ms hn;induction ms with
 | nil=>intro x;simp[Z3L,Z5f]
 | cons a as ih=>
  intro x;rw[q4] at hn;have v0:a∉Z3L as (x/2):=fun h=>
   hn.1 (qM.mp (Yg as (x/2) h))
  dsimp[Z3L]
  split_ifs with hx
  · rw[sum_insert v0,ih hn.2 (x/2)];simp[Z5f,hx]
  · simp[Z5f,hx,ih hn.2 (x/2)]
def Q5 (fuel t:Nat):Nat:=
 match fuel with
 | 0=>0
 | fuel+1=>if beq t 0 then 0 else 1+Q5 fuel (sr t 1)
def Z3n (n:Nat):Nat:=
 if n≤ 1 then 1 else Q5 16 (n-1)
def Z1J:LN->Nat->Nat
 | [],_=>0
 | i :: is,g=>(if g % 2=1 then 2 ^ i else 0)|||Z1J is (g/2)
def Z3o:LN->Nat->Nat
 | _,0=>0
 | [],_=>0
 | p :: ps,g=>
  let rest:=Z3o ps (sr g 1)
  match land g 1 with
  | 0=>rest
  | _+1=>p+rest
lemma Z3o_eq_orig:∀ (ps:LN) (g:Nat),
 Z3o ps g=match ps with|[]=>0|p :: ps'=>(if g % 2==1 then p else 0)+Z3o ps' (g/2)
 | [],0=>rfl
 | [],g+1=>rfl
 | p :: ps,0=>by simp[Z3o]
 | p :: ps,g+1=>by
  change (let rest:=Z3o ps ((g+1)>>> 1)
   match (g+1)&&& 1 with|0=>rest|_ + 1=>p+rest)=_
  rw[qSr,pow_one,and_one_is_mod]
  cases h:(g+1)% 2 with
  | zero=>simp
  | succ k=>
   have hk:k=0:=by have:=mod_lt (g+1) (by omega:0 < 2);omega
   subst hk;simp
def bO:Nat->Nat->Nat->LN
 | 0,_,_=>[]
 | _+1,_,0=>[]
 | fuel+1,i,m+1=>if beq (land (m+1) 1) 1 then i :: bO fuel (i+1) (sr (m+1) 1) else bO fuel (i+1) (sr (m+1) 1)
def Z1K (n m:Nat):LN:=bO n 0 m
lemma Z8:∀ (is:LN) (x a:Nat),
 (Z1J is x).testBit a=true->a∈is
 | [],_,a,ha=>by simp[Z1J] at ha
 | i :: is,x,a,ha=>by
  dsimp[Z1J] at ha;rw[Nat.testBit_or,qOr] at ha;rcases ha with h1|h2
  · split_ifs at h1
    · rw[qk] at h1;exact (of_decide_eq_true h1)▸ qG
    · simp at h1
  · exact qO i (Z8 is (x/2) a h2)
lemma Z3:∀ (is:LN),is.Nodup->∀ (x:Nat),
 Z3o (is.map (fun i=>2 ^ i)) x=Z1J is x
 | [],_,x=>by rw[List.map_nil,Z3o_eq_orig];simp[Z1J]
 | i :: is,hnd,x=>by
  rw[q4] at hnd;have ih:=Z3 is hnd.2 (x/2);rw[List.map_cons,Z3o_eq_orig];dsimp[Z1J];rw[ih];by_cases hm:x % 2=1
  · simp only[hm,qBs,↓reduceIte]
    have v0:(Z1J is (x/2)).testBit i=false:=by
     cases htb:(Z1J is (x/2)).testBit i
     · rfl
     · exact False.elim (hnd.1 (Z8 is (x/2) i htb))
    rw[Nat.add_comm];apply q8;intro a;rw[ZF i _ a v0,Nat.testBit_or,qk];simp[eq_comm]
  · simp[hm,beq_false_of_ne hm]
lemma Q6 (f:Fin 12->Fin 12):∀ (ms:LF) (x:Nat),
 Z3L (ms.map f) x=(Z3L ms x).image f
 | [],_=>by simp[Z3L]
 | a :: as,x=>by
  rw[List.map_cons];dsimp[Z3L];split_ifs
  · rw[image_insert,Q6 f as (x/2)]
  · exact Q6 f as (x/2)
lemma Xu (ms:LF) {i:Nat} (hi:i < ms.length):
 Z3L ms (2 ^ i)={ms.get ⟨i,hi⟩}:=by
 ext a;rw[Y8,qb];constructor
 · rintro ⟨j,hj,rfl⟩
   rw[qk] at hj;have v1:i=j.val:=of_decide_eq_true hj;have v0:(⟨i,hi⟩:Fin ms.length)=j:=Fin.ext v1;rw[← v0]
 · intro ha;subst ha;refine ⟨⟨i,hi⟩,?_,rfl⟩;simp
lemma Zu (ms:LF):
 ∀ (idxs:LN),(∀ i∈idxs,i < ms.length)->∀ (g:Nat),
  Z3L (idxs.map (fun i=>ms.getD i 0)) g=Z3L ms (Z1J idxs g)
 | [],_,g=>by simp[Z3L,Z1J,Xr]
 | i :: is,hlt,g=>by
  have hi:i < ms.length:=hlt i qG;have v1:∀ j∈is,j < ms.length:=fun j hj=>hlt j (qO i hj);have ih:=Zu ms is v1 (g/2)
  have v0:ms.getD i 0=ms.get ⟨i,hi⟩:=by simp[getD_eq_getElem?_getD,hi]
  rw[List.map_cons];dsimp[Z3L,Z1J];rw[Q3,← ih]
  split_ifs with hg
  · rw[v0,Xu ms hi,insert_eq]
  · rw[Xr,empty_union]
lemma Z_ (ms ks:LF):∀ (g:Nat),g < 2 ^ ms.length->
 Z3L (ms++ks) g=Z3L ms g
 | g,hg=>by
  induction ms generalizing g with
  | nil=>simp at hg;subst hg;simp[Xr]
  | cons a as ih=>
   have v0:g/2 < 2 ^ as.length:=by
    dsimp at hg;rw[qW,qY] at hg;exact div_lt_of_lt_mul hg
   dsimp only[List.cons_append,Z3L];split_ifs
   · rw[ih (g/2) v0]
   · exact ih (g/2) v0
lemma Yh (ms ks:LF) (x:Nat):
 Z3L (ms++ks) x=Z3L ms x∪Z3L ks (x/2 ^ ms.length):=by
 induction ms generalizing x with
 | nil=>simp[Z3L]
 | cons a as ih=>
  dsimp only[List.cons_append,Z3L]
  have v0:x/2/2 ^ as.length=x/2 ^ (as.length+1):=by rw[Nat.div_div_eq_div_mul,qY,← qW]
  split_ifs
  · rw[ih (x/2),v0,insert_union,List.length_cons]
  · rw[ih (x/2),v0,List.length_cons]
lemma Xv (ks:LF):
 Z3L ks (2 ^ ks.length-1)=ks.toFinset:=by
 induction ks with
 | nil=>simp[Z3L]
 | cons a as ih=>
  have hp:1≤ 2 ^ as.length:=Nat.one_le_pow _ _ (by omega)
  have v1:(2 ^ (as.length+1)-1)% 2=1:=by
   rw[qW,qY];omega
  have v0:(2 ^ (as.length+1)-1)/2=2 ^ as.length-1:=by
   rw[qW,qY];omega
  dsimp[Z3L];rw[if_pos v1,v0,ih,List.toFinset_cons]
lemma Z9:∀ (i n m x:Nat),i < n->
 (x+m*2 ^ n).testBit i=x.testBit i
 | 0,n+1,m,x,_=>by
  simp only[testBit_zero];rw[qW,← Nat.mul_assoc,Nat.add_mul_mod_self_right]
 | i+1,n+1,m,x,hi=>by
  rw[qm,qm];rw[qW,← Nat.mul_assoc,Nat.add_mul_div_right _ _ (by omega)];exact Z9 i n m (x/2) (by omega)
lemma Zv (ms ks:LF) {x:Nat} (hx:x < 2 ^ ms.length):
 Z3L (ms++ks) (x+(2 ^ ks.length-1)*2 ^ ms.length)=
  Z3L ms x∪ks.toFinset:=by
 rw[Yh]
 have h1:Z3L ms (x+(2 ^ ks.length-1)*2 ^ ms.length)=Z3L ms x:=by
  ext b;simp only[Y8]
  constructor<;>rintro ⟨i,hi,rfl⟩<;>refine ⟨i,?_,rfl⟩
  · rw[Z9 _ _ _ _ i.isLt] at hi;exact hi
  · rw[Z9 _ _ _ _ i.isLt];exact hi
 have h2:(x+(2 ^ ks.length-1)*2 ^ ms.length)/2 ^ ms.length=2 ^ ks.length-1:=by rw[Nat.add_mul_div_right _ _ (two_pow_pos _),Nat.div_eq_of_lt hx,zero_add]
 rw[h1,h2,Xv]
lemma ZJ {ms ks:LF} (hn:(ms++ks).Nodup) {x:Nat}
 (hx:x < 2 ^ ms.length):
 (Z3L (ms++ks) (x+(2 ^ ks.length-1)*2 ^ ms.length)).card=
  ks.length+(Z3L ms x).card:=by
 rw[Zv ms ks hx]
 have hd:Disjoint (Z3L ms x) ks.toFinset:=by
  rw[disjoint_left];intro a ham hak;have h1:a∈ms:=qM.mp (Yg ms x ham);have h2:a∈ks:=qM.mp hak;rw[qV] at hn;exact hn.2.2 a h1 a h2 rfl
 rw[qCu hd,qT (qV.mp hn).2.1,
  add_comm]
structure bS where
 words:LN
 w9:Nat
 l9:Nat
 cWd:Nat
 bLf:Nat
def bS.init:LN->bS
 | []=>⟨[],0,0,0,0⟩
 | w :: ws=>⟨ws,sr w 60,900,land w 0xfffffffffffffff,60⟩
def bS.rB1 (bs:bS):Nat × bS:=
 if ble 1 bs.bLf then
  (land bs.cWd 1,⟨bs.words,bs.w9,bs.l9,sr bs.cWd 1,bs.bLf-1⟩)
 else if ble 1 bs.l9 then
  let c:=land bs.w9 0xfffffffffffffff
  (land c 1,⟨bs.words,sr bs.w9 60,bs.l9-60,sr c 1,59⟩)
 else
  match bs.words with
  | w :: ws=>
   let c:=land w 0xfffffffffffffff
   (land c 1,⟨ws,sr w 60,900,sr c 1,59⟩)
  | []=>(0,⟨[],0,0,0,0⟩)
def bS.rB:Nat->bS->Nat × bS
 | 0,bs=>(0,bs)
 | n+1,bs=>
  let k:=n+1
  if ble k bs.bLf then
   let p:=sl 1 k
   (land bs.cWd (p-1),⟨bs.words,bs.w9,bs.l9,sr bs.cWd k,bs.bLf-k⟩)
  else
   let (b,bs1):=bs.rB1;let (rest,bs2):=rB n bs1
   (b+2*rest,bs2)
def Z3p:Nat->Nat->LN
 | 0,_=>[]
 | r+1,c=>(land c 7):: Z3p r (sr c 3)
def Z3N:LF->Fin 12->Option Nat
 | [],_=>none
 | m :: ms,a=>if a=m then some 0 else (Z3N ms a).map (·+1)
lemma Xw:∀ (ms:LF) (a:Fin 12),
 Z3N ms a=none↔a∉ms
 | [],_=>by simp[Z3N]
 | m :: ms,a=>by
  dsimp[Z3N]
  split_ifs with h
  · subst h;simp
  · simp[Xw ms a,h]
lemma Q7:∀ (ms:LF),ms.Nodup->∀ (i:Nat) (hi:i < ms.length),
 Z3N ms ms[i]=some i
 | [],_,_,hi=>by simp at hi
 | m :: ms,hn,0,_=>by simp[Z3N]
 | m :: ms,hn,i+1,hi=>by
  rw[q4] at hn;dsimp[Z3N]
  have v0:i < ms.length:=by simpa using hi
  have v1:ms[i]≠m:=fun h=>hn.1 (h ▸ qd v0);rw[if_neg v1,Q7 ms hn.2 i v0];rfl
def Z4r (ms:LF) (p:LN) (a:Fin 12):Fin 12:=
 match Z3N ms a with
 | none=>a
 | some i=>ms.getD (p.getD i 0) 0
def Z3O (r:Nat) (p:LN):Bool:=
 p.length==r&&p.Nodup&&p.all (· < r)
lemma Xx (ms:LF) (p:LN) {a:Fin 12} (ha:a∉ms):
 Z4r ms p a=a:=by
 rw[Z4r,(Xw ms a).mpr ha]
lemma Q8 (ms:LF) (hn:ms.Nodup) (p:LN)
 (hpLen:p.length=ms.length) (hpLt:∀ j∈p,j < ms.length)
 {a:Fin 12} (ha:a∈ms):
 ∃ i:Fin ms.length,ms[i.val]=a∧
  ∃ hpi:p.getD i.val 0 < ms.length,Z4r ms p a=ms[p.getD i.val 0]'hpi:=by
 obtain ⟨i,rfl⟩:=List.mem_iff_get.mp ha
 have hi:i.val < p.length:=by rw[hpLen];exact i.isLt
 have v2:p.getD i.val 0∈p:=by
  rw[getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,qt];exact qd hi
 have v0:p.getD i.val 0 < ms.length:=hpLt _ v2;refine ⟨i,rfl,v0,?_⟩;have v1:Z3N ms ms[i.val]=some i.val:=Q7 ms hn i.val i.isLt;simp only[Z4r,List.get_eq_getElem,v1];rw[getD_eq_getElem?_getD,List.getElem?_eq_getElem v0,qt]
lemma Z1L (ms:LF) (hn:ms.Nodup) (p:LN)
 (hnp:p.Nodup) (hpLen:p.length=ms.length) (hpLt:∀ j∈p,j < ms.length):
 Function.Injective (Z4r ms p):=by
 intro a b hab
 by_cases ha:a∈ms<;>by_cases hb:b∈ms
 · obtain ⟨ia,haeq,hpia,hea⟩:=Q8 ms hn p hpLen hpLt ha
   obtain ⟨ib,hbeq,hpib,heb⟩:=Q8 ms hn p hpLen hpLt hb;rw[hea,heb] at hab;have v0:p.getD ia.val 0=p.getD ib.val 0:=
    Fin.val_eq_of_eq ((qN.mp hn) (a₁:=⟨p.getD ia.val 0,hpia⟩)
     (a₂:=⟨p.getD ib.val 0,hpib⟩) hab)
   have v2:ia.val < p.length:=by rw[hpLen];exact ia.isLt
   have v1:ib.val < p.length:=by rw[hpLen];exact ib.isLt
   rw[getD_eq_getElem?_getD,List.getElem?_eq_getElem v2,qt,
    getD_eq_getElem?_getD,List.getElem?_eq_getElem v1,qt] at v0
   have v4:(⟨ia.val,v2⟩:Fin p.length)=⟨ib.val,v1⟩:=
    (qN.mp hnp) v0
   have v3:ia=ib:=Fin.ext (congrArg (Fin.val:Fin p.length->Nat) v4);subst v3;rw[← haeq,← hbeq]
 · obtain ⟨_,_,hpia,hea⟩:=Q8 ms hn p hpLen hpLt ha;rw[hea,Xx ms p hb] at hab;exact False.elim (hb (hab ▸ qd hpia))
 · obtain ⟨_,_,hpib,heb⟩:=Q8 ms hn p hpLen hpLt hb;rw[Xx ms p ha,heb] at hab;exact False.elim (ha (hab.symm ▸ qd hpib))
 · rw[Xx ms p ha,Xx ms p hb] at hab;exact hab
noncomputable def Z3P (ms:LF) (hn:ms.Nodup) (p:LN)
 (hv:Z3O ms.length p=true):Equiv.Perm (Fin 12):=
 have h1:p.length=ms.length:=by
  simp only[Z3O,qA,qBi] at hv;exact hv.1.1
 have h2:p.Nodup:=by
  simp only[Z3O,qA,qD] at hv;exact hv.1.2
 have h3:∀ j∈p,j < ms.length:=by
  simp only[Z3O,qA,qE,qD] at hv;exact hv.2
 Equiv.ofBijective (Z4r ms p)
  ((Fintype.bijective_iff_injective_and_card (Z4r ms p)).mpr
   ⟨Z1L ms hn p h2 h1 h3,rfl⟩)
lemma Q9 (ms:LF) (hn:ms.Nodup) (p:LN)
 (hv:Z3O ms.length p=true):
 ms.map (Z3P ms hn p hv)=p.map (fun j=>ms.getD j 0):=by
 have h1:p.length=ms.length:=by
  simp only[Z3O,qA,qBi] at hv;exact hv.1.1
 apply List.ext_getElem (by simp[h1]);intro k hk1 hk2
 have v1:k < ms.length:=by simpa using hk1
 have v2:k < p.length:=by simpa[h1] using hk1
 simp only[ql];have v0:Z3N ms ms[k]=some k:=Q7 ms hn k v1;change Z4r ms p ms[k]=ms.getD p[k] 0;simp[Z4r,v0,getD_eq_getElem?_getD,v2]
lemma ZK (ms:LF) (hn:ms.Nodup) (p:LN)
 (hv:Z3O ms.length p=true) (x:Nat):
 (Z3L ms x).image (Z3P ms hn p hv)=Z3L ms (Z1J p x):=by
 have h3:∀ j∈p,j < ms.length:=by
  simp only[Z3O,qA,qE,qD] at hv;exact hv.2
 rw[← Q6,Q9 ms hn p hv,Zu ms p h3]
lemma Ya (ms:LF) (hn:ms.Nodup) (p:LN)
 (hv:Z3O ms.length p=true) {a:Fin 12} (ha:a∉ms):
 Z3P ms hn p hv a=a:=
 Xx ms p ha
def Z3q (ws p:LN):Bool:=
 (List.range ws.length).all (fun i=>ws.getD i 0==ws.getD (p.getD i 0) 0)
lemma Yi (ms:LF) (hn:ms.Nodup) (wf:WF)
 (p:LN) (hv:Z3O ms.length p=true)
 (hw:Z3q (ms.map wf) p=true):
 ∀ a:Fin 12,wf (Z3P ms hn p hv a)=wf a:=by
 have h1:p.length=ms.length:=by
  simp only[Z3O,qA,qBi] at hv;exact hv.1.1
 have h3:∀ j∈p,j < ms.length:=by
  simp only[Z3O,qA,qE,qD] at hv;exact hv.2
 intro a;by_cases ha:a∈ms
 · obtain ⟨i,haeq,hpi,hea⟩:=Q8 ms hn p h1 h3 ha
   have v0:i.val < (ms.map wf).length:=by simp
   have v2:p.getD i.val 0 < (ms.map wf).length:=by simpa[getD_eq_getElem?_getD] using hpi
   simp only[Z3q,qE,qR,qBi] at hw;have v1:=hw i.val v0;rw[getD_eq_getElem?_getD,List.getElem?_eq_getElem v0,qt,
    getD_eq_getElem?_getD,List.getElem?_eq_getElem v2,qt,
    ql,ql] at v1
   have v3:Z3P ms hn p hv a=ms[p.getD i.val 0]'hpi:=hea;rw[v3,← haeq,v1]
 · rw[Ya ms hn p hv ha]
def Z4Y:Nat->Nat
 | 1=>5|2=>6|3=>6|4=>5|5=>6|6=>7|7=>6|8=>7
 | 9=>6|10=>7|11=>6|12=>6|13=>5|14=>7|16=>5|17=>6
 | 18=>4|20=>6|22=>5|24=>7|25=>3|26=>6|27=>6|28=>5
 | 29=>6|30=>5|31=>6|32=>4|_=>0
def Z3Q:Nat->LN
 | 1=>[7,11,23]|2=>[7,57,58,60]|3=>[7,15,23,56]|4=>[7,25]
 | 5=>[7,57,58]|6=>[7,15,23,39,71]|7=>[15,23,27,39,43,51]
 | 8=>[15,23,39,71]|9=>[7,15,23,39]|10=>[7,15,23,104]
 | 11=>[7,15,56]|12=>[15,23,39]|13=>[7,27,29]|14=>[7,121,122,124]
 | 16=>[15,23,27]|17=>[7,56]|18=>[7,11]|20=>[7,57]
 | 22=>[7,27]|24=>[7,120]|25=>[7]|26=>[15,23,47]
 | 27=>[15,31,47]|28=>[15,23]|29=>[31,47]|30=>[15,31]
 | 31=>[15,51]|32=>[15]|_=>[]
def Z5g (F:SS):Prop:=
 ∃ a∈F,∃ b∈F,∃ c∈F,a≠b∧a≠c∧b≠c∧
  a.card=3∧b.card=3∧c.card=3∧(a∪b∪c).card≤ 5
def Z5h (F:SS):Prop:=
 ∃ a∈F,∃ b∈F,∃ c∈F,∃ d∈F,
  a≠b∧a≠c∧a≠d∧b≠c∧b≠d∧c≠d∧
  a.card=3∧b.card=3∧c.card=3∧d.card=3∧(a∪b∪c∪d).card≤ 6
def Z5s (t:Nat) (F:SS):Prop:=
 Z4Y t≠0∧∃ ms:LF,ms.Nodup∧ms.length=Z4Y t∧
  ∀ g∈Z3Q t,Z3L ms g∈F
def Z3r (t:Nat) (F:SS):Prop:=
 if t=34 then Z5g F else if t=35 then Z5h F else Z5s t F
lemma Z1M (e:Equiv.Perm (Fin 12)) {F:SS}:
 Z5g (F.image (Finset.image e))->Z5g F:=by
 rintro ⟨a,ha,b,hb,c,hc,hab,hac,hbc,ha3,hb3,hc3,hu⟩;obtain ⟨a',ha',rfl⟩:=qI.mp ha;obtain ⟨b',hb',rfl⟩:=qI.mp hb;obtain ⟨c',hc',rfl⟩:=qI.mp hc;refine ⟨a',ha',b',hb',c',hc',fun h=>hab (by rw[h]),fun h=>hac (by rw[h]),
  fun h=>hbc (by rw[h]),?_,?_,?_,?_⟩
 · simpa[qK _ e.injective] using ha3
 · simpa[qK _ e.injective] using hb3
 · simpa[qK _ e.injective] using hc3
 · have v0:(a'.image e∪b'.image e∪c'.image e)=(a'∪b'∪c').image e:=by
    simp[image_union]
   rwa[v0,qK _ e.injective] at hu
lemma Z1N (e:Equiv.Perm (Fin 12)) {F:SS}:
 Z5h (F.image (Finset.image e))->Z5h F:=by
 rintro ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd,ha3,hb3,hc3,hd3,hu⟩;obtain ⟨a',ha',rfl⟩:=qI.mp ha;obtain ⟨b',hb',rfl⟩:=qI.mp hb;obtain ⟨c',hc',rfl⟩:=qI.mp hc;obtain ⟨d',hd',rfl⟩:=qI.mp hd;refine ⟨a',ha',b',hb',c',hc',d',hd',fun h=>hab (by rw[h]),fun h=>hac (by rw[h]),
  fun h=>had (by rw[h]),fun h=>hbc (by rw[h]),fun h=>hbd (by rw[h]),
  fun h=>hcd (by rw[h]),?_,?_,?_,?_,?_⟩
 · simpa[qK _ e.injective] using ha3
 · simpa[qK _ e.injective] using hb3
 · simpa[qK _ e.injective] using hc3
 · simpa[qK _ e.injective] using hd3
 · have v0:(a'.image e∪b'.image e∪c'.image e∪d'.image e)=(a'∪b'∪c'∪d').image e:=by
    simp[image_union]
   rwa[v0,qK _ e.injective] at hu
lemma Z3s (e:Equiv.Perm (Fin 12)) {t:Nat} {F:SS}:
 Z5s t (F.image (Finset.image e))->Z5s t F:=by
 rintro ⟨hrt,ms,hn,hlen,hg⟩;refine ⟨hrt,ms.map e.symm,hn.map e.symm.injective,by simpa using hlen,?_⟩;intro g hgg;obtain ⟨X,hXF,hXeq⟩:=qI.mp (hg g hgg);rw[Q6,← hXeq]
 have v0:(X.image e).image e.symm=X:=by ext x;simp
 rwa[v0]
lemma Yj (e:Equiv.Perm (Fin 12)) {t:Nat} {F:SS}:
 Z3r t (F.image (Finset.image e))->Z3r t F:=by
 dsimp[Z3r];split_ifs
 · exact Z1M e
 · exact Z1N e
 · exact Z3s e
def Z3R (n t:Nat) (ws:LN):LN:=
 let v0:=Z4X n;let v1:=Z5r n;let v2:=Z5p
 match t,ws with
 | 1,[w0,w1,w2]=>
  Z1K n (v1 w0 w1)++Z1K n (v0 w0 w1)++
   Z1K n (v0 w1 w0)++Z1K n (v0 w2 (v2 w0 w1))
 | 2,[w0,w1,w2,w3]=>
  Z1K n (v1 w0 w1)++Z1K n (v1 w0 w2)++
   Z1K n (v1 w0 w3)++Z1K n (v0 w1 w0)
 | 3,[w0,w1,w2,w3]=>
  let d1:=v0 w1 w0;let d2:=v0 w2 w0
  Z1K n w0++Z1K n d1++Z1K n d2++Z1K n (v0 w3 (v2 d1 d2))
 | 4,[w0,w1]=>
  let p:=v1 w0 w1
  Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 5,[w0,w1,w2]=>
  let p1:=v1 w0 w1;let p2:=v1 w0 w2
  Z1K n p1++Z1K n p2++Z1K n (v0 w0 (v2 p1 p2))++Z1K n (v0 w1 p1)
 | 6,[w0,w1,w2,w3,w4]=>
  Z1K n w0++Z1K n (v0 w1 w0)++Z1K n (v0 w2 w0)++
   Z1K n (v0 w3 w0)++Z1K n (v0 w4 w0)
 | 7,w0 :: w1 :: _=>
  let p:=v1 w0 w1;let u:=v2 w0 w1
  Z1K n p++Z1K n (v0 u p)
 | 8,[w0,w1,w2,w3]=>
  let tl:=v1 w0 w1
  Z1K n tl++Z1K n (v0 w0 tl)++Z1K n (v0 w1 tl)++
   Z1K n (v0 w2 tl)++Z1K n (v0 w3 tl)
 | 9,[w0,w1,w2,w3]=>Z1K n w0++Z1K n (v0 w1 w0)++Z1K n (v0 w2 w0)++Z1K n (v0 w3 w0)
 | 10,[w0,w1,w2,w3]=>
  let d1:=v0 w1 w0;let d2:=v0 w2 w0
  Z1K n w0++Z1K n d1++Z1K n d2++Z1K n (v0 w3 d1)
 | 11,[w0,w1,w2]=>
  let d:=v0 w1 w0
  Z1K n w0++Z1K n d++Z1K n (v0 w2 d)
 | 12,[w0,w1,w2]=>
  let tl:=v1 w0 w1
  Z1K n tl++Z1K n (v0 w0 tl)++Z1K n (v0 w1 tl)++Z1K n (v0 w2 tl)
 | 13,[w0,w1,w2]=>
  let p:=v1 (v1 w0 w1) w2
  Z1K n p++Z1K n (v0 (v1 w0 w1) p)++Z1K n (v0 (v1 w0 w2) p)++
   Z1K n (v0 w1 (v1 w0 w1))
 | 14,[w0,w1,w2,w3]=>
  Z1K n (v1 w0 w1)++Z1K n (v1 w0 w2)++Z1K n (v1 w0 w3)++
   Z1K n (v0 w1 w0)
 | 16,[w0,w1,w2]=>
  let u:=v2 w0 w1;let c:=v1 (v1 w0 w1) w2
  Z1K n c++Z1K n (v0 u w2)++Z1K n (v0 u w1)++Z1K n (v0 u w0)
 | 17,[w0,w1]=>Z1K n w0++Z1K n w1
 | 18,[w0,w1]=>let p:=v1 w0 w1;Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 20,[w0,w1]=>let p:=v1 w0 w1;Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 22,[w0,w1]=>let p:=v1 w0 w1;Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 24,[w0,w1]=>Z1K n w0++Z1K n w1
 | 25,[w0]=>Z1K n w0
 | 26,[w0,w1,w2]=>
  let p:=v1 w0 w1
  Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)++Z1K n (v0 w2 w0)
 | 27,[w0,w1,w2]=>Z1K n w0++Z1K n (v0 w1 w0)++Z1K n (v0 w2 w0)
 | 28,[w0,w1]=>let p:=v1 w0 w1;Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 29,[w0,w1]=>let p:=v1 w0 w1;Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 30,[w0,w1]=>Z1K n w0++Z1K n (v0 w1 w0)
 | 31,[w0,w1]=>let p:=v1 w0 w1;Z1K n p++Z1K n (v0 w0 p)++Z1K n (v0 w1 p)
 | 32,[w0]=>Z1K n w0
 | _,_=>[]
def Yk (n rj:Nat) (idxs ws gS:LN):Bool:=
 rj != 0&&idxs.length==rj&&idxs.Nodup&&idxs.all (· < n)&&
  gS.all (fun g=>ws.contains (Z1J idxs g))
def Z3t (r k:Nat) (gS Gs:LN) (idx:Nat):Option Nat:=
 if idx < gS.length then gS[idx]?
 else (Gs[idx-gS.length]?).map (fun a=>a+(2 ^ k-1)*2 ^ r)
def Z1O (r k:Nat) (gS Gs:LN):LN->Option (LN)
 | []=>some []
 | idx :: rest=>
  match Z3t r k gS Gs idx,Z1O r k gS Gs rest with
  | some w,some ws=>some (w :: ws)
  | _,_=>none
def VL (r k mS:Nat) (gS Gs:LN) (t:Nat) (wi:LN):Bool:=
 if t==0 then
  match wi with
  | [idx]=>
   if gS.length≤ idx then
    match Gs[idx-gS.length]? with
    | some a=>!(k==0&&a==0)&&k+Z5o r a < mS
    | none=>false
   else false
  | _=>false
 else
  match Z1O r k gS Gs wi with
  | none=>false
  | some ws=>
   let n:=r+k
   if t==34 then
    match ws with
    | [w0,w1,w2]=>
     w0 != w1&&w0 != w2&&w1 != w2&&
      Z5o n w0==3&&Z5o n w1==3&&Z5o n w2==3&&
      Z5o n (Z5p (Z5p w0 w1) w2)≤ 5
    | _=>false
   else if t==35 then
    match ws with
    | [w0,w1,w2,w3]=>
     w0 != w1&&w0 != w2&&w0 != w3&&w1 != w2&&w1 != w3&&w2 != w3&&
      Z5o n w0==3&&Z5o n w1==3&&Z5o n w2==3&&Z5o n w3==3&&
      Z5o n (Z5p (Z5p (Z5p w0 w1) w2) w3)≤ 6
    | _=>false
   else
    let v0:=Z3R n t ws
    Yk n (Z4Y t) v0 ws (Z3Q t)
lemma Yl {F:SS} {ms ks:LF}
 {gS Gs:LN}
 (hg_lt:∀ g∈gS,g < 2 ^ ms.length)
 (hgF:∀ g∈gS,Z3L ms g∈F)
 (hGs_lt:∀ a∈Gs,a < 2 ^ ms.length)
 (hGsF:∀ a∈Gs,Z3L ms a∪ks.toFinset∈F)
 {idx w:Nat} (hlook:Z3t ms.length ks.length gS Gs idx=some w):
 w < 2 ^ (ms++ks).length∧Z3L (ms++ks) w∈F:=by
 dsimp[Z3t] at hlook;have v5:1≤ 2 ^ ks.length:=Nat.one_le_pow _ _ (by omega)
 have v0:2 ^ (ms++ks).length=2 ^ ms.length*2 ^ ks.length:=by simp[pow_add]
 split_ifs at hlook with hlt
 · have hg:w∈gS:=by
    have v4:=qd hlt;rw[List.getElem?_eq_getElem hlt,Option.some.injEq] at hlook;exact hlook ▸ v4
   have v1:=hg_lt w hg
   have v2:2 ^ ms.length≤ 2 ^ (ms++ks).length:=by
    rw[v0];exact Nat.le_mul_of_pos_right _ v5
   refine ⟨qLt v1 v2,?_⟩;rw[Z_ ms ks w v1];exact hgF w hg
 · cases hG:Gs[idx-gS.length]? with
   | none=>simp[hG] at hlook
   | some a=>
    simp only[hG,Option.map_some,Option.some.injEq] at hlook;have ha:a∈Gs:=mem_of_getElem? hG;have v3:=hGs_lt a ha;rw[← hlook];refine ⟨?_,?_⟩
    · rw[v0];have h1:a+(2 ^ ks.length-1)*2 ^ ms.length <
       2 ^ ms.length+(2 ^ ks.length-1)*2 ^ ms.length:=by omega
      have h2:2 ^ ms.length+(2 ^ ks.length-1)*2 ^ ms.length=
       2 ^ ms.length*2 ^ ks.length:=by
       calc 2 ^ ms.length+(2 ^ ks.length-1)*2 ^ ms.length
        = 1*2 ^ ms.length+(2 ^ ks.length-1)*2 ^ ms.length:=by rw[qZ]
        _=(1+(2 ^ ks.length-1))*2 ^ ms.length:=by rw[← Nat.add_mul]
        _=2 ^ ks.length*2 ^ ms.length:=by rw[show 1+(2 ^ ks.length-1)=2 ^ ks.length by omega]
        _=2 ^ ms.length*2 ^ ks.length:=qY _ _
      omega
    · rw[Zv ms ks v3];exact hGsF a ha
lemma Yb {F:SS} {ms ks:LF}
 {gS Gs:LN}
 (hg_lt:∀ g∈gS,g < 2 ^ ms.length)
 (hgF:∀ g∈gS,Z3L ms g∈F)
 (hGs_lt:∀ a∈Gs,a < 2 ^ ms.length)
 (hGsF:∀ a∈Gs,Z3L ms a∪ks.toFinset∈F):
 ∀ {wi ws:LN},Z1O ms.length ks.length gS Gs wi=some ws->
  ∀ w∈ws,w < 2 ^ (ms++ks).length∧Z3L (ms++ks) w∈F
 | [],_,h=>by simp[Z1O] at h;subst h;intro w hw;simp at hw
 | idx :: rest,ws,h=>by
  dsimp[Z1O] at h;cases hl1:Z3t ms.length ks.length gS Gs idx with
  | none=>simp[hl1] at h
  | some w0=>
   cases hl2:Z1O ms.length ks.length gS Gs rest with
   | none=>simp[hl1,hl2] at h
   | some ws'=>
    simp only[hl1,hl2,Option.some.injEq] at h;subst h;intro w hw;rcases qC.mp hw with rfl|hw'
    · exact Yl hg_lt hgF hGs_lt hGsF hl1
    · exact Yb hg_lt hgF hGs_lt hGsF hl2 w hw'
lemma Zj {l:LF} (hn:l.Nodup):l.length≤ 12:=by have h1:=qT hn;have h2:l.toFinset.card≤ Fintype.card (Fin 12):=card_le_univ _;simpa using h1 ▸ h2
lemma Y0 {F:SS} {ms ks:LF}
 (hn:(ms++ks).Nodup) {gS Gs:LN} {mS t:Nat} {wi:LN}
 (hg_lt:∀ g∈gS,g < 2 ^ ms.length)
 (hgF:∀ g∈gS,Z3L ms g∈F)
 (hGs_lt:∀ a∈Gs,a < 2 ^ ms.length)
 (hGsF:∀ a∈Gs,Z3L ms a∪ks.toFinset∈F)
 (hlow:∀ X∈F,X.Nonempty->mS≤ X.card)
 (jA:VL ms.length ks.length mS gS Gs t wi=true):
 t≠0∧Z3r t F:=by
 have v7:ms.Nodup:=(qV.mp hn).1
 have v1:2 ^ (ms++ks).length≤ 4096:=by
  have hle:=Zj hn;simpa using qPl (by omega:0 < 2) hle
 by_cases ht0:t=0
 · subst ht0;exfalso;simp only[VL,qBs,↓reduceIte] at jA
   rcases wi with _|⟨idx,_|_⟩<;>simp at jA
   have ⟨_,jA'⟩:=jA;cases hG:Gs[idx-gS.length]? with
   | none=>simp[hG] at jA'
   | some a=>
    simp only[hG,qA,qOr,Bool.not_eq_true',
     beq_eq_false_iff_ne,ne_eq,qD] at jA'
    have ha:a∈Gs:=mem_of_getElem? hG;have v9:a < 2 ^ ms.length:=hGs_lt a ha;have hXF:Z3L ms a∪ks.toFinset∈F:=hGsF a ha
    have v8:(Z3L ms a∪ks.toFinset).card=ks.length+Z5o ms.length a:=by
     have:=ZJ hn v9;rw[Zv ms ks v9] at this;simpa[Xs ms v7 a] using this
    have hne:(Z3L ms a∪ks.toFinset).Nonempty:=by
     by_cases hk0:ks.length=0
     · have ha0:a≠0:=by
        rcases jA'.1 with h|h;exact False.elim (h hk0);exact h
       rw[← qr,v8,hk0,zero_add];rw[← Xs ms v7 a,qr,qNe];intro he;apply ha0;exact Q2 ms v7 v9 (two_pow_pos _) (he.trans (Xr ms).symm)
     · rw[← qr,v8];omega
    have hge:=hlow _ hXF hne;omega
 · refine ⟨ht0,?_⟩
   have htb:(t==0)=false:=beq_false_of_ne ht0;simp only[VL,htb,qFl,↓reduceIte] at jA;cases hlook:Z1O ms.length ks.length gS Gs wi with
   | none=>simp[hlook] at jA
   | some ws=>
    simp only[hlook] at jA;have hws:=Yb hg_lt hgF hGs_lt hGsF hlook;have v0:(ms++ks).length=ms.length+ks.length:=List.length_append;by_cases ht34:t=34
    · subst ht34;simp only[qBs,↓reduceIte] at jA
      rcases ws with _|⟨w0,_|⟨w1,_|⟨w2,_|_⟩⟩⟩<;>try (simp at jA;done)
      simp only[qA,bne_iff_ne,ne_eq,qBi,qD] at jA;have ⟨h0l,h0F⟩:=hws w0 (by simp);have ⟨h1l,h1F⟩:=hws w1 (by simp);have ⟨h2l,h2F⟩:=hws w2 (by simp);have v4:w0 < 4096:=qLt h0l v1;have v3:w1 < 4096:=qLt h1l v1;have v5:w2 < 4096:=qLt h2l v1;have v2:w0|||w1 < 4096:=q5 (n:=12) v4 v3
      have v6:Z5p (Z5p w0 w1) w2=w0|||w1|||w2:=by rw[Z1I v4 v3,Z1I v2 v5]
      refine (if_pos rfl).mpr ?_;refine ⟨Z3L (ms++ks) w0,h0F,Z3L (ms++ks) w1,h1F,
       Z3L (ms++ks) w2,h2F,?_,?_,?_,?_,?_,?_,?_⟩
      · intro heq;exact jA.1.1.1.1.1.1 (Q2 _ hn h0l h1l heq)
      · intro heq;exact jA.1.1.1.1.1.2 (Q2 _ hn h0l h2l heq)
      · intro heq;exact jA.1.1.1.1.2 (Q2 _ hn h1l h2l heq)
      · rw[Xs _ hn w0,v0];exact jA.1.1.1.2
      · rw[Xs _ hn w1,v0];exact jA.1.1.2
      · rw[Xs _ hn w2,v0];exact jA.1.2
      · rw[← Q3,← Q3,Xs _ hn,v0,← v6];exact jA.2
    · by_cases ht35:t=35
      · subst ht35;simp only[show (35==34)=false by decide,qFl,↓reduceIte,
         qBs] at jA
        rcases ws with _|⟨w0,_|⟨w1,_|⟨w2,_|⟨w3,_|_⟩⟩⟩⟩<;>try (simp at jA;done)
        simp only[qA,bne_iff_ne,ne_eq,qBi,qD] at jA;have ⟨h0l,h0F⟩:=hws w0 (by simp);have ⟨h1l,h1F⟩:=hws w1 (by simp);have ⟨h2l,h2F⟩:=hws w2 (by simp);have ⟨h3l,h3F⟩:=hws w3 (by simp);have v4:w0 < 4096:=qLt h0l v1;have v3:w1 < 4096:=qLt h1l v1;have v5:w2 < 4096:=qLt h2l v1;have v13:w3 < 4096:=qLt h3l v1;have v2:w0|||w1 < 4096:=q5 (n:=12) v4 v3;have v10:w0|||w1|||w2 < 4096:=q5 (n:=12) v2 v5
        have v6:Z5p (Z5p (Z5p w0 w1) w2) w3=w0|||w1|||w2|||w3:=by rw[Z1I v4 v3,Z1I v2 v5,Z1I v10 v13]
        rw[Z3r,if_neg (by omega),if_pos rfl];refine ⟨Z3L (ms++ks) w0,h0F,Z3L (ms++ks) w1,h1F,
         Z3L (ms++ks) w2,h2F,Z3L (ms++ks) w3,h3F,
         ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · intro heq;exact jA.1.1.1.1.1.1.1.1.1.1 (Q2 _ hn h0l h1l heq)
        · intro heq;exact jA.1.1.1.1.1.1.1.1.1.2 (Q2 _ hn h0l h2l heq)
        · intro heq;exact jA.1.1.1.1.1.1.1.1.2 (Q2 _ hn h0l h3l heq)
        · intro heq;exact jA.1.1.1.1.1.1.1.2 (Q2 _ hn h1l h2l heq)
        · intro heq;exact jA.1.1.1.1.1.1.2 (Q2 _ hn h1l h3l heq)
        · intro heq;exact jA.1.1.1.1.1.2 (Q2 _ hn h2l h3l heq)
        · rw[Xs _ hn w0,v0];exact jA.1.1.1.1.2
        · rw[Xs _ hn w1,v0];exact jA.1.1.1.2
        · rw[Xs _ hn w2,v0];exact jA.1.1.2
        · rw[Xs _ hn w3,v0];exact jA.1.2
        · rw[← Q3,← Q3,← Q3,Xs _ hn,
           v0,← v6]
          exact jA.2
      · have v16:(t==34)=false:=beq_false_of_ne ht34;have v19:(t==35)=false:=beq_false_of_ne ht35;simp only[v16,v19,qFl,↓reduceIte,Yk,
         qA,bne_iff_ne,ne_eq,qBi,qE,
         qD,qCm] at jA
        rw[Z3r,if_neg ht34,if_neg ht35];set idxs:=Z3R (ms.length+ks.length) t ws;have hlt:∀ i∈idxs,i < (ms++ks).length:=fun i hi=>v0 ▸ jA.1.2 i hi;let ms':=idxs.map (fun i=>(ms++ks).getD i 0)
        have v20:ms'.Nodup:=by
         rw[qN];intro a b hab
         have ha:a.val < idxs.length:=by simpa[ms'] using a.isLt
         have hb:b.val < idxs.length:=by simpa[ms'] using b.isLt
         have hai:idxs[a.val]< (ms++ks).length:=hlt _ (qd ha);have hbi:idxs[b.val]< (ms++ks).length:=hlt _ (qd hb);simp only[ms',ql,getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hai,List.getElem?_eq_getElem hbi,qt] at hab
         have v18:idxs[a.val]=idxs[b.val]:=
          Fin.val_eq_of_eq ((qN.mp hn)
           (a₁:=⟨idxs[a.val],hai⟩) (a₂:=⟨idxs[b.val],hbi⟩) hab)
         have v17:=Fin.val_eq_of_eq ((qN.mp jA.1.1.2)
          (a₁:=⟨a.val,ha⟩) (a₂:=⟨b.val,hb⟩) v18)
         exact Fin.ext v17
        refine ⟨jA.1.1.1.1,ms',v20,by simp[ms',jA.1.1.1.2],?_⟩;intro g hg;have v12:Z1J idxs g∈ws:=jA.2 g hg;rw[Zu (ms++ks) idxs hlt g];exact (hws _ v12).2
def Z4Z (k wo:Nat) (ws:LN) (x:Nat):Nat:=
 2*(k*wo+Z5f ws x)
structure Z4_ where
 G:Nat
 Gs:LN
 cP:Nat
 cC:Nat
 rM:Nat
 rS:Nat
lemma Z5o_zero:∀ n,Z5o n 0=0
 | 0=>rfl
 | n+1=>by simp[Z5o,Z5o_zero n]
lemma Z5f_zero:∀ ws,Z5f ws 0=0
 | []=>rfl
 | _ :: ws=>by simp[Z5f,Z5f_zero ws]
lemma Z5f_le_sum:∀ (ws:LN) (x:Nat),Z5f ws x≤ ws.sum
 | [],_=>by simp[Z5f]
 | w :: ws,x=>by have:=Z5f_le_sum ws (x/2);simp[Z5f];split_ifs<;>omega
def zOo:Nat->Nat->Nat
 | 0,_=>0
 | _+1,0=>0
 | n+1,x+1=>land (x+1) 1+zOo n (sr (x+1) 1)
lemma z5o:∀ n x,zOo n x=Z5o n x
 | 0,0=>rfl
 | 0,x+1=>rfl
 | n+1,0=>by simp[zOo,Z5o_zero]
 | n+1,x+1=>by
  dsimp[zOo,Z5o];rw[z5o n ((x+1)>>> 1)];rw[and_one_is_mod,qSr,pow_one]
def zFf:LN->Nat->Nat
 | [],_=>0
 | _ :: _,0=>0
 | w :: ws,x+1=>
  let r:=zFf ws (sr (x+1) 1)
  if beq (land (x+1) 1) 1 then w+r else r
lemma z5f:∀ ws x,zFf ws x=Z5f ws x
 | [],0=>rfl
 | [],x+1=>rfl
 | w :: ws,0=>by simp[zFf,Z5f_zero]
 | w :: ws,x+1=>by
  dsimp only[zFf,Z5f];rw[z5f ws _]
  have h1:sr (x+1) 1=(x+1)/2:=by change (x+1)>>> 1=_;rw[qSr,pow_one]
  have h2:land (x+1) 1=(x+1)% 2:=and_one_is_mod (x+1);rw[h1];simp only[h2]
  cases h:(x+1)% 2 with
  | zero=>rw[show beq 0 1=false from rfl];simp
  | succ k=>
   have hk:k=0:=by have:=mod_lt (x+1) (by omega:0 < 2);omega
   subst hk;rw[show beq 1 1=true from rfl];simp
def zZf (k wo:Nat) (ws:LN) (x:Nat):Nat:=2*(k*wo+zFf ws x)
lemma z4e (k wo:Nat) (ws:LN) (x:Nat):zZf k wo ws x=Z4Z k wo ws x:=by simp[zZf,Z4Z,z5f]
def mkPv (k wo:Nat) (ws:LN):Nat->Nat
 | 0=>0
 | n+1=>lor (mkPv k wo ws n) (sl (zZf k wo ws n) (sl n 4))
lemma mkPv_eq_rec (k wo:Nat) (ws:LN):∀ n:Nat,
 mkPv k wo ws n=Nat.rec 0 (fun m acc=>lor acc (sl (Z4Z k wo ws m) (16*m))) n
 | 0=>rfl
 | n+1=>by
  dsimp[mkPv];rw[mkPv_eq_rec k wo ws n,z4e];congr 2;change n <<< 4=16*n;rw[qSl];omega
lemma mPt (f:Nat->Nat) (hf:∀ i,f i < 65536):
 ∀ (n:Nat),(Nat.rec 0 (fun m acc=>lor acc (sl (f m) (16*m))) n:Nat)< 2 ^ (16*n):=by
 intro n;induction n with
 | zero=>simp
 | succ n ih=>
  dsimp;apply q5
  · exact qLt ih (qPl (by omega) (by omega))
  · change (f n)<<< (16*n)< 2 ^ (16*(n+1));rw[qSl,Nat.mul_add,pow_add,Nat.mul_one,qY (2 ^ (16*n)) (2 ^ 16)];exact Nat.mul_lt_mul_of_pos_right (hf n) (two_pow_pos _)
lemma mPL (f:Nat->Nat) (hf:∀ i,f i < 65536):
 ∀ (n u:Nat),u < n->
 let tab:=Nat.rec 0 (fun m acc=>lor acc (sl (f m) (16*m))) n
 land (sr tab (sl u 4)) 0xffff=f u:=by
 intro n;induction n with
 | zero=>intro u hu;omega
 | succ n ih=>
  intro u hu;apply q8;intro i;dsimp;change (((Nat.rec 0 (fun m acc=>acc|||f m <<< (16*m)) n|||f n <<< (16*n))>>> (u <<< 4))&&& 0xffff).testBit i=(f u).testBit i;rw[testBit_land,testBit_shiftRight,testBit_lor,testBit_shiftLeft]
  have hshift:u <<< 4=16*u:=by rw[qSl];omega
  rw[hshift];by_cases hi:i < 16
  · have hmask:Nat.testBit 0xffff i=true:=by
     have:(0xffff:Nat)=2 ^ 16-1:=rfl
     rw[this,Nat.testBit_two_pow_sub_one];simp[hi]
    rw[hmask,Bool.and_true];rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hun|rfl
    · have hlt:¬ (16*n≤ 16*u+i):=by omega
      simp only[hlt,decide_false,Bool.false_and,Bool.or_false]
      have:=ih u hun;have tb:=congrArg (fun x=>Nat.testBit x i) this
      change ((Nat.rec 0 (fun m acc=>acc|||f m <<< (16*m)) n >>> (u <<< 4))&&& 0xffff).testBit i=(f u).testBit i at tb;simpa[testBit_land,testBit_shiftRight,hshift,hmask] using tb
    · have hprev:=mPt f hf u
      have hp1:(Nat.rec 0 (fun m acc=>acc|||f m <<< (16*m)) u:Nat).testBit (16*u+i)=false:=
       qg (qLt hprev (qPl (by omega) (by omega)))
      have hle:16*u≤ 16*u+i:=by omega
      simp[hp1,hle]
  · have h16:16≤ i:=by omega
    have hmask:Nat.testBit 0xffff i=false:=
     qg (qLt (by decide:0xffff < 2 ^ 16) (qPl (by omega) h16))
    have hfi:Nat.testBit (f u) i=false:=
     qg (qLt (hf u) ((by rfl:65536=2 ^ 16)▸ qPl (by omega) h16))
    simp[hmask,hfi]
def zO4 (r k wo:Nat) (ws:LN) (pV:Nat):Prop:=
 ∀ u < 2 ^ r,land (sr pV (sl u 4)) 0xffff=Z4Z k wo ws u
lemma mPo (r k wo:Nat) (ws:LN) (hlt:2*(k*wo+ws.sum)< 65536):
 zO4 r k wo ws (mkPv k wo ws (sl 1 r)):=by
 intro u hu;rw[mkPv_eq_rec];apply mPL (Z4Z k wo ws) (fun i=>by have:=Z5f_le_sum ws i;dsimp[Z4Z];omega)
 change u < 1 <<< r;rw[qSl,qZ];exact hu
def z5a (W pV:Nat) (s:Z4_) (u p:Nat):Z4_:=
 let pv:=land (sr pV (sl u 4)) 0xffff
 if beq (land s.rM p) 0 then ⟨lor s.G p,u :: s.Gs,s.cP+pv,s.cC+1,s.rM,s.rS⟩
 else ⟨lor s.G p,u :: s.Gs,s.cP+pv,s.cC+1,Nat.xor s.rM p,s.rS-(W-pv)⟩
def Z50 (W pV:Nat) (s:Z4_) (u:Nat):Z4_:=
 let p:=sl 1 u
 if beq (land s.G p) 0 then z5a W pV s u p else s
def Z4s (W pV:Nat) (x:Nat):LN->Z4_->Z4_
 | [],s=>s
 | y :: ys,s=>
  let u:=lor x y;let p:=sl 1 u
  if beq (land s.G p) 0 then Z4s W pV x ys (z5a W pV s u p)
  else Z4s W pV x ys s
lemma z4c (W pV x y:Nat) (ys:LN) (s:Z4_):
 Z4s W pV x (y :: ys) s=Z4s W pV x ys (Z50 W pV s (lor x y)):=by
 dsimp[Z4s,Z50];cases beq (land s.G (sl 1 (lor x y))) 0 <;> rfl
def Xy (W pV:Nat) (cg:LN) (s:Z4_) (x:Nat):Z4_:=
 let p:=sl 1 x
 if beq (land s.G p) 0 then
  let s0:=z5a W pV s x p;let s1:=Z4s W pV x cg s0
  Z4s W pV x s.Gs s1
 else s
def Z51 (W pV:Nat) (s:Z4_) (x:Nat):Z4_:=
 let p:=sl 1 x
 if beq (land s.rM p) 0 then s
 else
  let pv:=land (sr pV (sl x 4)) 0xffff
  ⟨s.G,s.Gs,s.cP,s.cC,Nat.xor s.rM p,s.rS-(W-pv)⟩
def Z4t (W pV:Nat):Z4_->LN->Z4_
 | s,[]=>s
 | s,x :: xs=>Z4t W pV (Z51 W pV s x) xs
def Z1P (gS cur:LN):LN:=
 let c1:=cur.foldl (fun acc z=>gS.foldl (fun acc2 g=>
  let u:=or7 z g;if acc2.contains u then acc2 else acc2++[u]) acc) cur
 c1.foldl (fun acc z=>c1.foldl (fun acc2 w=>
  let u:=or7 z w;if acc2.contains u then acc2 else acc2++[u]) acc) c1
def Z4u (gS:LN):LN:=
 let c0:=gS.foldl (fun acc g=>if acc.contains g then acc else acc++[g]) []
 Z1P gS (Z1P gS c0)
def Z4v (r:Nat) (gS cg:LN):Bool:=
 r≤ 7&&cg.all (· < 2 ^ r)&&gS.all (cg.contains ·)&&
  cg.all (fun a=>cg.all (fun b=>cg.contains (or7 a b)))
lemma VM {r:Nat} {gS cg:LN} (h:Z4v r gS cg=true):
 r≤ 7∧(∀ a∈cg,a < 2 ^ r)∧(∀ g∈gS,g∈cg)∧
  (∀ a∈cg,∀ b∈cg,(a|||b)∈cg):=by
 simp only[Z4v,qA,qD,qE,
  qCm] at h
 refine ⟨h.1.1.1,h.1.1.2,h.1.2,?_⟩;intro a ha b hb
 have v0:2 ^ r < 256:=by
  have:2 ^ r≤ 2 ^ 7:=qPl (by omega) h.1.1.1;omega
 have v1:a < 256:=lt_trans (h.1.1.2 a ha) v0;have v2:b < 256:=lt_trans (h.1.1.2 b hb) v0;simpa[Z3m v1 v2] using h.2 a ha b hb
structure Z4d (r k wo W:Nat) (ws:LN) (ms:LF)
 (H:SS) (es:LN) (rP:Nat->Bool)
 (s:Z4_):Prop where
 nd:s.Gs.Nodup
 lt:∀ a∈s.Gs,a < 2 ^ r
 bit:∀ a,s.G.testBit a=true↔a∈s.Gs
 memH:∀ a∈s.Gs,Z3L ms a∈H
 curP_eq:s.cP=(s.Gs.map (Z4Z k wo ws)).sum
 curCnt_eq:s.cC=s.Gs.length
 rem_lt:∀ a,s.rM.testBit a=true->a < 2 ^ r
 rem_spec:∀ a,s.rM.testBit a=true↔(rP a=true∧a∉s.Gs∧a∉es)
 rem_neg:∀ a,rP a=true->Z4Z k wo ws a < W
 remSum_eq:s.rS=
  ∑ a∈(Finset.range (2 ^ r)).filter (fun a=>s.rM.testBit a),(W-Z4Z k wo ws a)
lemma lp0 (M u:Nat):beq (M &&& (1 <<< u)) 0 = !(M.testBit u):=by
 rw[qSl,qZ]
 by_cases h:M.testBit u=true
 · have hne:(M &&& 2 ^ u)≠0:=fun hz=>by
    have ht:(M &&& 2 ^ u).testBit u=true:=by rw[Nat.testBit_and,h,qk];simp
    rw[hz] at ht;simp at ht
   cases hb:(M &&& 2 ^ u).beq 0 with
   | false=>simp[h]
   | true=>exact False.elim (hne (beq_eq.mp hb))
 · have hff:M.testBit u=false:=qEf.mpr h
   have heq:(M &&& 2 ^ u)=0:=q8 fun i=>by
    rw[Nat.testBit_and,qk,zero_testBit];by_cases hi:u=i
    · subst hi;simp[hff]
    · simp[hi]
   simp[hff,heq]
lemma lp1 (M u:Nat):beq (land M (sl 1 u)) 0=!(M.testBit u):=lp0 M u
lemma Z1Q {r k wo W pV:Nat} {ws:LN} {ms:LF}
 {H:SS} {es:LN} {rP:Nat->Bool}
 {s:Z4_} {u:Nat} (hi:Z4d r k wo W ws ms H es rP s)
 (hu_lt:u < 2 ^ r) (huH:Z3L ms u∈H)
 (hpv:land (sr pV (sl u 4)) 0xffff=Z4Z k wo ws u):
 let s':=Z50 W pV s u
 Z4d r k wo W ws ms H es rP s'∧(∀ a∈s.Gs,a∈s'.Gs)∧u∈s'.Gs:=by
 intro s';dsimp only[s',Z50,z5a];simp only[lp1];cases hGb:s.G.testBit u with
 | true=>simp only[qNt,qFl,↓reduceIte];exact ⟨hi,fun _ h=>h,(hi.bit u).mp hGb⟩
 | false=>
  simp only[qNf,↓reduceIte];have v7:u∉s.Gs:=fun h=>false_ne_true (hGb ▸ (hi.bit u).mpr h);rw[hpv]
  have v5:∀ a,(lor s.G (sl 1 u)).testBit a=true↔a∈u :: s.Gs:=by
   intro a;change (s.G|||1 <<< u).testBit a=true↔_
   rw[testBit_lor,qSl,qZ,qk,qOr,qD,hi.bit a,qC];by_cases ha:a=u
   · subst ha;simp
   · simp[ha,Ne.symm ha]
  by_cases hru:s.rM.testBit u=true
  · simp only[hru,qNt,qFl,↓reduceIte]
    have v0:∀ a,(Nat.xor s.rM (sl 1 u)).testBit a=true↔decide (a≠u)=true∧s.rM.testBit a=true:=by
     intro a;change (s.rM ^^^ 1 <<< u).testBit a=true↔_
     rw[Nat.testBit_xor,qSl,qZ,qk];by_cases ha:a=u
     · subst ha;simp[hru]
     · simp[ha,Ne.symm ha]
    have v3:∀ a,(Nat.xor s.rM (sl 1 u)).testBit a=true->a < 2 ^ r:=fun a ha=>
     hi.rem_lt a ((v0 a).mp ha).2
    have v1:∀ a,(Nat.xor s.rM (sl 1 u)).testBit a=true↔(rP a=true∧a∉u :: s.Gs∧a∉es):=by
     intro a;rw[v0 a,qD,hi.rem_spec a,qC,not_or];tauto
    have v2:s.rS-(W-Z4Z k wo ws u)=
     ∑ a∈(Finset.range (2 ^ r)).filter (fun a=>(Nat.xor s.rM (sl 1 u)).testBit a),(W-Z4Z k wo ws a):=by
     let S:=(Finset.range (2 ^ r)).filter (fun a=>s.rM.testBit a);let S':=(Finset.range (2 ^ r)).filter (fun a=>(Nat.xor s.rM (sl 1 u)).testBit a)
     have v8:S'=S.erase u:=by ext a;simp only[S',S,qF,mem_erase,qMr,v0,qD];tauto
     change _=∑ a∈S',(W-Z4Z k wo ws a);rw[v8,hi.remSum_eq];have v4:u∈S:=qF.mpr ⟨qMr.mpr hu_lt,hru⟩;have v6:=add_sum_erase S (fun a=>W-Z4Z k wo ws a) v4;dsimp only[S] at v6 ⊢;omega
    refine ⟨⟨q4.mpr ⟨v7,hi.nd⟩,?_,v5,?_,?_,?_,v3,v1,hi.rem_neg,v2⟩,
     fun _ ha=>qO u ha,qG⟩
    · intro a ha;rcases qC.mp ha with rfl|ha';exact hu_lt;exact hi.lt a ha'
    · intro a ha;rcases qC.mp ha with rfl|ha';exact huH;exact hi.memH a ha'
    · simp[hi.curP_eq,Nat.add_comm]
    · simp[hi.curCnt_eq]
  · have hrf:s.rM.testBit u=false:=qEf.mpr hru;simp only[hrf,qNf,↓reduceIte]
    have v1:∀ a,s.rM.testBit a=true↔(rP a=true∧a∉u :: s.Gs∧a∉es):=by
     intro a;rw[hi.rem_spec a,qC,not_or];constructor
     · intro h;refine ⟨h.1,⟨?_,h.2.1⟩,h.2.2⟩;rintro rfl;exact hru ((hi.rem_spec a).mpr h)
     · exact fun h=>⟨h.1,h.2.1.2,h.2.2⟩
    refine ⟨⟨q4.mpr ⟨v7,hi.nd⟩,?_,v5,?_,?_,?_,hi.rem_lt,v1,hi.rem_neg,hi.remSum_eq⟩,
     fun _ ha=>qO u ha,qG⟩
    · intro a ha;rcases qC.mp ha with rfl|ha';exact hu_lt;exact hi.lt a ha'
    · intro a ha;rcases qC.mp ha with rfl|ha';exact huH;exact hi.memH a ha'
    · simp[hi.curP_eq,Nat.add_comm]
    · simp[hi.curCnt_eq]
lemma VN {r k wo W pV:Nat} {ws:LN} {ms:LF}
 {H:SS} {es:LN} {rP:Nat->Bool}
 (hpv:zO4 r k wo ws pV) {x:Nat} (hx_lt:x < 2 ^ r):
 ∀ (ys:LN) (s:Z4_),
  (∀ y∈ys,y < 2 ^ r∧Z3L ms (x|||y)∈H)->
  Z4d r k wo W ws ms H es rP s->
  let res:=Z4s W pV x ys s
  Z4d r k wo W ws ms H es rP res∧
   (∀ a∈s.Gs,a∈res.Gs)∧(∀ y∈ys,(x|||y)∈res.Gs)
 | [],s,_,hi=>⟨hi,fun _ h=>h,fun _ h=>by simp at h⟩
 | y :: ys,s,hyH,hi=>by
  have hy:=hyH y qG;have v2:lor x y < 2 ^ r:=q5 hx_lt hy.1;have hstep:=Z1Q hi v2 hy.2 (hpv _ v2);have ih:=VN hpv hx_lt ys (Z50 W pV s (lor x y)) (fun z hz=>hyH z (qO y hz)) hstep.1
  rw[z4c];refine ⟨ih.1,fun a ha=>ih.2.1 a (hstep.2.1 a ha),fun z hz=>?_⟩;rcases qC.mp hz with rfl|hz'
  · exact ih.2.1 _ hstep.2.2
  · exact ih.2.2 z hz'
lemma Z4e (x:Nat):x|||x=x:=
 q8 fun i=>by simp
lemma Z4f (x y z:Nat):(x|||y)|||(x|||z)=x|||(y|||z):=
 q8 fun i=>by simp;cases x.testBit i<;>simp
lemma ZL {r k wo W pV:Nat} {ws cg:LN} {ms:LF}
 {H:SS} {es:LN} {rP:Nat->Bool}
 (hpv:zO4 r k wo ws pV) (hc:∀ A∈H,∀ B∈H,A∪B∈H)
 (hcg_lt:∀ g∈cg,g < 2 ^ r)
 (hcg_uc:∀ a∈cg,∀ b∈cg,(a|||b)∈cg)
 (hcg_op:∀ g∈cg,∀ A∈H,A∪Z3L ms g∈H)
 {s:Z4_} {x:Nat} (hi:Z4d r k wo W ws ms H es rP s)
 (hs_cg:∀ a∈s.Gs,∀ g∈cg,(a|||g)∈s.Gs)
 (hs_uc:∀ a∈s.Gs,∀ b∈s.Gs,(a|||b)∈s.Gs)
 (hx_lt:x < 2 ^ r) (hxH:Z3L ms x∈H):
 let s':=Xy W pV cg s x
 Z4d r k wo W ws ms H es rP s'∧
  (∀ a∈s'.Gs,∀ g∈cg,(a|||g)∈s'.Gs)∧
  (∀ a∈s'.Gs,∀ b∈s'.Gs,(a|||b)∈s'.Gs)∧
  (∀ a∈s.Gs,a∈s'.Gs)∧x∈s'.Gs:=by
 intro s';dsimp only[s',Xy];simp only[lp1];cases hxG:s.G.testBit x with
 | true=>simp only[qNt,qFl,↓reduceIte];exact ⟨hi,hs_cg,hs_uc,fun _ h=>h,(hi.bit x).mp hxG⟩
 | false=>
  simp only[qNf,↓reduceIte];have h0:=Z1Q hi hx_lt hxH (hpv x hx_lt);dsimp only[Z50] at h0;rw[lp1,hxG,qNf,if_pos rfl] at h0;set s0:=z5a W pV s x (sl 1 x);have v12:∀ g∈cg,g < 2 ^ r∧Z3L ms (x|||g)∈H:=fun g hg=>⟨hcg_lt g hg,by rw[Q3];exact hcg_op g hg _ hxH⟩;have h1:=VN hpv hx_lt cg s0 v12 h0.1;set s1:=Z4s W pV x cg s0;have hsH:∀ y∈s.Gs,y < 2 ^ r∧Z3L ms (x|||y)∈H:=fun y hy=>⟨hi.lt y hy,by rw[Q3];exact hc _ hxH _ (hi.memH y hy)⟩;have h2:=VN hpv hx_lt s.Gs s1 hsH h1.1;set s2:=Z4s W pV x s.Gs s1;have v5:∀ a∈s.Gs,a∈s2.Gs:=fun a ha=>h2.2.1 a (h1.2.1 a (h0.2.1 a ha));have v6:x∈s2.Gs:=h2.2.1 x (h1.2.1 x h0.2.2);have v2:∀ g∈cg,(x|||g)∈s2.Gs:=fun g hg=>h2.2.1 _ (h1.2.2 g hg);have v0:∀ y∈s.Gs,(x|||y)∈s2.Gs:=h2.2.2
  have v1:∀ a∈s2.Gs,a∈s.Gs∨a=x∨(∃ g∈cg,a=x|||g)∨(∃ y∈s.Gs,a=x|||y):=by
   intro a ha
   have hs0:∀ z∈s0.Gs,z=x∨z∈s.Gs:=by
    intro z hz;dsimp[s0,z5a] at hz;split_ifs at hz<;>exact qC.mp hz
   have v3:∀ {ys:LN} {st:Z4_} {u:Nat},
    (u∈(Z4s W pV x ys st).Gs->u∈st.Gs∨∃ y∈ys,u=lor x y):=by
    intro ys st u hu;induction ys generalizing st with
    | nil=>exact Or.inl hu
    | cons w ws' ihf=>
     rw[z4c] at hu;rcases ihf (st:=Z50 W pV st (lor x w)) hu with hst|⟨y,hy,rfl⟩
     · dsimp only[Z50,z5a] at hst;split_ifs at hst <;>
        first | exact Or.inl hst | (rcases qC.mp hst with rfl|hst';exact Or.inr ⟨w,qG,rfl⟩;exact Or.inl hst')
     · exact Or.inr ⟨y,qO w hy,rfl⟩
   rcases v3 ha with ha1|⟨y,hy,rfl⟩
   · rcases v3 ha1 with ha0|⟨g,hg,rfl⟩
     · rcases hs0 a ha0 with rfl|has;exact Or.inr (Or.inl rfl);exact Or.inl has
     · exact Or.inr (Or.inr (Or.inl ⟨g,hg,rfl⟩))
   · exact Or.inr (Or.inr (Or.inr ⟨y,hy,rfl⟩))
  have v7:∀ a∈s2.Gs,∀ g∈cg,(a|||g)∈s2.Gs:=by
   intro a ha g hg;rcases v1 a ha with has|rfl|⟨g1,hg1,rfl⟩|⟨y,hy,rfl⟩
   · exact v5 _ (hs_cg a has g hg)
   · exact v2 g hg
   · rw[lor_assoc];exact v2 _ (hcg_uc g1 hg1 g hg)
   · rw[lor_assoc];exact v0 _ (hs_cg y hy g hg)
  have v8:∀ a∈s2.Gs,∀ b∈s2.Gs,(a|||b)∈s2.Gs:=by
   intro a ha b hb;rcases v1 a ha with has|rfl|⟨g1,hg1,rfl⟩|⟨y1,hy1,rfl⟩
   · rcases v1 b hb with hbs|rfl|⟨g2,hg2,rfl⟩|⟨y2,hy2,rfl⟩
     · exact v5 _ (hs_uc a has b hbs)
     · rw[lor_comm];exact v0 a has
     · rw[← lor_assoc,lor_comm a x,lor_assoc];exact v0 _ (hs_cg a has g2 hg2)
     · rw[← lor_assoc,lor_comm a x,lor_assoc];exact v0 _ (hs_uc a has y2 hy2)
   · rcases v1 b hb with hbs|rfl|⟨g2,hg2,rfl⟩|⟨y2,hy2,rfl⟩
     · exact v0 b hbs
     · rw[Z4e];exact v6
     · rw[← lor_assoc,Z4e];exact v2 g2 hg2
     · rw[← lor_assoc,Z4e];exact v0 y2 hy2
   · rcases v1 b hb with hbs|rfl|⟨g2,hg2,rfl⟩|⟨y2,hy2,rfl⟩
     · rw[lor_assoc,lor_comm g1 b];exact v0 _ (hs_cg b hbs g1 hg1)
     · rw[lor_comm,← lor_assoc,Z4e];exact v2 g1 hg1
     · rw[Z4f];exact v2 _ (hcg_uc g1 hg1 g2 hg2)
     · rw[Z4f,lor_comm g1 y2];exact v0 _ (hs_cg y2 hy2 g1 hg1)
   · rcases v1 b hb with hbs|rfl|⟨g2,hg2,rfl⟩|⟨y2,hy2,rfl⟩
     · rw[lor_assoc];exact v0 _ (hs_uc y1 hy1 b hbs)
     · rw[lor_comm,← lor_assoc,Z4e];exact v0 y1 hy1
     · rw[Z4f];exact v0 _ (hs_cg y1 hy1 g2 hg2)
     · rw[Z4f];exact v0 _ (hs_uc y1 hy1 y2 hy2)
  exact ⟨h2.1,v7,v8,v5,v6⟩
lemma Z1R {r k wo W pV:Nat} {ws:LN} {ms:LF}
 {H:SS} {es:LN} {rP:Nat->Bool}
 {s:Z4_} (hi:Z4d r k wo W ws ms H es rP s)
 {x:Nat} (hx_lt:x < 2 ^ r)
 (hpv:land (sr pV (sl x 4)) 0xffff=Z4Z k wo ws x):
 Z4d r k wo W ws ms H (x :: es) rP (Z51 W pV s x):=by
 dsimp only[Z51];simp only[lp1];cases hrx:s.rM.testBit x with
 | false=>
  simp only[qNf,↓reduceIte];refine ⟨hi.nd,hi.lt,hi.bit,hi.memH,hi.curP_eq,hi.curCnt_eq,hi.rem_lt,?_,
   hi.rem_neg,hi.remSum_eq⟩
  intro a;rw[hi.rem_spec a,qC,not_or];constructor
  · intro h;refine ⟨h.1,h.2.1,?_,h.2.2⟩;rintro rfl;have:s.rM.testBit a=true:=(hi.rem_spec a).mpr h;simp[hrx] at this
  · exact fun h=>⟨h.1,h.2.1,h.2.2.2⟩
 | true=>
  simp only[qNt,qFl,↓reduceIte,hpv]
  have v0:∀ a,(Nat.xor s.rM (sl 1 x)).testBit a=true↔decide (a≠x)=true∧s.rM.testBit a=true:=by
   intro a;change (s.rM ^^^ 1 <<< x).testBit a=true↔_
   rw[Nat.testBit_xor,qSl,qZ,qk];by_cases ha:a=x
   · subst ha;simp[hrx]
   · simp[ha,Ne.symm ha]
  have v6:∀ a,(Nat.xor s.rM (sl 1 x)).testBit a=true->a < 2 ^ r:=fun a ha=>
   hi.rem_lt a ((v0 a).mp ha).2
  have v1:∀ a,(Nat.xor s.rM (sl 1 x)).testBit a=true↔(rP a=true∧a∉s.Gs∧a∉x :: es):=by
   intro a;rw[v0 a,qD,hi.rem_spec a,qC,not_or];tauto
  have v2:s.rS-(W-Z4Z k wo ws x)=
   ∑ a∈(Finset.range (2 ^ r)).filter (fun a=>(Nat.xor s.rM (sl 1 x)).testBit a),(W-Z4Z k wo ws a):=by
   let S:=(Finset.range (2 ^ r)).filter (fun a=>s.rM.testBit a);let S':=(Finset.range (2 ^ r)).filter (fun a=>(Nat.xor s.rM (sl 1 x)).testBit a)
   have v5:S'=S.erase x:=by ext a;simp only[S',S,qF,mem_erase,qMr,v0,qD];tauto
   have v4:x∈S:=qF.mpr ⟨qMr.mpr hx_lt,hrx⟩;change _=∑ a∈S',(W-Z4Z k wo ws a);rw[v5,hi.remSum_eq];have v3:=add_sum_erase S (fun a=>W-Z4Z k wo ws a) v4;dsimp only[S] at v3 ⊢;omega
  exact ⟨hi.nd,hi.lt,hi.bit,hi.memH,hi.curP_eq,hi.curCnt_eq,v6,v1,hi.rem_neg,v2⟩
lemma VO {r k wo W pV:Nat} {ws:LN} {ms:LF}
 {H:SS} {rP:Nat->Bool} (hpv:zO4 r k wo ws pV):
 ∀ (xs es:LN) (s:Z4_),
  (∀ x∈xs,x < 2 ^ r)->
  Z4d r k wo W ws ms H es rP s->
  Z4d r k wo W ws ms H (xs++es) rP (Z4t W pV s xs)
 | [],_,s,_,hi=>hi
 | x :: xs,es,s,hlt,hi=>by
  have hx:=hlt x qG;have h1:=Z1R hi hx (hpv x hx);have h2:=VO hpv xs (x :: es) (Z51 W pV s x)
   (fun y hy=>hlt y (qO x hy)) h1
  change Z4d r k wo W ws ms H ((x :: xs)++es) rP (Z4t W pV (Z51 W pV s x) xs);refine ⟨h2.nd,h2.lt,h2.bit,h2.memH,h2.curP_eq,h2.curCnt_eq,h2.rem_lt,?_,h2.rem_neg,h2.remSum_eq⟩;intro a;rw[h2.rem_spec a];simp only[mem_append,qC];tauto
def Z3S (G rM:Nat):List (Nat × Nat)->Nat × LN × Nat
 | []=>(0,[],0)
 | (ax,defc):: xs=>
  let (g1,c1,c1s):=Z3S G rM xs;let g':=if beq (land G ax) 0 then g1 else g1+1
  if ble 1 defc&&!(beq (land rM ax) 0) then (g',defc :: c1,c1s+defc) else (g',c1,c1s)
def t3s (m1 m2 m3 a:Nat):Nat × Nat × Nat:=
 if ble m1 a then (a,m1,m2) else if ble m2 a then (m1,a,m2) else if ble m3 a then (m1,m2,a) else (m1,m2,m3)
def z3Lp (G rM:Nat):List (Nat × Nat)->Nat->Nat->Nat->Nat->Nat->Nat->Nat × Nat × Nat × Nat × Nat × Nat
 | [],g1,ln,sm,m1,m2,m3=>(g1,ln,sm,m1,m2,m3)
 | (ax,defc):: xs,g1,ln,sm,m1,m2,m3=>
  let g':=if beq (land G ax) 0 then g1 else g1+1
  if ble 1 defc&&!(beq (land rM ax) 0) then
   let tp:=t3s m1 m2 m3 defc
   z3Lp G rM xs g' (ln+1) (sm+defc) tp.1 tp.2.1 tp.2.2
  else z3Lp G rM xs g' ln sm m1 m2 m3
def t3v (v m1 m2 m3:Nat):Nat:=
 if beq v 0 then 0 else if beq v 1 then m1 else if beq v 2 then m1+m2 else m1+m2+m3
def Z3T (W uC tgtPos tgtNeg:Nat) (sings:List (Nat × Nat)) (st:Z4_):Bool:=
 let lhs:=tgtPos+st.cC*W;let rhs:=st.cP+tgtNeg
 if ble (lhs+st.rS) rhs then true
 else if beq uC 0 then false
 else
  let (g1,ln,c1Sum,m1,m2,m3):=z3Lp st.G st.rM sings 0 0 0 0 0 0;let v1:=(if beq uC 2 then 3 else 2)-g1
  if ble ln v1 then false
  else ble (lhs+(st.rS-c1Sum)+t3v v1 m1 m2 m3) rhs
lemma Y1 {α:Type*} {a:α} {l₂ as:List α} (hs:Subperm l₂ (a :: as)):
 Subperm l₂ as∨∃ l₂',Perm l₂ (a :: l₂')∧Subperm l₂' as:=by
 obtain ⟨l₃,hp,hsub⟩:=hs;cases hsub with
 | cons _ hsub'=>exact Or.inl ⟨l₃,hp,hsub'⟩
 | cons_cons _ hsub'=>exact Or.inr ⟨_,hp.symm,⟨_,Perm.refl _,hsub'⟩⟩
def t3I (m1 m2 m3:Nat) (seen:LN):Prop:=
 m3≤ m2∧m2≤ m1∧∀ (l:LN) (v:Nat),v≤ 3->l.Subperm seen->l.length≤ v->l.sum≤ t3v v m1 m2 m3
lemma t3S {m1 m2 m3 a:Nat} {seen:LN} (hinv:t3I m1 m2 m3 seen):
 let (n1,n2,n3):=t3s m1 m2 m3 a;t3I n1 n2 n3 (a :: seen):=by
 rcases hinv with ⟨h32,h21,hbd⟩
 have step_case:∀ n1 n2 n3:Nat,n3≤ n2->n2≤ n1->
  (∀ v≤ 3,t3v v m1 m2 m3≤ t3v v n1 n2 n3)->
  (∀ v≤ 2,a+t3v v m1 m2 m3≤ t3v (v+1) n1 n2 n3)->
  t3I n1 n2 n3 (a :: seen):=by
  intro n1 n2 n3 hn32 hn21 hno ha;refine ⟨hn32,hn21,fun l v hv hsub hlen=>?_⟩
  rcases Y1 hsub with h_in|⟨l',hp,hsub'⟩
  · exact le_trans (hbd l v hv h_in hlen) (hno v hv)
  · have hl'v:l'.length+1≤ v:=by have hlp:=hp.length_eq;rw[List.length_cons] at hlp;omega
    cases v with
    | zero=>omega
    | succ v'=>rw[hp.sum_eq,List.sum_cons];exact le_trans (Nat.add_le_add_left (hbd l' v' (by omega) hsub' (by omega)) a) (ha v' (by omega))
 dsimp[t3s];split_ifs with h1 h2 h3
 · have hm1:=ble_eq.mp h1;exact step_case a m1 m2 h21 hm1 (fun v _=>by rcases v with _|_|_|_|_ <;> first | omega | (simp[t3v];try omega)) (fun v _=>by rcases v with _|_|_|_ <;> first | omega | (simp[t3v];try omega))
 · have hm2:=ble_eq.mp h2;have:a < m1:=by by_contra h;exact h1 (ble_eq.mpr (by omega))
   exact step_case m1 a m2 hm2 (by omega) (fun v _=>by rcases v with _|_|_|_|_ <;> first | omega | (simp[t3v];try omega)) (fun v _=>by rcases v with _|_|_|_ <;> first | omega | (simp[t3v];try omega))
 · have hm3:=ble_eq.mp h3;have:a < m2:=by by_contra h;exact h2 (ble_eq.mpr (by omega))
   exact step_case m1 m2 a (by omega) h21 (fun v _=>by rcases v with _|_|_|_|_ <;> first | omega | (simp[t3v];try omega)) (fun v _=>by rcases v with _|_|_|_ <;> first | omega | (simp[t3v];try omega))
 · have:a < m3:=by by_contra h;exact h3 (ble_eq.mpr (by omega))
   exact step_case m1 m2 m3 h32 h21 (fun _ _=>le_rfl) (fun v _=>by rcases v with _|_|_|_ <;> first | omega | (simp[t3v];try omega))
lemma z3Ls (G rM:Nat):∀ xs g1 ln sm m1 m2 m3 seen,
 t3I m1 m2 m3 seen->
 let z:=Z3S G rM xs;let r:=z3Lp G rM xs g1 ln sm m1 m2 m3
 r.1=g1+z.1∧r.2.1=ln+z.2.1.length∧r.2.2.1=sm+z.2.2∧
 (∀ (l:LN) (v:Nat),v≤ 3->l.Subperm (z.2.1++seen)->l.length≤ v->l.sum≤ t3v v r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2)
 | [],g1,ln,sm,m1,m2,m3,seen,hinv=>⟨rfl,rfl,rfl,fun l v hv hsub hlen=>hinv.2.2 l v hv (by simpa[Z3S] using hsub) hlen⟩
 | (ax,defc):: xs,g1,ln,sm,m1,m2,m3,seen,hinv=>by
  dsimp[Z3S,z3Lp];rcases hzs:Z3S G rM xs with ⟨g0,c0,s0⟩;cases hG:beq (land G ax) 0 with
  | true=>
   simp only[↓reduceIte];split_ifs with hact
   · have hinv':=t3S (a:=defc) hinv;have ih:=z3Ls G rM xs g1 (ln+1) (sm+defc) (t3s m1 m2 m3 defc).1 (t3s m1 m2 m3 defc).2.1 (t3s m1 m2 m3 defc).2.2 (defc :: seen) hinv'
     rcases ih with ⟨h_1,h_2,h_3,h_4⟩;simp only[hzs] at h_1 h_2 h_3 h_4 ⊢
     refine ⟨h_1,by simp[h_2];omega,by omega,fun l v hv hsub hlen=>?_⟩;exact h_4 l v hv (hsub.trans (List.perm_middle.symm.subperm)) hlen
   · rcases z3Ls G rM xs g1 ln sm m1 m2 m3 seen hinv with ⟨h_1,h_2,h_3,h_4⟩
     simp only[hzs] at h_1 h_2 h_3 h_4 ⊢;exact ⟨h_1,h_2,h_3,h_4⟩
  | false=>
   simp only[qFl,↓reduceIte];split_ifs with hact
   · have hinv':=t3S (a:=defc) hinv;have ih:=z3Ls G rM xs (g1+1) (ln+1) (sm+defc) (t3s m1 m2 m3 defc).1 (t3s m1 m2 m3 defc).2.1 (t3s m1 m2 m3 defc).2.2 (defc :: seen) hinv'
     rcases ih with ⟨h_1,h_2,h_3,h_4⟩;simp only[hzs] at h_1 h_2 h_3 h_4 ⊢
     refine ⟨by omega,by simp[h_2];omega,by omega,fun l v hv hsub hlen=>?_⟩;exact h_4 l v hv (hsub.trans (List.perm_middle.symm.subperm)) hlen
   · rcases z3Ls G rM xs (g1+1) ln sm m1 m2 m3 seen hinv with ⟨h_1,h_2,h_3,h_4⟩
     simp only[hzs] at h_1 h_2 h_3 h_4 ⊢;exact ⟨by omega,h_2,h_3,h_4⟩
def Z4h (k wo W mS:Nat) (ws:LN) (b:Nat):Nat × Nat:=
 let a:=sl 1 b;let p:=zZf k wo ws a;let d:=if ble mS (k+1)&&!(ble W p) then W-p else 0
 (sl 1 a,d)
def Z4i (k wo W mS:Nat) (ws:LN) (bs:LN):List (Nat × Nat):=
 bs.map (Z4h k wo W mS ws)
lemma Xz (k wo W mS:Nat) (ws:LN) {G rM:Nat}:
 ∀ (bs:LN),
  let res:=Z3S G rM (Z4i k wo W mS ws bs)
  res.1=(bs.filter (fun b=>G.testBit (2 ^ b))).length∧
  res.2.2=res.2.1.sum∧
  Perm res.2.1
   ((bs.filter (fun b=>
    mS≤ k+1&&Z4Z k wo ws (2 ^ b)< W&&rM.testBit (2 ^ b))).map
    (fun b=>W-Z4Z k wo ws (2 ^ b)))
 | []=>by simp[Z4i,Z3S]
 | b :: bs=>by
  have ih:=Xz k wo W mS ws (G:=G) (rM:=rM) bs;have v1:Z4i k wo W mS ws (b :: bs)=Z4h k wo W mS ws b :: Z4i k wo W mS ws bs:=rfl;change let res:=Z3S G rM (Z4i k wo W mS ws (b :: bs));_;rw[v1];dsimp only[Z3S]
  have hsh:sl 1 b=2 ^ b:=by change 1 <<< b=2 ^ b;rw[qSl,qZ]
  have hblf (a b0:Nat):(ble a b0=false)↔b0 < a:=by rw[← Bool.not_eq_true,ble_eq];omega
  have hce:(ble mS (k+1)&&!(ble W (Z4Z k wo ws (2 ^ b))))=decide (mS≤ k+1∧Z4Z k wo ws (2 ^ b)< W):=by
   rw[Bool.eq_iff_iff];simp only[qA,Bool.not_eq_true',ble_eq,hblf,qD]
  have hdp:Z4h k wo W mS ws b=(sl 1 (2 ^ b),if mS≤ k+1∧Z4Z k wo ws (2 ^ b)< W then W-Z4Z k wo ws (2 ^ b) else 0):=by
   dsimp only[Z4h];rw[hsh];simp only[z4e,hce,qD]
  have v3:(Z4h k wo W mS ws b).1=sl 1 (2 ^ b):=by rw[hdp]
  rw[v3,lp1,lp1];by_cases hcond:mS≤ k+1∧Z4Z k wo ws (2 ^ b)< W
  · have hd:(Z4h k wo W mS ws b).2=W-Z4Z k wo ws (2 ^ b):=by rw[hdp,if_pos hcond]
    have hb1:ble 1 (W-Z4Z k wo ws (2 ^ b))=true:=ble_eq.mpr (by omega)
    have v0:(mS≤ k+1&&Z4Z k wo ws (2 ^ b)< W)=true:=by simp[hcond]
    rw[hd,hb1]
    cases hGb:G.testBit (2 ^ b)<;>cases hRb:rM.testBit (2 ^ b)<;>
     simp only[v0,hGb,hRb,qNf,qNt,Bool.and_true,Bool.and_false,
      qFl,↓reduceIte,List.filter_cons,List.map_cons,List.length_cons,
      List.sum_cons,ih.1,ih.2.1,Nat.add_comm,true_and]
    · exact ih.2.2
    · exact Perm.cons _ ih.2.2
    · exact ih.2.2
    · exact Perm.cons _ ih.2.2
  · have v0:(mS≤ k+1&&Z4Z k wo ws (2 ^ b)< W)=false:=
     Bool.and_eq_false_iff.mpr (by
      by_cases h1:mS≤ k+1
      · exact Or.inr (by simp[show ¬(Z4Z k wo ws (2 ^ b)< W) from fun h=>hcond ⟨h1,h⟩])
      · exact Or.inl (by simp[h1]))
    have hd:(Z4h k wo W mS ws b).2=0:=by rw[hdp,if_neg hcond]
    rw[hd];cases hGb:G.testBit (2 ^ b)<;>
     simp[v0,hGb,ih.1,ih.2.1,ih.2.2,Nat.add_comm,show ble 1 0=false from rfl]
lemma Ym:∀ (r a:Nat),a < 2 ^ r->(Z5o r a=0↔a=0)
 | 0,a,ha=>by simp at ha;simp[ha,Z5o]
 | r+1,a,ha=>by
  have v0:a/2 < 2 ^ r:=by rw[qW,qY] at ha;exact div_lt_of_lt_mul ha
  have ih:=Ym r (a/2) v0;dsimp[Z5o]
  cases hm:qn a<;>omega
lemma YL:∀ (r a:Nat),a < 2 ^ r->(Z5o r a=1↔∃ b < r,a=2 ^ b)
 | 0,a,ha=>by
  simp at ha;subst ha;simp[Z5o]
 | r+1,a,ha=>by
  have v1:a/2 < 2 ^ r:=by rw[qW,qY] at ha;exact div_lt_of_lt_mul ha
  have ih:=YL r (a/2) v1;have h0:=Ym r (a/2) v1;dsimp[Z5o];constructor
  · intro hp
    cases hm:qn a
    · have v4:Z5o r (a/2)=1:=by omega
      obtain ⟨b,hb,v0⟩:=ih.mp v4;refine ⟨b+1,by omega,?_⟩;rw[qW,qY];omega
    · have v3:Z5o r (a/2)=0:=by omega
      have haz:a/2=0:=h0.mp v3;refine ⟨0,by omega,?_⟩;omega
  · rintro ⟨b,hb,rfl⟩
    cases b with
    | zero=>simp only[Nat.pow_zero];have:Z5o r (1/2)=0:=h0.mpr rfl;omega
    | succ b=>
     rw[qW,qY]
     have v2:(2*2 ^ b)% 2=0:=by omega
     have v0:(2*2 ^ b)/2=2 ^ b:=by omega
     rw[v2,v0,zero_add];exact (YL r (2 ^ b) (pow_lt_pow_right (by omega) (by omega))).mpr
      ⟨b,by omega,rfl⟩
lemma Z1S:∀ {b1 b2:Nat},2 ^ b1=2 ^ b2->b1=b2:=by
 intro b1 b2 h;rcases Nat.lt_trichotomy b1 b2 with hlt|heq|hgt
 · have:2 ^ b1 < 2 ^ b2:=pow_lt_pow_right (by omega) hlt;omega
 · exact heq
 · have:2 ^ b2 < 2 ^ b1:=pow_lt_pow_right (by omega) hgt;omega
lemma Yd {α:Type*} [DecidableEq α] {f:α->Nat} {S T:Finset α}
 (hsub:S⊆T):∑ x∈S,f x≤ ∑ x∈T,f x:=by
 rw[← sum_sdiff hsub];omega
lemma YM {ms:LF} (hn:ms.Nodup) {r k wo W mS uC tP tgtNeg:Nat}
 (hr:ms.length=r) {wf:WF}
 {H:SS} (hHM:∀ A∈H,A⊆ms.toFinset)
 {es:LN} {rP:Nat->Bool} {st:Z4_}
 (hinv:Z4d r k wo W (ms.map wf) ms H es rP st)
 (hrem1:∀ a < 2 ^ r,Z5o r a=1->rP a=true->mS≤ k+1)
 (hexH:∀ y∈es,Z3L ms y∉H)
 (hcomp:∀ A∈H,Z4Z k wo (ms.map wf) (Z3M ms A)< W->
  rP (Z3M ms A)=true)
 (hcp:uC≠0->
  (H.filter (fun A=>A.card=1)).card≤ (if uC=2 then 3 else 2))
 (hok:Z3T W uC tP tgtNeg
  (Z4i k wo W mS (ms.map wf) (List.range r)) st=true):
 (tP:Int)-(tgtNeg:Int)≤
  ∑ A∈H,(2*((k*wo+∑ i∈A,wf i:Nat):Int)-(W:Int)):=by
 let ws:=ms.map wf;have v33:∀ {A:SF},A⊆ms.toFinset->
  (2*((k*wo+∑ i∈A,wf i:Nat):Int)-(W:Int))=
   ((Z4Z k wo ws (Z3M ms A):Int)-(W:Int)):=by
  intro A hA
  have hsm:∑ i∈A,wf i=Z5f ws (Z3M ms A):=by
   conv_lhs=>rw[← ZH ms hn hA]
   exact Q4 wf ms hn _
  simp[Z4Z,ws,hsm]
 have v36:(∑ A∈H,(2*((k*wo+∑ i∈A,wf i:Nat):Int)-(W:Int)))=
  ∑ A∈H,((Z4Z k wo ws (Z3M ms A):Int)-(W:Int)):=
  qh rfl (fun A hA=>v33 (hHM A hA))
 rw[v36];let SG:SS:=st.Gs.toFinset.image (Z3L ms)
 have v15:SG⊆H:=by
  intro A hA;obtain ⟨a,ha,rfl⟩:=qI.mp hA;exact hinv.memH a (qM.mp ha)
 have v12:Set.InjOn (Z3L ms) (st.Gs.toFinset:Set Nat):=by
  intro a ha b hb heq;exact Q2 ms hn (hr ▸ hinv.lt a (qM.mp ha))
   (hr ▸ hinv.lt b (qM.mp hb)) heq
 have v24:SG.card=st.cC:=by
  dsimp[SG];rw[card_image_of_injOn v12,qT hinv.nd,hinv.curCnt_eq]
 have v31:∑ A∈SG,((Z4Z k wo ws (Z3M ms A):Int)-(W:Int))=
  (st.cP:Int)-(st.cC*W:Int):=by
  rw[sum_sub_distrib,sum_const];simp only[v24]
  have hp:(∑ A∈SG,(Z4Z k wo ws (Z3M ms A):Int))=(st.cP:Int):=by
   dsimp[SG];rw[sum_image v12];have v7:∑ a∈st.Gs.toFinset,(Z4Z k wo ws (Z3M ms (Z3L ms a)):Int)=
    ∑ a∈st.Gs.toFinset,(Z4Z k wo ws a:Int):=by
    apply qh rfl;intro a ha;rw[ZI ms hn (hr ▸ hinv.lt a (qM.mp ha))]
   have hmc:∀ l:LN,(l.map (fun a=>(Z4Z k wo ws a:Int))).sum=((l.map (Z4Z k wo ws)).sum:Int):=fun l=>by induction l with | nil=>simp | cons a t ih=>simp[ih]
   have v40:∑ a∈st.Gs.toFinset,(Z4Z k wo ws a:Int)=(st.cP:Int):=by rw[List.sum_toFinset _ hinv.nd,hmc,← hinv.curP_eq]
   rw[v7,v40]
  rw[hp,nsmul_eq_mul]
 rw[← sum_sdiff v15,v31];let Hrem:=(H \ SG).filter (fun A=>st.rM.testBit (Z3M ms A));let Hpos:=(H \ SG)\ Hrem;have v0:Hrem⊆H \ SG:=qFs _ _
 have v14:0≤ ∑ A∈Hpos,((Z4Z k wo ws (Z3M ms A):Int)-(W:Int)):=by
  apply sum_nonneg;intro A hA;obtain ⟨hAS,hAnR⟩:=qSd.mp hA;obtain ⟨hAH,hAnSG⟩:=qSd.mp hAS
  have hnb:st.rM.testBit (Z3M ms A)=false:=by
   cases hb:st.rM.testBit (Z3M ms A)
   · rfl
   · exact False.elim (hAnR (qF.mpr ⟨hAS,hb⟩))
  have v46:Z3M ms A∉st.Gs:=by
   intro hg;apply hAnSG;exact qI.mpr ⟨Z3M ms A,qM.mpr hg,
    ZH ms hn (hHM A hAH)⟩
  have v47:Z3M ms A∉es:=by
   intro hex;apply hexH _ hex;rwa[ZH ms hn (hHM A hAH)]
  have hge:W≤ Z4Z k wo ws (Z3M ms A):=by
   by_contra v9;push Not at v9;have hp:=hcomp A hAH v9;have v3:=(hinv.rem_spec (Z3M ms A)).mpr ⟨hp,v46,v47⟩;simp[hnb] at v3
  omega
 have v18:∀ A∈Hrem,Z4Z k wo ws (Z3M ms A)< W:=by
  intro A hA;have v3:=(qF.mp hA).2;exact hinv.rem_neg _ ((hinv.rem_spec _).mp v3).1
 have v19:∑ A∈Hrem,((Z4Z k wo ws (Z3M ms A):Int)-(W:Int))=
  -((∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A)):Nat):Int):=by
  have v7:∑ A∈Hrem,((Z4Z k wo ws (Z3M ms A):Int)-(W:Int))=
   ∑ A∈Hrem,-((W-Z4Z k wo ws (Z3M ms A):Nat):Int):=by
   apply qh rfl;intro A hA;have v9:=v18 A hA;omega
  rw[v7,sum_neg_distrib];congr 1;induction Hrem using Finset.induction with
  | empty=>simp
  | insert a S ha ih=>simp only[sum_insert ha,Nat.cast_add,ih]
 rw[← sum_sdiff v0,v19]
 refine le_trans ?_ (add_le_add (le_add_of_nonneg_left (by dsimp only[Hpos] at v14;convert v14)) le_rfl)
 have v4:∀ {T:SS},T⊆Hrem->
  Set.InjOn (Z3M ms) (T:Set (SF)):=by
  intro T hT A hA B hB heq;have hAM:=hHM A (qSd.mp (v0 (hT hA))).1;have hBM:=hHM B (qSd.mp (v0 (hT hB))).1
  calc A=Z3L ms (Z3M ms A):=(ZH ms hn hAM).symm
   _=Z3L ms (Z3M ms B):=by rw[heq]
   _=B:=ZH ms hn hBM
 let Srem:=(Finset.range (2 ^ r)).filter (fun a=>st.rM.testBit a);by_cases huc0:uC=0
 · subst huc0;dsimp[Z3T] at hok
   by_cases hfast:tP+st.cC*W+st.rS≤ st.cP+tgtNeg
   · have v35:Hrem.image (Z3M ms)⊆Srem:=fun x hx=>by obtain ⟨A,hA,rfl⟩:=qI.mp hx;exact qF.mpr ⟨qMr.mpr (hr ▸ VK ms A),(qF.mp hA).2⟩
     have hle:∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A))≤ st.rS:=by
      rw[hinv.remSum_eq]
      calc _=∑ a∈Hrem.image (Z3M ms),(W-Z4Z k wo ws a):=(sum_image (f:=fun a=>W-Z4Z k wo ws a) (v4 Subset.rfl)).symm
      _≤ _:=Yd v35
     omega
   rw[if_neg (by simp only[ble_eq];exact hfast)] at hok;simp at hok
 · dsimp[Z3T] at hok
   by_cases hfast:tP+st.cC*W+st.rS≤ st.cP+tgtNeg
   · have v35:Hrem.image (Z3M ms)⊆Srem:=by
      intro x hx;obtain ⟨A,hA,rfl⟩:=qI.mp hx;exact qF.mpr ⟨qMr.mpr (hr ▸ VK ms A),(qF.mp hA).2⟩
     have hle:∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A))≤ st.rS:=by
      rw[hinv.remSum_eq]
      calc ∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A))
       = ∑ a∈Hrem.image (Z3M ms),(W-Z4Z k wo ws a):=(sum_image (f:=fun a=>W-Z4Z k wo ws a) (v4 Subset.rfl)).symm
       _≤ ∑ a∈Srem,(W-Z4Z k wo ws a):=Yd v35
     omega
   rw[if_neg (by simp only[ble_eq];exact hfast),if_neg (by simp only[beq_eq];exact huc0)] at hok;set rp:=z3Lp st.G st.rM (Z4i k wo W mS ws (List.range r)) 0 0 0 0 0 0;have hzsp:=z3Ls st.G st.rM (Z4i k wo W mS ws (List.range r)) 0 0 0 0 0 0 []
     ⟨le_rfl,le_rfl,fun l v _ hsub _=>by obtain rfl:=List.subperm_nil.mp hsub;simp⟩
   dsimp only at hzsp;change rp.1=_∧rp.2.1=_∧rp.2.2.1=_∧_ at hzsp
   have hc1_not:¬ ble rp.2.1 ((if beq uC 2 then 3 else 2)-rp.1)=true:=by
     intro hc1;rw[if_pos hc1] at hok;simp at hok
   rw[if_neg hc1_not,ble_eq] at hok;have hsings:=Xz k wo W mS ws (G:=st.G) (rM:=st.rM) (List.range r);set res:=Z3S st.G st.rM (Z4i k wo W mS ws (List.range r));let H1:=Hrem.filter (fun A=>A.card=1);let Hoth:=Hrem \ H1;let S1:=Srem.filter (fun a=>Z5o r a=1);have v11:S1⊆Srem:=qFs _ _;have v2:H1⊆Hrem:=qFs _ _
   have v8:res.2.2=∑ a∈S1,(W-Z4Z k wo ws a):=by
     rw[hsings.2.1,hsings.2.2.sum_eq];let fbs:=(List.range r).filter (fun b=>
      mS≤ k+1&&Z4Z k wo ws (2 ^ b)< W&&st.rM.testBit (2 ^ b))
     have v30:fbs.Nodup:=List.nodup_range.filter _;have v23:Set.InjOn (fun b:Nat=>2 ^ b) (fbs.toFinset:Set Nat):=
      fun _ _ _ _ heq=>Z1S heq
     have v44:fbs.toFinset.image (fun b=>2 ^ b)=S1:=by
      ext a;simp only[qI,qM,fbs,qB,qR,
       qA,qD,S1,Srem,qF,qMr]
      constructor
      · rintro ⟨b,⟨hbr,⟨⟨_,_⟩,v3⟩⟩,rfl⟩
        refine ⟨⟨pow_lt_pow_right (by omega) hbr,v3⟩,?_⟩;exact (YL r (2 ^ b) (pow_lt_pow_right (by omega) hbr)).mpr
         ⟨b,hbr,rfl⟩
      · rintro ⟨⟨har,v3⟩,v5⟩
        obtain ⟨b,hbr,rfl⟩:=(YL r a har).mp v5;have hremP:=(hinv.rem_spec (2 ^ b)).mp v3;have v25:mS≤ k+1:=hrem1 (2 ^ b) har v5 hremP.1;have v9:Z4Z k wo ws (2 ^ b)< W:=hinv.rem_neg _ hremP.1;exact ⟨b,⟨hbr,⟨⟨v25,v9⟩,v3⟩⟩,rfl⟩
     rw[← v44,sum_image v23,← List.sum_toFinset _ v30]
   have hc1Sum_le:res.2.2≤ st.rS:=by
     rw[v8,hinv.remSum_eq];exact Yd v11
   have hoth_le:∑ A∈Hoth,(W-Z4Z k wo ws (Z3M ms A))≤ st.rS-res.2.2:=by
     have v34:Hoth.image (Z3M ms)⊆Srem \ S1:=by
      intro x hx;obtain ⟨A,hA,rfl⟩:=qI.mp hx;obtain ⟨hAR,hAn1⟩:=qSd.mp hA;have hmS:Z3M ms A∈Srem:=
       qF.mpr ⟨qMr.mpr (hr ▸ VK ms A),(qF.mp hAR).2⟩
      have v42:A.card≠1:=fun hc1=>hAn1 (qF.mpr ⟨hAR,hc1⟩)
      have v5:Z5o r (Z3M ms A)≠1:=by
       have hAM:=hHM A (qSd.mp (v0 hAR)).1;rw[← hr,← Xs ms hn (Z3M ms A),ZH ms hn hAM];exact v42
      exact qSd.mpr ⟨hmS,fun hs1=>v5 (qF.mp hs1).2⟩
     have v37:∑ a∈Srem \ S1,(W-Z4Z k wo ws a)=st.rS-res.2.2:=by
      have hs:=sum_sdiff v11 (f:=fun a=>W-Z4Z k wo ws a);rw[← hinv.remSum_eq,← v8] at hs;omega
     rw[← v37]
     calc ∑ A∈Hoth,(W-Z4Z k wo ws (Z3M ms A))
      = ∑ a∈Hoth.image (Z3M ms),(W-Z4Z k wo ws a):=
       (sum_image (f:=fun a=>W-Z4Z k wo ws a)
        (v4 (sdiff_subset (s:=Hrem) (t:=H1)))).symm
      _≤ ∑ a∈Srem \ S1,(W-Z4Z k wo ws a):=Yd v34
   have hg1_le:res.1≤ (SG.filter (fun A=>A.card=1)).card:=by
     rw[hsings.1];let Bs:=((List.range r).filter (fun b=>st.G.testBit (2 ^ b))).toFinset;have hBs:Bs.card=((List.range r).filter (fun b=>st.G.testBit (2 ^ b))).length:=
      qT (List.nodup_range.filter _)
     rw[← hBs];apply card_le_card_of_injOn (fun b=>Z3L ms (2 ^ b))
     · intro b hb;obtain ⟨hbr,hgb⟩:=qB.mp (qM.mp hb);rw[qR,← hr] at hbr;have hbG:2 ^ b∈st.Gs:=(hinv.bit _).mp hgb;refine qF.mpr ⟨qI.mpr ⟨2 ^ b,qM.mpr hbG,rfl⟩,?_⟩;dsimp only;rw[Xu ms hbr,qw]
     · intro b1 hb1 b2 hb2 heq;have h1:=qR.mp (qB.mp (qM.mp hb1)).1;have h2:=qR.mp (qB.mp (qM.mp hb2)).1;rw[← hr] at h1 h2;dsimp only at heq;rw[Xu ms h1,Xu ms h2,singleton_inj] at heq;exact Fin.val_eq_of_eq ((List.nodup_iff_injective_get.mp hn) (a₁:=⟨b1,h1⟩) (a₂:=⟨b2,h2⟩) heq)
   have v32:Disjoint (SG.filter (fun A=>A.card=1)) H1:=by
     rw[disjoint_left];intro A hAS v16;exact (qSd.mp (v0 (v2 v16))).2 (qF.mp hAS).1
   have v28:(SG.filter (fun A=>A.card=1))∪H1⊆H.filter (fun A=>A.card=1):=by
     intro A hA;rcases mem_union.mp hA with h1|h2
     · exact qF.mpr ⟨v15 (qF.mp h1).1,(qF.mp h1).2⟩
     · exact qF.mpr ⟨(qSd.mp (v0 (v2 h2))).1,(qF.mp h2).2⟩
   let v6:=if uC=2 then 3 else 2;let v1:=v6-res.1
   have v21:H1.card≤ v1:=by
     have h1:=qL v28;rw[qCu v32] at h1;have hlim:=hcp huc0;dsimp[v1,v6];omega
   let l₂:=(H1.toList.map (Z3M ms)).map (fun a=>W-Z4Z k wo ws a)
   have v41:Subperm l₂ res.2.1:=by
     apply Subperm.trans _ hsings.2.2.symm.subperm;let fbs:=(List.range r).filter (fun b=>
      mS≤ k+1&&Z4Z k wo ws (2 ^ b)< W&&st.rM.testBit (2 ^ b))
     have v39:(H1.toList.map (Z3M ms)).Nodup:=
      List.Nodup.map_on (fun x hx y hy=>
       v4 v2 (qp.mp hx) (qp.mp hy)) H1.nodup_toList
     have v27:Subperm (H1.toList.map (Z3M ms)) (fbs.map (fun b=>2 ^ b)):=by
      apply List.Nodup.subperm v39;intro a ha;obtain ⟨A,hA,rfl⟩:=List.mem_map.mp ha;have v16:=qp.mp hA;have hAR:=v2 v16;have hAc:A.card=1:=(qF.mp v16).2;have har:Z3M ms A < 2 ^ r:=hr ▸ VK ms A;have v3:st.rM.testBit (Z3M ms A)=true:=(qF.mp hAR).2
      have v5:Z5o r (Z3M ms A)=1:=by
       have hAM:=hHM A (qSd.mp (v0 hAR)).1;rw[← hr,← Xs ms hn (Z3M ms A),ZH ms hn hAM];exact hAc
      obtain ⟨b,hbr,hpow⟩:=(YL r _ har).mp v5;have hremP:=(hinv.rem_spec (Z3M ms A)).mp v3;have v25:=hrem1 _ har v5 hremP.1;have v9':Z4Z k wo ws (Z3M ms A)< W:=hinv.rem_neg _ hremP.1;rw[List.mem_map];refine ⟨b,qB.mpr ⟨qR.mpr hbr,?_⟩,hpow.symm⟩;rw[← hpow];simp[v25,v9',v3]
     obtain ⟨l',hp',hsub'⟩:=v27;have v22:=hsub'.map (fun a=>W-Z4Z k wo ws a);dsimp only[fbs] at v22;rw[List.map_map] at v22;exact ⟨l'.map (fun a=>W-Z4Z k wo ws a),hp'.map _,v22⟩
   have hl₂_len:l₂.length≤ v1:=by simpa[l₂,q3] using v21
   have hv1_le3:v1≤ 3:=by dsimp[v1,v6];split_ifs <;> omega
   have v26:l₂.sum≤ t3v v1 rp.2.2.2.1 rp.2.2.2.2.1 rp.2.2.2.2.2:=hzsp.2.2.2 l₂ v1 hv1_le3 (by simpa using v41) hl₂_len
   have hl₂_sum:l₂.sum=∑ A∈H1,(W-Z4Z k wo ws (Z3M ms A)):=by
     dsimp[l₂];rw[List.map_map];simp
   have v10:∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A))=
      (∑ A∈Hoth,(W-Z4Z k wo ws (Z3M ms A)))+
      ∑ A∈H1,(W-Z4Z k wo ws (Z3M ms A)):=by
     rw[← sum_sdiff v2]
   have vr1:rp.1=res.1:=by simpa[res] using hzsp.1
   have vr22:rp.2.2.1=res.2.2:=by simpa[res] using hzsp.2.2.1
   have v29:(if beq uC 2 then 3 else 2)-rp.1=v1:=by
     rw[vr1];dsimp[v1,v6];cases uC<;>simp
   have hdef_le:∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A))≤
      (st.rS-rp.2.2.1)+t3v ((if beq uC 2 then 3 else 2)-rp.1) rp.2.2.2.1 rp.2.2.2.2.1 rp.2.2.2.2.2:=by
     rw[v29,vr22,v10,← hl₂_sum];omega
   have hadd:tP+st.cC*W+((st.rS-rp.2.2.1)+t3v ((if beq uC 2 then 3 else 2)-rp.1) rp.2.2.2.1 rp.2.2.2.2.1 rp.2.2.2.2.2)≤ st.cP+tgtNeg:=by simpa[Nat.add_assoc] using hok
   have htot:tP+st.cC*W+∑ A∈Hrem,(W-Z4Z k wo ws (Z3M ms A))≤ tP+st.cC*W+((st.rS-rp.2.2.1)+t3v ((if beq uC 2 then 3 else 2)-rp.1) rp.2.2.2.1 rp.2.2.2.2.1 rp.2.2.2.2.2):=Nat.add_le_add_left hdef_le _
   have:=le_trans htot hadd;omega
structure Z4w where
 r:Nat
 wo:Nat
 W:Nat
 ws:LN
 gS:LN
 pS:LN
 pB:Nat
structure Cfg where
 ba:Z4w
 k:Nat
 tg:LN
 tB:Nat
 mS:Nat
 uC:Nat
 fE:Bool:=false
 fN:Bool:=false
abbrev Cfg.r (c:Cfg):=c.ba.r
abbrev Cfg.W (c:Cfg):=c.ba.W
abbrev Cfg.wo (c:Cfg):=c.ba.wo
abbrev Cfg.ws (c:Cfg):=c.ba.ws
abbrev Cfg.gS (c:Cfg):=c.ba.gS
abbrev Cfg.pS (c:Cfg):=c.ba.pS
abbrev Cfg.pB (c:Cfg):=c.ba.pB
def zJf:LN->Nat->Nat
 | [],_=>0 | _ :: _,0=>0
 | i :: is,g+1=>let r:=zJf is (sr (g+1) 1);if beq (land (g+1) 1) 1 then lor (sl 1 i) r else r
lemma zJ0:∀ is,Z1J is 0=0 | []=>rfl | _ :: is=>by simp[Z1J,zJ0 is]
lemma zJe:∀ is g,zJf is g=Z1J is g
 | [],0=>rfl | [],g+1=>rfl | i :: is,0=>by simp[zJf,zJ0]
 | i :: is,g+1=>by
  dsimp only[zJf,Z1J];rw[zJe is _]
  have h1:sr (g+1) 1=(g+1)/2:=by change (g+1)>>> 1=_;rw[qSr,pow_one]
  have hm:land (g+1) 1=(g+1)% 2:=and_one_is_mod (g+1);rw[h1];simp only[hm]
  cases h:(g+1)% 2 with
  | zero=>rw[show beq 0 1=false from rfl];simp
  | succ k=>
   have hk:k=0:=by have:=mod_lt (g+1) (by omega:0 < 2);omega
   subst hk;rw[show beq 1 1=true from rfl];simp[qSl]
def qBf (gS p:LN):Bool:=gS.all (fun g=>gS.contains (zJf p g))
def Qb (gS p:LN):Bool:=gS.all (fun g=>gS.contains (Z1J p g))
lemma qBe (gS p:LN):qBf gS p=Qb gS p:=List.all_congr rfl fun g=>by rw[zJe]
def zOf (r:Nat) (p:LN):Bool:=beq p.length r&&p.Nodup&&p.all (fun i=>ble (i+1) r)
lemma zOe (r:Nat) (p:LN):zOf r p=Z3O r p:=by
 dsimp[zOf,Z3O]
 have h1:beq p.length r=(p.length==r):=by rw[Bool.eq_iff_iff];simp[beq_eq]
 have hlt (a b:Nat):(a+1≤ b)=(a < b):=propext Nat.succ_le_iff
 have h2:p.all (fun i=>ble (i+1) r)=p.all (· < r):=List.all_congr rfl fun i=>by rw[Bool.eq_iff_iff];simp[ble_eq,hlt]
 rw[h1,h2]
def zqf (ws p:LN):Bool:=(List.range ws.length).all (fun i=>beq (ws.getD i 0) (ws.getD (p.getD i 0) 0))
lemma zqe (ws p:LN):zqf ws p=Z3q ws p:=List.all_congr rfl fun i=>by rw[Bool.eq_iff_iff];simp[beq_eq]
def Z3U (b:Z4w):Bool:=
 ble b.r 7&&beq b.ws.length b.r&&b.gS.all (fun g=>ble (g+1) (sl 1 b.r))&&
  b.pS.all (fun c=>let p:=Z3p b.r c;zOf b.r p&&zqf b.ws p&&qBf b.gS p)
inductive P4 (α:Type)
 | leaf (v:α)
 | node4 (a b c d:P4 α)
 | empty
def P4.gA {α:Type}:Nat->P4 α->Nat->Option α
 | _,.leaf v,_=>some v
 | _,.empty,_=>none
 | sh+2,.node4 a b c d,i=>
  match land (sr i sh) 3 with
  | 0=>P4.gA sh a i
  | 1=>P4.gA sh b i
  | 2=>P4.gA sh c i
  | _=>P4.gA sh d i
 | _,.node4 _ _ _ _,_=>none
structure PTab (α:Type) where
 len:Nat
 sh:Nat
 tree:P4 α
abbrev PT:=PTab (Nat × Nat)
def PTab.get? {α:Type} (t:PTab α) (i:Nat):Option α:=
 if ble t.len i then none else P4.gA t.sh t.tree i
def p4 {α:Type}:List (P4 α)->List (P4 α)
 | a :: b :: c :: d :: rest=>.node4 a b c d :: p4 rest
 | [a,b,c]=>[.node4 a b c .empty]
 | [a,b]=>[.node4 a b .empty .empty]
 | [a]=>[.node4 a .empty .empty .empty]
 | []=>[]
def mP4 {α:Type}:Nat->Nat->List (P4 α)->Nat × P4 α
 | _,sh,[t]=>(sh,t)
 | fuel+1,sh,ts=>mP4 fuel (sh+2) (p4 ts)
 | _,sh,_=>(sh,.empty)
def mPT {α:Type} (xs:List α):PTab α:=
 let (sh,t):=mP4 6 0 (xs.map P4.leaf);⟨xs.length,sh,t⟩
def mL (pp:LN):Nat->Nat
 | 0=>0
 | i+1=>lor (mL pp i) (sl (Z3o pp i) (sl i 3))
def mH (pp:LN):Nat->Nat
 | 0=>0
 | i+1=>lor (mH pp i) (sl (Z3o pp (sl i 4)) (sl i 3))
def mNP (r:Nat) (pS:LN):PT:=
 mPT (pS.map (fun c=>let pp:=(Z3p r c).map (fun i=>sl 1 i);(mL pp 16,mH pp 8)))
def nO (r c lo hi:Nat):Bool:=
 let pp:=(Z3p r c).map (fun i=>sl 1 i);beq lo (mL pp 16)&&beq hi (mH pp 8)
def bOk (b:Z4w) (cg:LN):Bool:=
 Z3U b&&(cg==Z4u b.gS)&&Z4v b.r b.gS cg
def cO (cf:Cfg):Bool:=
 let b:=cf.ba;(cf.mS != 0||cf.tg.isEmpty)&&(2*(cf.k*b.wo+b.ws.sum)< 65536)
def lN (loTab hiTab g:Nat):Nat:=
 land (sr loTab (sl (land g 15) 3)) 0x7f+
  land (sr hiTab (sl (sr g 4) 3)) 0x7f
def VPF (lo hi M:Nat):LN->Bool
 | []=>true
 | x :: xs=>if beq (land (sr M (lN lo hi x)) 1) 1 then VPF lo hi M xs else false
def aV (M1:Nat) (e1:LN) (M2:Nat) (e2:LN):List (Nat × Nat)->Bool
 | []=>true
 | (lo,hi):: rest=>if VPF lo hi M1 e1 then (if VPF lo hi M2 e2 then aV M1 e1 M2 e2 rest else false) else false
def mF (x:Nat):LN->Bool
 | []=>false
 | y :: ys=>if beq x y then true else mF x ys
def nF:LN->Bool
 | []=>true
 | x :: xs=>if mF x xs then false else nF xs
def YkF (n rj:Nat) (idxs ws gS:LN):Bool:=
 !(beq rj 0)&&beq idxs.length rj&&nF idxs&&idxs.all (fun i=>ble (i+1) n)&&gS.all (fun g=>mF (zJf idxs g) ws)
def Z3tF (mask:Nat) (gS Gs:LN) (idx:Nat):Option Nat:=
 if ble (idx+1) gS.length then gS[idx]? else (Gs[idx-gS.length]?).map (fun a=>a+mask)
def Z1OF (mask:Nat) (gS Gs:LN):LN->Option (LN)
 | []=>some []
 | idx :: rest=>match Z3tF mask gS Gs idx,Z1OF mask gS Gs rest with | some w,some ws=>some (w :: ws) | _,_=>none
def VLF (r k mS mask:Nat) (gS Gs:LN) (t:Nat) (wi:LN):Bool:=
 if beq t 0 then
  match wi with
  | [idx]=>if ble gS.length idx then match Gs[idx-gS.length]? with
   | some a=>!(beq k 0&&beq a 0)&&ble (k+zOo r a+1) mS | none=>false else false
  | _=>false
 else match Z1OF mask gS Gs wi with
  | none=>false
  | some ws=>let n:=r+k
   if beq t 34 then match ws with
    | [w0,w1,w2]=>!(beq w0 w1)&&!(beq w0 w2)&&!(beq w1 w2)&&beq (zOo n w0) 3&&beq (zOo n w1) 3&&beq (zOo n w2) 3&&ble (zOo n (Z5p (Z5p w0 w1) w2)) 5
    | _=>false
   else if beq t 35 then match ws with
    | [w0,w1,w2,w3]=>!(beq w0 w1)&&!(beq w0 w2)&&!(beq w0 w3)&&!(beq w1 w2)&&!(beq w1 w3)&&!(beq w2 w3)&&beq (zOo n w0) 3&&beq (zOo n w1) 3&&beq (zOo n w2) 3&&beq (zOo n w3) 3&&ble (zOo n (Z5p (Z5p (Z5p w0 w1) w2) w3)) 6
    | _=>false
   else YkF n (Z4Y t) (Z3R n t ws) ws (Z3Q t)
def Z4x (M y:Nat):Nat:=lor M (sl 1 y)
def VQ (n:Nat):Nat->bS->LN × bS
 | 0,bs=>([],bs)
 | m+1,bs=>let (v,bs1):=bs.rB n;let (vs,bs2):=VQ n m bs1;(v :: vs,bs2)
def Z4y:Nat->Nat
 | 0=>1|34=>3|35=>4|1=>3|2=>4|3=>4|4=>2|5=>3|6=>5|7=>6|8=>4|9=>4|10=>4|11=>3|12=>3|13=>3|14=>4|16=>3|17=>2|18=>2|20=>2|22=>2|24=>2|25=>1|26=>3|27=>3|28=>2|29=>2|30=>2|31=>2|32=>1|_=>0
def gPN (pt:PT):LN->Option (List (Nat × Nat))
 | []=>some []
 | pi :: pis=>match pt.get? pi,gPN pt pis with | some p,some ps=>some (p :: ps) | _,_=>none
def VR (cf:Cfg) (cg:LN) (sings:List (Nat × Nat)) (pt:PT) (pV mask:Nat):
 Nat->bS->Z4_->LN->Nat->LN->Nat->Nat->Option bS
 | 0,_,_,_,_,_,_,_=>none
 | fuel+1,bs,st,bx,ex,es,tP,tN=>
  let b:=cf.ba;let (b0,bs1):=bs.rB1
  match b0 with
  | 0=>if Z3T b.W cf.uC tP tN sings st then some bs1 else none
  | _=>let (b1,bs2):=bs1.rB1
   match b1 with
   | 0=>let (x,bs3):=bs2.rB b.r
    if beq (land (sr st.rM x) 1) 0 then none
    else match VR cf cg sings pt pV mask fuel bs3 (Xy b.W pV cg st x) (x :: bx) ex es tP tN with
     | none=>none
     | some bs4=>VR cf cg sings pt pV mask fuel bs4 (Z51 b.W pV st x) bx (Z4x ex x) (x :: es) tP tN
   | _=>let (b2,bs3):=bs2.rB1
    match b2 with
    | 0=>let (rep,bs4):=bs3.rB b.r
     if beq (land (sr st.rM rep) 1) 0 then none
     else let (bm,bs4a):=bs4.rB1;let (m,bs5):=if beq bm 0 then (1,bs4a) else bs4a.rB 6
      if beq m 0 then none
      else let (pis,bs6):=VQ b.pB m bs5
       match gPN pt pis with
       | none=>none
       | some pps=>if !(aV st.G bx ex es pps) then none
        else match VR cf cg sings pt pV mask fuel bs6 (Xy b.W pV cg st rep) (rep :: bx) ex es tP tN with
         | none=>none
         | some bs7=>let xs:=rep :: pps.map (fun pr=>lN pr.1 pr.2 rep)
          VR cf cg sings pt pV mask fuel bs7 (Z4t b.W pV st xs) bx (xs.foldl Z4x ex) (xs++es) tP tN
    | _=>let (b3,bs4):=bs3.rB1
     match b3 with
     | 0=>let (x,bs5):=bs4.rB b.r;let (tIdx,bs6):=bs5.rB cf.tB
      match cf.tg[tIdx]? with
      | some t=>if beq (land (sr st.rM x) 1) 0 then none
       else let st1:=Xy b.W pV cg st x;let wb:=Z3n (b.gS.length+st1.Gs.length);let (wi,bs7):=VQ wb (Z4y t) bs6
        if VLF b.r cf.k cf.mS mask b.gS st1.Gs t wi then
         VR cf cg sings pt pV mask fuel bs7 (Z51 b.W pV st x) bx (Z4x ex x) (x :: es) tP tN else none
      | none=>none
     | _=>let (tIdx,bs5):=bs4.rB cf.tB
      match cf.tg[tIdx]? with
      | none=>none
      | some t=>let wb:=Z3n (b.gS.length+st.Gs.length);let (wi,bs6):=VQ wb (Z4y t) bs5
       if VLF b.r cf.k cf.mS mask b.gS st.Gs t wi then some bs6 else none
def Z4z (r k wo W mS:Nat) (fN:Bool) (ws:LN):Nat × Nat:=
 (List.range (2 ^ r)).foldl (fun (m,sm) a=>let p:=zZf k wo ws a
  if (!fN||a != 0)&&(if k==0&&a==0 then true else mS≤ k+zOo r a)&&p < W then (m+2 ^ a,sm+(W-p)) else (m,sm)) (0,0)
def Z3V (r k wo W mS:Nat) (ws:LN):List (Nat × Nat):=Z4i k wo W mS ws (List.range r)
def Z3W (cf:Cfg) (cg:LN) (pV:Nat):Z4_ × LN:=
 let b:=cf.ba;let (rm0,rs0):=Z4z b.r cf.k b.wo b.W cf.mS cf.fN b.ws;let v0:Z4_:=⟨0,[],0,0,rm0,rs0⟩
 if cf.mS==0 then (v0,[])
 else if cf.k==0||cf.fE then (Xy b.W pV cg v0 0,[0])
 else if cf.k==12-b.r then let top:=sl 1 b.r - 1;(Xy b.W pV cg v0 top,[top])
 else (v0,[])
def Z3X (cf:Cfg) (cg:LN) (pt:PT) (words:LN) (tP tN:Nat):Bool:=
 let b:=cf.ba
 cO cf&&
  let pV:=mkPv cf.k b.wo b.ws (sl 1 b.r);let mask:=sl (sl 1 cf.k - 1) b.r;let (st0,bxs0):=Z3W cf cg pV
  (VR cf cg (Z3V b.r cf.k b.wo b.W cf.mS b.ws) pt pV mask 64 (bS.init words) st0 bxs0 0 [] tP tN).isSome
inductive Skel
 | leaf (idx:Nat)
 | branch (x:Nat) (s1 s0:Skel)
 | orbit (rep:Nat) (pis:LN) (s1 s0:Skel)
 | elim (x t:Nat) (wi:LN) (s0:Skel)
def hIn (lo hi:Nat):Skel->Bool
 | .leaf j=>ble lo j&&ble (j+1) hi
 | .branch _ s1 s0=>hIn lo hi s1||hIn lo hi s0
 | .orbit _ _ s1 s0=>hIn lo hi s1||hIn lo hi s0
 | .elim _ _ _ s0=>hIn lo hi s0
inductive ASk
 | empty
 | leaf (idx:Nat)
 | branch (x:Nat) (s1 s0:ASk)
 | orbit (rep:Nat) (pis:LN) (s1 s0:ASk)
 | elim (x t:Nat) (wi:LN) (s0:ASk)
def mAS (lo hi:Nat):Skel->ASk
 | .leaf j=>if ble lo j&&ble (j+1) hi then .leaf j else .empty
 | .branch x s1 s0=>
  match mAS lo hi s1,mAS lo hi s0 with
  | .empty,.empty=>.empty
  | a1,a0=>.branch x a1 a0
 | .orbit rep pis s1 s0=>
  match mAS lo hi s1,mAS lo hi s0 with
  | .empty,.empty=>.empty
  | a1,a0=>.orbit rep pis a1 a0
 | .elim x t wi s0=>
  match mAS lo hi s0 with
  | .empty=>.empty
  | a0=>.elim x t wi a0
def ZTG (cf:Cfg) (cg:LN) (sings:List (Nat × Nat)) (pt:PT) (pV mask tP tN lo:Nat) (wss:List (LN)):
 ASk->Z4_->LN->Nat->LN->Bool
 | .empty,_,_,_,_=>true
 | .leaf j,st,bx,ex,es=>
  match wss[j-lo]? with | none=>false | some ws=>(VR cf cg sings pt pV mask 64 (bS.init ws) st bx ex es tP tN).isSome
 | .branch x a1 a0,st,bx,ex,es=>
  if beq (land (sr st.rM x) 1) 0 then false
  else ZTG cf cg sings pt pV mask tP tN lo wss a1 (Xy cf.W pV cg st x) (x :: bx) ex es&&
   ZTG cf cg sings pt pV mask tP tN lo wss a0 (Z51 cf.W pV st x) bx (Z4x ex x) (x :: es)
 | .orbit rep pis a1 a0,st,bx,ex,es=>
  if beq (land (sr st.rM rep) 1) 0||pis.isEmpty then false
  else match gPN pt pis with
   | none=>false
   | some pps=>if !(aV st.G bx ex es pps) then false
    else ZTG cf cg sings pt pV mask tP tN lo wss a1 (Xy cf.W pV cg st rep) (rep :: bx) ex es&&
     match a0 with
     | .empty=>true
     | _=>let xs:=rep :: pps.map (fun pr=>lN pr.1 pr.2 rep)
      ZTG cf cg sings pt pV mask tP tN lo wss a0 (Z4t cf.W pV st xs) bx (xs.foldl Z4x ex) (xs++es)
 | .elim x t wi a0,st,bx,ex,es=>
  if beq (land (sr st.rM x) 1) 0||!(cf.tg.contains t) then false
  else let st1:=Xy cf.W pV cg st x
   if VLF cf.r cf.k cf.mS mask cf.gS st1.Gs t wi then
    ZTG cf cg sings pt pV mask tP tN lo wss a0 (Z51 cf.W pV st x) bx (Z4x ex x) (x :: es) else false
def ZT (cf:Cfg) (cg:LN) (pt:PT) (sk:Skel) (lo:Nat) (wss:List (LN)) (tP tN:Nat):Bool:=
 let b:=cf.ba
 cO cf&&
  let pV:=mkPv cf.k b.wo b.ws (sl 1 b.r);let mask:=sl (sl 1 cf.k - 1) b.r;let (st0,bxs0):=Z3W cf cg pV;let sings:=Z3V b.r cf.k b.wo b.W cf.mS b.ws
  ZTG cf cg sings pt pV mask tP tN lo wss (mAS lo (lo+wss.length) sk) st0 bxs0 0 []
def Z1T:Skel->LN
 | .leaf i=>[i]
 | .branch _ s1 s0=>Z1T s1++Z1T s0
 | .orbit _ _ s1 s0=>Z1T s1++Z1T s0
 | .elim _ _ _ s0=>Z1T s0
def pF (F:SS) (M K:SF):
 SS:=
 (F.filter (fun X=>X \ M=K)).image (fun X=>X∩M)
lemma pFS (F:SS) (M K:SF):
 ∀ A∈pF F M K,A⊆M:=by
 intro A hA;obtain ⟨X,_,rfl⟩:=qI.mp hA;exact inter_subset_right
lemma projFiber_op {F:SS} (hc:∀ X∈F,∀ Y∈F,X∪Y∈F)
 {M V:SF} (hVF:V∈F) (hVM:V⊆M) (K:SF):
 ∀ A∈pF F M K,A∪V∈pF F M K:=by
 intro A hA;obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf;refine qI.mpr ⟨X∪V,qF.mpr ⟨hc X hXF V hVF,?_⟩,?_⟩
 · rw[union_sdiff_distrib,hXK,qi.mpr hVM,union_empty]
 · rw[qq,inter_eq_left.mpr hVM]
lemma ZB {e:Equiv.Perm (Fin 12)} {M K:SF}
 (he_out:∀ a∉M,e a=a) (F:SS):
 pF (F.image (Finset.image e.symm)) M K=
  (pF F M K).image (Finset.image e.symm):=by
 have v0:∀ a∉M,e.symm a=a:=fun a ha=>
  (e.symm_apply_eq).mpr (he_out a ha).symm
 have v1:∀ a∈M,e.symm a∈M:=by
  intro a ha;by_contra hnot;have:=he_out (e.symm a) hnot;rw[e.apply_symm_apply] at this;exact hnot (this ▸ ha)
 have v2:∀ X:SF,(X.image e.symm)\ M=X \ M:=by
  intro X;ext a;simp only[qSd,qI];constructor
  · rintro ⟨⟨b,hb,rfl⟩,hna⟩
    have v5:b∉M:=fun hm=>hna (v1 b hm);rw[v0 b v5];exact ⟨hb,v5⟩
  · rintro ⟨haX,hna⟩;exact ⟨⟨a,haX,v0 a hna⟩,hna⟩
 have v3:∀ X:SF,(X.image e.symm)∩M=(X∩M).image e.symm:=by
  intro X;ext a;simp only[mem_inter,qI];constructor
  · rintro ⟨⟨b,hb,rfl⟩,haM⟩
    have v4:b∈M:=by by_contra hnb;rw[v0 b hnb] at haM;exact hnb haM
    exact ⟨b,⟨hb,v4⟩,rfl⟩
  · rintro ⟨b,⟨hbX,v4⟩,rfl⟩;exact ⟨⟨b,hbX,rfl⟩,v1 b v4⟩
 ext A;simp only[pF,qI,qF];constructor
 · rintro ⟨Y,⟨⟨X,hXF,rfl⟩,hYK⟩,rfl⟩
   rw[v2] at hYK;rw[v3];exact ⟨X∩M,⟨X,⟨hXF,hYK⟩,rfl⟩,rfl⟩
 · rintro ⟨B,⟨⟨X,⟨hXF,hXK⟩,rfl⟩,rfl⟩⟩
   exact ⟨X.image e.symm,⟨⟨X,hXF,rfl⟩,by rw[v2,hXK]⟩,v3 X⟩
structure Z3Z (cf:Cfg) (ms ks:LF) (wf:WF)
 (F H:SS):Prop where
 hnF:(ms++ks).Nodup
 hr:ms.length=cf.r
 hk:ks.length=cf.k
 hws:cf.ws=ms.map wf
 hF_uc:∀ X∈F,∀ Y∈F,X∪Y∈F
 hFl:cf.mS≠0->∀ X∈F,X.Nonempty->cf.mS≤ X.card
 hFp:∀ t∈cf.tg,t≠0->¬ Z3r t F
 hgf:cf.mS≠0->∀ g∈cf.gS,Z3L ms g∈F
 hHe:H=pF F ms.toFinset ks.toFinset
 hHo:∀ g∈cf.gS,∀ A∈H,A∪Z3L ms g∈H
 hH_allowed:cf.mS≠0->∀ A∈H,
  (cf.k=0∧A=∅)∨cf.mS≤ cf.k+A.card
 hcp:cf.uC≠0->
  (H.filter (fun A=>A.card=1)).card≤ (if cf.uC=2 then 3 else 2)
 hno0:cf.fN=true->∅∉H
lemma XC {cf:Cfg} {ms ks:LF} {wf:WF}
 {F H:SS} (hs:Z3Z cf ms ks wf F H)
 {p:LN} (hv:Z3O cf.r p=true)
 (hg:Qb cf.gS p=true):
 let v0:ms.Nodup:=(qV.mp hs.hnF).1;let e:=Z3P ms v0 p (hs.hr ▸ hv)
 Z3Z cf ms ks wf (F.image (Finset.image e.symm)) (H.image (Finset.image e.symm)):=by
 intro v0 e;have v3:∀ a∉ms.toFinset,e a=a:=fun a ha=>
  Ya ms v0 p (hs.hr ▸ hv) (fun hm=>ha (qM.mpr hm))
 refine ⟨hs.hnF,hs.hr,hs.hk,hs.hws,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro X' hX' Y' hY';obtain ⟨X,hXF,rfl⟩:=qI.mp hX';obtain ⟨Y,hYF,rfl⟩:=qI.mp hY';rw[← image_union];exact qI.mpr ⟨X∪Y,hs.hF_uc X hXF Y hYF,rfl⟩
 · intro hms X' hX' hne;obtain ⟨X,hXF,rfl⟩:=qI.mp hX';rw[qK _ e.symm.injective];exact hs.hFl hms X hXF (by simpa using hne)
 · intro t ht htn hp;exact hs.hFp t ht htn (Yj e.symm hp)
 · intro hms g hgg
   have v4:Z1J p g∈cf.gS:=by simpa[qCm] using (qE.mp hg) g hgg
   have v5:Z3L ms (Z1J p g)∈F:=hs.hgf hms _ v4;have v1:(Z3L ms g).image e=Z3L ms (Z1J p g):=
    ZK ms v0 p (hs.hr ▸ hv) g
   have v2:((Z3L ms g).image e).image e.symm=Z3L ms g:=by ext x;simp
   rw[← v2,v1];exact qI.mpr ⟨_,v5,rfl⟩
 · rw[hs.hHe,ZB v3]
 · intro g hgg A' hA';obtain ⟨A,hAH,rfl⟩:=qI.mp hA'
   have v4:Z1J p g∈cf.gS:=by simpa[qCm] using (qE.mp hg) g hgg
   have v1:(Z3L ms g).image e=Z3L ms (Z1J p g):=
    ZK ms v0 p (hs.hr ▸ hv) g
   have v2:((Z3L ms g).image e).image e.symm=Z3L ms g:=by ext x;simp
   have hU:A∪Z3L ms (Z1J p g)∈H:=hs.hHo _ v4 A hAH;rw[← v2,v1,← image_union];exact qI.mpr ⟨_,hU,rfl⟩
 · intro hms A' hA';obtain ⟨A,hAH,rfl⟩:=qI.mp hA';rw[qK _ e.symm.injective,image_eq_empty];exact hs.hH_allowed hms A hAH
 · intro huc;have v6:(H.image (Finset.image e.symm)).filter (fun A=>A.card=1)=
    (H.filter (fun A=>A.card=1)).image (Finset.image e.symm):=by
    ext A;simp only[qF,qI];constructor
    · rintro ⟨⟨B,hBH,rfl⟩,hc1⟩
      rw[qK _ e.symm.injective] at hc1;exact ⟨B,⟨hBH,hc1⟩,rfl⟩
    · rintro ⟨B,⟨hBH,hc1⟩,rfl⟩
      exact ⟨⟨B,hBH,rfl⟩,by rw[qK _ e.symm.injective];exact hc1⟩
   rw[v6,qK _ (image_injective e.symm.injective)];exact hs.hcp huc
 · intro hne h0;obtain ⟨A,hAH,hAe⟩:=qI.mp h0;exact hs.hno0 hne ((image_eq_empty.mp hAe)▸ hAH)
def Z3_ (r k wo W mS:Nat) (fN:Bool) (ws:LN) (a:Nat):Bool:=
 a < 2 ^ r&&(!fN||a != 0)&&
  (if k==0&&a==0 then true else mS≤ k+Z5o r a)&&Z4Z k wo ws a < W
lemma Ye (P:Nat->Bool) (f:Nat->Nat):
 ∀ (l:LN) (m sm:Nat),
  l.Nodup->(∀ a∈l,m.testBit a=false)->
  let res:=l.foldl (fun (m,sm) a=>
   if P a then (m+2 ^ a,sm+f a) else (m,sm)) (m,sm)
  (∀ x,res.1.testBit x=true↔m.testBit x=true∨(x∈l∧P x=true))∧
  res.2=sm+∑ x∈l.toFinset.filter (fun a=>P a=true),f x
 | [],_,_,_,_=>by simp
 | a :: as,m,sm,hnd,hfresh=>by
  rw[q4] at hnd;have v3:m.testBit a=false:=hfresh a qG;dsimp only[List.foldl_cons];by_cases hPa:P a=true
  · simp only[hPa,↓reduceIte]
    have v2:∀ y∈as,(m+2 ^ a).testBit y=false:=by
     intro y hy;rw[ZF a m y v3];have v5:y≠a:=fun h=>hnd.1 (h ▸ hy);simp[v5,hfresh y (qO a hy)]
    have ih:=Ye P f as (m+2 ^ a) (sm+f a) hnd.2 v2;refine ⟨fun x=>?_,?_⟩
    · rw[ih.1 x,ZF a m x v3]
      by_cases hxa:x=a
      · subst hxa;simp[hPa]
      · simp only[qOr,qD,qC,hxa,false_or]
    · have v0:(a :: as).toFinset.filter (fun x=>P x=true)=
       insert a (as.toFinset.filter (fun x=>P x=true)):=by
       ext y;simp only[qF,qM,qC,qo];constructor
       · rintro ⟨rfl|hy,hPy⟩;left;rfl;right;exact ⟨hy,hPy⟩
       · rintro (rfl|⟨hy,hPy⟩);exact ⟨Or.inl rfl,hPa⟩;exact ⟨Or.inr hy,hPy⟩
      have v4:a∉as.toFinset.filter (fun x=>P x=true):=fun h=>
       hnd.1 (qM.mp (qF.mp h).1)
      rw[ih.2,v0,sum_insert v4];omega
  · have v1:P a=false:=qEf.mpr hPa;simp only[v1,qFl,↓reduceIte];have ih:=Ye P f as m sm hnd.2
     (fun y hy=>hfresh y (qO a hy))
    refine ⟨fun x=>?_,?_⟩
    · rw[ih.1 x,qC];constructor
      · rintro (hm|⟨hx,hPx⟩);exact Or.inl hm;exact Or.inr ⟨Or.inr hx,hPx⟩
      · rintro (hm|⟨rfl|hx,hPx⟩)
        · exact Or.inl hm
        · exact False.elim (false_ne_true (v1 ▸ hPx))
        · exact Or.inr ⟨hx,hPx⟩
    · have v0:(a :: as).toFinset.filter (fun x=>P x=true)=
       as.toFinset.filter (fun x=>P x=true):=by
       ext y;simp only[qF,qM,qC];constructor
       · rintro ⟨rfl|hy,hPy⟩
         · exact False.elim (false_ne_true (v1 ▸ hPy))
         · exact ⟨hy,hPy⟩
       · rintro ⟨hy,hPy⟩;exact ⟨Or.inr hy,hPy⟩
      rw[ih.2,v0]
lemma VT (r k wo W mS:Nat) (fN:Bool) (ws:LN):
 let rm:=Z4z r k wo W mS fN ws
 (∀ a,rm.1.testBit a=true↔Z3_ r k wo W mS fN ws a=true)∧
 rm.2=∑ a∈(Finset.range (2 ^ r)).filter (fun a=>rm.1.testBit a),
  (W-Z4Z k wo ws a):=by
 let P:=fun a=>(!fN||a != 0)&&
  (if k==0&&a==0 then true else mS≤ k+Z5o r a)&&Z4Z k wo ws a < W
 have h:=Ye P (fun a=>W-Z4Z k wo ws a)
  (List.range (2 ^ r)) 0 0 List.nodup_range (fun _ _=>zero_testBit _)
 have v0:Z4z r k wo W mS fN ws=
  (List.range (2 ^ r)).foldl (fun (m,sm) a=>
   if P a then (m+2 ^ a,sm+(W-Z4Z k wo ws a)) else (m,sm)) (0,0):=by
  dsimp[Z4z];simp only[z4e,z5o,P]
 change let rm:=Z4z r k wo W mS fN ws;_;refine ⟨fun a=>?_,?_⟩
 · rw[v0,h.1 a];simp only[zero_testBit,qFl,false_or,qR,Z3_,P,
    qA,qD]
   tauto
 · rw[v0,h.2,zero_add]
   congr 1;ext a;simp only[qF,qM,qR,qMr];have h1:=h.1 a;simp only[zero_testBit,qFl,false_or,qR] at h1;rw[h1];tauto
lemma Z40:∀ r,Z5o r 0=0
 | 0=>rfl
 | r+1=>by simp[Z5o,Z40 r]
lemma Z3w {r k wo W mS:Nat} {fne:Bool} {ws:LN} {a:Nat}
 (h:Z3_ r k wo W mS fne ws a=true):a < 2 ^ r:=by
 simp only[Z3_,qA,qD] at h;exact h.1.1.1
lemma Z1U {r k wo W mS:Nat} {fne:Bool} {ws:LN} {a:Nat}
 (h:Z3_ r k wo W mS fne ws a=true):Z4Z k wo ws a < W:=by
 simp only[Z3_,qA,qD] at h;exact h.2
lemma VU {r k wo W mS:Nat} {fne:Bool} {ws:LN} {a:Nat}
 (hpop:Z5o r a=1) (h:Z3_ r k wo W mS fne ws a=true):mS≤ k+1:=by
 have v1:a≠0:=by intro h0;subst h0;simp[Z40] at hpop
 simp only[Z3_,qA,qD] at h;have h1:=h.1.2
 have v0:¬ ((k==0)=true∧(a==0)=true):=by simp[v1]
 rw[if_neg v0,qD] at h1;omega
lemma VV {cf:Cfg} {ms ks:LF} {wf:WF}
 {F H:SS} (hs:Z3Z cf ms ks wf F H)
 {A:SF} (hAH:A∈H)
 (hlt:Z4Z cf.k cf.wo (ms.map wf) (Z3M ms A)< cf.W):
 Z3_ cf.r cf.k cf.wo cf.W cf.mS cf.fN cf.ws
  (Z3M ms A)=true:=by
 have v0:ms.Nodup:=(qV.mp hs.hnF).1;have v2:A⊆ms.toFinset:=pFS F ms.toFinset ks.toFinset A (hs.hHe ▸ hAH);have v3:Z3M ms A < 2 ^ cf.r:=hs.hr ▸ VK ms A;simp only[Z3_,qA,qD];refine ⟨⟨⟨v3,?_⟩,?_⟩,hs.hws ▸ hlt⟩
 · cases hne:cf.fN
   · simp
   · have v4:A≠∅:=fun hAe=>hs.hno0 hne (hAe ▸ hAH)
     have v1:Z3M ms A≠0:=fun hm=>v4 (by
      rw[← ZH ms v0 v2,hm,Xr])
     simp[v1]
 · by_cases hms:cf.mS=0
   · split_ifs
     · rfl
     · rw[qD,hms];exact zero_le _
   · have v5:=hs.hH_allowed hms A hAH
     have hcard:Z5o cf.r (Z3M ms A)=A.card:=by rw[← hs.hr,← Xs ms v0,ZH ms v0 v2]
     rcases v5 with ⟨hk0,hAe⟩|hle
     · have v1:Z3M ms A=0:=by
        rw[hAe];simpa[Xr] using ZI ms v0 (two_pow_pos _)
       simp[hk0,v1]
     · split_ifs
       · rfl
       · rw[qD];omega
lemma Y2 {cf:Cfg} {ms ks:LF} {wf:WF}
 {F H:SS} (hs:Z3Z cf ms ks wf F H):
 ∀ A∈H,∀ B∈H,A∪B∈H:=by
 intro A hA B hB;rw[hs.hHe] at hA hB ⊢;obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨Y,hYf,rfl⟩:=qI.mp hB;obtain ⟨hXF,hXK⟩:=qF.mp hXf;obtain ⟨hYF,hYK⟩:=qF.mp hYf;refine qI.mpr ⟨X∪Y,qF.mpr ⟨hs.hF_uc X hXF Y hYF,?_⟩,?_⟩
 · rw[union_sdiff_distrib,hXK,hYK,union_idempotent]
 · exact qq X Y ms.toFinset
structure Z4m (cf:Cfg) (ms:LF) (H:SS) (cg:LN) (st:Z4_) (bx:LN) (ex:Nat) (es:LN):Prop where
 core:Z4d cf.r cf.k cf.wo cf.W cf.ws ms H es
  (Z3_ cf.r cf.k cf.wo cf.W cf.mS cf.fN cf.ws) st
 s_cg:∀ a∈st.Gs,∀ g∈cg,(a|||g)∈st.Gs
 s_uc:∀ a∈st.Gs,∀ b∈st.Gs,(a|||b)∈st.Gs
 bL:∀ y∈bx,y < 2 ^ cf.r
 bG:∀ (p Ms:LN),Z3O cf.r p=true->Qb cf.gS p=true->
  (∀ a∈Ms,∀ g∈cg,(a|||g)∈Ms)->(∀ a∈Ms,∀ b∈Ms,(a|||b)∈Ms)->
  (∀ y∈bx,Z1J p y∈Ms)->∀ a∈st.Gs,Z1J p a∈Ms
 eL:∀ y∈es,y < 2 ^ cf.r
 eB:∀ a,ex.testBit a=true↔a∈es
 eH:∀ y∈es,Z3L ms y∉H
lemma YN (M y a:Nat):(Z4x M y).testBit a=true↔M.testBit a=true∨a=y:=by
 dsimp[Z4x];change (M|||1 <<< y).testBit a=true↔_;rw[testBit_lor,qSl,qZ,qk];by_cases ha:a=y
 · subst ha;simp
 · simp[ha,Ne.symm ha]
lemma Qd (xs:LN) (ex a:Nat):(xs.foldl Z4x ex).testBit a=true↔ex.testBit a=true∨a∈xs:=by
 induction xs generalizing ex with | nil=>simp | cons x xs ih=>simp only[List.foldl_cons,qC];rw[ih (Z4x ex x),YN];tauto
lemma XA:∀ {r:Nat} {p:LN} {x:Nat},(∀ j∈p,j < r)->Z1J p x < 2 ^ r
 | _,[],_,_=>by dsimp[Z1J];exact two_pow_pos _
 | r,j :: js,x,hp=>by
  have hj:j < r:=hp j qG;have v0:=XA (r:=r) (p:=js) (x:=x/2) (fun w hw=>hp w (qO j hw));dsimp[Z1J];apply q5 _ v0;split_ifs
  · exact pow_lt_pow_right (by omega) hj
  · exact two_pow_pos _
lemma zJl:∀ (p:LN) (u v:Nat),Z1J p (u|||v)=Z1J p u|||Z1J p v
 | [],u,v=>by simp[Z1J]
 | i :: is,u,v=>by
  dsimp[Z1J]
  have hd:(u|||v)/2=u/2|||v/2:=q8 fun j=>by change ((u|||v)>>> 1).testBit j=(u >>> 1|||v >>> 1).testBit j;simp[testBit_shiftRight]
  have hm:(u|||v)% 2=1↔(u % 2=1∨v % 2=1):=by
   have tb:∀ a:Nat,a % 2=1↔a.testBit 0=true:=fun a=>by rw[testBit_zero];cases qn a with | inl h=>simp[h] | inr h=>simp[h]
   rw[tb,tb,tb,testBit_lor,qOr]
  rw[hd,zJl is];by_cases hu:u % 2=1 <;> by_cases hv:v % 2=1
  · have huv:(u|||v)% 2=1:=hm.mpr (Or.inl hu);simp only[hu,hv,huv,↓reduceIte];apply q8;intro j;simp only[testBit_lor];cases (2 ^ i).testBit j <;> cases (Z1J is (u/2)).testBit j <;> cases (Z1J is (v/2)).testBit j <;> rfl
  · have huv:(u|||v)% 2=1:=hm.mpr (Or.inl hu);simp only[hu,hv,huv,↓reduceIte];apply q8;intro j;simp only[testBit_lor,zero_testBit];cases (2 ^ i).testBit j <;> cases (Z1J is (u/2)).testBit j <;> cases (Z1J is (v/2)).testBit j <;> rfl
  · have huv:(u|||v)% 2=1:=hm.mpr (Or.inr hv);simp only[hu,hv,huv,↓reduceIte];apply q8;intro j;simp only[testBit_lor,zero_testBit];cases (2 ^ i).testBit j <;> cases (Z1J is (u/2)).testBit j <;> cases (Z1J is (v/2)).testBit j <;> rfl
  · have huv:¬((u|||v)% 2=1):=fun h=>by rcases hm.mp h with h1|h1<;>contradiction
    simp only[hu,hv,huv,↓reduceIte];apply q8;intro j;simp only[testBit_lor,zero_testBit];rfl
lemma Z3v {b:Z4w} (hv:Z3U b=true):b.r≤ 7:=by dsimp[Z3U] at hv;simp only[qA,ble_eq] at hv;exact hv.1.1.1
lemma Qe {b:Z4w} (hv:Z3U b=true):∀ g∈b.gS,g < 2 ^ b.r:=by dsimp[Z3U] at hv;simp only[qA,qE,ble_eq] at hv;intro g hg;have:=hv.1.2 g hg;rw[qSl,qZ] at this;omega
lemma XB {b:Z4w} (hv:Z3U b=true) {c:Nat} (hc:c∈b.pS):let p:=Z3p b.r c;Z3O b.r p=true∧Z3q b.ws p=true∧Qb b.gS p=true:=by dsimp[Z3U] at hv;simp only[qA,qE,zOe,zqe,qBe] at hv;have h:=hv.2 c hc;exact ⟨h.1.1,h.1.2,h.2⟩
lemma ZN {cf:Cfg} (ht:(cf.mS != 0||cf.tg.isEmpty)=true) (hms:cf.mS=0):cf.tg=[]:=by simp only[qOr,bne_iff_ne,ne_eq,List.isEmpty_iff] at ht;exact ht.resolve_left (fun h=>h hms)
lemma ZO {α β:Type*} (P:β->Prop) (f:List β->α->List β) (l₀:List α) (hf:∀ acc x,x∈l₀->(∀ y∈acc,P y)->∀ y∈f acc x,P y):
 ∀ (l:List α) (acc:List β),(∀ x∈l,x∈l₀)->(∀ y∈acc,P y)->∀ y∈l.foldl f acc,P y
 | [],_, _,h=>h
 | a :: as,acc,hl,h=>ZO P f l₀ hf as (f acc a) (fun x hx=>hl x (qO a hx)) (hf acc a (hl a qG) h)
lemma zJz {r:Nat} {gS cg:LN} {p:LN} (hg_lt:∀ g∈gS,g < 2 ^ r) (_hp:Z3O r p=true) (hqb:Qb gS p=true) (hcg:Z4v r gS cg=true):
 ∀ g∈Z4u gS,Z1J p g∈cg:=by
 have huc:=VM hcg;let P:=fun g=>g < 2 ^ r∧Z1J p g∈cg;have v3:2 ^ r < 256:=by have:2 ^ r≤ 2 ^ 7:=qPl (by omega) huc.1;omega
 have v2:∀ a b,P a->P b->P (or7 a b):=fun a b ha hb=>by rw[Z3m (lt_trans ha.1 v3) (lt_trans hb.1 v3)];refine ⟨q5 ha.1 hb.1,?_⟩;rw[zJl];exact huc.2.2.2 _ ha.2 _ hb.2
 have vbase:∀ g∈gS,P g:=fun g hg=>⟨hg_lt g hg,huc.2.2.1 _ (by simpa[qCm] using (qE.mp hqb) g hg)⟩
 have v0:∀ (acc:LN) u,P u->(∀ y∈acc,P y)->∀ y∈(if acc.contains u then acc else acc++[u]),P y:=fun acc u hu hacc y hy=>by
  split_ifs at hy
  · exact hacc y hy
  · rcases mem_append.mp hy with hy'|hy'
    · exact hacc y hy'
    · simp only[List.mem_singleton] at hy';exact hy' ▸ hu
 have v1:∀ (cur:LN),(∀ z∈cur,P z)->∀ y∈Z1P gS cur,P y:=fun cur hcur=>by
  let f1:=fun acc z=>gS.foldl (fun acc2 g=>let u:=or7 z g;if acc2.contains u then acc2 else acc2++[u]) acc;let c1:=cur.foldl f1 cur;have v4:∀ y∈c1,P y:=ZO P f1 cur (fun acc z hz hacc=>ZO P _ gS (fun acc2 g hg hacc2=>v0 acc2 (or7 z g) (v2 z g (hcur z hz) (vbase g hg)) hacc2) gS acc (fun _ h=>h) hacc) cur cur (fun _ h=>h) hcur;exact ZO P _ c1 (fun acc z hz hacc=>ZO P _ c1 (fun acc2 w hw hacc2=>v0 acc2 (or7 z w) (v2 z w (v4 z hz) (v4 w hw)) hacc2) c1 acc (fun _ h=>h) hacc) c1 c1 (fun _ h=>h) v4
 let c0:=gS.foldl (fun acc g=>if acc.contains g then acc else acc++[g]) []
 have v6:∀ y∈c0,P y:=ZO P _ gS (fun acc g hg hacc=>v0 acc g (vbase g hg) hacc) gS [] (fun _ h=>h) (fun _ h=>by simp at h)
 intro g hg;exact (v1 _ (v1 c0 v6) g hg).2
lemma Z3x {r:Nat} (hr:r≤ 7) {ms:LF} {H:SS} {gS:LN} (hg_lt:∀ g∈gS,g < 2 ^ r) (hg_op:∀ g∈gS,∀ A∈H,A∪Z3L ms g∈H):
 ∀ g∈Z4u gS,∀ A∈H,A∪Z3L ms g∈H:=by
 let P:=fun g=>g < 2 ^ r∧∀ A∈H,A∪Z3L ms g∈H;have v3:2 ^ r < 256:=by have:2 ^ r≤ 2 ^ 7:=qPl (by omega) hr;omega
 have v2:∀ a b,P a->P b->P (or7 a b):=fun a b ha hb=>by rw[Z3m (lt_trans ha.1 v3) (lt_trans hb.1 v3)];refine ⟨q5 ha.1 hb.1,fun A hA=>?_⟩;rw[Q3,← union_assoc];exact hb.2 _ (ha.2 A hA)
 have v0:∀ (acc:LN) u,P u->(∀ y∈acc,P y)->∀ y∈(if acc.contains u then acc else acc++[u]),P y:=fun acc u hu hacc y hy=>by
  split_ifs at hy
  · exact hacc y hy
  · rcases mem_append.mp hy with hy'|hy'
    · exact hacc y hy'
    · simp only[List.mem_singleton] at hy';exact hy' ▸ hu
 have v1:∀ (cur:LN),(∀ z∈cur,P z)->∀ y∈Z1P gS cur,P y:=fun cur hcur=>by
  let f1:=fun acc z=>gS.foldl (fun acc2 g=>let u:=or7 z g;if acc2.contains u then acc2 else acc2++[u]) acc;let c1:=cur.foldl f1 cur;have v4:∀ y∈c1,P y:=ZO P f1 cur (fun acc z hz hacc=>ZO P _ gS (fun acc2 g hg hacc2=>v0 acc2 (or7 z g) (v2 z g (hcur z hz) ⟨hg_lt g hg,hg_op g hg⟩) hacc2) gS acc (fun _ h=>h) hacc) cur cur (fun _ h=>h) hcur;exact ZO P _ c1 (fun acc z hz hacc=>ZO P _ c1 (fun acc2 w hw hacc2=>v0 acc2 (or7 z w) (v2 z w (v4 z hz) (v4 w hw)) hacc2) c1 acc (fun _ h=>h) hacc) c1 c1 (fun _ h=>h) v4
 let c0:=gS.foldl (fun acc g=>if acc.contains g then acc else acc++[g]) []
 have v6:∀ y∈c0,P y:=ZO P _ gS (fun acc g hg hacc=>v0 acc g ⟨hg_lt g hg,hg_op g hg⟩ hacc) gS [] (fun _ h=>h) (fun _ h=>by simp at h)
 intro g hg A hA;exact (v1 _ (v1 c0 v6) g hg).2 A hA
def Z3oO:LN->Nat->Nat | [],_=>0 | p :: ps,g=>(if g % 2==1 then p else 0)+Z3oO ps (g/2)
lemma Z3oO_z:∀ pp,Z3oO pp 0=0 | []=>rfl | _ :: pp=>by simp[Z3oO,Z3oO_z pp]
lemma Z3o_O:∀ ps g,Z3o ps g=Z3oO ps g
 | [],0=>rfl | [],g+1=>rfl | p :: ps,0=>by rw[Z3o_eq_orig,Z3oO_z];cases ps <;> rfl
 | p :: ps,g+1=>by rw[Z3o_eq_orig];dsimp[Z3oO];rw[Z3o_O ps ((g+1)/2)]
lemma zOp:∀ (k:Nat) (pp:LN) (a b:Nat),a < 2 ^ k->Z3oO pp (a+2 ^ k*b)=Z3oO pp a+Z3oO pp (2 ^ k*b)
 | 0,pp,a,b,ha=>by have:a=0:=(by omega);subst this;simp[Z3oO_z]
 | k+1,[],_,_,_=>rfl
 | k+1,p :: ps,a,b,ha=>by
  dsimp[Z3oO];have hm:(a+2 ^ (k+1)*b)% 2=a % 2:=by rw[qW,qY _ 2,Nat.mul_assoc];omega
  have hm0:(2 ^ (k+1)*b)% 2=0:=by rw[qW,qY _ 2,Nat.mul_assoc];omega
  have hd1:(a+2 ^ (k+1)*b)/2=a/2+2 ^ k*b:=by rw[qW,qY _ 2,Nat.mul_assoc];omega
  have hd2:(2 ^ (k+1)*b)/2=2 ^ k*b:=by rw[qW,qY _ 2,Nat.mul_assoc];omega
  rw[hm,hm0,hd1,hd2,zOp k ps (a/2) b (by omega)];simp;omega
lemma mT8_lt (f:Nat->Nat) (hf:∀ i,f i < 128):∀ (n:Nat),(Nat.rec 0 (fun m acc=>lor acc (sl (f m) (8*m))) n:Nat)< 2 ^ (8*n):=by
 intro n;induction n with | zero=>simp | succ n ih=>
  dsimp;apply q5;· exact qLt ih (qPl (by omega) (by omega))
  · change (f n)<<< (8*n)< 2 ^ (8*(n+1));rw[qSl,Nat.mul_add,pow_add,Nat.mul_one,qY (2 ^ (8*n)) (2 ^ 8)];exact Nat.mul_lt_mul_of_pos_right (lt_trans (hf n) (by decide:128 < 256)) (two_pow_pos _)
lemma mT8_lu (f:Nat->Nat) (hf:∀ i,f i < 128):∀ (n u:Nat),u < n->
 land (sr (Nat.rec 0 (fun m acc=>lor acc (sl (f m) (8*m))) n) (sl u 3)) 0x7f=f u:=by
 intro n;induction n with | zero=>intro u hu;omega | succ n ih=>
  intro u hu;apply q8;intro i;dsimp;change (((Nat.rec 0 (fun m acc=>acc|||f m <<< (8*m)) n|||f n <<< (8*n))>>> (u <<< 3))&&& 0x7f).testBit i=(f u).testBit i;rw[testBit_land,testBit_shiftRight,testBit_lor,testBit_shiftLeft]
  have hshift:u <<< 3=8*u:=by rw[qSl];omega
  rw[hshift];by_cases hi:i < 7
  · have hmask:Nat.testBit 0x7f i=true:=by have:(0x7f:Nat)=2 ^ 7-1:=rfl;rw[this,Nat.testBit_two_pow_sub_one];simp[hi]
    rw[hmask,Bool.and_true];rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hun|rfl
    · have hlt:¬ (8*n≤ 8*u+i):=by omega
      simp only[hlt,decide_false,Bool.false_and,Bool.or_false];have:=ih u hun;have tb:=congrArg (fun x=>Nat.testBit x i) this;change ((Nat.rec 0 (fun m acc=>acc|||f m <<< (8*m)) n >>> (u <<< 3))&&& 0x7f).testBit i=(f u).testBit i at tb;simpa[testBit_land,testBit_shiftRight,hshift,hmask] using tb
    · have hp1:(Nat.rec 0 (fun m acc=>acc|||f m <<< (8*m)) u:Nat).testBit (8*u+i)=false:=
       qg (qLt (mT8_lt f hf u) (qPl (by omega) (by omega)))
      have hle:8*u≤ 8*u+i:=by omega
      simp[hp1,hle]
  · have h7:7≤ i:=by omega
    have hmask:Nat.testBit 0x7f i=false:=qg (qLt (by decide:0x7f < 2 ^ 7) (qPl (by omega) h7));have hfi:Nat.testBit (f u) i=false:=qg (qLt (hf u) ((by rfl:128=2 ^ 7)▸ qPl (by omega) h7));simp[hmask,hfi]
lemma mLo_r (pp:LN):∀ i,mL pp i=Nat.rec 0 (fun m acc=>lor acc (sl (Z3o pp m) (8*m))) i
 | 0=>rfl
 | i+1=>by
  dsimp[mL];rw[mLo_r pp i];change _||| _ <<< (i <<< 3)=_||| _ <<< (8*i)
  have h:i <<< 3=8*i:=by rw[qSl];omega
  rw[h];rfl
lemma mHi_r (pp:LN):∀ i,mH pp i=Nat.rec 0 (fun m acc=>lor acc (sl (Z3o pp (16*m)) (8*m))) i
 | 0=>rfl
 | i+1=>by
  dsimp[mH];rw[mHi_r pp i];change _|||Z3o pp (i <<< 4) <<< (i <<< 3)=_|||Z3o pp (16*i) <<< (8*i)
  have h1:i <<< 4=16*i:=by rw[qSl];omega
  have h2:i <<< 3=8*i:=by rw[qSl];omega
  rw[h1,h2];rfl
lemma NOkS {r c lo hi:Nat} (hr:r≤ 7) (hp:Z3O r (Z3p r c)=true) (hn:nO r c lo hi=true):∀ x < 2 ^ r,lN lo hi x=Z1J (Z3p r c) x:=by
 simp only[nO,qA,beq_eq] at hn;let p:=Z3p r c;let pp:=p.map (fun i=>sl 1 i);have hp':Z3O r p=true:=hp;simp only[Z3O,qA,qD,qE] at hp'
 have hpp_eq:pp=p.map (fun i=>2 ^ i):=map_congr_left (fun i _=>by change 1 <<< i=2 ^ i;rw[qSl,qZ])
 have hbd:∀ g,Z3o pp g < 128:=fun g=>by rw[hpp_eq,Z3 p hp'.1.2 g];exact qLt (XA hp'.2) (qPl (by omega) hr)
 intro x hx;have hlo_lt:land x 15 < 16:=Nat.and_lt_two_pow x (by decide:15 < 2 ^ 4)
 have hhi_lt:sr x 4 < 8:=by have:=qLt hx (qPl (by omega) hr);change x >>> 4 < 8;rw[qSr];omega
 have hlo_ok:=mT8_lu (Z3o pp) hbd 16 (land x 15) hlo_lt;have hhi_ok:=mT8_lu (fun m=>Z3o pp (16*m)) (fun m=>hbd (16*m)) 8 (sr x 4) hhi_lt;rw[← mLo_r] at hlo_ok;rw[← mHi_r] at hhi_ok;rw[hn.1,hn.2];change lN (mL pp 16) (mH pp 8) x=Z1J p x;unfold lN;rw[hlo_ok,hhi_ok]
 have hdec:x=land x 15+16*(sr x 4):=by
  change x=(x &&& 15)+16*(x >>> 4);rw[qSr];have:x &&& 15=x % 16:=by have:(15:Nat)=2^4-1:=rfl;rw[this,qAm]
  omega
 have h16:(16:Nat)=2 ^ 4:=rfl
 have hsp:Z3o pp x=Z3o pp (land x 15)+Z3o pp (16*(sr x 4)):=by
  rw[Z3o_O,Z3o_O,Z3o_O];conv_lhs=>rw[hdec]
  simpa only [h16] using zOp 4 pp (land x 15) (sr x 4) hlo_lt
 rw[← hsp,hpp_eq,Z3 p hp'.1.2 x]
lemma p4l {α:Type}:∀ (ts:List (P4 α)),ts.length≤ 4*(p4 ts).length
 | _ :: _ :: _ :: _ :: rest=>by have:=p4l rest;dsimp[p4];omega
 | [_,_,_]=>by simp[p4] | [_,_]=>by simp[p4] | [_]=>by simp[p4] | []=>by simp[p4]
lemma p4g {α:Type} (sh:Nat) (xs:List α):
 ∀ (ts:List (P4 α)) (off:Nat),
  (∀ k i v,P4.gA sh (ts.getD k .empty) i=some v->xs[off+k*2 ^ sh+i % 2 ^ sh]?=some v)->
  ∀ k i v,P4.gA (sh+2) ((p4 ts).getD k .empty) i=some v->
   xs[off+k*2 ^ (sh+2)+i % 2 ^ (sh+2)]?=some v:=by
 intro ts off hts k
 have hq:∀ i,land (sr i sh) 3=(i / 2 ^ sh)% 4:=fun i=>by
  change (i >>> sh)&&& (2 ^ 2-1)=_;rw[qSr,qAm]
 have hi2:∀ i,i % 2 ^ (sh+2)=((i / 2 ^ sh)% 4)*2 ^ sh+i % 2 ^ sh:=fun i=>by
  have h1:=div_add_mod (i / 2 ^ sh) 4;have h2:=div_add_mod i (2 ^ sh);have hm1:i % 2 ^ sh < 2 ^ sh:=mod_lt _ (two_pow_pos _);have hm2:(i / 2 ^ sh)% 4 < 4:=mod_lt _ (by decide)
  have hpow:2 ^ (sh+2)=4*2 ^ sh:=by rw[pow_add];omega
  have h3:i=2 ^ (sh+2)*(i / 2 ^ sh / 4)+(((i / 2 ^ sh)% 4)*2 ^ sh+i % 2 ^ sh):=by
   calc i=2 ^ sh*(i / 2 ^ sh)+i % 2 ^ sh:=h2.symm
    _=2 ^ sh*(4*(i / 2 ^ sh / 4)+(i / 2 ^ sh)% 4)+i % 2 ^ sh:=by conv_lhs=>rw[← h1]
    _=2 ^ (sh+2)*(i / 2 ^ sh / 4)+(((i / 2 ^ sh)% 4)*2 ^ sh+i % 2 ^ sh):=by rw[hpow,Nat.mul_add];ac_rfl
  have hlt:((i / 2 ^ sh)% 4)*2 ^ sh+i % 2 ^ sh < 2 ^ (sh+2):=by
   rw[hpow];calc ((i / 2 ^ sh)% 4)*2 ^ sh+i % 2 ^ sh < ((i / 2 ^ sh)% 4)*2 ^ sh+2 ^ sh:=Nat.add_lt_add_left hm1 _
    _=((i / 2 ^ sh)% 4+1)*2 ^ sh:=by rw[Nat.add_mul,qZ]
    _≤ 4*2 ^ sh:=mul_le_mul_right _ hm2
  conv_lhs=>rw[h3,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hlt]
 induction ts using p4.induct generalizing off k with
 | case1 a b c d rest ih=>
  intro i v hg;cases k with
  | zero=>
   dsimp only[p4,List.getD_cons_zero] at hg;have h0:=mod_lt (i / 2 ^ sh) (by decide:0 < 4)
   change (match land (sr i sh) 3 with | 0=>P4.gA sh a i | 1=>P4.gA sh b i | 2=>P4.gA sh c i | _=>P4.gA sh d i)=some v at hg
   rw[hq] at hg;rcases (by omega:(i / 2 ^ sh)% 4=0∨(i / 2 ^ sh)% 4=1∨(i / 2 ^ sh)% 4=2∨(i / 2 ^ sh)% 4=3) with hm|hm|hm|hm <;> rw[hm] at hg
   · simpa[hi2 i,hm,Nat.add_assoc] using hts 0 i v hg
   · simpa[hi2 i,hm,Nat.add_assoc] using hts 1 i v hg
   · simpa[hi2 i,hm,Nat.add_assoc] using hts 2 i v hg
   · simpa[hi2 i,hm,Nat.add_assoc] using hts 3 i v hg
  | succ k=>
   dsimp only[p4,List.getD_cons_succ] at hg
   have:=ih (off+4*2 ^ sh) (fun k' i' v' h'=>by have h'':=hts (k'+4) i' v' (by simpa[List.getD] using h');rwa[show off+4*2 ^ sh+k'*2 ^ sh+i' % 2 ^ sh=off+(k'+4)*2 ^ sh+i' % 2 ^ sh from by rw[Nat.add_mul];ac_rfl]) k i v hg
   rwa[show off+(k+1)*2 ^ (sh+2)+i % 2 ^ (sh+2)=off+4*2 ^ sh+k*2 ^ (sh+2)+i % 2 ^ (sh+2) from by rw[pow_add,show (2:Nat)^ 2=4 from rfl,Nat.add_mul,qZ,qY (2 ^ sh) 4];ac_rfl]
 | case2 a b c=>
  intro i v hg;cases k with
  | zero=>
   dsimp only[p4,List.getD_cons_zero] at hg
   change (match land (sr i sh) 3 with | 0=>P4.gA sh a i | 1=>P4.gA sh b i | 2=>P4.gA sh c i | _=>P4.gA sh .empty i)=some v at hg
   rw[hq] at hg;have h0:=mod_lt (i / 2 ^ sh) (by decide:0 < 4)
   rcases (by omega:(i / 2 ^ sh)% 4=0∨(i / 2 ^ sh)% 4=1∨(i / 2 ^ sh)% 4=2∨(i / 2 ^ sh)% 4=3) with hm|hm|hm|hm <;> rw[hm] at hg
   · simpa[hi2 i,hm,Nat.add_assoc] using hts 0 i v hg
   · simpa[hi2 i,hm,Nat.add_assoc] using hts 1 i v hg
   · simpa[hi2 i,hm,Nat.add_assoc] using hts 2 i v hg
   · simp[P4.gA] at hg
  | succ k=>simp[p4,P4.gA] at hg
 | case3 a b=>
  intro i v hg;cases k with
  | zero=>
   dsimp only[p4,List.getD_cons_zero] at hg
   change (match land (sr i sh) 3 with | 0=>P4.gA sh a i | 1=>P4.gA sh b i | 2=>P4.gA sh .empty i | _=>P4.gA sh .empty i)=some v at hg
   rw[hq] at hg;have h0:=mod_lt (i / 2 ^ sh) (by decide:0 < 4)
   rcases (by omega:(i / 2 ^ sh)% 4=0∨(i / 2 ^ sh)% 4=1∨(i / 2 ^ sh)% 4=2∨(i / 2 ^ sh)% 4=3) with hm|hm|hm|hm <;> rw[hm] at hg
   · simpa[hi2 i,hm,Nat.add_assoc] using hts 0 i v hg
   · simpa[hi2 i,hm,Nat.add_assoc] using hts 1 i v hg
   · simp[P4.gA] at hg
   · simp[P4.gA] at hg
  | succ k=>simp[p4,P4.gA] at hg
 | case4 a=>
  intro i v hg;cases k with
  | zero=>
   dsimp only[p4,List.getD_cons_zero] at hg
   change (match land (sr i sh) 3 with | 0=>P4.gA sh a i | 1=>P4.gA sh .empty i | 2=>P4.gA sh .empty i | _=>P4.gA sh .empty i)=some v at hg
   rw[hq] at hg;have h0:=mod_lt (i / 2 ^ sh) (by decide:0 < 4)
   rcases (by omega:(i / 2 ^ sh)% 4=0∨(i / 2 ^ sh)% 4=1∨(i / 2 ^ sh)% 4=2∨(i / 2 ^ sh)% 4=3) with hm|hm|hm|hm <;> rw[hm] at hg
   · simpa[hi2 i,hm,Nat.add_assoc] using hts 0 i v hg
   · simp[P4.gA] at hg
   · simp[P4.gA] at hg
   · simp[P4.gA] at hg
  | succ k=>simp[p4,P4.gA] at hg
 | case5=>intro i v hg;simp[p4,P4.gA] at hg
lemma mPg {α:Type} (xs:List α):
 ∀ fuel sh ts sh' t,
  (∀ k i v,P4.gA sh (ts.getD k .empty) i=some v->xs[k*2 ^ sh+i % 2 ^ sh]?=some v)->
  mP4 fuel sh ts=(sh',t)->
  ∀ i v,i < ts.length*2 ^ sh->P4.gA sh' t i=some v->xs[i]?=some v:=by
 intro fuel;induction fuel with
 | zero=>
  intro sh ts sh' t hts hm i v hi hg;rcases ts with _|⟨a,r⟩
  · simp[mP4] at hm;rcases hm with ⟨rfl,rfl⟩;simp[P4.gA] at hg
  · rcases r with _|⟨b,r2⟩
    · simp[mP4] at hm;rcases hm with ⟨rfl,rfl⟩;have hi':i < 2 ^ sh:=by simpa using hi
      have:=hts 0 i v (by simpa using hg);simpa[Nat.mod_eq_of_lt hi'] using this
    · simp[mP4] at hm;rcases hm with ⟨rfl,rfl⟩;simp[P4.gA] at hg
 | succ fuel ih=>
  intro sh ts sh' t hts hm i v hi hg;rcases ts with _|⟨a,r⟩
  · simp at hi
  · rcases r with _|⟨b,r2⟩
    · dsimp[mP4] at hm;rcases hm with ⟨rfl,rfl⟩;have hi':i < 2 ^ sh:=by simpa using hi
      have:=hts 0 i v (by simpa using hg);simpa[Nat.mod_eq_of_lt hi'] using this
    · have hi':i < (p4 (a :: b :: r2)).length*2 ^ (sh+2):=by
       have hlen:=p4l (a :: b :: r2);rw[pow_add]
       calc i < (a :: b :: r2).length*2 ^ sh:=hi
        _≤ (4*(p4 (a :: b :: r2)).length)*2 ^ sh:=mul_le_mul_right _ hlen
        _=(p4 (a :: b :: r2)).length*(2 ^ sh*2 ^ 2):=by rw[show (2:Nat)^ 2=4 from rfl];ac_rfl
      exact ih (sh+2) (p4 (a :: b :: r2)) sh' t (by simpa using p4g sh xs (a :: b :: r2) 0 (by simpa using hts)) hm i v hi' hg
lemma mTg {α:Type} (xs:List α) (i:Nat) (v:α) (h:(mPT xs).get? i=some v):xs[i]?=some v:=by
 dsimp[PTab.get?,mPT] at h;cases hble:ble xs.length i with
 | true=>simp[hble] at h
 | false=>
  simp only[hble,qFl,↓reduceIte] at h
  have hi:i < xs.length:=by by_contra hge;exact false_ne_true (hble ▸ ble_eq.mpr (by omega))
  have h0:∀ k j w,P4.gA 0 ((xs.map P4.leaf).getD k .empty) j=some w->xs[k*2 ^ 0+j % 2 ^ 0]?=some w:=by
   intro k j w hk;rw[getD_eq_getElem?_getD] at hk;cases hk_lt:ble xs.length k with
   | true=>have hk':xs.length≤ k:=ble_eq.mp hk_lt;rw[List.getElem?_eq_none (by simp[hk'])] at hk;simp[P4.gA] at hk
   | false=>
    have hk':k < xs.length:=by by_contra hge;exact false_ne_true (hk_lt ▸ ble_eq.mpr (by omega))
    rw[List.getElem?_eq_getElem (by simp[hk']),ql] at hk;simp only[qt,P4.gA,Option.some.injEq] at hk;subst hk;simp[Nat.mod_one,List.getElem?_eq_getElem hk']
  exact mPg xs 6 0 (xs.map P4.leaf) (mP4 6 0 (xs.map P4.leaf)).1 (mP4 6 0 (xs.map P4.leaf)).2 h0 rfl i v (by simpa using hi) h
lemma POkS {b:Z4w} (hvc:Z3U b=true) {pi lo hi:Nat} (hget:(mNP b.r b.pS).get? pi=some (lo,hi)):
 ∃ c∈b.pS,∀ x < 2 ^ b.r,lN lo hi x=Z1J (Z3p b.r c) x:=by
 have hm:=mTg _ pi (lo,hi) hget;rw[List.getElem?_map] at hm
 cases hc:b.pS[pi]? with
 | none=>simp[hc] at hm
 | some c=>
  rw[hc] at hm;simp only[Option.map_some,Option.some.injEq,Prod.mk.injEq] at hm;have hno:nO b.r c lo hi=true:=(qA _ _).mpr ⟨beq_eq.mpr hm.1.symm,beq_eq.mpr hm.2.symm⟩;exact ⟨c,mem_of_getElem? hc,NOkS (Z3v hvc) (XB hvc (mem_of_getElem? hc)).1 hno⟩
lemma gPNS {b:Z4w} (hvc:Z3U b=true):
 ∀ (pis:LN) (pps:List (Nat × Nat)),gPN (mNP b.r b.pS) pis=some pps->∀ pr∈pps,∃ c∈b.pS,∀ x < 2 ^ b.r,lN pr.1 pr.2 x=Z1J (Z3p b.r c) x
 | [],pps,h=>by simp[gPN] at h;subst h;intro pr hp;simp at hp
 | pi :: pis,pps,h=>by
  dsimp[gPN] at h;cases hg:(mNP b.r b.pS).get? pi with
  | none=>simp[hg] at h
  | some pr0=>cases hr:gPN (mNP b.r b.pS) pis with
   | none=>simp[hg,hr] at h
   | some pps'=>
    simp[hg,hr] at h;subst h;intro pr hp;rcases qC.mp hp with rfl|hp'
    · exact POkS hvc hg
    · exact gPNS hvc pis pps' hr pr hp'
lemma mFe (x:Nat):∀ ys:LN,mF x ys=ys.contains x
 | []=>rfl
 | y :: ys=>by
  dsimp[mF];rw[mFe x ys,Bool.eq_iff_iff];simp only[qCm,qC]
  cases h:beq x y with
  | true=>simp[beq_eq.mp h]
  | false=>have hne:x≠y:=fun he=>false_ne_true (h ▸ beq_eq.mpr he);simp[hne]
lemma nFe:∀ xs:LN,nF xs=decide xs.Nodup
 | []=>rfl
 | x :: xs=>by
  dsimp[nF];rw[mFe,nFe xs,Bool.eq_iff_iff];simp only[qCm,q4]
  cases hx:xs.contains x with
  | false=>have hnx:x∉xs:=(by simpa[qCm] using hx);simp[hnx]
  | true=>have hix:x∈xs:=(by simpa[qCm] using hx);simp[hix]
lemma yKF (n rj:Nat) (idxs ws gS:LN):YkF n rj idxs ws gS=Yk n rj idxs ws gS:=by
 dsimp[YkF,Yk]
 have ha:idxs.all (fun i=>ble (i+1) n)=idxs.all (· < n):=List.all_congr rfl fun i=>by rw[Bool.eq_iff_iff];simp[ble_eq]
 have hb:gS.all (fun g=>mF (zJf idxs g) ws)=gS.all (fun g=>ws.contains (Z1J idxs g)):=List.all_congr rfl fun g=>by rw[mFe,zJe]
 have hc:(!(beq rj 0))=(rj != 0):=by cases rj <;> rfl
 have hd:beq idxs.length rj=(idxs.length == rj):=by rw[Bool.eq_iff_iff];simp[beq_eq]
 rw[ha,hb,hc,hd,nFe]
lemma z3F (r k:Nat) (gS Gs:LN) (idx:Nat):Z3tF ((1 <<< k - 1) <<< r) gS Gs idx=Z3t r k gS Gs idx:=by
 dsimp[Z3tF,Z3t];have hm:(1 <<< k - 1) <<< r=(2 ^ k - 1) * 2 ^ r:=by rw[qSl,qSl,qZ]
 by_cases h:idx < gS.length
 · simp[h,ble_eq.mpr h]
 · have hb:ble (idx+1) gS.length=false:=qEf.mpr (mt ble_eq.mp (by omega));simp[h,hb,hm]
lemma z1F (r k:Nat) (gS Gs:LN):∀ wi,Z1OF ((1 <<< k - 1) <<< r) gS Gs wi=Z1O r k gS Gs wi
 | []=>rfl | idx :: rest=>by dsimp[Z1OF,Z1O];rw[z3F,z1F r k gS Gs rest]
lemma vLF (r k mS:Nat) (gS Gs:LN) (t:Nat) (wi:LN):
 VLF r k mS ((1 <<< k - 1) <<< r) gS Gs t wi=VL r k mS gS Gs t wi:=by
 dsimp[VLF,VL]
 have beq_nat (x y:Nat):beq x y=(x == y):=by rw[Bool.eq_iff_iff];simp[beq_eq]
 have ble_nat (x y:Nat):ble x y=decide (x≤ y):=by rw[Bool.eq_iff_iff];simp[ble_eq]
 have bne_nat (x y:Nat):(!(x == y))=(x != y):=rfl
 by_cases ht0:t=0
 · subst ht0;simp only[↓reduceIte,qBs,beq_eq]
   cases wi with | nil=>rfl | cons idx rest=>cases rest with | cons _ _=>rfl | nil=>
    by_cases h1:gS.length≤ idx
    · simp only[h1,ble_eq.mpr h1,↓reduceIte];cases Gs[idx-gS.length]? with | none=>rfl | some a=>
       have hlt:decide (k+Z5o r a+1≤ mS)=decide (k+Z5o r a < mS):=by rw[decide_eq_decide];omega
       simp only[z5o,beq_nat,ble_nat,hlt]
    · have hb:ble gS.length idx=false:=qEf.mpr (mt ble_eq.mp h1);simp only[h1,hb,qFl,↓reduceIte]
 · have hb0:beq t 0=false:=qEf.mpr (mt beq_eq.mp ht0);have he0:(t==0)=false:=beq_false_of_ne ht0
   simp only[hb0,he0,qFl,↓reduceIte];rw[z1F];cases Z1O r k gS Gs wi with | none=>rfl | some ws=>
    by_cases h34:t=34;· subst h34;simp[beq_nat,ble_nat,z5o,bne_nat]
    · by_cases h35:t=35;· subst h35;simp[beq_nat,ble_nat,z5o,bne_nat]
      · have hb34:beq t 34=false:=qEf.mpr (mt beq_eq.mp h34);have hb35:beq t 35=false:=qEf.mpr (mt beq_eq.mp h35);simp[h34,h35,hb34,hb35,yKF]
lemma bt0 {M x:Nat} (h:beq (land (sr M x) 1) 0=false):M.testBit x=true:=by
 change beq (M >>> x &&& 1) 0=false at h
 have:=bTe M x;unfold bT at this;have hbt:(M >>> x &&& 1) < 2:=Nat.and_lt_two_pow (M >>> x) (by omega:1 < 2^1)
 cases hv:(M >>> x &&& 1) with
 | zero=>rw[hv] at h;simp at h
 | succ k=>
  have hk:k=0:=by omega
  subst hk;have h1:beq (M >>> x &&& 1) 1=true:=by rw[hv];rfl
  rw[← this];exact h1
lemma YQ {cf:Cfg} {ms ks:LF} {wf:WF} {F H:SS} {pV:Nat}
 (hs:Z3Z cf ms ks wf F H) (hvc:Z3U cf.ba=true) (hcg:Z4v cf.r cf.gS (Z4u cf.gS)=true)
 (hpv:zO4 cf.r cf.k cf.wo cf.ws pV) (hcg_op:∀ g∈Z4u cf.gS,∀ A∈H,A∪Z3L ms g∈H)
 {st:Z4_} {bx:LN} {ex:Nat} {es:LN} (hi:Z4m cf ms H (Z4u cf.gS) st bx ex es)
 {x:Nat} (hx_lt:x < 2 ^ cf.r) (hxH:Z3L ms x∈H):
 Z4m cf ms H (Z4u cf.gS) (Xy cf.W pV (Z4u cf.gS) st x) (x :: bx) ex es:=by
 have hcks:=VM hcg;have hcl:=ZL hpv (Y2 hs) hcks.2.1 hcks.2.2.2 hcg_op hi.core hi.s_cg hi.s_uc hx_lt hxH;refine ⟨hcl.1,hcl.2.1,hcl.2.2.1,?_,?_,hi.eL,hi.eB,hi.eH⟩
 · intro y hy;rcases qC.mp hy with rfl|hy';exact hx_lt;exact hi.bL y hy'
 · intro p Ms hp hqb hMcg hMuc hbx a ha;dsimp[Xy] at ha;simp only[lp0] at ha;cases hxG:st.G.testBit x with
   | true=>simp only[hxG,qNt,qFl,↓reduceIte] at ha;exact hi.bG p Ms hp hqb hMcg hMuc (fun y hy=>hbx y (qO x hy)) a ha
   | false=>
    have hs0:∀ z∈(z5a cf.W pV st x (sl 1 x)).Gs,z=x∨z∈st.Gs:=fun z hz=>by
     dsimp[z5a] at hz;split_ifs at hz<;>exact qC.mp hz
    have v3:∀ {ys:LN} {st0:Z4_} {u:Nat},(u∈(Z4s cf.W pV x ys st0).Gs->u∈st0.Gs∨∃ y∈ys,u=lor x y):=by
     intro ys st0 u hu;induction ys generalizing st0 with | nil=>exact Or.inl hu | cons w ws' ihf=>
      rw[z4c] at hu;rcases ihf (st0:=Z50 cf.W pV st0 (lor x w)) hu with hst|⟨y,hy,rfl⟩
      · dsimp[Z50,z5a] at hst;split_ifs at hst <;>
         first | exact Or.inl hst | (rcases qC.mp hst with rfl|hst';exact Or.inr ⟨w,qG,rfl⟩;exact Or.inl hst')
      · exact Or.inr ⟨y,qO w hy,rfl⟩
    simp only[hxG,qNf,↓reduceIte] at ha
    rcases v3 ha with ha1|⟨y,hy,rfl⟩
    · rcases v3 ha1 with ha0|⟨g,hg,rfl⟩
      · rcases hs0 a ha0 with hax|has
        · rw[hax];exact hbx x qG
        · exact hi.bG p Ms hp hqb hMcg hMuc (fun y hy=>hbx y (qO x hy)) a has
      · change Z1J p (x ||| g)∈Ms;rw[zJl];exact hMcg _ (hbx x qG) _ (zJz (Qe hvc) hp hqb hcg g hg)
    · change Z1J p (x ||| y)∈Ms;rw[zJl];exact hMuc _ (hbx x qG) _ (hi.bG p Ms hp hqb hMcg hMuc (fun z hz=>hbx z (qO x hz)) y hy)
lemma Z41 {W pV:Nat} (s:Z4_) (x:Nat):(Z51 W pV s x).Gs=s.Gs:=by dsimp[Z51];split_ifs<;>rfl
lemma Z3y {W pV:Nat}:∀ (xs:LN) (s:Z4_),(Z4t W pV s xs).Gs=s.Gs | [],_=>rfl | x :: xs,s=>by dsimp[Z4t];rw[Z3y xs,Z41]
lemma YR {cf:Cfg} {ms:LF} {H:SS} {cg:LN} {pV:Nat} {st:Z4_} {bx:LN} {ex:Nat} {es:LN}
 (hpv:zO4 cf.r cf.k cf.wo cf.ws pV) (hi:Z4m cf ms H cg st bx ex es) {x:Nat} (hx_lt:x < 2 ^ cf.r) (hxH:Z3L ms x∉H):
 Z4m cf ms H cg (Z51 cf.W pV st x) bx (Z4x ex x) (x :: es):=by
 have hr:=Z1R hi.core hx_lt (hpv x hx_lt);have v0:(Z51 cf.W pV st x).Gs=st.Gs:=Z41 st x;refine ⟨hr,v0 ▸ hi.s_cg,v0 ▸ hi.s_uc,hi.bL,v0 ▸ hi.bG,?_,?_,?_⟩
 · intro y hy;rcases qC.mp hy with rfl|hy';exact hx_lt;exact hi.eL y hy'
 · intro a;rw[YN,hi.eB a,qC,eq_comm (a:=a) (b:=x)];tauto
 · intro y hy;rcases qC.mp hy with rfl|hy';exact hxH;exact hi.eH y hy'
lemma Yo {cf:Cfg} {ms:LF} {H:SS} {cg:LN} {pV:Nat} {st:Z4_} {bx:LN} {ex:Nat} {es:LN}
 (hpv:zO4 cf.r cf.k cf.wo cf.ws pV) (hi:Z4m cf ms H cg st bx ex es) {xs:LN} (hxs:∀ y∈xs,y < 2 ^ cf.r∧Z3L ms y∉H):
 Z4m cf ms H cg (Z4t cf.W pV st xs) bx (xs.foldl Z4x ex) (xs++es):=by
 have hr:=VO hpv xs es st (fun y hy=>(hxs y hy).1) hi.core;have v0:(Z4t cf.W pV st xs).Gs=st.Gs:=Z3y xs st;refine ⟨hr,v0 ▸ hi.s_cg,v0 ▸ hi.s_uc,hi.bL,v0 ▸ hi.bG,?_,?_,?_⟩
 · intro y hy;rcases mem_append.mp hy with hy1|hy2;exact (hxs y hy1).1;exact hi.eL y hy2
 · intro a;rw[Qd,hi.eB a,mem_append];tauto
 · intro y hy;rcases mem_append.mp hy with hy1|hy2;exact (hxs y hy1).2;exact hi.eH y hy2
lemma Z5 {cf:Cfg} {ms ks:LF} {wf:WF} {F H:SS} (hs:Z3Z cf ms ks wf F H)
 (hvc:Z3U cf.ba=true) (ht:(cf.mS != 0||cf.tg.isEmpty)=true) {Gs:LN} (hG_lt:∀ a∈Gs,a < 2 ^ cf.r)
 (hG_H:∀ a∈Gs,Z3L ms a∈H) {t:Nat} (ht_mem:t∈cf.tg) {wi:LN} (jA:VL cf.r cf.k cf.mS cf.gS Gs t wi=true):False:=by
 by_cases hms:cf.mS=0
 · rw[ZN ht hms] at ht_mem;simp at ht_mem
 · have v0:=Qe hvc
   have v1:∀ a∈Gs,Z3L ms a∪ks.toFinset∈F:=fun a ha=>qI.mp (hs.hHe ▸ hG_H a ha)|> fun ⟨X,hXf,hXeq⟩=>by
    obtain ⟨hXF,hXK⟩:=qF.mp hXf;have v2:X∩ms.toFinset∪X \ ms.toFinset=X:=by rw[union_comm,qSu]
    rwa[← hXeq,← hXK,v2]
   have hbw:=Y0 hs.hnF (fun g hg=>hs.hr ▸ v0 g hg) (hs.hgf hms) (fun a ha=>hs.hr ▸ hG_lt a ha) v1 (hs.hFl hms) (hs.hr ▸ hs.hk ▸ jA);exact hs.hFp t ht_mem hbw.1 hbw.2
lemma XD {cf:Cfg} {ms ks:LF} {wf:WF} {F H:SS} {cg:LN} {st:Z4_} {bx:LN} {ex:Nat} {es:LN}
 {tP tN:Nat} (hs:Z3Z cf ms ks wf F H) (hi:Z4m cf ms H cg st bx ex es)
 (hok:Z3T cf.W cf.uC tP tN (Z3V cf.r cf.k cf.wo cf.W cf.mS cf.ws) st=true):
 (tP:Int)-(tN:Int)≤ ∑ A∈H,(2*((cf.k*cf.wo+∑ i∈A,wf i:Nat):Int)-(cf.W:Int)):=by
 have v1:ms.Nodup:=(qV.mp hs.hnF).1;have v2:∀ A∈H,Z4Z cf.k cf.wo (ms.map wf) (Z3M ms A)< cf.W->Z3_ cf.r cf.k cf.wo cf.W cf.mS cf.fN (ms.map wf) (Z3M ms A)=true:=fun A hAH hlt=>hs.hws ▸ VV hs hAH hlt;exact YM v1 hs.hr (fun A hA=>pFS F ms.toFinset ks.toFinset A (hs.hHe ▸ hA)) (hs.hws ▸ hi.core) (fun _ _ hpop hr=>VU hpop hr) hi.eH v2 hs.hcp (by simpa[Z3V,hs.hws] using hok)
lemma Qf {cf:Cfg} {ms ks:LF} {wf:WF} {F H:SS} {pV:Nat} (hs:Z3Z cf ms ks wf F H)
 (hvc:Z3U cf.ba=true) (hcg:Z4v cf.r cf.gS (Z4u cf.gS)=true) (hpv:zO4 cf.r cf.k cf.wo cf.ws pV)
 (hbot:cf.mS≠0->(cf.k=0∨cf.fE=true)->∅∈H) (htop:cf.mS≠0->cf.k=12-cf.r->ms.toFinset∈H):
 let init:=Z3W cf (Z4u cf.gS) pV;Z4m cf ms H (Z4u cf.gS) init.1 init.2 0 []:=by
 let b:=cf.ba;let cg:=Z4u b.gS;have v2:=Z3x (Z3v hvc) (Qe hvc) hs.hHo;have hrm:=VT b.r cf.k b.wo b.W cf.mS cf.fN b.ws;let v0:Z4_:=⟨0,[],0,0,(Z4z b.r cf.k b.wo b.W cf.mS cf.fN b.ws).1,(Z4z b.r cf.k b.wo b.W cf.mS cf.fN b.ws).2⟩
 have v3:Z4d b.r cf.k b.wo b.W b.ws ms H [] (Z3_ b.r cf.k b.wo b.W cf.mS cf.fN b.ws) v0:=
  ⟨nodup_nil,fun _ h=>by simp[v0] at h,fun _=>by simp[v0],fun _ h=>by simp[v0] at h,rfl,rfl,fun a ha=>Z3w ((hrm.1 a).mp ha),fun a=>by dsimp only[v0];rw[hrm.1 a];simp,fun _ ha=>Z1U ha,hrm.2⟩
 have v1:Z4m cf ms H cg v0 [] 0 []:=⟨v3,fun _ h=>by simp[v0] at h,fun _ h=>by simp[v0] at h,fun _ h=>by simp at h,fun _ _ _ _ _ _ _ _ ha=>by simp[v0] at ha,fun _ h=>by simp at h,fun _=>by simp,fun _ h=>by simp at h⟩
 dsimp only[Z3W];change Z4m cf ms H cg (if cf.mS==0 then (v0,[]) else if cf.k==0||cf.fE then (Xy b.W pV cg v0 0,[0]) else if cf.k==12-b.r then let top:=sl 1 b.r - 1;(Xy b.W pV cg v0 top,[top]) else (v0,[])).1 _ 0 []
 split_ifs with hm0 hke hkt
 · exact v1
 · exact YQ hs hvc hcg hpv v2 v1 (two_pow_pos _) (by rw[Xr];exact hbot (by simpa using hm0) (by simpa[qOr,qBi] using hke))
 · have hk:cf.k=12-b.r:=by simpa using hkt
   have htop_lt:sl 1 b.r - 1 < 2 ^ b.r:=by change 1 <<< b.r - 1 < _;rw[qSl,qZ];exact Nat.sub_lt (two_pow_pos _) (by omega)
   have htop_eq:sl 1 b.r - 1 = 2 ^ b.r - 1:=by change 1 <<< b.r - 1 = _;rw[qSl,qZ]
   exact YQ hs hvc hcg hpv v2 v1 htop_lt (by have hr':ms.length=b.r:=hs.hr;rw[htop_eq,← hr',Xv];exact htop (by simpa using hm0) hk)
 · exact v1
lemma VPFS (lo hi M:Nat) (elems:LN):VPF lo hi M elems=true↔∀ x∈elems,M.testBit (lN lo hi x)=true:=by
 induction elems with | nil=>simp[VPF] | cons x xs ih=>
  unfold VPF;show (if bT M (lN lo hi x) then VPF lo hi M xs else false)=true↔_;rw[bTe M (lN lo hi x)]
  cases hm:M.testBit (lN lo hi x) <;> simp[hm,ih]
lemma aVPFS (M1:Nat) (e1:LN) (M2:Nat) (e2:LN):∀ (pps:List (Nat × Nat)),
 aV M1 e1 M2 e2 pps=true↔∀ pr∈pps,VPF pr.1 pr.2 M1 e1=true∧VPF pr.1 pr.2 M2 e2=true
 | []=>by simp[aV]
 | (lo,hi):: rest=>by unfold aV;cases h1:VPF lo hi M1 e1 <;> cases h2:VPF lo hi M2 e2 <;> simp[h1,h2,aVPFS M1 e1 M2 e2 rest]
lemma Zc {e:Equiv.Perm (Fin 12)} (wf:WF) (hwf:∀ a:Fin 12,wf (e a)=wf a) (H:SS) (k wo W:Nat):
 (∑ A∈H.image (Finset.image e.symm),(2*((k*wo+∑ i∈A,wf i:Nat):Int)-(W:Int)))=∑ A∈H,(2*((k*wo+∑ i∈A,wf i:Nat):Int)-(W:Int)):=by
 rw[sum_image (fun A _ B _ heq=>image_injective e.symm.injective heq)];apply qh rfl;intro A _
 have v0:∑ i∈A.image e.symm,wf i=∑ i∈A,wf i:=by rw[sum_image (fun a _ b _ heq=>e.symm.injective heq)];apply qh rfl;intro a _;have h:=hwf (e.symm a);rw[e.apply_symm_apply] at h;exact h.symm
 rw[v0]
lemma XE {cf:Cfg} {ms ks:LF} {wf:WF} {F H:SS} {pV:Nat}
 (hs:Z3Z cf ms ks wf F H) (hvc:Z3U cf.ba=true) (hcg:Z4v cf.r cf.gS (Z4u cf.gS)=true)
 (hpv:zO4 cf.r cf.k cf.wo cf.ws pV) {st:Z4_} {bx:LN} {ex:Nat} {es:LN}
 (hi:Z4m cf ms H (Z4u cf.gS) st bx ex es) {rep:Nat} (hrL:rep < 2 ^ cf.r)
 {c lo hiN:Nat} (hc:c∈cf.pS) (hnib:∀ x < 2 ^ cf.r,lN lo hiN x=Z1J (Z3p cf.r c) x)
 (hfG:VPF lo hiN st.G bx=true) (hfE:VPF lo hiN ex es=true) (hpM:Z3L ms (Z1J (Z3p cf.r c) rep)∈H):
 let v0:ms.Nodup:=(qV.mp hs.hnF).1;let p:=Z3p cf.r c;let hvp:=(XB hvc hc).1;let e:=Z3P ms v0 p (hs.hr ▸ hvp);let F':=F.image (Finset.image e.symm);let H':=H.image (Finset.image e.symm)
 Z3Z cf ms ks wf F' H'∧Z4m cf ms H' (Z4u cf.gS) (Xy cf.W pV (Z4u cf.gS) st rep) (rep :: bx) ex es∧∀ a:Fin 12,wf (e a)=wf a:=by
 intro v0 p hvp e F' H';have ⟨_,hwp,hgp⟩:=XB hvc hc;have hs':=XC hs hvp hgp
 have hbxG:∀ y∈bx,Z1J p y∈st.Gs:=fun y hy=>by have hb:=((VPFS lo hiN st.G bx).mp hfG) y hy;rw[hnib y (hi.bL y hy)] at hb;exact (hi.core.bit _).mp hb
 have hGf:∀ a∈st.Gs,Z1J p a∈st.Gs:=hi.bG p st.Gs hvp hgp hi.s_cg hi.s_uc hbxG
 have hEf:∀ y∈es,Z1J p y∈es:=fun y hy=>by have hb:=((VPFS lo hiN ex es).mp hfE) y hy;rw[hnib y (hi.eL y hy)] at hb;exact (hi.eB _).mp hb
 have v8:Z3L ms rep∈H':=by
  have v2:(Z3L ms rep).image e=Z3L ms (Z1J p rep):=ZK ms v0 p (hs.hr ▸ hvp) rep;have v1:((Z3L ms rep).image e).image e.symm=Z3L ms rep:=by ext z;simp
  rw[← v1,v2];exact qI.mpr ⟨_,hpM,rfl⟩
 have v12:∀ a∈st.Gs,Z3L ms a∈H':=fun a ha=>by
  have v10:Z3L ms (Z1J p a)∈H:=hi.core.memH _ (hGf a ha);have v2:(Z3L ms a).image e=Z3L ms (Z1J p a):=ZK ms v0 p (hs.hr ▸ hvp) a;have v1:((Z3L ms a).image e).image e.symm=Z3L ms a:=by ext z;simp
  rw[← v1,v2];exact qI.mpr ⟨_,v10,rfl⟩
 have v9:∀ y∈es,Z3L ms y∉H':=fun y hy hyH'=>by
  have hnH:Z3L ms (Z1J p y)∉H:=hi.eH _ (hEf y hy);obtain ⟨B,hBH,hBeq⟩:=qI.mp hyH';have v1:(B.image e.symm).image e=B:=by ext z;simp
  have v2:(Z3L ms y).image e=Z3L ms (Z1J p y):=ZK ms v0 p (hs.hr ▸ hvp) y;rw[← v2,← hBeq,v1] at hnH;exact hnH hBH
 have v7:Z4d cf.r cf.k cf.wo cf.W cf.ws ms H' es (Z3_ cf.r cf.k cf.wo cf.W cf.mS cf.fN cf.ws) st:=
  ⟨hi.core.nd,hi.core.lt,hi.core.bit,v12,hi.core.curP_eq,hi.core.curCnt_eq,hi.core.rem_lt,hi.core.rem_spec,hi.core.rem_neg,hi.core.remSum_eq⟩
 exact ⟨hs',YQ hs' hvc hcg hpv (Z3x (Z3v hvc) (Qe hvc) hs'.hHo) ⟨v7,hi.s_cg,hi.s_uc,hi.bL,hi.bG,hi.eL,hi.eB,v9⟩ hrL v8,Yi ms v0 wf p (hs.hr ▸ hvp) (hs.hws ▸ hwp)⟩
lemma Yf {cf:Cfg} {ms:LF} {H:SS} (hvc:Z3U cf.ba=true)
 {rep:Nat} (hrL:rep < 2 ^ cf.r) (hnR:Z3L ms rep∉H) {pis:LN} {pps:List (Nat × Nat)} (hmap:gPN (mNP cf.r cf.pS) pis=some pps)
 (hnone:¬ ∃ pr∈pps,Z3L ms (lN pr.1 pr.2 rep)∈H):
 ∀ y∈(rep :: pps.map (fun pr=>lN pr.1 pr.2 rep)),y < 2 ^ cf.r∧Z3L ms y∉H:=by
 intro y hy;rcases qC.mp hy with rfl|hy'
 · exact ⟨hrL,hnR⟩
 · obtain ⟨pr,hpr,rfl⟩:=List.mem_map.mp hy';obtain ⟨c,hc,hnib⟩:=gPNS hvc pis pps hmap pr hpr;have hvp:=(XB hvc hc).1;simp only[Z3O,qA,qD,qE] at hvp;rw[hnib rep hrL];exact ⟨XA hvp.2,fun hm=>hnone ⟨pr,hpr,by rw[hnib rep hrL];exact hm⟩⟩
theorem Y3 (cf:Cfg) (hvc:Z3U cf.ba=true)
 (ht:(cf.mS != 0||cf.tg.isEmpty)=true) (hcg:Z4v cf.r cf.gS (Z4u cf.gS)=true)
 (pV:Nat) (hpv:zO4 cf.r cf.k cf.wo cf.ws pV) (tP tN:Nat):
 ∀ (fuel:Nat) (bs:bS) (ms ks:LF) (wf:WF) (F H:SS) (st:Z4_) (bx:LN) (ex:Nat) (es:LN) (bsO:bS),
  Z3Z cf ms ks wf F H->Z4m cf ms H (Z4u cf.gS) st bx ex es->
  VR cf (Z4u cf.gS) (Z3V cf.r cf.k cf.wo cf.W cf.mS cf.ws) (mNP cf.r cf.pS) pV ((1 <<< cf.k - 1) <<< cf.r) fuel bs st bx ex es tP tN=some bsO->
  (tP:Int)-(tN:Int)≤ ∑ A∈H,(2*((cf.k*cf.wo+∑ i∈A,wf i:Nat):Int)-(cf.W:Int)):=by
 intro fuel;induction fuel with
 | zero=>intro _ _ _ _ _ _ _ _ _ _ _ _ _ jB;simp[VR] at jB
 | succ fuel ih=>
  intro bs ms ks wf F H st bx ex es bsO hs hi jB;have v3:=Z3x (Z3v hvc) (Qe hvc) hs.hHo;dsimp only[VR] at jB;cases hb0:bs.rB1.1 with
  | zero=>
   simp only[hb0] at jB;cases hle:Z3T cf.W cf.uC tP tN (Z3V cf.r cf.k cf.wo cf.W cf.mS cf.ws) st with
   | false=>simp only[hle,qFl,↓reduceIte] at jB;simp at jB
   | true=>exact XD hs hi hle
  | succ _=>
   simp only[hb0] at jB;cases hb1:bs.rB1.2.rB1.1 with
   | zero=>
    simp only[hb1] at jB;set r2:=bs.rB1.2.rB1.2.rB cf.r;set x:=r2.1
    cases hnx:beq (land (sr st.rM x) 1) 0 with
    | true=>simp only[hnx,↓reduceIte] at jB;simp at jB
    | false=>
     simp only[hnx,qFl,↓reduceIte] at jB;have v1:x < 2 ^ cf.r:=hi.core.rem_lt x (bt0 hnx)
     cases hbr1:VR cf (Z4u cf.gS) (Z3V cf.r cf.k cf.wo cf.W cf.mS cf.ws) (mNP cf.r cf.pS) pV ((1 <<< cf.k - 1) <<< cf.r) fuel r2.2 (Xy cf.W pV (Z4u cf.gS) st x) (x :: bx) ex es tP tN with
     | none=>simp only[hbr1] at jB;simp at jB
     | some bs4=>
      simp only[hbr1] at jB;by_cases v4:Z3L ms x∈H
      · exact ih r2.2 ms ks wf F H _ (x :: bx) ex es bs4 hs (YQ hs hvc hcg hpv v3 hi v1 v4) hbr1
      · exact ih bs4 ms ks wf F H _ bx (Z4x ex x) (x :: es) bsO hs (YR hpv hi v1 v4) jB
   | succ _=>
    simp only[hb1] at jB;set r2:=bs.rB1.2.rB1.2.rB1;cases hb2:r2.1 with
    | zero=>
     simp only[hb2] at jB;set r3:=r2.2.rB cf.r;set v0:=r3.1
     cases hnr:beq (land (sr st.rM v0) 1) 0 with
     | true=>simp only[hnr,↓reduceIte] at jB;simp at jB
     | false=>
      simp only[hnr,qFl,↓reduceIte] at jB
      set bm:=r3.2.rB1;set r4:=if beq bm.1 0 then (1,bm.2) else bm.2.rB 6;cases hm0:beq r4.1 0 with
      | true=>simp only[hm0,↓reduceIte] at jB;simp at jB
      | false=>
       simp only[hm0,qFl,↓reduceIte] at jB;set r5:=VQ cf.pB r4.1 r4.2;cases hmap:gPN (mNP cf.r cf.pS) r5.1 with
       | none=>simp only[hmap] at jB;simp at jB
       | some pps=>
        simp only[hmap] at jB;cases hfix:aV st.G bx ex es pps with
        | false=>simp only[hfix,qNf,↓reduceIte] at jB;simp at jB
        | true=>
         simp only[hfix,qNt,qFl,↓reduceIte] at jB;have v2:v0 < 2 ^ cf.r:=hi.core.rem_lt v0 (bt0 hnr);have v5:=(aVPFS st.G bx ex es pps).mp hfix
         cases hbr1:VR cf (Z4u cf.gS) (Z3V cf.r cf.k cf.wo cf.W cf.mS cf.ws) (mNP cf.r cf.pS) pV ((1 <<< cf.k - 1) <<< cf.r) fuel r5.2 (Xy cf.W pV (Z4u cf.gS) st v0) (v0 :: bx) ex es tP tN with
         | none=>simp only[hbr1] at jB;simp at jB
         | some bs7=>
          simp only[hbr1] at jB;by_cases hrepH:Z3L ms v0∈H
          · exact ih r5.2 ms ks wf F H _ (v0 :: bx) ex es bs7 hs (YQ hs hvc hcg hpv v3 hi v2 hrepH) hbr1
          · by_cases hex:∃ pr∈pps,Z3L ms (lN pr.1 pr.2 v0)∈H
            · obtain ⟨pr,hpr,hpM⟩:=hex;obtain ⟨c,hc,hnib⟩:=gPNS hvc r5.1 pps hmap pr hpr;obtain ⟨hfg,hfex⟩:=v5 pr hpr;have hstep:=XE hs hvc hcg hpv hi v2 hc hnib hfg hfex (by rwa[← hnib v0 v2]);have v6:=ih r5.2 ms ks wf _ _ _ (v0 :: bx) ex es bs7 hstep.1 hstep.2.1 hbr1;rwa[Zc wf hstep.2.2 H cf.k cf.wo cf.W] at v6
            · exact ih bs7 ms ks wf F H _ bx _ _ bsO hs (Yo hpv hi (Yf hvc v2 hrepH hmap hex)) jB
    | succ _=>
     simp only[hb2] at jB;set r3:=r2.2.rB1;cases hb3:r3.1 with
     | zero=>
      simp only[hb3] at jB;set r4:=r3.2.rB cf.r;set x:=r4.1;set r5:=r4.2.rB cf.tB;cases htag:cf.tg[r5.1]? with
      | none=>simp only[htag] at jB;simp at jB
      | some t=>
       simp only[htag] at jB;cases hnx:beq (land (sr st.rM x) 1) 0 with
       | true=>simp only[hnx,↓reduceIte] at jB;simp at jB
       | false=>
        simp only[hnx,qFl,↓reduceIte] at jB
        cases jA:VLF cf.r cf.k cf.mS ((1 <<< cf.k - 1) <<< cf.r) cf.gS (Xy cf.W pV (Z4u cf.gS) st x).Gs t (VQ (Z3n (cf.gS.length+(Xy cf.W pV (Z4u cf.gS) st x).Gs.length)) (Z4y t) r5.2).1 with
        | false=>simp only[jA,qFl,↓reduceIte] at jB;simp at jB
        | true=>
         simp only[jA,↓reduceIte] at jB;have v1:x < 2 ^ cf.r:=hi.core.rem_lt x (bt0 hnx)
         have jA':VL cf.r cf.k cf.mS cf.gS (Xy cf.W pV (Z4u cf.gS) st x).Gs t (VQ (Z3n (cf.gS.length+(Xy cf.W pV (Z4u cf.gS) st x).Gs.length)) (Z4y t) r5.2).1=true:=by rw[← vLF];exact jA
         have v4:Z3L ms x∉H:=fun hx_in=>Z5 hs hvc ht (YQ hs hvc hcg hpv v3 hi v1 hx_in).core.lt (YQ hs hvc hcg hpv v3 hi v1 hx_in).core.memH (mem_of_getElem? htag) jA';exact ih _ ms ks wf F H _ bx (Z4x ex x) (x :: es) bsO hs (YR hpv hi v1 v4) jB
     | succ _=>
      simp only[hb3] at jB;set r5:=r3.2.rB cf.tB;cases htag:cf.tg[r5.1]? with
      | none=>simp only[htag] at jB;simp at jB
      | some t=>
       simp only[htag] at jB;cases jA:VLF cf.r cf.k cf.mS ((1 <<< cf.k - 1) <<< cf.r) cf.gS st.Gs t (VQ (Z3n (cf.gS.length+st.Gs.length)) (Z4y t) r5.2).1 with
       | false=>simp only[jA,qFl,↓reduceIte] at jB;simp at jB
       | true=>exact False.elim (Z5 hs hvc ht hi.core.lt hi.core.memH (mem_of_getElem? htag) (by rw[← vLF];exact jA))
theorem YS (cf:Cfg) (cg:LN) (pt:PT) (hbase:bOk cf.ba cg=true) (hpt:pt=mNP cf.r cf.pS) (words:LN) (tP tN:Nat)
 (hcheck:Z3X cf cg pt words tP tN=true) (ms ks:LF) (wf:WF) (F H:SS) (hs:Z3Z cf ms ks wf F H)
 (hbot:cf.mS≠0->(cf.k=0∨cf.fE=true)->∅∈H) (htop:cf.mS≠0->cf.k=12-cf.r->ms.toFinset∈H):
 (tP:Int)-(tN:Int)≤ ∑ A∈H,(2*((cf.k*cf.wo+∑ i∈A,wf i:Nat):Int)-(cf.W:Int)):=by
 dsimp[bOk] at hbase;simp only[qA,qBi] at hbase;have hvc:=hbase.1.1;have hcg_eq:cg=Z4u cf.gS:=hbase.1.2;have hcg:Z4v cf.r cf.gS (Z4u cf.gS)=true:=hcg_eq ▸ hbase.2;dsimp[Z3X,cO] at hcheck;simp only[qA,qD] at hcheck;have hpv:=mPo cf.r cf.k cf.wo cf.ws hcheck.1.2;obtain ⟨bsO,hsome⟩:=qc.mp (hcg_eq ▸ hcheck.2);exact Y3 cf hvc hcheck.1.1 hcg (mkPv cf.k cf.wo cf.ws (sl 1 cf.r)) hpv tP tN 64 (bS.init words) ms ks wf F H _ _ 0 [] bsO hs (Qf hs hvc hcg hpv hbot htop) (hpt ▸ hsome)
structure ZC where
 cf:Cfg
 pt:PT
 pv:Nat
 tp:Nat
 tn:Nat
abbrev ZC.cg (c:ZC):LN:=Z4u c.cf.gS
abbrev ZC.msk (c:ZC):Nat:=(1 <<< c.cf.k - 1) <<< c.cf.r
abbrev ZC.xy (c:ZC) (st:Z4_) (x:Nat):=Xy c.cf.W c.pv c.cg st x
abbrev ZC.e (c:ZC) (st:Z4_) (x:Nat):=Z51 c.cf.W c.pv st x
abbrev ZC.et (c:ZC) (st:Z4_) (xs:LN):=Z4t c.cf.W c.pv st xs
lemma z1ne:∀ sk:Skel,∃ j,j∈Z1T sk
 | .leaf i=>⟨i,by simp[Z1T]⟩
 | .branch _ s1 _=>by obtain ⟨i,hi⟩:=z1ne s1;exact ⟨i,by simp[Z1T,hi]⟩
 | .orbit _ _ s1 _=>by obtain ⟨i,hi⟩:=z1ne s1;exact ⟨i,by simp[Z1T,hi]⟩
 | .elim _ _ _ s0=>z1ne s0
def zP (c:ZC) (lo hi:Nat):Skel->Z4_->LN->Nat->LN->Prop
 | .leaf j,st,bx,ex,es=>lo≤ j->j < hi->
  ∃ ws,(VR c.cf c.cg (Z3V c.cf.r c.cf.k c.cf.wo c.cf.W c.cf.mS c.cf.ws) c.pt c.pv c.msk 64 (bS.init ws) st bx ex es c.tp c.tn).isSome=tt
 | .branch x s1 s0,st,bx,ex,es=>
  hIn lo hi (.branch x s1 s0)=tt->beq (land (sr st.rM x) 1) 0=ff∧
  zP c lo hi s1 (c.xy st x) (x :: bx) ex es∧zP c lo hi s0 (c.e st x) bx (Z4x ex x) (x :: es)
 | .orbit rep pis s1 s0,st,bx,ex,es=>
  hIn lo hi (.orbit rep pis s1 s0)=tt->(beq (land (sr st.rM rep) 1) 0||pis.isEmpty)=ff∧
  ∃ pps,gPN c.pt pis=some pps∧aV st.G bx ex es pps=tt∧
  zP c lo hi s1 (c.xy st rep) (rep :: bx) ex es∧
  let xs:=rep :: pps.map (fun pr=>lN pr.1 pr.2 rep)
  zP c lo hi s0 (c.et st xs) bx (xs.foldl Z4x ex) (xs++es)
 | .elim x t wi s0,st,bx,ex,es=>
  hIn lo hi (.elim x t wi s0)=tt->(beq (land (sr st.rM x) 1) 0||!(c.cf.tg.contains t))=ff∧
  VLF c.cf.r c.cf.k c.cf.mS c.msk c.cf.gS (c.xy st x).Gs t wi=tt∧
  zP c lo hi s0 (c.e st x) bx (Z4x ex x) (x :: es)
lemma hIS (lo mid hi:Nat):∀ sk,lo≤ mid->mid≤ hi->hIn lo hi sk=tt->hIn lo mid sk=tt∨hIn mid hi sk=tt
 | .leaf _,_,_,hj=>by simp only[hIn,qA,ble_eq] at *;omega
 | .branch _ s1 s0,h1,h2,hj=>by simp only[hIn,qOr] at *;rcases hj with a|b;rcases hIS lo mid hi s1 h1 h2 a with c|d;exact .inl (.inl c);exact .inr (.inl d);rcases hIS lo mid hi s0 h1 h2 b with c|d;exact .inl (.inr c);exact .inr (.inr d)
 | .orbit _ _ s1 s0,h1,h2,hj=>by simp only[hIn,qOr] at *;rcases hj with a|b;rcases hIS lo mid hi s1 h1 h2 a with c|d;exact .inl (.inl c);exact .inr (.inl d);rcases hIS lo mid hi s0 h1 h2 b with c|d;exact .inl (.inr c);exact .inr (.inr d)
 | .elim _ _ _ s0,h1,h2,hj=>hIS lo mid hi s0 h1 h2 hj
lemma hIM (lo hi:Nat):∀ sk j,j∈Z1T sk->lo≤ j->j < hi->hIn lo hi sk=tt
 | .leaf i,j,hj,h1,_=>by simp only[Z1T,List.mem_singleton] at hj;subst hj;simp[hIn,ble_eq,h1];omega
 | .branch _ s1 s0,j,hj,h1,h2=>by simp only[Z1T,mem_append] at hj;simp only[hIn,qOr];rcases hj with h|h;exact .inl (hIM lo hi s1 j h h1 h2);exact .inr (hIM lo hi s0 j h h1 h2)
 | .orbit _ _ s1 s0,j,hj,h1,h2=>by simp only[Z1T,mem_append] at hj;simp only[hIn,qOr];rcases hj with h|h;exact .inl (hIM lo hi s1 j h h1 h2);exact .inr (hIM lo hi s0 j h h1 h2)
 | .elim _ _ _ s0,j,hj,h1,h2=>hIM lo hi s0 j hj h1 h2
lemma zPV (c:ZC) (lo hi:Nat):∀ sk st bx ex es,hIn lo hi sk=ff->zP c lo hi sk st bx ex es
 | .leaf j,_,_,_,_,hf=>fun hj1 _=>by have ht:hIn lo hi (.leaf j)=tt:=(by simp[hIn,ble_eq,hj1];omega);rw[hf] at ht;cases ht
 | .branch _ _ _,_,_,_,_,hf=>fun ht=>by rw[hf] at ht;cases ht
 | .orbit _ _ _ _,_,_,_,_,hf=>fun ht=>by rw[hf] at ht;cases ht
 | .elim _ _ _ _,_,_,_,_,hf=>fun ht=>by rw[hf] at ht;cases ht
lemma mAe (lo hi:Nat):∀ sk,(mAS lo hi sk=.empty)↔(hIn lo hi sk=ff)
 | .leaf j=>by dsimp[mAS,hIn];split_ifs with h <;> simp[h]
 | .branch _ s1 s0=>by
  dsimp[mAS,hIn];have ih1:=mAe lo hi s1;have ih0:=mAe lo hi s0
  cases h1:mAS lo hi s1 <;> cases h0:mAS lo hi s0 <;> simp_all
 | .orbit _ _ s1 s0=>by
  dsimp[mAS,hIn];have ih1:=mAe lo hi s1;have ih0:=mAe lo hi s0
  cases h1:mAS lo hi s1 <;> cases h0:mAS lo hi s0 <;> simp_all
 | .elim _ _ _ s0=>by
  dsimp[mAS,hIn];have ih0:=mAe lo hi s0
  cases h0:mAS lo hi s0 <;> simp_all
lemma zGP (c:ZC) (lo hi:Nat) (wss:List (LN)):
 ∀ sk st bx ex es,ZTG c.cf c.cg (Z3V c.cf.r c.cf.k c.cf.wo c.cf.W c.cf.mS c.cf.ws) c.pt c.pv c.msk c.tp c.tn lo wss (mAS lo hi sk) st bx ex es=tt->
  zP c lo hi sk st bx ex es
 | .leaf j,st,bx,ex,es,h=>fun hj1 hj2=>by
  dsimp[mAS] at h;rw[if_pos (by simp[ble_eq,hj1];omega)] at h;dsimp[ZTG] at h
  cases hw:wss[j-lo]? with | none=>rw[hw] at h;simp at h | some ws=>rw[hw] at h;exact ⟨ws,h⟩
 | .branch x s1 s0,st,bx,ex,es,h=>fun hin=>by
  have h1:=zGP c lo hi wss s1 (c.xy st x) (x :: bx) ex es;have h0:=zGP c lo hi wss s0 (c.e st x) bx (Z4x ex x) (x :: es);dsimp only[mAS] at h
  cases hm1:mAS lo hi s1 <;> cases hm0:mAS lo hi s0 <;> rw[hm1,hm0] at h <;> dsimp only at h
  · have hf1:hIn lo hi s1=ff:=(mAe lo hi s1).mp hm1;have hf0:hIn lo hi s0=ff:=(mAe lo hi s0).mp hm0;simp[hIn,hf1,hf0] at hin
  all_goals
    dsimp only[ZTG] at h;cases hnx:beq (land (sr st.rM x) 1) 0 with
    | true=>simp only[hnx,↓reduceIte] at h;cases h
    | false=>
     simp only[hnx,qFl,↓reduceIte,qA] at h
     refine ⟨rfl,h1 (by rw[hm1];first | exact h.1 | rfl),h0 (by rw[hm0];first | exact h.2 | rfl)⟩
 | .orbit rep pis s1 s0,st,bx,ex,es,h=>fun hin=>by
  have h1:=zGP c lo hi wss s1 (c.xy st rep) (rep :: bx) ex es;dsimp only[mAS] at h
  cases hm1:mAS lo hi s1 <;> cases hm0:mAS lo hi s0 <;> rw[hm1,hm0] at h <;> dsimp only at h
  · have hf1:hIn lo hi s1=ff:=(mAe lo hi s1).mp hm1;have hf0:hIn lo hi s0=ff:=(mAe lo hi s0).mp hm0;simp[hIn,hf1,hf0] at hin
  all_goals
    dsimp only[ZTG] at h;cases jA:(beq (land (sr st.rM rep) 1) 0||pis.isEmpty) with
    | true=>simp only[jA,↓reduceIte] at h;cases h
    | false=>
     simp only[jA,qFl,↓reduceIte] at h;cases hmap:gPN c.pt pis with
     | none=>simp[hmap] at h
     | some pps=>
      simp only[hmap] at h;cases hfix:aV st.G bx ex es pps with
      | false=>simp only[hfix,qNf,↓reduceIte] at h;cases h
      | true=>
       simp only[hfix,qNt,qFl,↓reduceIte,qA] at h
       refine ⟨rfl,pps,rfl,hfix,h1 (by rw[hm1];first | exact h.1 | rfl),?_⟩
       exact zGP c lo hi wss s0 _ _ _ _ (by rw[hm0];first | exact h.2 | rfl)
 | .elim x t wi s0,st,bx,ex,es,h=>fun hin=>by
  dsimp only[mAS] at h;cases hm0:mAS lo hi s0 <;> rw[hm0] at h <;> dsimp only at h
  · have hf0:hIn lo hi s0=ff:=(mAe lo hi s0).mp hm0;simp[hIn,hf0] at hin
  all_goals
    dsimp only[ZTG] at h;cases jA:(beq (land (sr st.rM x) 1) 0||!(c.cf.tg.contains t)) with
    | true=>simp only[jA,↓reduceIte] at h;cases h
    | false=>
     simp only[jA,qFl,↓reduceIte] at h
     cases hvl:VLF c.cf.r c.cf.k c.cf.mS c.msk c.cf.gS (c.xy st x).Gs t wi with
     | false=>simp only[hvl,qFl,↓reduceIte] at h
     | true=>simp only[hvl,↓reduceIte] at h;exact ⟨rfl,rfl,zGP c lo hi wss s0 _ _ _ _ (by rw[hm0];exact h)⟩
lemma zb1 {c lo hi x s1 s0 st bx ex es} (h:zP c lo hi (.branch x s1 s0) st bx ex es):
 zP c lo hi s1 (c.xy st x) (x :: bx) ex es:=by
 by_cases hs:hIn lo hi s1=tt
 · exact (h (by simp[hIn,hs])).2.1
 · exact zPV c lo hi s1 _ _ _ _ (qEf.mpr hs)
lemma zb0 {c lo hi x s1 s0 st bx ex es} (h:zP c lo hi (.branch x s1 s0) st bx ex es):
 zP c lo hi s0 (c.e st x) bx (Z4x ex x) (x :: es):=by
 by_cases hs:hIn lo hi s0=tt
 · exact (h (by simp[hIn,hs])).2.2
 · exact zPV c lo hi s0 _ _ _ _ (qEf.mpr hs)
lemma zo1 {c lo hi rep pis s1 s0 st bx ex es} (h:zP c lo hi (.orbit rep pis s1 s0) st bx ex es):
 zP c lo hi s1 (c.xy st rep) (rep :: bx) ex es:=by
 by_cases hs:hIn lo hi s1=tt
 · obtain ⟨_,_,_,_,hs1,_⟩:=h (by simp[hIn,hs]);exact hs1
 · exact zPV c lo hi s1 _ _ _ _ (qEf.mpr hs)
lemma zo0 {c lo hi rep pis s1 s0 st bx ex es pps} (hm:gPN c.pt pis=some pps) (h:zP c lo hi (.orbit rep pis s1 s0) st bx ex es):
 let xs:=rep :: pps.map (fun pr=>lN pr.1 pr.2 rep)
 zP c lo hi s0 (c.et st xs) bx (xs.foldl Z4x ex) (xs++es):=by
 by_cases hs:hIn lo hi s0=tt
 · obtain ⟨_,pps1,hm1,_,_,hs0⟩:=h (by simp[hIn,hs]);rw[hm] at hm1;cases hm1;exact hs0
 · exact zPV c lo hi s0 _ _ _ _ (qEf.mpr hs)
lemma ze0 {c lo hi x t wi s0 st bx ex es} (h:zP c lo hi (.elim x t wi s0) st bx ex es):
 zP c lo hi s0 (c.e st x) bx (Z4x ex x) (x :: es):=by
 by_cases hs:hIn lo hi s0=tt
 · exact (h hs).2.2
 · exact zPV c lo hi s0 _ _ _ _ (qEf.mpr hs)
lemma zPM (c:ZC) (lo mid hi:Nat) (hlm:lo≤ mid) (hmh:mid≤ hi):
 ∀ sk {st bx ex es},zP c lo mid sk st bx ex es->zP c mid hi sk st bx ex es->zP c lo hi sk st bx ex es
 | .leaf j,_,_,_,_,h1,h2=>fun hj1 hj2=>by
  by_cases hm:j < mid
  · exact h1 hj1 hm
  · exact h2 (by omega) hj2
 | .branch x s1 s0,st,_,_,_,h1,h2=>fun hin=>by
  have hnx:beq (land (sr st.rM x) 1) 0=ff:=by rcases hIS lo mid hi (.branch x s1 s0) hlm hmh hin with a|b;exact (h1 a).1;exact (h2 b).1
  exact ⟨hnx,zPM c lo mid hi hlm hmh s1 (zb1 h1) (zb1 h2),zPM c lo mid hi hlm hmh s0 (zb0 h1) (zb0 h2)⟩
 | .orbit rep pis s1 s0,st,bx,ex,es,h1,h2=>fun hin=>by
  have ⟨hb,pps,hm,hf⟩:(beq (land (sr st.rM rep) 1) 0||pis.isEmpty)=ff∧∃ pps,gPN c.pt pis=some pps∧aV st.G bx ex es pps=tt:=by
   rcases hIS lo mid hi (.orbit rep pis s1 s0) hlm hmh hin with a|b
   · obtain ⟨hb,pps,hm,hf,_,_⟩:=h1 a;exact ⟨hb,pps,hm,hf⟩
   · obtain ⟨hb,pps,hm,hf,_,_⟩:=h2 b;exact ⟨hb,pps,hm,hf⟩
  exact ⟨hb,pps,hm,hf,zPM c lo mid hi hlm hmh s1 (zo1 h1) (zo1 h2),zPM c lo mid hi hlm hmh s0 (zo0 hm h1) (zo0 hm h2)⟩
 | .elim x t wi s0,st,bx,ex,es,h1,h2=>fun hin=>by
  have ⟨hb,hv⟩:(beq (land (sr st.rM x) 1) 0||!(c.cf.tg.contains t))=ff∧VLF c.cf.r c.cf.k c.cf.mS c.msk c.cf.gS (c.xy st x).Gs t wi=tt:=by
   rcases hIS lo mid hi (.elim x t wi s0) hlm hmh hin with a|b
   · obtain ⟨hb,hv,_⟩:=h1 a;exact ⟨hb,hv⟩
   · obtain ⟨hb,hv,_⟩:=h2 b;exact ⟨hb,hv⟩
  exact ⟨hb,hv,zPM c lo mid hi hlm hmh s0 (ze0 h1) (ze0 h2)⟩
theorem zOk (c:ZC) (hvc:Z3U c.cf.ba=true) (hpt:c.pt=mNP c.cf.r c.cf.pS)
 (ht:(c.cf.mS != 0||c.cf.tg.isEmpty)=true) (hcg:Z4v c.cf.r c.cf.gS c.cg=true)
 (hpv:zO4 c.cf.r c.cf.k c.cf.wo c.cf.ws c.pv) (m:Nat):
 ∀ (sk:Skel) (ms ks:LF) (wf:WF) (F H:SS) (st:Z4_) (bx:LN) (ex:Nat) (es:LN),
  (Z1T sk).all (fun j=>ble (j+1) m)=tt->Z3Z c.cf ms ks wf F H->Z4m c.cf ms H c.cg st bx ex es->
  zP c 0 m sk st bx ex es->
  (c.tp:Int)-(c.tn:Int)≤ ∑ A∈H,(2*((c.cf.k*c.cf.wo+∑ i∈A,wf i:Nat):Int)-(c.cf.W:Int)):=by
 intro sk;induction sk with
 | leaf j=>
  intro ms ks wf F H st bx ex es hbd hs hi jB;dsimp only[Z1T] at hbd;have ⟨ws,hws⟩:=jB (zero_le _) (ble_eq.mp (by simpa using hbd));obtain ⟨bsO,hsome⟩:=qc.mp hws;exact Y3 c.cf hvc ht hcg c.pv hpv c.tp c.tn 64 (bS.init ws) ms ks wf F H st bx ex es bsO hs hi (hpt ▸ hsome)
 | branch x s1 s0 ih1 ih0=>
  intro ms ks wf F H st bx ex es hbd hs hi jB
  have hin:hIn 0 m (.branch x s1 s0)=tt:=by obtain ⟨j,hj⟩:=z1ne (.branch x s1 s0);exact hIM 0 m _ j hj (zero_le _) (ble_eq.mp (qE.mp hbd j hj))
  dsimp only[Z1T] at hbd;simp only[all_append,qA] at hbd;obtain ⟨hnx,hp1,hp0⟩:=jB hin;have v2:x < 2 ^ c.cf.r:=hi.core.rem_lt x (bt0 hnx);have v1:=Z3x (Z3v hvc) (Qe hvc) hs.hHo
  by_cases v7:Z3L ms x∈H
  · exact ih1 ms ks wf F H _ (x :: bx) ex es hbd.1 hs (YQ hs hvc hcg hpv v1 hi v2 v7) hp1
  · exact ih0 ms ks wf F H _ bx (Z4x ex x) (x :: es) hbd.2 hs (YR hpv hi v2 v7) hp0
 | orbit rep pis s1 s0 ih1 ih0=>
  intro ms ks wf F H st bx ex es hbd hs hi jB
  have hin:hIn 0 m (.orbit rep pis s1 s0)=tt:=by obtain ⟨j,hj⟩:=z1ne (.orbit rep pis s1 s0);exact hIM 0 m _ j hj (zero_le _) (ble_eq.mp (qE.mp hbd j hj))
  dsimp only[Z1T] at hbd;simp only[all_append,qA] at hbd;obtain ⟨jA,pps,hmap,hfix,hp1,hp0⟩:=jB hin
  have hnr:st.rM.testBit rep=true:=by simp only[or_eq_false_iff] at jA;exact bt0 jA.1
  have v3:rep < 2 ^ c.cf.r:=hi.core.rem_lt rep hnr;have v8:=(aVPFS st.G bx ex es pps).mp hfix
  by_cases hrepH:Z3L ms rep∈H
  · exact ih1 ms ks wf F H _ (rep :: bx) ex es hbd.1 hs (YQ hs hvc hcg hpv (Z3x (Z3v hvc) (Qe hvc) hs.hHo) hi v3 hrepH) hp1
  · by_cases hex:∃ pr∈pps,Z3L ms (lN pr.1 pr.2 rep)∈H
    · obtain ⟨pr,hpr,hpM⟩:=hex;obtain ⟨_,hc,hnib⟩:=gPNS hvc pis pps (hpt ▸ hmap) pr hpr;obtain ⟨hfg,hfex⟩:=v8 pr hpr;have hstep:=XE hs hvc hcg hpv hi v3 hc hnib hfg hfex (by rwa[← hnib rep v3]);have v9:=ih1 ms ks wf _ _ _ (rep :: bx) ex es hbd.1 hstep.1 hstep.2.1 hp1;rwa[Zc wf hstep.2.2 H c.cf.k c.cf.wo c.cf.W] at v9
    · exact ih0 ms ks wf F H _ bx _ _ hbd.2 hs (Yo hpv hi (Yf hvc v3 hrepH (hpt ▸ hmap) hex)) hp0
 | elim x t wi s0 ih0=>
  intro ms ks wf F H st bx ex es hbd hs hi jB
  have hin:hIn 0 m (.elim x t wi s0)=tt:=by obtain ⟨j,hj⟩:=z1ne (.elim x t wi s0);exact hIM 0 m _ j hj (zero_le _) (ble_eq.mp (qE.mp hbd j hj))
  obtain ⟨jA,hvl,hp0⟩:=jB hin
  have hnx:st.rM.testBit x=true:=by simp only[or_eq_false_iff] at jA;exact bt0 jA.1
  have htc:t∈c.cf.tg:=by simp only[or_eq_false_iff,Bool.not_eq_false',qCm,qD] at jA;exact jA.2
  have v2:x < 2 ^ c.cf.r:=hi.core.rem_lt x hnx;have v1:=Z3x (Z3v hvc) (Qe hvc) hs.hHo
  have hvl':VL c.cf.r c.cf.k c.cf.mS c.cf.gS (c.xy st x).Gs t wi=true:=by rw[← vLF];exact hvl
  have v7:Z3L ms x∉H:=fun hx_in=>Z5 hs hvc ht (YQ hs hvc hcg hpv v1 hi v2 hx_in).core.lt (YQ hs hvc hcg hpv v1 hi v2 hx_in).core.memH htc hvl';exact ih0 ms ks wf F H _ bx (Z4x ex x) (x :: es) hbd hs (YR hpv hi v2 v7) hp0
def FBO (cf:Cfg) (tP tN:Nat):Prop:=
 ∀ (ms ks:LF) (wf:WF) (F H:SS),Z3Z cf ms ks wf F H->
  (cf.mS≠0->(cf.k=0∨cf.fE=true)->∅∈H)->(cf.mS≠0->cf.k=12-cf.r->ms.toFinset∈H)->
  (tP:Int)-(tN:Int)≤ ∑ A∈H,(2*((cf.k*cf.wo+∑ i∈A,wf i:Nat):Int)-(cf.W:Int))
abbrev VW:=FBO
abbrev mPV (cf:Cfg):=mkPv cf.k cf.wo cf.ws (1 <<< cf.r)
abbrev mC0 (cf:Cfg) (pt:PT) (p n:Nat):ZC:=⟨cf,pt,mPV cf,p,n⟩
def LC (cf:Cfg) (cg:LN) (pt:PT) (sk:Skel) (p n lo hi:Nat):Prop:=
 cO cf=tt∧cg=Z4u cf.gS∧zP (mC0 cf pt p n) lo hi sk (Z3W cf (Z4u cf.gS) (mPV cf)).1 (Z3W cf (Z4u cf.gS) (mPV cf)).2 0 []
lemma Tc {b:Z4w} {cf:Cfg} {cg:LN} {pt:PT} {sk:Skel} {lo p n:Nat}
 (hb:bOk b cg=tt) (wss:List (LN)) (h:ZT cf cg pt sk lo wss p n=tt:=by decide+kernel) (hcb:cf.ba=b:=by rfl):LC cf cg pt sk p n lo (lo+wss.length):=by
 dsimp[bOk] at hb;simp only[qA,qBi] at hb;have hcg:cg=Z4u cf.gS:=by dsimp only[Cfg.gS] at *;exact hcb ▸ hb.1.2
 dsimp[ZT] at h;simp only[qA] at h;refine ⟨h.1,hcg,?_⟩;have hz:=h.2;rw[hcg] at hz;exact zGP (mC0 cf pt p n) lo (lo+wss.length) wss sk _ _ 0 [] hz
lemma Tm {cf:Cfg} {cg:LN} {pt:PT} {sk:Skel} {lo mid hi p n:Nat}
 (h1:LC cf cg pt sk p n lo mid) (h2:LC cf cg pt sk p n mid hi) (hlm:lo≤ mid:=by decide) (hmh:mid≤ hi:=by decide):LC cf cg pt sk p n lo hi:=
 ⟨h1.1,h1.2.1,zPM (mC0 cf pt p n) lo mid hi hlm hmh sk h1.2.2 h2.2.2⟩
theorem Tz {cf:Cfg} {cg:LN} {pt:PT} {sk:Skel} {m p n:Nat}
 (hb:bOk cf.ba cg=tt) (h:LC cf cg pt sk p n 0 m) (hbd:(Z1T sk).all (fun j=>ble (j+1) m)=tt:=by decide) (hpt:pt=mNP cf.r cf.pS:=by rfl):FBO cf p n:=by
 dsimp[bOk] at hb;simp only[qA,qBi] at hb;have hvc:=hb.1.1;have hcg_eq:cg=Z4u cf.gS:=hb.1.2;have hcg:Z4v cf.r cf.gS (Z4u cf.gS)=true:=hcg_eq ▸ hb.2;obtain ⟨hcfg,_,hz⟩:=h;dsimp[cO] at hcfg;simp only[qA,qD] at hcfg;have hpv:=mPo cf.r cf.k cf.wo cf.ws hcfg.2;intro ms ks wf F H hs hbot htop;exact zOk (mC0 cf pt p n) hvc hpt hcfg.1 hcg hpv m sk ms ks wf F H _ _ 0 [] hbd hs (Qf hs hvc hcg hpv hbot htop) hz
abbrev C (b:Z4w) (k:Nat) (tg:LN) (f:Nat):Cfg:=
 ⟨b,k,tg,if tg.length≤ 2 then 1 else if tg.length≤ 4 then 2 else 3,
  if beq f 0 then 4 else if beq f 17 then 0 else 3,
  if beq f 0||beq f 17 then 0 else (f-1)% 4,
  if beq f 0||beq f 17 then false else beq (((f-1)/4)% 2) 1,
  if beq f 0||beq f 17 then false else beq ((f-1)/8) 1⟩
def cK (b:Z4w) (cg:LN) (pt:PT) (xs:List (Nat × LN × LN × Nat)):Bool:=
 xs.all (fun x=>Z3X (C b (x.1 % 32) x.2.1 (x.1 / 32)) cg pt x.2.2.1 (x.2.2.2 % 65536) (x.2.2.2 / 65536))
lemma gK {b:Z4w} {cg:LN} {pt:PT} {xs} {kf:Nat} {tg:LN} {ws:LN} {pn:Nat}
 (hb:bOk b cg=tt) (hall:cK b cg pt xs=tt) (i:Nat) (hi:xs[i]?=some (kf,tg,ws,pn)) (hpt:pt=mNP b.r b.pS:=by rfl):
 FBO (C b (kf % 32) tg (kf / 32)) (pn % 65536) (pn / 65536):=
 YS (C b (kf % 32) tg (kf / 32)) cg pt hb hpt ws (pn % 65536) (pn / 65536) (qE.mp hall _ (mem_of_getElem? hi))
def cQ (xs:List (Z4w × LN × PT × LN)):Bool:=
 xs.all (fun x=>Z3X (C x.1 0 [] 17) x.2.1 x.2.2.1 x.2.2.2 0 0)
lemma gQ {xs} {b cg pt ws} (hb:bOk b cg=tt) (hall:cQ xs=tt) (i:Nat) (hi:xs[i]?=some (b,cg,pt,ws):=by rfl) (hpt:pt=mNP b.r b.pS:=by rfl):FBO (C b 0 [] 17) 0 0:=
 YS (C b 0 [] 17) cg pt hb hpt ws 0 0 (qE.mp hall _ (mem_of_getElem? hi))
def cB (xs:List (Z4w × LN)):Bool:=xs.all (fun x=>bOk x.1 x.2)
lemma gB {xs:List (Z4w × LN)} (hall:cB xs=tt) {b:Z4w} {cg:LN}
 (i:Nat) (hi:xs[i]?=some (b,cg):=by rfl):bOk b cg=tt:=qE.mp hall _ (mem_of_getElem? hi)
abbrev mP (b:Z4w):=mNP b.r b.pS
abbrev I:=Skel.branch
abbrev J:=Skel.leaf
abbrev N:=Skel.orbit
abbrev O:=Skel.elim
abbrev KOk b cg pt xs:=bOk b cg=tt∧cK b cg pt xs=tt
abbrev Ob s g:=bOk s g=tt
abbrev uN (k:ℕ) (F:SS):=¬ Z5s k F
end UC
namespace UCC
-- Each row of the certificate model stores the three cumulative frequencies
-- for four base-four digits. The preceding digit selects the row.
private def digitTable : Nat → Nat
  | 0 => 0xe696f69d7d24572891
  | 1 => 0xeec7b5911e274f1688
  | 2 => 0xfb5a3ab1cf2b737911
  | 3 => 0xeec775998da44f5996
  | 4 => 0xf2f8bbadceee7f89d6
  | 5 => 0xe685b38d0ce34ad6cc
  | 6 => 0xeef877a5de655f7a9a
  | _ => 0xfb697ab20f6b778a58

private def decodeDigits (table : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, state, prev, acc =>
    if state ≤ 256 then acc else
      let row := table >>> (18 * prev)
      let a := row % 64
      let b := (row >>> 6) % 64
      let c := (row >>> 12) % 64
      let slot := state % 64
      let q := state / 64
      if slot < a then decodeDigits table fuel (a*q + slot) 0 (4*acc)
      else if slot < b then decodeDigits table fuel ((b-a)*q + slot-a) 1 (4*acc+1)
      else if slot < c then decodeDigits table fuel ((c-b)*q + slot-b) 2 (4*acc+2)
      else decodeDigits table fuel ((64-c)*q + slot-c) 3 (4*acc+3)

-- The search verifier reads least-significant 960-bit words first.
private def splitWords : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => if n = 0 then [] else (n % 2^960) :: splitWords k (n >>> 960)

private def packed (model code : Nat) : List Nat :=
  let data := decodeDigits (digitTable model) (64 * (code.log2 + 1)) code 0 0
  splitWords (data.log2 / 960 + 1) data

open UC
def hx0:=0x2c688
def hx1:=0x2c681
def hx2:=0x25681
def hx3:=0x25688
def hx4:=0x2c650
def hx5:=0x2b888
def hx6:=0x2c642
def hx7:=0x2c611
def hx8:=0x2c60a
def hx9:=0x2b881
def hx10:=0x23a88
def hx11:=0x1d888
def hx12:=0x1ca88
def hx13:=0x25650
def hx14:=0x2b850
def hx15:=0x23a81
def hx16:=0x1d881
def hx17:=0x1ca81
def hx18:=0x2560a
def hx19:=0x25611
def hx20:=0x25642
def shared0 : List Nat := [4,5,17,18,22,24]
def shared1 : List Nat := [1,2,3,4,34]
def shared2 : List Nat := [1,4,5,6,34]
def shared3 : List Nat := [4,5,14,17,34]
def shared4 : List Nat := [4,14,17,20,34]
def shared5 : List Nat := [1,2,7,6,8,13,14,12,42,44,43]
def shared6 : List Nat := [1,4,5,6,7,34]
def shared7 : List Nat := [1,4,5,8,9,34]
def shared8 : List Nat := [1,4,5,11,12,13,34]
def shared9 : List Nat := [3,23,20,107,104]
def shared10 : List Nat := [0x1ac688,0x1ac681,0x1ac642,0x1ac650,0x1ac611,0x1ac60a,0x1ab881,0x1ab888,0x1ab80a,0x1ab811,0x1ab850,0x1ab842,0x1a3a42,0x1a3a50,0x1a3a11,0x1a3a0a,0x1a3a88,0x1a3a81,0x1a560a,0x1a5611,0x1a5650,0x1a5642,0x1a5681,0x1a5688,0x19d888,0x19d881,0x19d842,0x19d850,0x19d811,0x19d80a,0x19ca50,0x19ca42,0x19ca81,0x19ca88,0x19ca0a,0x19ca11,0xee888,0xee881,0xee842,0xee850,0xee811,0xee80a,0xecc50,0xecc42,0xecc81,0xecc88,0xecc0a,0xecc11,0xe5c88,0xe5c81,0xe5c42,0xe5c50,0xe5c11,0xe5c0a,0xe6a81,0xe6a88,0xe6a0a,0xe6a11,0xe6a50,0xe6a42,0xf580a,0xf5811,0xf5850,0xf5842,0xf5881,0xf5888,0xf4a42,0xf4a50,0xf4a11,0xf4a0a,0xf4a88,0xf4a81,0x11ea42,0x11ea50,0x11ea11,0x11ea0a,0x11ea88,0x11ea81,0x11dc50,0x11dc42,0x11dc81,0x11dc88,0x11dc0a,0x11dc11,0x133a81,0x133a88,0x133a0a,0x133a11,0x133a50,0x133a42,0x135688,0x135681,0x135642,0x135650,0x135611,0x13560a,0x12bc42,0x12bc50,0x12bc11,0x12bc0a,0x12bc88,0x12bc81,0x12e60a,0x12e611,0x12e650,0x12e642,0x12e681,0x12e688,0x15e881,0x15e888,0x15e80a,0x15e811,0x15e850,0x15e842,0x15cc88,0x15cc81,0x15cc42,0x15cc50,0x15cc11,0x15cc0a,0x174650,0x174642,0x174681,0x174688,0x17460a,0x174611,0x173842,0x173850,0x173811,0x17380a,0x173888,0x173881,0x163c0a,0x163c11,0x163c50,0x163c42,0x163c81,0x163c88,0x166642,0x166650,0x166611,0x16660a,0x166688,0x166681]
def shared11 : List Nat := [hx0,hx1,hx6,hx4,hx7,hx8,hx9,hx5,0x2b80a,0x2b811,hx14,0x2b842,0x23a42,0x23a50,0x23a11,0x23a0a,hx10,hx15,hx18,hx19,hx13,hx20,hx2,hx3,hx11,hx16,0x1d842,0x1d850,0x1d811,0x1d80a,0x1ca50,0x1ca42,hx17,hx12,0x1ca0a,0x1ca11]
def shared12 : List Nat := [0x4688,0x4681,0x44c1,0x44c8,0x28c8,0x28c1,0x2701,0x2708,0x3881,0x3888,0x3508,0x3501]
def shared13 : List Nat := [hx0,hx1,0x2c4c1,0x2c4c8,0x2a8c8,0x2a8c1,0x2a701,0x2a708,hx9,hx5,0x2b508,0x2b501,0x22ac1,0x22ac8,0x22748,0x22741,hx10,hx15,0x23541,0x23548,0x254c8,0x254c1,hx2,hx3,0x14ac8,0x14ac1,0x14741,0x14748,0x13948,0x13941,0x13b01,0x13b08,0x158c1,0x158c8,0x15708,0x15701,0x1d501,0x1d508,hx11,hx16,0x1c548,0x1c541,hx17,hx12,0x1a941,0x1a948,0x1ab08,0x1ab01]
def shared14 : List Nat := [15,23,39,71,31,47,79,55,87,103,63,95,111,119,127]
def shared15 : List Nat := [hx0,hx1,hx6,hx4,hx7,hx8,0x2c40b,0x2c419,0x2c458,0x2c443,0x2c4c1,0x2c4c8,0x2c2d0,0x2c2c2,0x2c283,0x2c298,0x2c21a,0x2c213,0x2c053,0x2c05a,0x2c099,0x2c08b,0x2c0ca,0x2c0d1,0x25443,0x25458,0x25419,0x2540b,0x254c8,0x254c1,0x252c2,0x252d0,0x25213,0x2521a,0x25298,0x25283,0x2508b,0x25099,0x2505a,0x25053,0x250d1,0x250ca,hx18,hx19,hx13,hx20,hx2,hx3]
def shared16 : List Nat := [0x34e1880840b318e1820e23008102c9900ac300812048950d720d024290cf3861c20c11e2b]
def shared17 : List Nat := (packed 7 0x1282cf7ca286d82cd2532b2713e7312d684c0a64a33e37aafe46a2f576f214d2fd1094330de869f57f1fdd60fdabc94f80f0c247e619e89b20e12828a959b547362361accdec7ba0026b2f2d502b782fd041eb6c12d6f4ddb805c5f2c5efb17047f70a0d7d6ca19e2809a9d36cb53cb0a684a629a3b59)
def shared18 : List Nat := [0x408286cc1815863060a431420cc38d2061c204892c020b906182604a0545c30e933470a430810a0b]
def shared19 : List Nat := [0x1021417421020a1b48c303a86088650c304c204282c042b40881050da441983052181836c11722c115cc36086099421430c320b0240860d81a810c53014223160a05421826a1060c058050908a44a23086024602e0411048c858820918844650d45c30e9330e348187081224b]

def B0:Z4w:=⟨4,0,4,[1,1,1,1],[7,11,13],[0x688,0x650,0x458,0x4c8,0x2d0,0x298],3⟩
def G0:=[7,11,13,15]
def P0:=mP B0
def B1:Z4w:=⟨5,0,12,[3,3,2,2,2],[7,11,19],shared12,4⟩
def G1:=[7,11,19,15,23,27,31]
def P1:=mP B1
def B2:Z4w:=⟨5,0,14,[4,3,3,2,2],[7,11,21],[0x4688,0x3850],1⟩
def G2:=[7,11,21,15,23,31]
def P2:=mP B2
def B3:Z4w:=⟨5,0,9,[2,2,2,2,1],[7,11,28],[0x4688,0x4681,0x44c1,0x44c8],2⟩
def G3:=[7,11,28,15,31]
def P3:=mP B3
def B5:Z4w:=⟨6,0,6,[1,1,1,1,1,1],[7,11,52,56],[hx0,hx1,0x2c4c1,0x2c4c8,0x254c8,0x254c1,hx2,hx3,0x84e5,0x84ec,0x86ac,0x86a5,0x16a5,0x16ac,0x14ec,0x14e5],4⟩
def G5:=[7,11,52,56,15,55,63,59,60]
def P5:=mP B5
def B6:Z4w:=⟨6,0,6,[1,1,1,1,1,1],[7,25,42,52],[hx0,0x294e0,0x2a318,hx14,0x204e9,0x22159,0x23a11,hx2,0xd4c4,0xaa1c,0xb154,0x86ac,0x1086b,0x1414b,0x11a23,0x15303,0x1d842,0x1ca0a,0x19162,0x1832a,0x3315,0x44cd,0x16a5,0x285d],5⟩
def G6:=[7,25,42,52,31,47,55,59,61,62,63]
def P6:=mP B6
lemma b0:cB [(B0,G0),(B1,G1),(B2,G2),(B3,G3),(B5,G5),(B6,G6)]=tt:=by decide+kernel
lemma o0:Ob B0 G0:=gB b0 0
lemma o1:Ob B1 G1:=gB b0 1
lemma o2:Ob B2 G2:=gB b0 2
lemma o3:Ob B3 G3:=gB b0 3
lemma o5:Ob B5 G5:=gB b0 4
lemma o6:Ob B6 G6:=gB b0 5
lemma kQ:cQ [(B0,G0,P0,[0x28110b2344293]),(B1,G1,P1,[0x90158cce4622cac0420b008412310e56043158a2e08614c92d840a2c4824d463985330983243105b10523]),(B2,G2,P2,[0x32c20a92d2981663010c82a08641992e08190c2549310224811142a4914205015091c21109488502e102b10c98864c429258291430613]),(B3,G3,P3,[0xc4350528c820461510206a18308cc464902a2c22214502920124a1836872b00b1984308c4806298514628a2751843a8e498ac241a32920d63349423124b211388e0a0b]),(B5,G5,P5,(packed 2 0x1b1e5188f1214f15ee95abdfff8693b4449d84196418952b932289b6df2bd2722ffe62345058323ab8fbb688a10a92e5eff5da769ecae46d8298743bdc63c29a313c7806166323c5bdd825e381720bb5caa449242d9a13e3f856b54e1356cdcc0f3e47d9727812929d3581aa96c7563873eb86e30bb6b67c191e1df3ebf12238a79d4b055315c2b1b975541636e9fd)),(B6,G6,P6,[0x2288298c011c935b2644a82511865c3604430e1b043301b023108861e261cc3084e5184210889c930e458e49988144cad90b204e3c5702312225a23188108861e27110c2119c8308861c27443204160b])]=tt:=by decide+kernel
theorem Z42:FBO (C B0 0 [] 17) 0 0:=gQ o0 kQ 0
theorem Z43:FBO (C B1 0 [] 17) 0 0:=gQ o1 kQ 1
theorem Z44:FBO (C B2 0 [] 17) 0 0:=gQ o2 kQ 2
theorem Z45:FBO (C B3 0 [] 17) 0 0:=gQ o3 kQ 3
theorem Z46:FBO (C B5 0 [] 17) 0 0:=gQ o5 kQ 4
theorem Z47:FBO (C B6 0 [] 17) 0 0:=gQ o6 kQ 5
def B7:Z4w:=⟨6,1,32,[5,5,4,4,4,4],[15,23,27,39,43,51],shared13,6⟩
def G7:=[15,23,27,39,43,51,31,47,63,55,59]
def P7:=mP B7
def B8:Z4w:=⟨7,2,58,[8,8,8,6,6,6,6],[15,23,39,71],shared10,8⟩
def G8:= shared14 
def P8:=mP B8
def B9:Z4w:=⟨6,2,66,[10,10,10,8,8,8],[15,23,39],shared11,6⟩
def G9:=[15,23,39,31,47,55,63]
def P9:=mP B9
def Ba:Z4w:=⟨5,2,56,[9,9,8,8,8],[15,23,27],shared12,4⟩
def Ga:=[15,23,27,31]
def Pa:=mP Ba
def Bb:Z4w:=⟨6,2,46,[6,6,6,6,6,4],[15,23,47],[hx0,hx1,hx6,hx4,hx7,hx8],3⟩
def Gb:=[15,23,47,31,63]
def Pb:=mP Bb
def Bc:Z4w:=⟨6,1,18,[2,2,2,2,2,2],[15,31,47],shared15,6⟩
def Gc:=[15,31,47,63]
def Pc:=mP Bc
def Bd:Z4w:=⟨5,1,20,[3,3,3,2,2],[15,23],[0x4688,0x4681,0x4642,0x4650,0x4611,0x460a,0x3881,0x3888,0x380a,0x3811,0x3850,0x3842],4⟩
def Gd:=[15,23,31]
def Pd:=mP Bd
def Be:Z4w:=⟨6,1,24,[3,3,3,3,3,3],[31,47],shared15,6⟩
def Ge:=[31,47,63]
def Pe:=mP Be
def Bf:Z4w:=⟨5,1,22,[3,3,3,3,3],[15,31],[0x4688,0x4681,0x4642,0x4650,0x4611,0x460a,0x440b,0x4419,0x4458,0x4443,0x44c1,0x44c8,0x42d0,0x42c2,0x4283,0x4298,0x421a,0x4213,0x4053,0x405a,0x4099,0x408b,0x40ca,0x40d1],5⟩
def Gf:=[15,31]
def Pf:=mP Bf
def Bg:Z4w:=⟨6,1,24,[3,3,3,3,3,3],[15,51],[hx0,hx1,0x2c4c1,0x2c4c8,0x254c8,0x254c1,hx2,hx3,0x13948,0x13941,0x13b01,0x13b08,0x1a941,0x1a948,0x1ab08,0x1ab01],4⟩
def Gg:=[15,51,63]
def Pg:=mP Bg
def Bh:Z4w:=⟨4,2,36,[5,5,5,5],[15],[0x688,0x681,0x642,0x650,0x611,0x60a,0x40b,0x419,0x458,0x443,0x4c1,0x4c8,0x2d0,0x2c2,0x283,0x298,0x21a,0x213,0x53,0x5a,0x99,0x8b,0xca,0xd1],5⟩
def Gh:=[15]
def Ph:=mP Bh
lemma b1:cB [(B7,G7),(B8,G8),(B9,G9),(Ba,Ga),(Bb,Gb),(Bc,Gc),(Bd,Gd),(Be,Ge),(Bf,Gf),(Bg,Gg),(Bh,Gh)]=tt:=by decide+kernel
lemma o7:Ob B7 G7:=gB b1 0
lemma o8:Ob B8 G8:=gB b1 1
lemma o9:Ob B9 G9:=gB b1 2
lemma oa:Ob Ba Ga:=gB b1 3
lemma ob:Ob Bb Gb:=gB b1 4
lemma oc:Ob Bc Gc:=gB b1 5
lemma od:Ob Bd Gd:=gB b1 6
lemma oe:Ob Be Ge:=gB b1 7
lemma of:Ob Bf Gf:=gB b1 8
lemma og:Ob Bg Gg:=gB b1 9
lemma oh:Ob Bh Gh:=gB b1 10
lemma k0:KOk B7 G7 P7 [(0,[0],[0x0],0),(1,[0],[0x312181dc628b861d56eb861a8a0288412097358e1820e3b],0),(2,[0],[0x312181dc675c30d45014420904b9ac10a1a8b041d46e1880840b318344090a53068915c9321522b91681214961225a44246389034324ac60692a581239a29225c28255c930c85214c8a64b2390a465722c950e6402b0cf3861c20c11e2b],0),(3,[0],[0x1890c0ee3386202102cc60d020593201586008163041646a106810148670c10711881214a64090a4b0280a254342cc805618b92604a45728c5c93d10250aa148ae458b91619c1089110912b180509254306614091229c888121496049724d024298c45020904592c6605720d024290cf3861c20c11e2b],0),(4,[0],shared16,0),(5,[0],[0x69c31010816631e70c3841823c5638608388c02040b],0),(6,[0],[0x205804e1880840b318e1820e23],0)]:=⟨o7,by decide+kernel⟩
lemma k1:KOk B8 G8 P8 [(0,[7],[0xd100a0703172d8f478c0ed8c6c6034400c5da64c4a48909492dcd8da04025dcb],100),(1,[7],packed 3 0x27d6e694f7e3288aa29ed0ed567a4af6985dab30072144670c75b68a4ce65fccae45881136f75c53b78f4e9ef763c487b9a75dcd1ccc3afea4a8b1c156c54a36d93b482f2d90584e9ef18b644e4907bda0149d72904d92aea990d1f6d2fa559d41af1c95bb26a4304292194093ed17f31700173565510233eca792c530446bcfdec5f7642317a77252a666defebb5eb27ab79625f8f30bb4b847bb2e413039e12d052a3c273d373abeb4fcd94bd81f10e194483147344919bc3788451da29bb6d935d8a0144ad90fa038d74f8ee54e7786ba891fc0c335e0476206a6b840f3ca68b934906e6dca9387abc1fc499a58836650c6cb5d5ac37ba5eb49d4708bec1d99f8faf18c03800985cf8e503bd483c1ea0cc852b99c7edead2919e23b8f8fe4bce230080909f2bef6d23996aec09effdaf175428bbf3a3583352b317b5a06a4397054787f57ac8db4298153e67cef98ba53b110c0fd51ed3b9a520da1814c03602896b51615b251b0f67e1c8e4a1b841f5321635dea030fd49d8d45b0ba06b76561d6a5713b960d32d065299329177e5ba279697ac250345b1e493246a467a7d926e02492c692d45f4c3f27cc4243b2a34724ece622e10a1c56f78faa8f90578bb338d24edf8f04ed155fb06995ca6c87a15bde3eafe175ea753e89a1e71f376e32d8594053bc724595dbc2d896de5a0c9edd,0),(4,[7],packed 6 0x283dd7fe79e52e25761b8b77a26fe5a812a11255007130697ffb4cda80f1bbba93554e0b14a6e17165a67836ad3aff120eced280482ede7641f8517adf22ab57eb51da4dc87e441bb268afaa032f5467e036ba68549a8b56841f1220ad5ffae264553278741a95b1355f24c4aae3928837bcd76478e9a235cfd4130ac505ded3160ee27,0),(5,[7],[0x1224360770c0804141b1812300c060b30c54180c1c431a0502906565854181c1a100c0e04025c4b0040402140b],58)]:=⟨o8,by decide+kernel⟩
def J7:=C B8 2 [7] 0
def S0:=(N 9  shared5  (N 18  shared9  (N 33 [6,123,131] (I 66 (J 0) (N 72 [33] (J 1) (J 2))) (J 3)) (N 3 [3] (J 4) (J 5))) (J 6))
abbrev t0:=LC J7 G8 P8 S0 0 15
lemma c0:t0 0 7:=Tc o8 [packed 7 0x64f2225344cd2926df5934a96cee7af937a8dd1eeef133447e68089bc5d32af13f2ad45bf4a9025e14576b4b53f96c14565217a504cf1d909f89fa497246e9a92bebc241f6e93ef9dfad1b20d360d06aa5d0e76d311421bff47a8e506764e2ee32dddc1c6db2fccc33d0878ec30aa3c698436608df35207fe1b361c7ded431254e7b0dd33a53da470f3ad3ddb2c3fca2d971c8d028ddb64ca4b89233c0886c6202d34c338329e00b3f3c8bb713e253ece23dd30d22b678495faa8058fd502b627029f863bb78c819116cb8f5e0c92f0e60faa6ce0,packed 7 0x1267704aeeb6fef072e28311fb529b7fdb7b63ecdca86198e927b3ec30e95dfbc83ec6020b826d763e3ee970d926fd705cd194b10ea4146d425511fda1e5be4139aa1049dd823d5905b4876af9d460b40b653e698382af2024d42b341617696a5a705a25eeb22ced8f577d3074995ee4db947c7572a19f7e0e69467407328660b82b215dd07d236058a3300f53c01de39a43085a6812ec2976579db1ed03d7fcca3cdf9f12aeac2d828fa42da94d38f4432fbdfe5f41abd28d61632a2f9e216dcfe9014e44db9d8b0c9589cd18e40e7834eb62b8c81958939faa1bbb4b95a0120443d677f04338f877cf493ec3579a7e326afd7c96f191dab6e7b8bab4b308afacc0af61c62d9b85e9689ac00d5bb2aeee72f24f02fc00497a237addeb6b114fe2d77b93028337ab52b425defc944b5a4b815e235dfdf62834249f76815e1047acaba701e73654d70b54797e7ec3bcc07a6537c2219dd9d5ee23b9bb801f5f778557fd3434c0276cd28ae66b3f39ea9b84b02d0bccef36db1f0552e31b26d3a5b78,packed 7 0x34cff1dfbfd96bea23a05dd67a111f6ea5f01a580a01aa114d830a93bbd00540f1df3a77c084b295ae76e6dcb435035174b8087c3f4eb7b3b5b73a0935ae9c510e3912a43ebefa8ec3252de3e866c3b3070489fddbf73150658c777e95d63cce31b64056e6ab768429529740ce1965cb2f7e37a18153d739f2c744284d7effd6bf28a1a21efc1a1a7405a62890257203a72fd44e841ae4c56d85e59f0d105608d55acabbc9fe7233a83f4c51d675deb040f1f78f6da8b7793253ded3773a9dae94d54702533712485ab9d33324456fce316ebe7c329d22d3ffeac75d9ef0c5eeea45244b9e97b9e8ee01b1ad8712918e162c32e7e611a4cb0eac2b097142eaf44fd1130f769fe526a36eae2162e964061f147a7d1e5d78f1cdb201f8f3783903b5813aead71cb79e5c2577313b4f7fc52064f34cd03ef8ba40d94f356b4c42124b2facb7808a10672b0410e9285ff2dfa2bcab8e7d4ef7ca02934f1f07d868e543891bbff783b49df22bcb7b3052fe3e5f6b056e0236273a0bdcc74c12a9b99dd96a2d6cc83cf5d3764662e7fd19c19160a5816cc02303111e94e8eabc6d616042e8e85c1c79364fef89f2a3553d98ae496d0b1fe8f89cb1905de7ced5e750781ed6166f99e72eb8934b19e5c0c23b9f937622d8603392aae70bd4881809c33fb898433d044329b675929bde58fea207e7f5b6f362,packed 6 0x2ab5fd48768b9a60d664d89fe63ffcdf8597cb4eaeaafed99a7e8e439c15399eef482fc47ae7cf6f01944622851a96185e7f149c8945afa5a8d1e35183b20fc7f90c08b17a2faeac127960677d596aab6f43786c79bede297fe2a2f6ea315efc74f1c20bbc7ac746f729d7e9cd7d2560a96521aa2695054c937c0c0ef705b7ee999c6a143f5dcd3eebdbc4fb42b231e6ea206287fedcf71a852bfe4b7f0a2260af7c05af8a74d039017ad9fb89475e1d0ea9b50b9d85e6d043ab09f95e9744643f6c815b027bb5850e53f235da3f052f1233a4639b123c34fc7e46deaf1ecc9c5c837e68b8a1693df4ba4c326b33761a337b1e738d7f4e89b5b8d2cc47089d101e932014fec96b4006f7bb2364799f6bfb28cfbea79028c12f929562d6d6ff28e418ff8c3e52561dcac07d4a57c6cc200fdc65102e40c88f1114a9076ba6ceaffa3127b3d174d89d5311af39f0f51c70ffa41cde179c547e1d15f8c112379144ce490b46fc2ae734910aa56b599c8674d892f8ba4d6487fe4cdc5f7f50f53f498b50f9ac63fcd3b76ccdfa48cf15a8f77733c7c53d0ef8b1a7ba98d92fea8371da86edd9e0dc1c17f4ca27ef36e6b079161deb748b92b62fcd7a6e4c9efc12bdba960e7e3641229dbd1a424d75c526638b37980cae203744e5e58c3d56e247c49345019f38602a7d696cd0e7bd59f548a5433a1c11d1974f21e71f62976520b403522f7b26ca243ba92f0abc02dccea8c4524ab2b411ed1a655f8e07aefd6490757845a27eb1c613b9453c187ae28751e13b47bd55e8065f5543a993c428505c5278bfb7dcda80f2ae4c403a2a66159b5b455f27ac52e3cd851a13115f202caa5e79f75e3313db662f80d7feaee4db9f639b127169fd40da771d9af07cdfbb712d7c3b61101847f4da58c55b5f0b726f3a3923d0d707bbee5fb3459534b1872186fdeda86e2819e7dba9035b991d,packed 3 0x5b8ff5892cb587fc9dd4554555871cae47128e1f55428e148fdb177b84f4ff376b3c11a113afd53b481d4d887a1bb9e7c5e28dca319d708ef5082f9225ef56792a2665f33244ad7b56015e10dab6281d0fe19ec0259e8051077e327977309e1ed92086969a5379917484e2bcef101b2e1d58631b9421c3d3632e065fdca7c60457ff069ac0208dfd55ac60c009d2761929f3b654a8c5958bb11a1fb2e98bcd1cab0bcecd6e0a3cc5fc9a46d5a38f672a55deb8f5cda4afc002d3149d8acd58e8d6c342f2852dd14122a77ff365212420bfccdf58a3802fafa205fa3edaeb35c45d4de5cc82ee2ac5d8b7c9768a886dacf5c2a6d6950e8884a1395e6885906f96e4c0cf2d288a19219c3c49bdf174ae03f7960875ba4a0d14aef315c9668311b4fe8a2d45fd46e93391f384bfb3c7bb07bdee307148394bc7208c09705d795f7091a1c661b963a4e6ffb7b21d1d8b91dd0bc7c38f591c8b82a89fe2dc98430,packed 6 0x3a0bd5405801bdb3ed89a7bd6a59242c66f04e9b3d717415aee15c3c9a249f577fcded259d482f783547d15fec29281eef24aef222ba822f7ec1ececb351fd87236f908901f4d721b8358a0f83cc90ffadb3245b75010710f7747929f8c5d442caa7c6c35bd72cc652a741e5cff8ada89c2d4a20b12abc267d0c04344c24ea9c106fea69e8e01b4dabf729bc34cefc7f8401bfad4c58dd902ac2edb7cd3dd03a63b401844cd233a81b7b525f4a7f57cff17b108ec4ed0e5f0797a6c80c93fa13c41450f16a172e942d8c575bff1c2d67d495b0faab60aa4e103bad4007d645bdc7146c1f60cabd65b34ac649828ac13046476fb6b231a42cb7975084a2ed1696960370de500e4a5851e29de15e6db20107465e90cd2b8c34094673a23aa9c89cf54eb9ef4f40a9187aa74d0a81f0906d9ff7052fa91326da7e17d4ab7cf19510b6ee0fe6f6685b4a3594c28c69a004639cb25623da17af33f4d2cfbe6a55f1e29c8957f64d05c60cdd6d965a845fc8255b7b9bf27abf105db7356e85e569e5ea617e4768a1d319b33ddcaa2bc9e6ece0a4b34e8bd8f4900f437eb4a29618f459572d9485621ff8955ea9a7d9158b4c1f05e28cb8a51d43a6d73cfa983acaada89b3bf0da1ccd9931d5d753af465e26d6516606f37c03583de6f157d4f8563dd851655f2bc8ec3806d025d7803f2d1a241a35be8a1976c246c6d0ed6c3af6f858bb9ac87bddd960ab8472a1c1ae4f37e7a432442a396159657ec50da87bf23cad4f1acc9fca79b8ef63dbf9bf44bd4647995a0fc816a2ff63e3cc661b566c95c8a4030a71b93cd4602e1ed8e0be99c7fc0ffbe17784ebcc0d8c7b6b20b40fbd22accf010c65e870372a6a4c95a77504b86d6321e5d57f141df5c13bc7e106a9c2edd96793e3b629c4912e32aa042ee96218ac9bb80805d14066f326d1535d22eabd7398b37623631a780fa109a61b8a0dbc1c01a495aa2341b4630b8745352905518604cab576442d5cc41ad53058ef54060e38a1d9314ebcdf384c513ab5cd538ac3606d5e2406542f25f5af789c6d8aa0680bc5461651613b8d5dd972a08f531d24cbd69e6a5e4d93b0a19a1e97feb6639834dd7fd4c30eda2c0189a3b1cc9044c37e631bfdddf44ec4e0c6a7d67b0fc6807567a87ea5f424c4c8660de504c7e3,packed 6 0x514a7809b4740b0300781c3ed237ebf70df17825fda22571583058422d5fbadc85ca8af2525217834fabd221c8eafd2a95c1a03bd27e0e3cebcd8a7f68f908f2b562e7c4be67e399c2d60bf67e75449e9f2785f8f6b7b308ee88b45537943cb7b0f4632a279a6b7a698cd7addb0442ef118fe542aeed8e7e9709ba1c329019bed98c7c57c65f2a741d3364308ffb0c3ddd0380d21fd3e3ed531c9c426a40506a18f5747cac7bd1e1546a1bb3ed97e1fa2e9de6de8d59de593eb90c33b77179407c2d5223b2a2e311308305c8b108d6dcfb88d16bfea50a26b764f7fc8dd48dc1eb35ab7ae03fb033823ea985151028cabdf2bee3e0b5de8fd94b844b28ece30cba82691b64cae600f751b610121019b2f8fba634e42807efbcf41145aecaaf778f58550444c6cde542ccbd1bcdfa06a4ba98c0f6bf038b10129a30200c4ad8f3d2009e723ea2848d4f277f22]
theorem Z29:FBO J7 0 15:=Tz o8 c0
def J8:=C B8 3 [7] 0
def S1:=(N 9  shared5  (J 0) (J 1))
abbrev t1:=LC J8 G8 P8 S1 0 0
lemma c1:t1 0 2:=Tc o8 [packed 6 0x2bc1eb1857cbfdf839487df6b44d2a05496bda900e4306da5e5d30e0eb1ef1c07e41e5e9a13e82e2bea7a22968230428e1408b7485f370ea0a8af38957a82c9407a59986ddc4f1e50af5dc8e88f152c3e7e58881f1aebbe07b1ebe14f5001819595a400cc4bb5d15454e88f45716bec4cf5cce11bb6835f66e14616b88adb067b5e54bdf3b771c9383e9da93fcb275cdab0be8ad2ec64c7e0936e505d92131d79492adeafd1e394fa0681218c1a94668731e1da95e6b05171e68c7e0be3ce41123228d61b74979fc8c9f59dd5160947db1496f947e19a2573e8f2dc9c817819386ff6d6b33f10fdac974acd1da5a319038852a1075a33cb4a74ffee79d2f9316dbaa563505ccae9aed780619396db2240f3d041dede9b5604f9d5b453b9d638ec701bbc8e5fcd792758746bb4aa26041868501d7ddb7b0978090018f76e4cd4f78b6789549c96f57bc6036f8faaf8676ad13e59d2a256ac8a8d60d2dda2cc646f9e6637952e5c75596bf7c0da577fa3ee3efdd13cc2c47b51eee7820812f89ed53088edb77578750ff9d8e2f24183b51b4b738e2ec6e2422e240b3910809e9db329ab195934b5e650c33023a9110fdc30e8eea58819afb6bb3714ec274713c68485ad5f50806f880ddf9d4d2a8a6ab01208894f5dd73450a8052c396cec4a0a6c12c43130a017feed764bf4b26226cd4432ce4d09b5acd29b8ddc0613db1834f8aee992312c9db5f840fae3f24f46fd061d546203ac7349d60d2cf52aa441fcd0e1ff05ebda6d4067789a68aa8294e9b1079e76959a35dc8ee65a53503be71e0ceda3514510f48e618f7b342c3ce5928f10162a027ed8b2e43c400799f72148433a569e31a164216aa81b095215f8010ec2d8b4c7d81c8ace683431c6c8f7df0ee6827c63856e0ecf685e358458360f49f24e165bcd67c59920573644fb43abb15be01260f30e060b615fee287b679ab3c1375bcc63312d9604ff85c2ec379d3a3a4f9a7efd2b4fc6cd8ad7f657e0b16848cac433ecfaae937ddb027717c7ffcc6440124c506387cd0cd79155072f9a5f78ffa4e2ccfec776dece3e41dd2737a0889704c1e664b1bbbb65a0636926692986dc782083edeb1b27a353a14837c6b23aca83090b1eb27bec3c79714d03aad856758ffff8a504338f1230ecf6bffa9822b200fc37e48a2f2a5ca05513732951981ba762674eac4099a612de62c4264fa8e2ff3bf21b8dea2bbc5df40cb551aacfc201788c33e15dc12300d40257a3063a1a294f2b8d466cbd512ef98ee85e2e1f3b4b1ddbe468a9713b49bac96d30a11d2c9144584244c3ce8913f316291ec06fbe7135ed5db154adac859f02b160ac2c0f5b2103b7c6bebf27e55bb26b23df251c797c5010bdbbcc12dce978c6dd711a93de57c8da9a145b26a7a8fdec1d92f3deb854baa25cd5f337c3704a00b3a66d5c566c681ba3b1b6803b945f5bcde9c2fca191c226d7900b1f170b449640cc3305cc2157e1c7833d5b235f00b2007a207024cc67b,packed 6 0x49a21e0149b0f80b85d1f029946dcd1c1ff8db84d218b7c4d640d9691073a4efc0addb7cc0cedd5bb02fffb51353e03e0be7fb96d855bf43e1a584fad2565f768de3b7eea79b556835e28e0765bed389ad9b7b3731378c91abe191549b229ca159569fe28e65e969616ff572ddc290ee717a58d4efa7c69c2577c70719573b9ddc798c766207f30c1df610af0e3d290682b533ef0bdfdd2cbe07ebc0a773283c47e1c8fc08d4667cef51082891b6926cc109ac5c16448705c2f04d9e233ab010e64bc232f335854747b259e05630260435d2f5852aef563935385070e9ea06d3e2d]
theorem Z2a:FBO J8 0 0:=Tz o8 c1
lemma k2:KOk B9 G9 P9 [(0,[8],[0x0],0),(1,[8],[0xe10a1c30f5369960c38d08122cb0162cb2e087559c6204143081112dd108077],0),(2,[8],packed 3 0x916495b59ed16fc398e2e8730bc85260193186f1a65857417e55a6d2d64bdd88c711f69701a99f63269df3c80515ca3eb817d1866730403c9918de38b58b8c769ee6ac6f396d5d817915f5cf801754d23ad55c6477458828b640219c73343ec4f9b3e79354818b1609d3a894e0341ec6ea1da996e0b6dde20fc1cc3d166384da491c0f73dbc4c4d7129811065409701ba1e18f02e4e9a5a1068cb9d452da875eef9021122488213939270305e8349303237b62d1e060ad58b45e40eec22e9c16668887489d4ef85ff48fd82eaa853c2cc59c499b21f9a3c0587a32d7716bf6fd182721f35f7be60d4de132b467e137575c6d5f95df5e1,0),(3,[8],packed 2 0x294f25d2f74ede27e4bb6f285da774fd82cf934980028a6dd7528e3bd86f262d5f64ed62d7692b25aef89d5ad4527467a1f57a90d7652d1518b8d762202bd2279e67f96f5a4c05d4d8b6e91352b05c5655d9e3ca0e18e60c1712624698aab18adc94ac4b1df54ff8c5b75130b2692bbd30f5b5c4697101508adb0241cb688c76118a18a3958fa94c7a6edb3ad4c181f732c1f55aa2924877ab61d7e1b2415a05c649cdc63e36316618fc49417672d83917d0c599123a3e0c478150bf17f323887f1b3b23783fbf2041d397ae56a49c3653f4577252ff7e2f4d00bcdacc23cc19a5990c9303e7fdd42ac60266fe98c47688c91a74fe430468fc9c33940f6446d37d08edae8cb09e89d9f6db147bf28050380f40c39519ed31e70bb63ff7c86b3c8e35f2e2dbac007bce335750c8eb08f8e5f6498f54afa0a229a6a2236e99a6308b7a8591bcbd3600c7203d486f19e4df5016f94dfaf564085b8dfa89653097553efed313615b2c2cc5f9fba3009f1828b79ee33c2c6ffd3035222bc603b1fbe9c63a794166e16703a2e74fb9e63bcab10bc35f190a4b54e37,0),(4,[8],shared17,0),(5,[8],shared18,0),(6,[8],[0x1871a40c384091258c18290c020810a0b],0)]:=⟨o9,by decide+kernel⟩
lemma k3:KOk Ba Ga Pa [(0,[12],[0x0],0),(1,[12],[0x712a4488b6b],0),(2,[12],[0x2405630d0364a6494f086a3d9645f21437925b39188b2b],0),(3,[12],[0xd2405632496ce4622cac730a6618cc9299a8d242b1882c1a0d518910e9606c92c1aa325324a78765827105832a24621cac315a48a2f65907d9609f65817821b10523],0),(4,[12],[0x3490158cce4622cac04490ac6494dcc299882c022496492c484a264a605844160349460d412310e560431984824d46098220b06330a05129228b821b10523],0),(5,[12],[0x90158cce4622cacc4148c04490ac620b],0),(6,[12],[0x20b01310523],0),(7,[12],[0x1],0)]:=⟨oa,by decide+kernel⟩
lemma k4:KOk Bb Gb Pb [(0,[12,16],[0x1ba6885e585cb430dce861b5e20b5b298f67531eaf105cda08277],0),(1,[12,16],packed 5 0x17f1ad7b303a55857d1b2ce93f03f7194daa1b658b94be44041334c69cf93a52b440f9904588eb526b8e27c11de672abfc3d861aa906a38d3b615c6f418dfe80f8f3e91d19d7a937fe1b67e920ea6523d590b3d67c7d6b94bbe04ae66b327086dbe430d288428833699236b22cce81af8a1dcfb1de76b097c9dc334343c051dd4ca5eeac661bd73b7b81f6a9dddc73bb4f27a437d2915a9e2ac94dbc36ce997cfdca5f67858bee9d3c806d00b9b9640c09e317151ffc6603a3287f61f458879317643ae34e1aeca6ca885a57ff35bfe670e2dcfb1ee1e0ac0b90729816f5e4e1a03cfe57a2cb574a38f572b51193234792b1d017a32e7cfff42c9331ec36f745b5146f74a12dd3b81db5118feaaf6deda5c6efe0436c90feef99a82fc98e8d40bb62acbbbfb7a4c5ca236ce330a7a6dd16da6841e436c3a6ef8beb1860622b0dd7a6f208829ebbe443c2c8452e6d84edaa6c4c29a628c3a9f06e638424212ac167b0880dc56ec662ec22c2e6f2336a5fed787e61e325cde2ba28179e64f19fe8b1e4d638a8246180846e933971333a35f8047bcfacab187c863813951a37eaa4c7d4138d024cc8dac3c51402f3a3b1068abcd38cafeb610ecd930aed3e1ed9c9fba59cd55e6a0cbd2f35c417,0),(4,[12,16],packed 4 0x4cd10cf683a6797dead3585227a24de5f11931ad7a7736b62cbfc2a9cd15b79f7f75913ee7f182e557f6cb719b078da8f7ff1ab44aa3df78c3e499fa021dfd5904d1594532b5bdd4bc532bf3d35b88d8ac77bfb63798742b0f9b1f0c3ef235330452f277cbc984e4d12c986ea126cf08304058a35a08fcfe6cfe1e2dabe8011a7e138a860cddd31a2985a7d806ed2204fc38eebf906912573d72961a7d,0),(5,[12,16],[0x18582a122151644292d1050d90442442c2d020120510a0b],0),(6,[12,16],[0x60a8488585904428100910a0b],46)]:=⟨ob,by decide+kernel⟩
def Qx:=C Bb 2 [12,16] 0
def S2:=(N 33 [1,2] (J 0) (J 1))
abbrev t2:=LC Qx Gb Pb S2 0 3
lemma c2:t2 0 2:=Tc ob [packed 1 0x55f92ca643a7084fceb279e3584d30e2f592070ba3ede2aee53f546f83e053fd9ab16c42f8ee2f2afcbdd669763c49edac5cd2846bb44729312ee6c769ee53666bea1e6cf11c3e8b0e2458156f7f91d1517ec3c9f0a79b23be19fc0f315e9d5a582af8a41954621c607c7e1bbe6ac53140dbcdb6cf2e62a6f1b0b3b54636aa64f75471985e34292b1449a6563b48cad3ac823137328d32a51e81525c7e8ae51519f63c8bb34c3acd7b38f7e7b10a25d47f724c8b8aa565f142572170fd68723c207b33078059cbcc5aecbbe240b504b5a49fe7b5c3cb6c9ca1b8d5aaeb76518f407bd7ee4599a7aeb27804e5450b932baf778028354534f3e5f76ae516515b9df3b8935d9c576bfec7472b4acc86a5f647a5f98af4a200b117078aa7e7e75854b2f47185abc0e4a7baad7cb6054af8a1046bbdc6ed05d217f9ccb438a1ec306a13393a3bf156d3be5f99c0bc968098243830c48d353aa9d3501ae6d7fe4b9ed98a73377ba90efc9e2680e13dab2c8f3955222fd0a6e54435668c5602ff1f3a009de15dcc5a974bebd049ab3a4668d3c1bce387f1eddd48a773f64e1825addb356746a5fcac2289727ca1a7b2c02c8565eb7857094d4c02c7d259658a746176e465e9bccfd0fbdfb2921d81459fd2df26405d778ae36e0bafcdf1c303a3ecaadd98de5f2b71c648ab44af3fe467dd5a4dd56ed136d1d63d9cb63bdbe522b1d762231d79e408cd59c102c4fd4135a3fb189cc66c60bf455078344c4e7b59baf44daba9eae11358b50691168218450dee6f9843cbfb7c09eb18c52a6dd12832197b1afd95a6e07d65a5afec1a4589737f1a0ab40312c961c7eb311ea2e4089f1658c947c0319886617913307bdc6350874d0f49f3f2b1ecc66d9e895d76be8fd81235653155dc034c64e86585530a0af3d69cdd299f47bc0bd6f12dc69de9fefdac9359ffbd292f87b02ff8a657bf2af6041fbc82d71339121e1d89d09efe5c995fd6d476359117f992c7c3444d067f44715e0d68e362d48f34ccffc362c1008c6e10097f009544b34cf1a1395672cbdbee7cd9f58db39295aa1eb670dd2c122e892b822c3f503b3a40cd61338700276dcbff6aaf8f1839eee45773ea2da88a2bb58fe92f19c96bfe7a1602d8b60ed834f4cbc23d254d4ff39c93faa0ae10024f23c95b82c90e20052ac448823c244ec5a375b99309ae05db6e2170f267c35975d278e428eac944224ba77a2ebceec7bf6922c8d74e1a1c0d03bdd30402cfd721e488d85633e08bcf2d3d6faf7190b6eae477feff62396d72509ed3f9debc96341a2cabf9a54d77ecf8e42f1b5a59e582cf2b85b0f77fe673be8749dcee4d917790ae7ab4257a5d855b0c6917b3f387664366688f1762f9a60e3219cbad8f7702a39cd9165f067cf023a6d82f780c5a149548cb86d21f2b8b1f4d0c27fc4fdd3c6230353645fad262731224074d99241077c985d2c3f250403b0d1654d14666f70192d077a17e9e5692267fe1ce1cb2446db61380e15e02a5d2b8cb3ef3fc89d433c93951aaad4dfe20a315d2678c03a90cc07698bfc80aa3ca7a337b650ece9d27ea724e98479d965dbada1f1dd8c397c3f799f697a9d986c8e81d64331c81fd2c78cb3158bf870deebb89dbcea67ca134389e3facb00fc15ddc0b3a59f5a70e9b95d07d27283bbdf90759ca4773087703d0e8d4,packed 1 0x6c5929a0b173e1857d5799893ce79f9885b63c46158940fe10ca0a43b88e0cfe3c5da7eec2e629e6e9c2e2b784f3688f514a3463224306bedc942442343facee29c027ca87c4213b90d9a7b746df92d0dbb08ee2e0b7536a732853dc26deb3cfce5be833cc6b6f2b9f529738e8b5ada1bc3c078272b87ca0f4fce6b1b71f77d4f81d761f20e1da4e17a99d54d7975de5a4c794e68f956da33cd8411c5c7ad17766489817558a3bea2e8c4265e9f7276a71613c55c579723a1f6316ca9d42f1438d791995ca353f277f5ca725faba8a4f99b0e7966198acb189d4df119fee60f97df97c8aa1f7cea759099bbbe6960c787a34afb14fc96763c7082effe14f37f22a472df3be02bdb01bc669cb79bd4879f2da7262c602887614a9e0e983d6c4e9ed6d71f89d87b7f3c2f8a1dd66b8924ce914f0c00bf6cf9d20417cb813568138dbf62dbc63ee4b1db27d29f4a5088393e7b4480418f9c4a29f2fdbc743828fc3d426dacc6f5926550e62d76434f050c6e2a09b47df3beee52a6cdd9fa30955dbbd4d490281d9c623432345d48b8ea8de0385e3746c55553f565b3a35ec7a98273c06a6bc9efaea2944c2eec92e0b811dba08f517af9089ed2b2649add21c8f7bee626316b712e3335f20f305d9fd0a50fd5565935ad3807364bb82f2eee005901bee63ef89e3182b2a5b3470b9b21168161f23ff1a367ea526e37b9e7fb5abc260cfd28f81a5dc322ac6f46adc7baa53cb11b104b79b87757262224576753da8fe26b248458beb85a8a228c707fd3f6b8a07f7464036216bbd3f4477eae22d0c5fc82797ad68191bb14f3508e7a4e503d6ccb28503a2dcb97dea0b4b654cd2aa26c0b5361a1f28dbec403d9100bd9dd71a346443c2059c560c43ae89f0e866858d3d57829e553aa3b35cd0e6225dac9c5c4a8d29d9495591264b4a3dde87ebd6336b88aa91e80ab9b0c04ec9fc80c2d63ccc7b3f8952574b96cc381ce056d433d7c7e3540a977172081c2c441562676e319b896a7abd09b1ea869bef1e1a4532d78160821478a9e3eb42ff106b3ba4993a343f95a39dc7b09b7f8c39839935a3f2ef744cae47b81c9352f459450b71f5c16065c6fd0c81dcbf0f1cd79865399bbc84d13e5ffd2f305a50c8f262901851c28e51c52f903c4ee3389f1dd20fd468c9dad8120115e4c666f6a8bb1552e329fbd0173c53cbc06343482d2d20bbf3f608ff782eb67c8edb82d9e223d5fbd0387bf0c4c591b331e616d57ab491c45945dae2fde0c45f1290914d5b5e9ba67f515fcdc22e363dc044dbb]
theorem Js:FBO Qx 0 3:=Tz ob c2
def Qy:=C Bb 3 [12,16] 0
def S3:=(N 1 [1,2] (J 0) (J 1))
abbrev t3:=LC Qy Gb Pb S3 0 0
lemma c3:t3 0 2:=Tc ob [packed 2 0x69bf26f64205269f1e02180a200bfa8891b485703b272c445a3437abe0a50b72fe947da6fffd008f73d7b24c891dbc0baa1b72c074255295550dcf5aac6689d03fd2e746bef9680668e1c799b38c9f0c33cb2af0a6ecdb182d54bb42be7057e92bbb5c347c899c213d15497f42fdfa7c033774f943c9afb465404b611632539aa2c4e4f43bc70867f33e1ff619d264c6d24bb2171ecb9771afd5a8adcde5f36b47a0de8f3659a6af1aa1938eb84c893dd528194c99c740c788bb6ee950cb5d2ad06dcd5aac7dbe9cdac4c0d0f749118ca28bd4c6041f742043bad06ef616638710229bfb7c28b0c02d2de51059262943368ce168f32629d2dead1c7ed432e5d8e87383cbfc13730e9e1a33ab1a30fd259cafc31b416779e0c87e84e75c2938aa47209306d61b3f4b40156a9fea96f4a907dba5a35022dad6418ca997f1e5cad414e09d6867cd4aae7d8ba736600a5b74022c0be629a6f247335d44f1de21aef320271cd5218edb04c8ef5753b450f410a1bcf64b3037da7d78eb7b6b5deaf49991276f4a6bf6ea1359470e9023dabad7c047bb347c78073fe404c85f5db86c0ea898fabb91b622b495ab35ec96fbf7fdb7b96c4b87f0c30868b49338ccb62a054d2896e756e477ef2865c28d1617a2d19280a392a86921fbbbd17e3aa5d428e32c450e3898afdc7cf8e86b7c77cf375e7ccb421ce0f48d51bff2bb4231771d344b9e3685cd7f4320df63b1eb93f3658796d34e8f9f8c730b2ca7a5c856ce38954709d7a653a823d1161,packed 2 0xb4a2fa70c65db460fb342d69152eb11afd4c1520af4045ba649506d14caaedf138c49af39c754c0f5d9f820fc939623b96dd3c4b92fb8b391279283d60ad306b1e623a7199dd242110737381a81f691c67f5ec310f9c4b4f3eb9a9b4875037b983e9108514a48e87cd2b82dd9718cf179b87830da6320875c24100b014fcdf7c749abb7b421b40421ef406cd280c2d9fa2d160013a67a19028d726d45ea9f21657f2a9016d51af5f4c9e07bceed5bc621e4433e196436d0a38a5782c69884268f71f8a4d987ece44be57c25c16d06a5af14a054ce869b48e198b57932af09a8057bff4ade94670d850df0839627e2d847ceb3bac3c092eb2ccd075fc2c35b8fd67d5709f657924769feca2c33d3970baa77eeb4af1d776ef9a32d3dfd79528953e3ea4d4a7e22443c7601298760a863907d82535e533d6ba9f46050cc3df53e5ad4bee971a4ad809654962a94d57b6640e0d6c21f6e172879b6cd08406e283fb7ecc0820a8c966fb19ba6240d4df85ee0b2be38cc69cb16542e1201a9f0b623e76e2ae470d5d853f18f47e0d13d02184276853b3a79473819334f86067c9c861324fc0aa6b8ae1b3e5ebcb4aecfb57c5a00ac70f5db37fcabd14563b994636f9ffe03e233b79828743710591e1ddcdcefb111342dcfd4948560451ba]
theorem Jt:FBO Qy 0 0:=Tz ob c3
lemma k5:KOk Bc Gc Pc [(0,[16,26],[0x546f8ea8fe9cdd7cbb29b6728b043ead0188102179b130dce261b5c4c35b898677230bce46175c8c2db918577],1179648),(1,[16,26],[0xb8bbb5e37546b8ea9369cdd6cbc2996728b043aac386e4f61a6375e8e6ebc9cdd7339bada7b0b31c2f47385e4e70bb1ce16d3f09326ebd1cdd7639bada7375acf61c654b2c78765ee4e72da5d51ee3e319a754dacf619670bc5ce171b9c2d5728b043cae0698a1e7101881022e9b3c4e73c4d73c4b73c477,0xe1bc39c37472030b93182043e2c8d1c614d93cb2237058b2c4e18d375e4e6ebc5ca68cb1657e8ecb5c9ce1],0),(2,[16,26],packed 5 0x58f99204d578a556c1668cf8b7fee9252817bc2c2f8b6ba1177467fd284eda7f5873136d06f78eb1fd7418cda50b0e398547ae3733439300665bd7daa3d747cb7826e7c834e6eec649f89beddc86a3a5289156c918aa737af5ab0ab40e74a1d6bd412266bf78856b5cb907969d351cfa55919db43742ec8e5704d733e032d7d983d5d201a7941f1e23c7cb24a830e7b209d7f9c69c3ea4c816244c8986065dccccc04e928b228089cc487ae617dfc461248ad1c8e6c66f0be214efa12fe8d981b5e6fffa57b4e1ca601de92320bfcf63abcb5e1a9b388ef37e72e2691530813d657530c89ab52832d731be46579185749ecbaaf5953ba9881967fcbd5c6c443b19c9d562f40812c61d1be868cea0e85ef2d616ac8d3c005d60ea9c655790dd591692a513cd598ac732567561a7c279502ddaa250cb65807d26f6580b674031abea4f0ea7bc102e7a272523f7efb1d6b8c18348618135416118a84e6d02fc8eb1dc8ed5ce2a444cc595898e49ab120772b0c5f290348de8546b9ffc8359fd6c00ec23893d748534dfa736c869c471e0c5385ddd72a2a382658e9ca8205ad85c43f62aef34ae1c2d5b0893f43d1c2b2972e0cd5d94728edf56e71e9c0c170a5031bcf78d35652389cfc0e551c5ea1df5053dc9c215b0972f1bf54fbf6e3eca6b1625c45f2a0d6c0dec8fff3975bdaa4ea2406352536fdea3873535e0bc4c992bd9622b71d6590dfa85b92a3e80c4ee168a0630121cf40042f9f0f7d9d750d910c310b2752ca4243fe74f80d13e78c40f59d3b33c4b5d4184d2292350a6204f09c932a6229016921d16765981a95a4722696e291362ee972261eaaa5b75737bec74a74a973fa152de6f46a07f0bbf647f946464e28b3b700362178527f3c7d6bf67edd77492f45e1f5955089247b1182e77dd43da430c9410bc39ea5687a5aefee8a5b1d5dcbb3e1027f68515b6720a57d920f62322280ac079140fa9b38647070c18804f143e495a9fda669a49d56a31bb52ef88c47d67c14049a0198f9fe210e5023e5cefdf250877391b78055ed7d7cbd3e70da843d544bfab7bda1055d0764189501dd87b51964f3377d17fdcdb1b53596c1525b84be35fa89a3b9b438c2ee62c9b0e19a6a3a9e7903a67dd52bde63952e748a4749b8483272531f48a0fd5a0e112a63658f6eb0003e794f525e83003beb0e47c2dc819b4821e9d42eecb05daa5515e4f3c99e5c64fb81bf8893ea778e73d801a0b5f4b19d07327f36c2f3dd360d689939a2c211739f45ca1fbce5e8bb3f5ea87178b39b6c6a836acffb68f1fc71dd74847fdee6da82c8c3f44507458ce10c42eb254cfcc060669fe2c25f23d6cc9d7e8de165964a4a05a8afa79309170477ab076b0a36b830334075e2dd8f4292b85e0835bdf8a77414f55bc235f9633a50aecf4b39c258ec124d27c4b506544bc3a832c76a61178075aa763cbd42d34ad7149bb5d11a0a3b4d248cb35f570f3f6c59f0bb1527693ab525614654dbea15bf3803b3f4769cb9d6f5366b9aabcf448583f6a021f3cfff7371cb7a87ad6b101e67ef5e36a004e3b85f1976fef01b0b442f7fbb1353854cf8d758548828bd30033d325dd73a9e66c45498a1349d5c42b0e167d581a8a72bc9fb4bef254cd8e,0),(3,[16,26],packed 3 0x123801600716cdd93c26e0e1820e3c46cde2bab71ed181f6eacd2634cc8ebf2cb9a29a521f4f4b169a0d341f5a57e54295e9fea3a10973752201b1c22ef0e2e410bfaa841f4ea9e66ec843f3fad9643d6249f33adf752011305cb1f0d1b051b653bea3acec4457bedf5e7037f5383c645ff1562690766d1b37dc452ff5e2de8de20995483514835097e0cf963231e6959661212b8e4f4b90262e23d06f26092232ab5fd41566b00abd850534dc02d04cdde3971485c0f6adb2a0c3144f0025c16ae745fa46743fc7848cd8ae89428c123bbc5f6e47f56fe02b7c7ed006ba249fa6146b081f948633c4e7d40e3b4bcd3b3c0427e53e2a15fba4ff6187d96a56f5fa6fc2308902a1483be0c825feee3bfd9d03894dbab3a3e4b6e6c20774dce8a50f43a4,0),(4,[16,26],[0x60804c10640805879a6460811e8b102e10640b97141d4680c40810b0d8b0833080a330b0ad024096198b48d97dc2031693179165160871590240945821c56e1061084375e08745808968110dc41b04a08c0c5044411044b108220a168172e283a8c80c284c60810e0b],0),(5,[16,26],[0x608300860810e0b],0),(6,[16,26],[0x608300860810e0b],18)]:=⟨oc,by decide+kernel⟩
lemma k6:KOk Bd Gd Pd [(0,[16,26,27],[0x0],1310720),(1,[16,26,27],[0x1925c73699085cb40b6740b5740b37642e7642d7642b7],0),(2,[16,26,27],[0x610da642172cc284146c369984c90d6d3a1c597325b0e64931d49a33994d0a461d4aa63a954a78a439b2ea5561cc968ba14cc785214e84d19cc922b986c436b8e87965cc96a3992467b520aec63324b0e64945cc9253992437349c33908b4b],0),(3,[16,26,27],[0xf1f98f1f94e42152cc284146c30d94eec3b264c753b92e653045662a2693210b1621051b436a8e86d49d0da8ba1ccc743994e87325e0b10c51492898e1a730ea661435a4e87345d0d653a1cc974358ce87315cc9623984c349a1ad87439a2e64b41d0d663a1aca74398ae64b11d0e61b992c2772190850b,0xc2420a3645186c6319a4e19c845a591fb],0),(4,[16,26,27],[0xc262180865314de43c102310cd270ce422d2c84280e613104c2609349c2140772190850b],0),(5,[16,26,27],[0x18404c4310850b],0),(6,[16,26,27],[0x42142cc4301],0),(7,[16,26,27],[0xc4301],20)]:=⟨od,by decide+kernel⟩
lemma k7:KOk Be Ge Pe [(0,[27],[0x0],0),(1,[27],packed 0 0xbad468c770211b7c10947fdaea6104449343fcc74071baa84aa9b4d731746cb4327135ad649d94d7db029b446b52479885d9be8e01c4eafbabd1c09da6e0c3dcdf3aee5993556bb47a364fc08b52f8ec5358d190976fa0174c45e87f80883b10ea6016e8060e7f2318696a229dd3ff6dd74c75e4141f16fdf17ace23c763360948b54aae8a14aa465b96e19b2c50cc372cc4b85a0f592c7f1d5bd79c2b,0),(2,[27],packed 0 0x3a3cdd591e7a8a18a1d2976c19bc25ed45cd7b5b413f62bd63a3908fddc640fc53c35ab9448c77d0c06019e83da0d2c8b1932008c6d0e17262cb78e8963132bab7602b479e738e724b9c4b75c23da0ee3126a8a0e4af6595d128fa3af685bf20021a8ec99a151122175d4cb7b6c7d39c683fbb7127789e520d7d7fce9a29eac114344e0f8d8af41ccdf5359500ede01abb2a833b037d8a5a47186ff3bb784c61252145205afb37082d8b7a1d2a8d05cd2ed3b89fc2e53ec8e3d8dd9ed1e453247b8f42d745d39a32c758a9762206a80646710362689cb914162e63232ab5439462bad6c3dd147b3b3b206fe1361be22b6a9fbf32dc99d1f860e790897086b311ef71e63aed37be50f08c9681acc95f660646fc4b3015447727c84ceb03071a7f174ced6ab4081d3be6598757e0f116532d95bede208d585c32553a4924ff3025c388eaa73b990e67a23f5d9298474e81e4a3d7179c1607c58c3f42a566baa76e664a9e45a8b61f5934fe0d91fcbfe0a1665dcf4d9a2b61aa2330be8f377e3d5ac68356d314c3179296861dedaecfc9b1df535fa3c0a954d43368ccb9dd2d19cb6428d651df9ea9caacad83b17e2c329db8c5d851d5af630f7efda2afbb016658dfc0bd1648ffff7499c4a5b4b6498e721e86205370908c5bfbca75c5acecb591d494f551e465eb5c07d0d749b56a70ccda01069c18b0174daa1920af348f41eb7d150d60630b259bf217277defd6b1df678c8ac309adcf021f00cdfffd6e25ca273d73d07d1b1ae3a81ae44f17ce84beeadf2ff45d34c342337aa0996531c10750c2c11fb6b7f1f55c2a8efdc8e92da2c7eea7b5dfb50e3e5168c120524436ee07488301ddb839f5722c27e7eb1b4088a75,0),(3,[27],packed 3 0x10999793d928456f28e54b4a7ae712dbbeb6da04f55ed3abbfad503e07f6585d6cd7fcd5396f1c8fc65061b518e6d941d0dab25c7d0dbe2c3495123f49df03e3baeceb0644f7505b2438f7f009d10eca070e74c03759d5cab27e4e1eb10cbd31ad0c3f13376632f09483ea1f6034bcc608b77c990db42e5e7f6cdfbfe74ea5a3c305bbdb9046572bfe858b5199b79884d20869f92729ee0f2289c3ae691690ab91eeaf0dc262df98a3cebdca6d947feaa21fdb57456c9b3afd8ecf40e383649cfdc5e90e290df95eba902708e180fbdcc812131946315a76aec4928293524523f4f9bb62377b78481a4be7f70f72e7ac5ae4eca31047ebeec2def47db12b1e9731dc95afcdf4b19e01fd1b5a801ff6e1280da4deb586fb6dcf72ebd5900e9002935e43ccebaecb578d9442aaa607f0ac9a7c56bbfaf79e55d364b5edb2ba97e9c5294c122a2f27837501a65f0ffce6ac638dffc5430dc87cb2856c78c80a266f44ef4b47a,0),(4,[27],packed 6 0x74fbe45c14e692f8eda8cd1457c1873da0ac6364547c589ae4847e4b386d9f5be9cb65e67a1ba8e9379fbc9594cf2d42461d80dcf5b71756c25217982ff412e9b1bd4256016e44e6bc52e2d5b5f820b18b40ff4f61643ec5733596f93f9b78a60e436cafdcb47dd0b12a142150e5eea3733b2961866140e88c75bdf37b66adbe3a92bf84e8dc048accc98762f68824fa2baefed109ca601f82da65376e884a3c4b08263de341f83bd10da381d73d8df25f514df96d0637da71877f3f5c93b80b7f0a00a02965d3abb986c428da52c16536fb683cbac04eadfe7ea9b41adc57bff3cdac3bad1e623706dc655052219765a398fd7584a2,0),(5,[27],[0xc1009820c0161e699182047a2c72e283a8d0188102161b0c2028cc2c2b40b2fb84062d2620451608715b841842baf043a2c21b8832823045022172e283a8c80c284c60810e0b],0),(6,[27],[0x60810e0b],0)]:=⟨oe,by decide+kernel⟩
lemma k8:KOk Bf Gf Pf [(0,[28,29],[0x0],1310720),(1,[28,29],[0x47a74797476747578190410b9b66e766d766b76677],0),(2,[28,29],[0x2b61eb51eb49cc20878b14a3cd27cd17cca7cc97cc67cc578190410b1b],0),(3,[28,29],[0x4157c3d7a3d79398410f1629479e4f9e2f9d4f9d2f9ccf9caf0320821636478bc74bc72ba06146cebc3bae8f162f146e81859330bae8eeb93b258ec953c52bc51bb1014cf341f321f311f309cc20870b],0),(4,[28,29],[0x4118410f161030b2661043c581028b20a9610e56049608ad4a38190410b1b0b15a06146c5a8cb15a06164cc28a194c349b1014cf3c1f3a1f391f389cc20870b],0),(5,[28,29],[0x4101082a11a06144cc20870b],0),(6,[28,29],[0x20808c20870b],0),(7,[28,29],[0xc20870b01],20)]:=⟨of,by decide+kernel⟩
lemma k9:KOk Bg Gg Pg [(0,[30],[0x0],1572864),(1,[30],[0x23103b8c9b47244ae99c72432e996754672311eab4593a2c5d946ec9376073b035e016f0077],0),(2,[30],[0x1a95519c8c47aac0d7f08765a85668e48c1c9123ac71c90c3ac59d62ae4831d1883a8cc1149cb339365214ee69852e65899939a3073544e6e69c98b3931372414ee498ddc39b3073650e4c71c98d3931973524e4629dcc37d2b922472542ef9572428e4a45d61ae98c72412eb0774c339203798ab2311e2b,0x6a60439acc15473aa35e063037318f1881dc66098e33137d8378a20e3b0340d2538e4a39c946bf0c67418fcb],0),(3,[30],[0xd40c64620ea309425728c2912b91648a244ae499429144a15cc398ab2311e2b0e49c5987199c61b8534730ea37d0bbe45df12ef857581ba609c40b18c30a44aa16710e8b7d2392a077ca3929075863920875833ac15c9013920178a20e23],0),(4,[30],[0x1a818c02c803881608168c41d46028d413920170100412e5181a6200e12e4581a3114895c930148c09cd40b80b98731564623c560896210a44a728c30cce519088160816c618320d0145212250248542ce21d16027f8438ac1ae30c048817c2180a0d0142503fc21c967f08715d0b107d8078a20e23],0),(5,[30],[0xd40c60108164620ea30120331564623c560081221102cce21d160816e10d8838a20e23],0),(6,[30],[0x102c020098838a20e23],24)]:=⟨og,by decide+kernel⟩
lemma k10:KOk Bh Gh Ph [(0,[30,31],[0x0],2097152),(1,[30,31],[0x473a35d16e877],0),(2,[30,31],[0x238f1a78cbc59e2af137],0),(3,[30,31],[0x6a6a5843ab8190410b3606a6c40566e97290ee57288ee37284e610438b],0),(4,[30,31],[0x210a88d030a4f40e610438b],0),(5,[30,31],[0x21446818526610438b],0),(6,[30,31],[0x30821c581],0),(7,[30,31],[0x1],0),(8,[30,31],[0x0],32)]:=⟨oh,by decide+kernel⟩
def Bi:Z4w:=⟨5,2,110,[24,24,18,18,12],[7,11,23],[0x4688,0x4681],1⟩
def Gi:=[7,11,23,15,31]
def Pi:=mP Bi
def Bj:Z4w:=⟨6,2,114,[24,24,24,10,10,10],[7,57,58,60],shared11,6⟩
def Gj:=[7,57,58,60,63,59,61,62]
def Pj:=mP Bj
def Bk:Z4w:=⟨6,1,48,[6,6,6,9,9,6],[7,15,23,56],[hx0,hx1,hx6,hx4,hx7,hx8,hx9,hx5,0x2b80a,0x2b811,hx14,0x2b842],4⟩
def Gk:=[7,15,23,56,63,31]
def Pk:=mP Bk
def Bm:Z4w:=⟨5,1,46,[11,7,7,7,7],[7,25],[0x4688,0x4650,0x14e0,0x1518,0x22e0,0x2318,0x3888,0x3850],3⟩
def Gm:=[7,25,31]
def Pm:=mP Bm
def Bn:Z4w:=⟨6,1,34,[6,6,4,4,4,4],[7,57,58],[hx0,hx1,hx9,hx5,hx10,hx15,hx2,hx3,hx11,hx16,hx17,hx12],4⟩
def Gn:=[7,57,58,63,59]
def Pn:=mP Bn
def Bo:Z4w:=⟨7,1,36,[5,5,5,4,4,4,4],[7,15,23,39,71],shared10,8⟩
def Go:=[7,15,23,39,71,31,47,79,55,87,103,63,95,111,119,127]
def Po:=mP Bo
lemma b2:cB [(Bi,Gi),(Bj,Gj),(Bk,Gk),(Bm,Gm),(Bn,Gn),(Bo,Go)]=tt:=by decide+kernel
lemma oi:Ob Bi Gi:=gB b2 0
lemma oj:Ob Bj Gj:=gB b2 1
lemma ok:Ob Bk Gk:=gB b2 2
lemma om:Ob Bm Gm:=gB b2 3
lemma on:Ob Bn Gn:=gB b2 4
lemma oo:Ob Bo Go:=gB b2 5
lemma k11:KOk Bi Gi Pi [(32,[34,35],[0xc41c741069d0419731059cc4157],120),(33,[34,35],[0x7161515174831f1053e2097e40cfc815e04037],0),(66,[34,35],[0x713161512110c120d28850e44a222832598468a324844492a4a294524a92c462368b10a0834c648a494c6280d6233048432970c566118688358c1a4121e90047a4009e0b],0),(291,[34,35],[0x1c4c5854525908860924c4868b28b1a21618ac4221a2c8aca2d0a4b824428a122318a0491c2109131920904a88aa104b09292425091088ca49158963060b],0),(163,[34,35],[0x14509108e182c92621091317113459158a2d0a4b220904a88aa104b0928352425091088ca4915896305c1],6291456),(36,[34,35],[0xc585452590925c11290d16218ac92c430489842345892d15a122b22b51685259182046204d10268825450910498c5021131c20848825881921158904a88c8aa102096129252484a1221091490963060b],0),(37,[34,35],[0xc525a2b61515164221822122516457040824c52514138412212263060b],0),(38,[34,35],[0x4968acc585454590a08880905860b],0),(39,[34,35],[0x62c2a2a2c8443044244820451625842213060b],110),(165,[34,35],[0x2898944c412a2848c1608c178421221091134591588ad45a14964412095142096104a12211096305c1],60),(166,[34,35],[0x250910490d182c0982f0844a2268b092d15a8b4244314221123109212305c1],116)]:=⟨oi,by decide+kernel⟩
lemma k12:KOk Bj Gj Pj [(32,[34,35],[0x1d4b20c470e93941d1d272b2749cac5ce502c73940a5ca1c30f53394071ce501a769960c38d08122cb],60),(33,[34,35],[0x10217961020a1b70850e187a9b4cb061c68409165840c38408ba5810217171415838ca1b060561982508b30545c30ed30354e4c33079b4ea1e6d3a178aca45d430c8acec1f2d4a4719430c85cda730ed380a3b0c022ea2e18749eb80c7d7014f8c019f1802be3003730e348187081224b],0),(66,[34,35],packed 2 0x5a44b96330044baba2485a4ed0aa15c4ddd4abaa619329a0666a259389c23799ed2f42613d6ec6b99117ce4c569912d45787d78bf6e1d68d6e214226773c7a89f4a9d2d8ab9012eed00c6cf6fc14a073b33f31ee1aa0a2ed98b5cec456ad87979c9bad06d6cb3a9fb459d83d6f86d4870a4a6051df220e4e48b9587a28e36bb2d499b941d5b59607aec05c41e1bf0a6ba53338335d5a504ba11daafcd653ee39e54f9873ad0ca47f79fd7f10e3b6b174e52f94d37e49875e8bcaedcc43a458b8fa3f034e459b7f4fd29c7853c71a269617b5623faad0ef2487bf18d1a19933964509ee45b36a25bc3671f05ef3e1a2baead36f03674dd6eb210b69b633177dc957239a4f4152a4d1eec6304e0b8d49715a807b9d1524434d8ccb768f5905a8001a8f72425d3645e8194b64353ca2cfae503fd92fe6c401c8f0ab9ca1b4c24bba1acf5e80d1aba70df8e447d92487979548cc3e2a72498c7e46b3969af5ccf8803d1a3596c8d7719ba0cb159770b94cefc9f27095829306b6b2cec11eb7935dfe97e68f6262fbb1d0b310f3d8890330e6961c3f862f361c9de80d06a669157234f72cd5d25fe70e4c88d2f857cc8e934dccce11e0957afafb3c97d9987da3d73d7b4b2fb0c7df01ccd351aaf5b14068fe5950e0295fa1130e9a2e02543fb094127eff437dd0269af91dfd1fa0d4cd36ee1e2526ea9ff9640c7882cb978026cb122c98b893f30f6547f44157fc898fca06cea7f3389d446b7b2885c,0),(291,[34,35],packed 7 0x1a5685a15c2a8ce139243f43b9092fdb17cd7aed069e96c19d317625698d4a682e503ea4e53ba202c8237498ff08686beca8608c21fd8725639139f5d9664fb03aac5356bee082298ea4f7868577b10b7686d4bfe7091d404eebfd04f7fd951dcb4ce6d98db9e170ab3667d207fe4f82bd398b5be914652c56a6e0be556be053983f0d534b0a70b60cadf8b4b97f70d0bcbc3f8053517eff11aef476a121c7765b5472cbfd6cd14250541ef779b59a4c0d0da083598da21c1d835c15b906be9923c868ac7e2f5832736788774f6341736ef6d81ebc3355161d9bf6f240ce70af9b22821089844d00a4488a8862a047935036473324ae45023adc67a3ba5a1de49f425661b4b3bb1f403ba0e2a5e6eab36a64525040078cbef09bea7c1dd70938456c52fca297f3cb1dcdb8e0299157c09465b05a3238ee93fd5c6da9f993339177fef380355212ecf5618a9e11f310af6eef2f37256e4aced54868f1b37656394dbaf6d26805c4f3fd16ab84a0c13d002d37937e52e2ac3af1d00f42793a22d4194b0166d983989f84b498d982d42b9574c1dcb78aaa6baa046dd63338104ccd2cc3ed87b2a7b513780f7a99ae4f5dd78d0c58,0),(163,[34,35],packed 7 0x430ac5a47bc8029bf6f968f8d35b9d94203c1d210a60b1b63cfc040027e2ced22dd7d80dc696907eb120c5a04b24ee0d771c2ad0a7b1d105625de5dcef395ecc434c27e7ea35026ae97ba3beeef712d043044a033a3c4e477e80aa04a7ca2fe5da146f97abe092066c3a8678d9c45f7c94bc9515df9b5067ab43ab26a1fd26ff7f3b145d40b25b1dfa9332e12bff8c7e692f4b41ca7b0bfe3ed9509ff853514a5fcd326dc4f7ee5026d4ebcf75f72459faffa45f4607a23c216584670c32466d16d4c294de0a1e3a5220cdee988812d5973d17f7beb386b8e787c72a4337d9f3a572711971bd3af27488fa7825da131099c31053ca658b6d346b191dc37c7b38f99dade37440fb4376d289de68d63f57b11370aab445ee78ae62bd8577020514ee97127e53b1ee090c386e4dd38526f56b866cdb55f161e61f7f34fe4947467ea490ebe0d3789e147c314f40c2083ad7bedbb24e3292726d753607f23de6eac6fbd75eac71a7105701c5d13fa462d5aaa484cb28a604a0e2ed08e9508a4cacfb2c416861b,5701632),(36,[34,35],packed 7 0xa40d1179589e6ba8f54c5b58fdd91778b756dfcc61ee7d69ec61eb1657c0b1f3cf5e7f243465567f48981742716d6d84f504a66e2270bb6a048837105a1b041027b5f5983b739126e54ed71809adcaeb9ae8224ed0a472543382a430667556b4bc1a179ad6d65da4fd231d6e7b59bc66be519212cdd30fddeb9770f9efad07b6e78ada14e16e3f93fa1db0899a07636765b599b387a079e7887f918bcf71d4ab89da7c5de9aa21d903bf6b7dbd143e360ad9587d96e5e84dd0e4da82c527be93a4d50e5b20209c605e3c95ec6ca8212f0da0afcbb2cb67c9f0ae906ccc41c1c62e56493b2f1a0947a6ac,0),(37,[34,35],[0xe1008204282cd32c1871a10245960ca1b06056180200a85230c194340a44198305218420629808225c8b0c1300545c30ed300401a1045421826a18600a8405508609a1401815083002301600b04650d02008c85a4545c30e9330e348187081224b],0),(38,[34,35],[0x1c269960c38d08122cb0408505804194360c0ac30926a0408b65808a10148c30650d02910660c14860629805822e659722d82182600a8b861da60314c04a10c1350c3018a602508609a1502a1060c05802328691408642d45c30e9330e348187081224b],114),(165,[34,35],packed 7 0x12a83963442b291b5510f63bd9e993d70376aaf6bd08b3666f6077c693c9e0d80232001d5d72ef50bff61bb12ae2c6902f4d2080026ea2a52533f8839a1bd126470874e14bc047909a05dd9c580cc1600c5fcc20468a04c6cc15ad4a6170d0fb7e60bd877011a9875f32f40f2c98837058cde73e9033f7cf9db765f8d6b48477eb60d2dfa0e1b26032e3f2f782835d97d4cad71100593c744b6aca669f1a9ca98d4f12e8e07627bcf234b17af3e,112)]:=⟨oj,by decide+kernel⟩
lemma k13:KOk Bk Gk Pk [(32,[2,34,35],[0x3a82b3ba82abba829bba8273ba826bc53210b2d9471ba3a8e372785371751c0d8ea381a9e14c259e14d55e14d4de14139d26026ba4c04b786721174b721326772132577213237],12),(33,[2,34,35],[0x61328686721174b0e9082c6ca10a5714c842cb6539872de31b83e31b43eb8323eb8313e31ac39085858ce21cd614afe0191e090313c120617c216187c50467c50457420a1b0d1b19268240c8ee38d49cd13b63707c73687d83617b63587b63517c704c7c704a7c70467d80457d8043786721164b],0),(66,[2,34,35],packed 0 0x8acdce1ea75be4318c3dcbed83a245154cb9b37cdb7b5fcf070ba777c622df36e7b3fde22303f6f61bab91ed52b03f7c743eefe961e84e49f6ed00116533ad6c5110fa6c8d9b80a0074254194d9eb286fee8124cff0878c1420117497486c9ad6bab39119de2166f649d2a5747b7ea8c97cb94ad2bc4b21232f00c07d0344b07a7243dbd86d0a4dca1d245c353ca9ad7399370a0013e49c0499696c31316552bf3eff31edfe8ea41017c66a9b76b6611bf909d0f09c70b5512a1615135d9badc04faf08c41a54c6c71bc4b88c26dfc9cdbfdc4d574672e4258c919db6390de26a41b70f8635c3ca2666250d9c03c57abd987e8194b823d049b1ac9b9b081d0e682065f02b915529fe34a42e95d06c2fe6f9e88e5fd209d4940e2771293b59801ddf98b38beb65ba072f9e77aaea8bd3b252fcffe41e9fb49ddf66dd591ba83805aaf0a36cc7fa0c214cdf6be81ab3e2261add6980a60fbe180d9b955b2f1d792c2c9f25405844be5452d0e1167c795ba33448d12ec6543394af94d78276f7692227c733c1159c4ae372b5da3a4da5cbaac79e137a8b9790a26bb53899eb01610a353c460a5dd5ccd929c9d5ca8ea2aa94487d0a591c80725de7f7be8596064b34acf6af2fe4e7b6c27d0bbcd8cc5554c05b0e3cb83c5ecef4130644fada2c3463861355c139e9e365f223c055849e375bd8894a55a3462f4966db257c06a37075bcaff554e302ddc97048c7946d211ad40a491f9b5abea64717f06eb67c6f0aa51f4cee3b726c9561ffd9af77153a3a762417ca9fa03e36429d140e55a6fcb926722487e49e37e19c7f3edc63d9ff002a9aebe4833857ed32446f509c5972,0),(291,[2,34,35],packed 2 0x21726199f9f2a06237b5d3fcd6a8d0ad833af1223e0e1c71f2dc4fe16ad0d1e3322da2e6b9df1b82deebec619c314f1cf223a10d96255d0bebd1e6d3664a63df98f5d1e9d3215019471890e4bb17ba9c093393bf90269acf72f20e7178c7ea8a782f4d681610c1b5b48a0e8c6c798e0c71e8cacb6df4d646967250599d4c26fae384706c73a2d2114fe92c742ca2f4fac0ccbc8638937ebe91dd73971db0538e36fecc3a04ab4847acf8ab9a303a23db73516300e4d758010d6f7089eed6f457fb6327dc63b69a98e814feae0aa723af853dc3683c2a457c5ff447efe11ea7addbfc9f1a92023e7c0af7b776ba34c480b9c5f8cd52136bce0873726bbd5397abda0e8ce575d337234453a4bfcd93908ed89b5de691b52d302929a9a44b2e4fdc96ec753e9e02599842000a1bf7b410d43f3fcb4f525f,0),(163,[2,34,35],packed 4 0x15bb91449e4ebe8477c023855990554519b82497264aab7567b23f115f32eee57cb3963575ce703939e2fbddfb59908378b9751b0212e6f829703f4b9bed12b3318ec77f395f7bef6b78104fe427e6dba4f440415cc25bf99af0146129023e693b95e4248dacafa26eb897d19dbc85734e4e9b194d65fc62f9c47e73b339615b63acba24df54945ef9cb66544f2174e9c8aac9717cdee9c06cd31a6fc27e57af86657a5e81104fd85a200788ca1cfa2e2e17d6e9e4c44bdfe6050674653246a99effccb4b776193f25439127c1c5832c1d1a374ba4f306b90d06c79d2bb0f0b483f55b2a01ae768f61f5437001a5e3fdc69507822105cac49fea5fdb9215ace5b842dbdf3497fc5765a5312abac8ddb1fe597aae6ebac704234d9015e6a13dd593f07b1ea7ccd21beb45998fde1a2b2ebd2d77fff750ddb95803bdc2f565f19cad866004712375117230742bb3f92d5c9e3f46451d8bde3dc62d1156404cc4f48cce92ad11b984673da70260d489a0067c88def5cca0c2e872205439c7f1bf844f867ff84250b83d5d17e02ec4c6d43a1cbf5f9547b0c2bc,1966080),(36,[2,34,35],packed 2 0x14e4eecbe9c1429f8e3b9f8a26ff7c9d4027cc707936fb84faf47a2142a15e91188a8a67fe8321e712d56793a6bbffb4bc619c00828bbb9866dbd6b8ce51719110f0959d5a4675781ab1c3cde3f1bc34f9d15b857dc25108cb6c97633a6b9bf843a8dd80fe30b54dc05b3d7c9bc519e34baa886b7585d400b3bcccdff134d6487c69e3dd4a70dc2af712820e073e5c8cc461cf94bdda6903014ed8eed392516cdd7691afadc371b3a413acf49da0177468702287bee3b7d2c05bfffc9c7f76654d25040e44292372df81931b89bd9ab45bbd58d9a3ff71f685b9f986aec719249c7f67023856,0),(37,[2,34,35],[0x1d309082c6cca1a04c2190202009085858c21a04285a1050d84218a60220983600c08426498d1b004d1386721164b004ea18ea19836850c1b810042a4140d3987298e219a3605482e219d431c43812044481718cc1300441710ce31844d13210a0b],0),(38,[2,34,35],[0x3286610d02408086899c43210b0b042b40850b420a1b00460d8c5342860dc08026498d1386721164b032e218e2198361836ea1a140120d398729860da9cc394e0420b886750d021138c66098e21844d13210a0b],48),(165,[2,34,35],packed 2 0x41fd3bf1fc1fecdf5a5626abf8a7b34d18234cc8d78ba01e8f94f39fa1449e08b30c5f299ed4071a5994d49af0f1005b5994b296e5639d06a69a04246b12eae73a0607fba190c24b53ab57a9217af4de3888903d2fdcdde4b4cb19e9236f8b4e20e9251afe4ac1e4f49077a62f348db68307cfa1c74140bff7275d51,30)]:=⟨ok,by decide+kernel⟩
lemma k14:KOk Bm Gm Pm [(32,[3,34,35],[0x643c7643a764367642e7],393216),(33,[3,34,35],[0x530773219bb2e1e5418bca8297c8267ec2574c871b420b879510a8f082c9e1058bc202c784052f08099e1012bc20237508753],0),(66,[3,34,35],[0x990e366143305274c6a10ea626438d94c6a10ea614c2c4b0b25127153906f8a65149c631868cd456a22a9849e9858382a40c7043712e28760df10e10123c202174c8713],0),(291,[3,34,35],[0x52199321c6ca635087530281714cc53612211c4b02a8a4e318a2b0a05a6351086cc215140a52626438d82c1a23c434c8713],0),(163,[3,34,35],[0xc2866625a6438d94c6a2a10ea61562592714c938c606b0d19a8acc2934c6a232de41f10c192823829c8174c8713],786432),(36,[3,34,35],[0x1486630a1981312d321c6c53181508753314c0ce1150a05c5302308100e299108e258250a920718c3085a3351581698d440ac28a29302c1a23c434c8713],0),(37,[3,34,35],[0x5219809421d4c02c53009163194c60541a23c434c8713],0),(38,[3,34,35],[0xa433012843a982204a23c434c8713],0),(39,[3,34,35],[0x1430a198502508753008048b18ca23c434c8713],36),(165,[3,34,35],[0xc286650875330b14cc5322c6302a98c29341a23c434c8713],12),(166,[3,34,35],[0x1850cc22511e21a6438994c605a23508753],24)]:=⟨om,by decide+kernel⟩
lemma k15:KOk Bn Gn Pn [(32,shared1,[0x420a5b4b0499e5824af0a12379608b3cb0455e14226ee810e763085baa1188b35a9081f1c084d70ec0f4740793a03c5d81d8e80ea74074bb0371d01b4e80d97],4),(33,shared1,[0x709508c459ad30a822d9611887a5c20571930a822d96840ae352193c38690815a6840acb0d63840ae340812ba04055d0201af08106784081b8856118873589636ba4c1dbe458e78c2a73c614bb4f871cdb034e6d8197250f198cf8cc57b561bc20561f0e47e1c4fc385f86a3f0d27e1a2fc331f8653f0c97,0x0],0),(66,shared1,packed 4 0x3b7704df153114ae051c8b24203cce5bb020d6c59b7dd39799aba9107d0c6ab6a4329874ec69e2ab159ba6d825782728e33c4c54d92ae218b0018252878bee42bfe196d2bff068079426d93947b6154a52c7915a0357b98b05f1abeaa478f6ecd1cb548580fa2fb11dd793931249fc045b962882e63b03d79fe84ddb57b1741aa3b1e8e5426bb7a76aa116e37bb0c4b2cd06c0ec2a021af303e44eefba41c3c81ddbd2e6245225c0713a3d953d9f0611d9328c38c6a45ff30c79c46f3c63dacf1ddff5929c5ff43690beee8ea4b8b938f19bb4e9e1a1b304ea96b10d142c0da64d746368eca0b27e05460570b8b064ad51076d09e9d385c3ebc883aaae381ea389793d95c9c6e997576c6ef54beaa4bf3befed44dae77d4447636876e701fa56315bdd56d9b7cec27d63122418aa5db88e761a31a81ea15a70ccbb6b89ded8aeeba3d852b31364ac634a3212e78c7f393589d8272445df04a2fd540b38517a627327ab17204a5cd7b053d8cdbe990a192457702f9619570ab71afce553991337702e8c103c8beb9eed714e79530838ff4d0ab3190f97fab57caf7ee89009a625674d0d240bf79fbcaec7a42c9773f2725d20a3ed6f8f7ab4f28c83d6042a7017b2f7ecee748275a9da4f15d6c67823d0dd5a6c45687bb538ba7d5278e6576b9a5bfbcde44f416dbdd090c78609a38547ae21f0b15a33f86bca2381952124b32babce964c0ecdb9cd48d13d9c666abe2fc9d295dfb0208a9af01ff21135ac1af31f45422712c6fcb6382c968d04b42edc9f22cb6c007fe5337fdeaf9102e580e7115ac2bd3658b6e3b487b0d31b7071e7375e74437b5b4bcf834e4642a620df22145733e1e2eecee2cb9958e38da71032d28331e773d5f0e7beac8d6fe69d5f397ba75d93b74736ec9382be8f4be29551d2c056609cf4c13f1fac174dc4834766e3f1facff3588ce6cc9b48b27ce0cc0979fbd1ec19fa77d91ff212ca84dd480392e47f5be1a56c731dd75486a59e65be45d5d7fe57c51677a312336f481d54864e32ff35c3ee124123e9cabc59ce1b7706b7dcdca99462ba94fcbea88e1e9776512ad53e73e932baf9e4215b59d51aa290069b9b188b74e327682e65ae1cf4e5da32e7900a652201f01da2f34cda730450dbdce44ed982b3fdf29a3a028d83d66fb6dfe367da302f8d202a5221067e1e7ae3d545a995c82e2c71835968b0be86fe5f0bf3101e74ab41df0cd63fc147a62852b1775e1d59a598047f364096daeb13e08b4c2f44db58bf8e5ac1afcc5eb99e58d530df0f9e769c35be53bd3b9b1c3f8261c662fb03626712a6f45c747221cacbef53b3ddd61f83b488245127d1ff8d4f80bec8a10c2688b98b6c84c408d1cdad6c4aea5ed79cd61a69f92d3a46749b70349b4645ddfecaab5e604009ce855f78ca6f85ea687c96e11d9915fdbe7b390bc97fe60e96b8744a1b7fc7d39b1630851720deac3c8cb7a38c8d4f3d63d08e830bd63853f7019feb6df09ce6a9296d9d058a872cae621ebfc7119a4a44c6d93fa,131072),(291,shared1,packed 4 0xb72e2716228658f3b1b1777fa54fbb7011c6507db30241fdab282fe8b5f32577e9bcd0b7dedcda787e3b757631f8d1b3706aec585a9eccd16a1b8d5b80eeb61aa8503a5c0ad3a725eb104e84cb0605ba7bfe8730fa9321c97cca9c3e4e712c38eb71a6213d96da7750a7236df510e90ded01c06a885eb038a109b9670cf8e1b71ca4ee1317758c1e97b4ad1111f27365ceebd4182a3b196daa48a811f066bbd0ebcc5661bb00b612e47a0f143a4e931ece69a6aca9257f6822661dfb7c338c4497f0ff624b9b91994bd3ee44c0754b518acae8a9ef5b860dc6d4747125b6eec3f2e5fdd91dc93d275cc25e073e6021af6a4f1613c3c22be14c854523d4846daa58f5abf9b4c7bbcf0f3728fc646209550cd2609e6b05443e5da23ba3a68a45bb12111465aaa5ddd668815932eb7e0ece5710fcdb11a319d779095e1fd52c5f506af07bd620cbdeb47b3fe3a77fc75958c0c4627e7038735715930ca9ae207097e40c77e6395a2c1800d8170e1a86e3342bb9,0),(163,shared1,packed 2 0x9748864d6201447393b1453a4151d14ef58ff5efe8443ad38025ef4c93cd4559e334a9373fc1142d3b8bac0562000e0c2bde03441f195ecf4894a19a4b40ff31aee902351bcbf473e52a6b58d2e00dbabcc211f71d386312d6c81c83c140202164ccc45d474bca2e513ae9ae9cd57e2920971eec9eaa947f5fb248b9e8bca85adc95459dbea29ef5444ceec96813441527ef56a8ba00c180b02295410bdd7887421dcc7634493a89019f510b2aa6dae151306934e46a3c9720870f81fd865d049570f98f35b2c481763dd4195e84bd8b417fa4cca66d062dcecbfe23336a3b6ee751d8a2cb0c88f2e2ad706035f77b6ffaaa1f41759262788a06808d06e9f48a5ec5185047dc214d9e689970f6d401e7cb9dca1180b004e4b608ce65a9e5fb0730d734c333ffecc88c1affbb3570371fd8885711daf4e5e46ad8c0b74ba5f00a129f201959c13f084008a180a810546f2676f867e85db2d54dcefeae4ad2bedd23bbc772002b818d6a057e44e6b40292a5aebbe682e08a28bb2533ce8cd0d2ace6fd06cb7e514e2e43d7dc996a9623a53444eddd736957e622b3ae24aba357d3c1518f92b3606949886f0801a9554ff9920a8dce1dc592793b940d3bde3324adb93d0549ccf12112e72a03926edee68db1f649d1c77925af7b6f42020ab260caa44f9d97e971062253361ba1a6ac1be42af2b7a0a8b1d319c8067e92cf5b81c1a35267b22ebcf67a9d0c0626055f2e31a114b191bcb79bbf9184198163c4b8e4200bf4036a8729361787d53d7b2603f32da637e1da262bf804270a7a60ccad709e62fd8fb8ebecaac1d0b1df8f6c25a29fdb069b7e7b9b82c78b4b571aa3421aeb545e97a5cccdcfd3d1c9f66edb2fb3d5e81c481d1dd3244a88f5a48705bb944e815741829977145676154ce4057467f4394eb71b3800667fa47731484db94b596ed31dec61da951539bc73a9aaf263dc356,262144),(36,shared1,packed 7 0x5ef5b3f646bcf221b4a514fe11537d37ce2b2a7167dd2da5b37df1344006fe9ecadab45aa490689d476dfb4fbe3180954f3ffbae27c225dfc802c1b62eac9dd1ff49a7309a086797c468da54f0b9e033ced4f22028799a1263a75983e8112fe8efee4a9ab99e71092760a48e0ea11337f51ac6062c99eff1114ac672b199e3c50ef1e03b517a1aab5a933a2c1e47bf,0),(37,shared1,[0x8561100840b00508298c11840ac3004e61844e51aa1188b258c61844016710e8b0050211620c102d8a3420a43],0),(38,shared1,[0x10ac22102c0208168414c600845508c4592c102c230815861c8b102cc61844102c22c4198a3420a43],34),(165,shared1,[0x10ac10ae102b0c840ac311024e619c8b1c8b113926a84622c9602440b60842b284215b1866098c31102422ce21d16088205928610ac285a05883420a43304c6198a3012205a0588302522816710e8b420a63],40)]:=⟨on,by decide+kernel⟩
lemma k16:KOk Bo Go Po [(32,[1,4,5],packed 3 0x1a7934b7106fa20f97fd11a9d10e8684d2059107dc0ce9736224d5dae265026990b344ed64f7d5debbc8c0b1f8c2289ad7c666fee8f5783483bb19fab736b7e68623e0f6141cbb7f7824b14da6447854671edb54b9c6a45fecc81bc86f907227ebc41a14672a589109de313fc5966ac64be18d5c9c61ff9c6c12833c1227250c1537ee0ec95fab622c7dc5689b,118),(33,[1,4,5],packed 3 0x25af375b757659abde2b5be1d068d789991db95c25bec1b5b75772dfe341c132960f45757f9f551c2aed58fc7282950508f4d489685fc3c6c5bfdf19dd3b1c995b21e17eb822fef73416ec14ae355bc2ba8348582caab2408f257b69ba258a9a5816a014b6e4448e2eab0f0191ded132e1931854ddadb569624e6d36b6e2d9823c3eca6479cd549142d8d8150c1415f6a03b1ad335fb94fb0c0a8da7c1c41512b0b8bad21fab5a04cf154a9a7bf3fce72efae3a48d1531fdf,0),(36,[1,4,5],packed 6 0xa21558442b2505468dbfebbe3d2e7a7236ebfec1d910af8ec9fd0f48b6cf154214a363e3fc1eae982c0b18b0ea0d1795307bf57dc44569b0c79d82f1d7c9e8f8233dc99e4f4327c5d212d9b84a64795d1bbb56d2c4b5221a6aab30553dfdf912c100ef1a596cfbc72337ddc4a74e72feb2e15f0018b4311705a223ed25a3b8be4349c72da623ef25e86d5bf809853f50459783c547fd595e2c9b57189e093c0292b04d4ee078782cff45b49c004bbdcc522e744aa3e1e0ab1b32a8b7e75827fdf5678e7745cd68ba06cd45dfcb919d6b00121,0),(37,[1,4,5],[0x4890d81dc31812300c060b30c54180c1c431a1ac505c0c592668140a4195961506070684030381009712c0102010506c1ec81b58b8520ca8b43440281c0c78a60402140b],36)]:=⟨oo,by decide+kernel⟩
def KT:=C Bo 2 [1,4,5] 2
def S4:=(O 1 4 [0,21] (O 2 4 [0,21] (O 4 4 [0,21] (N 9  shared5  (O 10 5 [0,6,15] (O 12 5 [0,6,15] (N 18  shared9  (J 0) (N 17 [20,104] (N 42 [3,7,10,123,120,130,127] (J 1) (J 2)) (J 3))))) (J 4)))))
abbrev t4:=LC KT Go Po S4 0 4
lemma c4:t4 0 5:=Tc oo [packed 6 0x548286f528f56f0170ac4fba29bc3e9d4fb9c1b1e953f817952f3a8de4f624882ea3642c2c74bfacf9f9c05a11aa10ff6aaf579a30f74ef3c5a2cc59f9301a2b55dcf3d5cb33a4f4db5dbbf20ed33e676c321ccbfb137f123795894f6913361c424fc4208cda1cf019ea1d1b9d332cae42877767115aa04b4291baf816d713565fc0c468bea68104815e035d4dd018a87c41cdb3786c24ade7d7b7a5bc109e92e202133485cbe071a76e9ff3d7c94a0760148e55d0ce1041e049e8ef4325a56788333157fb49e993fd11b4e7e98beedea91b91eeb8a218a2529b08991a54de8b9d304e78e5f6006edf2df3801e9d9630fee176a7aafaa97163603705208409faec600ba47797f9b6584181d60e9f2d80b79e23e45e5ebaa2bb29e627b5efdb2f85a43f3f0c4ad4503d9eeacdc9afb76ed063532a9bdbd4aa996ca45078a8660fbfb77c0546c1ad06cfcd9bfb78d18a76dbf4c24c0175a4da7fc420b1b222cfdac1bede91c5b5acb416d15613b0ff5b7b3cb413ec59288defeb6d5cd7346fe7c0905d6e0e68e25fc77c5c7c0e317e350594f10419c84c5f4a0ab3c03707ac072f6601fd739ade7b50f313d41bb68c6bfcac3481416e29f0447d6c48154ae77ecc63e5f7dd7e1734b771449e597f15a8d6496aed4da774ddb41b3f0db21b91226fddd57dfd5c238dec72dd8a8f06ec9c095b8f91724570523e2b9711bda07eecbf1c4ca1b4901184521f966d56f49a62aab49d063f94ebb393b6fee17ecc7f2da9265ad909e96a1d9207ca4e0bdbe310cfbe0fdabb8664fc254759222b1b4c76068da444dcd266c083084a403a1bfc75d9c718ef29a8daf6c980d1e7a190c4e94c099501c503b193392b29bd2fce0f26c89bed55bff33257a09932bc682d273a3399eb00548b227afdbaa1bf553ef3b055782438bc34c243be2aed791c6d1c86583edea6c33d034fa8c10c9bdcbc7d29166d9a6af0dd0d01ec4dd334df9d663d516bd1ba5e845c39678e54279fda7ed0123a3309fe12db23e030567a4eb60eb708194d775f285e916e2de9a275eea99fc52e9e29ef4450015ef58624159c0196e85f226253c56c83b126cfcc7698680c00b3dabf7e7f3c3e944bbae240321945365dd33f1bb4d9606810a4f1d6211d96879c66082d0e3611956020a98b6ee4045fbe4b4739a88a6769c614f10cfda14c0ab07743421e923af1ba40d7bc28a738d261b878453474384df345aa5a1862d98ea7ffdce6da8462da1a87e5d42c21e8d05c168ef28eb7fd3a990ed60239aaaf19cbb4242cf526ba871c38b4cd7b67bdad7c6b3fd5687f274d4054325fdd77684ddb012c5101f41a2c362a4e2fa,packed 7 0xfd5465a0d0554a256474c74d21042aa7616dffa27d2cee47b85c49e4dacf6905ce32cc274549cf2156332fc6dc6da5beaa620ece96bb26813b24e796f35f8823aca890d8cf69b71bc0c57397c07fc49200c4b481d9faaa205a83e6d48fc208c13b4227468e895a5186c25e2a608cbab9efb0576c7d8efd6307311e08c6403cdf4f0d50360ffef01ca2ed89b5a9a0072382cb02cc5febabc01c6669005423f2fb12310c245033509566dedc1bd2a189704684ad66a81fd2e264d9af9ad2fd024c757428d5c715582c9d97f19159f5fb730779f1aee4e88ec2144ea31d64dabdb4f8091648db6644510f370a1bbe3447f36a81a5ede062f94e9ae765edb18d3952c1619e6263eebd62d2f566b3fb2e6277dcdf6c018c6400655ddfec9a2f1df37bc0c5215560ba9cd10dd07dae190a56f62e7371b50d596953d9a8b46589809d0e4709f5633d78de97be52b1a1ac402898c0a9d443b3a83fcfa2d647f3f17f64a0097417281f021295a4e1b6886ce80d0986a38e99b5aa50b9c636c8817310cfe44a94bcc9e9307634ee7e77674a066252c7e2dc0370c8dd089019571161e65c7c95139281eb53e7b89b881435c2e7d4a05701b8eec40ed4b03f51f7e7a382542e3e640f360a68c6f2f938ced66388e4f8220ce23d2547ce06b0c74259e5e62f9b671bd06ca0cb3b2b84c16896c1626652311ff954a05d6bb30dd92cbb96405a0da537dfe1b5e6d84c957c6a1cace6ab1e9a73cc8f55ca1795be43b22775df35872ca9b32921f7b374539b6711eddc298bea187d49704da98a397081990349e9db7d4be2a9d26710f1a7315a18856e9dfcad55912a9becd4cdb16fedbfeb083bfa0a7e29bb3d0506f824de2724e432bf0c8bcc974fb8f1967d8947184c7c4745607f16e6343db14a30eadab8dfa23ae2913c14ad98dbd3ae5d98bff102cf1df0cfec6bcad14c0ab56aa38021220c858a32e7154c62bfd9c923e18c16d8b7ce1c4d8103caac2b691b838b10321c48ad7d628d51f5f3cea,packed 6 0x156c1395eac4de9fd076d6690fd0195f79b9e62dd2c59ae47a0340dc280193e888df43e7be5cd4bdc5bada9761c90bcc4c812d546ce1bb51aab67c8882472348bc8c9bf7f2a93eaeb1d15f786d63a48dd87131f5337ed787bfef41c30b0ec60c912ce2bb410c4035b332ed8c59339c495c8add9adc9940843c0b0a8b3226150c4fb57f6a7460cabbad9c765d087d03340801241219649a3a73b24772b909f9de236aff5f3bb65697a73a99c254e564554ef3fa3b040a34464b26ce6a212afccd8d3083b9d41b1dae578313164a970182e7a9b8c9b22c4d82a6a3d9eff837bba3939c7ee6c84da24f1884d566be11cbc3c556aaac3fa13e450054d0ac28a0431dbaefa8b52c49807a3b6cb1ace1013c584eadbe28391199f2bee9d34ad7a390fa728c8c69da46a865b9091f95137338229a33f8903cdba2f5c3b2e0e7d2b20278d707eed04c0cd78a96b70a2bba41d2c15efba1ca78e7cef37c301a341bb9a06872f043efca6455b60edccd97414d7d055943cd7db4376c87fff5d2eda44adf2ac3e165cc308132eb37534d5306fcbce6de0d152305b8a674720c756c0f0074c28a7180b8fe6a3397412ada,packed 3 0x58c7a8051c8936bd3c602aa206e6d15b28324f2396bc8ceaec2b6f70ee773f365f3a1d044a20240e4b48a0a1b4a87ef685731bc7b26a5115247cd40fb94f1ed53873bd8bb8e937398aac9c4a43b352c5da9c9965c0406bbd4098db428b24771de4cdfba1738a7c827386f03d7df98edf367017cb357f02850a904cc36a4aa56dc5f15487e0d5385c1ba303d750ba6a5d93716dc06f61510d6cfb7074b2be4f8acb8a5e1e12312c4caba05e71f4b4b642e2d4689aeadd80f5af3d3cfd745639b872222e7e658b4ecd0657edf6ffc3ac2e3cb0772e04d4f954db5199ab8385e8894ceffcc7b622ae87d05198e7fa3c839546c6d3b2bce8d3a41eff185a0bd8442bbe938a1a68ad24ae76005ca08642753a0ae0e82d9fbd01aa514ecba6ffe6894041a73519693f7bb0362662cba5c913d7021ebd955732deef3309111dd2b59acad7303ee48b89fbffff30b3fdd0585f942973d42f365397bfca599de5750cb7cf96322eeb5c75bb56151409085cc6db7ebe9cfc6379429ec2d0c723eec5b57c612df6733b69a2268676fd7bb48b8bf589de6a479b7ce671ed2f7e7e25321a2eb5d3f5716ca0ccf6b2c61fc796a3bc3b691970f69b01fd2befaea1b724235d40b9d8322815ff25a954864b30eec1fc8d70e70f7c4008afb84077ea2e7101688b93251bcb579dd5ef060ad808c81839acdcb5a1d47cfc269af93c27a851420e7e06b4fcdd7bf1a0b93556fca91aa08f4649e043f73da46126d2802eded9eb99162370876198f8c16911acc62f265986a392e561a04e69f889d75694a51738e903771831de0be8764b78f506de3a104ebe54f1ec5f6ddb18ddde1b48956193dd310f6bdf9b5e9be70414be8068939a781a01a30dfd8bfbd4cdb3f4c371cd2d3d4105c534a8beb3213c95af0768aa648c4e39ffd914cd6b74059479a2e,packed 6 0x3e5dc2649e0e06eff60274adc1d350740cdce73af838e32391dabc96ad1b679c3fd02dca9df9f450a433dc3a02ffe5ad21b13598118af377a0e563a46ff0973e6677cca24093d7c4b28b32a413dacaa148e2efc710d08f3ff38863772c201a76e84d95eb5b9540f5beef502fa040b21f89a87a3e4550e12710f52140160f03008f4491c83cbe7fbb5633deeaec662ee34498ced11a2123c3cdb34dce797e2ab947f5d204ca4bb91a8ac7b62a225ef658115baf57b53bd3ff1652539a77f6b9c0d26a0afd4b8ba7e76f1e683c863cadfc9a979ee3b7751944de921025c557d50835454d061d6bc15791c8d19c92e1827b354a501fd503b66036501a78eb2bb3ef875bb95820d68f4bb65389c1bca902cb0b1a73b5da706c52a880d6a94891ea506020a78411d224314296f87f3806914f1ed4f21ec3cea1205eed0462133e8085b8dee88f998e867e94ddee8b5744d2acf9e9f4f22c0857eed4dba12763bae9ada4056cd8ec3ae80b6923522562b8124677e69ea9f6609d5113c44def54d86f904867dd2f9407da6e298624a0c8967324a445275983be7cff1369d8e56cf0c4069eb2b5ae9fe9339d8a70e222a523eb56a83b424245d09ab46b353d31c6a74a82efbb5e7a21ed47dab4ba9801f5e30b62e71a39a528055ac7953fbe1051ff067b60a15f9df99e6a09936440710d91faa99a0593064fb56d936c91f029d14a806e9c0332ebe53b748dbcd53253b52bf9dace67027dbace959c9caeebef96d3803d2160a4377b0e79d301a9242ef82f0fdfa9125c95206086c5aabfdfb0750b0e87d89d9321fe34ff8c26a7376dbc359e4c2d1d9679c71c813fb7785d0aa1dfdf6dd846a6594444e40a212399ec7be1ea75d6cbe99fa36d37dab20d5f1edeac5e3f5055a0dfc338da34e1c2caf29e01672f004b780ba4c485510896d118416605ad3bb6db1e]
theorem Z2Q:FBO KT 0 4:=Tz oo c4
def KU:=C Bo 3 [1,4,5] 9
def S5:=(N 1 [1,2] (J 0) (J 1))
abbrev t5:=LC KU Go Po S5 0 6
lemma c5:t5 0 2:=Tc oo [packed 6 0x3fbce283be8d85fa82b4aa20bb2288f1c74d9ed2510a0fc88794fee1005338edf7f4d1a8a9a81c04a2a1b984c56a35008d7eaf2ddaa41c5d0bc2a6f90b84cb9a7e7b7a37ae5f4e3493348f968667a2c4c0cce045a242fe1bb210bc4d64ce70ee95edc07c23508888b067218481426eb6386021e874f7a4c6447919fff4b91aaccbc63d1ffe2e9c14a7583e5d437ed0e87b0ab144c8d0832122f2371baa384ec1fb793251f9369e0a5c2a58713985bd5a34c60acb20d72bd5919b16bfcca88a77b032be12b32422606b67a4d5ca3c6cc52d19813b5b3edd8d2c9425207a6bf7bfc90bde08a457f30c268cf5b98502546bc9ae112db5f0087dc69eccf21507e9065981e05e173305833895af1b684966b1e5f4f82cb4305f17748da880bc8454a131be40ff3b20bc9772ea39f5e21aae9fd0f179bb13961a9327c774695d6b334671235c104dae3d967877f834781b43d8b108ca25d3a274661628d50a2b494edfacf8683986cd869be8fc5b4735be734e1221f7c4200de4962747214b076a9c879218ba06607c410654980a31c2de666d4dbbcff3e6fe4b8e45fddc02dfb84b6da225e8d6dc5e5750f587d5df26da0f047e180839de54d0d7feead0e7c536b2a5782259b843f9dd6edba8bf68d96acad53775683f92b976c7a71ffeacd7af202cbd26ff4a9a7621979693943a268874edfd2f9c83f5e90ab19b6f0d227dc787bd33cff8ae8b6bc42e26d1d5618df5cae92d872d37d54530a6e0d2a314c947262f138c763bedeed272517aa5cb22d3313d9d308462993b07f0387fdb873dec3f997f61e9af04307a185a877dc9eebff21257da01d5046a65131d3f7ab9ef2666e1441a1,packed 6 0xea86eeda8200ad846d6d97c6acdcc954450a4af9346aade46c01ae01393ea19492dc3c177411f0af0cc3a96ff141406a2dd3fce42a9d9ad5faf90817c10d602b9decf883b078b44d5078dfe7ba5ce4d694ea825ee80a9de3717982f1c85485e833970a552afc3c1bf1e69bc033e9cdee531954628a75c96b64deeb1a597c05a412ea009a7852207f280d4393407ea2916d4059852a500d827ecfd0bea3cee6068030d6d06789e450900c027fb2b1be0f533d358b4ac768d0363b097a088516907f4403ab42fcadb6bedbea6c3ff80889dd895f8ba46abd8c8056ca58cf2d291cafd55878a157eed29616feb7a66e6d77cfc3902c7d3c59501e2560717973c42cf6b59f91b5c2a6895847bafc28a1aec48e47a30bf18d35c9cc54de4bd734912feed09939b6a00d55f56190755f53689e3013400f253ca61dd718c8267c8c043a639e48f798a34f5e04474897226a3e3578488ecb49c6dccceee284d81c00aecab58c597155c3a1723eb9585dbc1d4b4989e3ffd4bd29fa69bc423cdec536a7aac8c3b7523ded8299639ae19fa0acf3afbadf2710103fb1cb09f781b8af696ff6c3fe23c0e010a42c7c6e89f0c9abb921eccc8417f72422b88dbf551f1967be7ce092533da196144a32ecbcfeff81c5c6fde3bde066e07c181ac909e72fe2bd1b89036f8c6211a853ee4ade29ca05e404ea66cd26acc8e773bccaf6b851d4d7a008d2d451b1860bc87e25d671ae6ab556cd368eb16a5245665643b0de45f81ab43b603a0fc5f02d561e72935e0949ae450152f9e3c36cef3b22376f7ace73233dfb9ed0739e39c0e6fda4f22b05868d1e52b880b00eaf0fe0141fd6a7c314304d7468427441e4b12b0fee65c8ae6038c4f9188b9cd166f720470a9f84883ddfa91b1598be3f6a19ff4b3045c48e5c87b67076ecb4410b4ae39b5f2430fa12e256811a3ad04d0c5f54a39ea0774e94bc38a287a5cf8e66550db6f820fd85de29b2805762164c47dd0ded3cd6075ea876222ac906c45cdafb378e5cc1b1cdf104e0bf762e3dbd42761aca7c96692382e7f81643b3ce45701729a455b527df6d054c92237395b9d50175bb9c678220]
theorem Z2R:FBO KU 0 6:=Tz oo c5
def X5:=C Bo 3 [1,4,5] 5
def S6:=(N 9  shared5  (N 18  shared9  (N 40 [6,123,131] (J 0) (J 1)) (J 2)) (J 3))
abbrev t6:=LC X5 Go Po S6 0 33
lemma c6:t6 0 4:=Tc oo [packed 4 0x90eaaf287b8b3cf5755cbfc0db6e7f893f0ddad5f77560424f9f8e05b82d1cfd243e31707e671d78df5584a5c9e8664f625bd6433fc22ee422dd539a1345ddf8751e2d70ac8e1eb90648f0c29b3b6262a7fcc8a06a472f5a250afdf3619bc841768262601289c1909b0303aa91a4bee1e56f2d6b3e72d39891522c950ddc785f58f03dbcf7927c7a862f99a1e06431e3f1f03c065688f25c8ce0ca653aeccd54f7efdcb3c5202e133a3811b5658d5f1976349c0ae29d5a6de2b3162b2b153b790d2ef51fd130bfb3a1bb334cd1f027f78ea80b36894dc154331d27b90bad22672870854fcb7a899b119b26ca0305437527fd7ca0c033e4f11987be1a4f7c10fabb1bf5ff4393c9d82d3bd4fc7032aea0db4e74b61adddffc1dda68da01747c4c3313fde9eb332ff79111e19732e1f29eac71d60bf12bffe9c938077fdb0ef39e47db040554a79ef32722c7cc38930ec932e0509e409051630af82e010f7919019c7879f2cc88fea6e784943e102b4b3c10b5b60bea7d58311bd899eae572c91f4f80d13d2cb237198b21802c62702adbe8b30fa94a6da38422d91faedf11cb124bd8d386b49f7aca26c3459414841bb85f9e2c83a6e5d2a2b04b93aa35ff26c4f7370821b751bfe32ddde084f12e310a7cbc64a467505e0e7fa12e0690c0122e6325e1a673b5384adeced8dce910d22fd2ff0ce57ede1799f6127817551309c9cdeacec4a95ab1e60564c184f0f57a45b61485784463d,packed 4 0xb47f0e21315406f5425dcdbe50f164ece6c66913c271c0325d050c92536fd1fe2b7ab1a9ef3c70cd92832f5bd05bcdaf17a970b79f3d9e1b095cd7f5effa60011dcd47386922d81e409e8ec431f7ef7187cfa1d4f26ca115632b0abe78ff4c2a87691b4b2244916b6bf3a81297c790ad97fa13acbbbda66692287caf60ce0e49c05be3acc7abb2948d98e8a9083633cf92b65abe3919c1faf4c651772334f6395386bc21057ba9ac7bc4db4178e0bd67845cbe5b03b5a258567257808e3ba6f272d4a86f840c52770abd1e94349faa4c6c56e2cba05f6f35acc224a81804612c2a4f31faa0aea9d0ebc33cff8fa85aced93488a38666622eb62736a7e333cd70f49ce910bf75ee1ca2f66c4178ce5fecde5a7419fa3c7f9c9173ea332cc5c810ae9308231d7e7800085c049e3595c8550bc04dd15de3a93149808ade1f78cca081f14dcf8d7563e11e9f9ccd835e492e325354c338c0fcfd558fe19c855bcca099b4d59f4fc038e02513e1e6eee91a31074dcd207a2d800979fa4343987bf3173c3ab782af610c6abc6cb3922f08f9557e00cec29ad36b504b151cbdb77e2fedaf581a7140eba541f37f358245a5409b1b6f65e22f1c49785168d0c3f205aed5370363,packed 6 0x2514c5cb4358f3a61341829d78cbecb0d89238a117a0b4a6d9b2f5fc223aea90996747618de4ab3bdb9824037eab144e075b2d96a865c1b58490f77a1a02f49e2cf8af6ca8b9dc4eef654fc6196c03b4975101ec6b5287094c487ed4e396bd3ddc38d8831d4ede3f9c16a3d0ed83c6409445563283b3ca3e7ef4285286271be4340d6bf485594a6d159f4721948c3ba720f77471bd2771fabad6204abb3e33956bc5670b79ccef8bf329d8bbac4cc1062898f6734b9df9e84969dffd2edfd899daa66f2cc7c5d5fddbfa8fbb35bb283c5e8e7ef5112e99cf80585655e401fd4485443ed481b8d440e13fe4a6ae8666e3afa2f885892821c68c4214a1f5b796511c92880f9ad4a30ef00a6e6efebb9aa36d50d3b8915e98e0abc45904e231d3e10b19a0469306d8fa5592ad08127645219c6def33bbd36245ff358b09110f58bdb2eb6f7776505f0fc98a4b9e06bda5f349dba9d98c94d0b2e561e6341a8967323ceb4484e4bf84ff62e1cbe9a8efc13ff931de2c255089be34a29ae9fa9cbfe6e74237e625aee2ebd0614650b43fdb097c22918d2b9fc5aa51aa981c7fe144926f2532ded626c0b52382a606ecb9f2a1d365cbbf5546340ff6621c19ad45438db8c775e9f10daf20ecb74ff8405ae13c464d70847c2bfdc9f40a6f7409e776c8d979ec98b5aefc24c4183177a5ab5031a20bdf698a372fc3a0f1e262516edc9ebafac421522b93777ebbebe1552e20364eb89cd568ebee9b52218fa5c7eef8c3a1497d2962fd6209c695a689c74fe8956ebc43725263002ebf6e4ac91cc9e30f05f5b9d589f68fa88760ea514bde4184114eacb794df0a52ddf4b15e170e09e74b7e2a6f28b982434f8fefa5e1fda2c355ee045df156b47a7ba49cb86bdf,packed 6 0x1ad7fc7676a91d7cb033d893179b3c8f4af8e259a2f4c441c1ec7443f2775b34ab55bdaf3237100053e1930f376a1f7f1ac67012e1b3958d6e3b5fa0083c754374b30a3449e2e3a1953185e1af792f3598a2fe3938bb09c0aee2582d2d810346ff8b30dc6ebde8bab58c3ced6b4a908b818d8f2775366571aac894200a39d7c3acad829a8b67f8161cc673989e14136b877a415647395620cc11a8ecf91ed57dc6273797023d09fe6ba027820d3d7b972d3a75857e97e271d90328dea51dc50ae]
theorem XR:FBO X5 0 33:=Tz oo c6
def Bp:Z4w:=⟨6,1,32,[5,5,4,4,4,4],[15,23,27,39,43,51],shared13,6⟩
def Gp:=[15,23,27,39,43,51,31,47,63,55,59]
def Pp:=mP Bp
def Bt:Z4w:=⟨7,2,75,[11,11,11,8,8,8,8],[15,23,39,71],shared10,8⟩
def Gt:= shared14 
def Pt:=mP Bt
def Bu:Z4w:=⟨6,2,66,[10,10,10,8,8,8],[7,15,23,39],shared11,6⟩
def Gu:=[7,15,23,39,31,47,55,63]
def Pu:=mP Bu
def Bv:Z4w:=⟨7,1,34,[5,5,5,5,3,3,3],[7,15,23,104],[0x1ac688,0x1ac681,0x1ac642,0x1ac650,0x1ac611,0x1ac60a,0x174650,0x174642,0x174681,0x174688,0x17460a,0x174611],4⟩
def Gv:=[7,15,23,104,111,31,127]
def Pv:=mP Bv
def Bw:Z4w:=⟨6,2,62,[8,8,8,14,6,6],[7,15,56],[hx0,hx1,hx6,hx4,hx7,hx8,hx18,hx19,hx13,hx20,hx2,hx3],4⟩
def Gw:=[7,15,56,63]
def Pw:=mP Bw
def Bx:Z4w:=⟨6,2,66,[10,10,10,8,8,8],[15,23,39],shared11,6⟩
def Gx:=[15,23,39,31,47,55,63]
def Px:=mP Bx
lemma b3:cB [(Bp,Gp),(Bt,Gt),(Bu,Gu),(Bv,Gv),(Bw,Gw),(Bx,Gx)]=tt:=by decide+kernel
lemma op:Ob Bp Gp:=gB b3 0
lemma ot:Ob Bt Gt:=gB b3 1
lemma ou:Ob Bu Gu:=gB b3 2
lemma ov:Ob Bv Gv:=gB b3 3
lemma ow:Ob Bw Gw:=gB b3 4
lemma ox:Ob Bx Gx:=gB b3 5
lemma k17:KOk Bp Gp Pp [(32,[6,34,35],packed 5 0xaff754ef45e6662f6b0b9dc16e67e62813baf904a694dc4bef418a518d7a2314600675555aed024b7f9e4029214b0631637e046767aca062e05ed8a760e3d808dd911228ebbb37a7c04947aec7376a4aca6b0c02d7a38af11fc02f75a4aa23274bb39a4dd837462f399a5a72d976c24ea76f4428910e5e0b9cdf931b8ceada43ad1cd8972efe7c91ebf3503d5bc34514439e426ed941ef1d57a6b4e2eb9f069d43ee70558c7240e375808746bd75c3aac88060ad1f338747a48311f299bf11563036c2d1e09f9b36113717ea47e7cb0d6593fbcf1dac6b7e1a65780a1326e3f4e6ecaaeb738a08b608c01727c06e9306d1d629cc8f47f310264a48bb17c6b1087f534e62b65069caa6eb916fe7ce57d8d219636db272294b0db2847e08e175dd167d036d8a44863450db7a2480ae19c0869d4e9bef16bee71673264c3fc7e0598cd4b8a4cc31178179633299a3719dc99dd8a040f083f482a0b6738be5c6b,40),(33,[6,34,35],packed 0 0x25e0b347fe68713b7e944da0db214553224946508e2761205c07a3f3b2c6a9778f68b84e73e24f6fad4b3b6030a433fb1c643ce0cf8835ce9ba197cd0e76651c1091ec4fc47666c38d4ff1ead406c1740e600a9286b72e65873a0d3fc8f62473b82bcbfeeb92a8d8ecece4caa873b6ddb3dcd9aa2db3ecbef9057a600d6f624ff3ef84fa7c0add91a1dc84160da50fb01c30e0e56ec224b72ba187a3c97ec5e75c73d82573bc6a9aaf9a5ab7e2cd0d3611099334a7c5d07f9d520c6461e3a7afd932708e466d4952eeb3c2cf7634dd066bacd00969f85d8fae4e4bd815db3713adeef6ff792533394057496ef693788386938a209931e4873ee39f6b5e9934c135d4d2541576d0451cd1e0aa4f6ff91eaf93ae4ac2c6c84c98a2156a1c85f38a0bc0e4f40d780bde1716e4fd6665c2d7ce39f,0),(66,[6,34,35],packed 2 0xff8be6e1d6579e8d0f629e2d9f0e6d83ad00e57fe7688af5d7af6ea8c047604b91b2222c963788b0e54be2fd24616070f1a5611b66e5df9e5b52a150f03d7be5f9e81f0b902a353537fd8a0cbe243c8cf55b330f923afab9bcefb09058b2eea7b9978afee0488366cf6590a8af9a295ff5743106e5d347c0081d148b35314f4beece637f5551c566f8e54f54efe5f3a7756897419e5391a80d196ec602746fd64b71730a1771198fe81fbab89de6c08ffeab443158270abb445427de16bebd506932c29e84168c0f99f26b1cb7c1f37d7697425990ca1f632a43223ac8c8bf124eee1864e57757d9a064483f16c9b033babbc22d70ee12b03169e1fa343b2b76c28d36005859f3fe40190a1a6d0c0082f8e1a48816d1473c52410c5d6ed1a8c6b25853a3272015de034ce146bfe0bfd99dcc1127dc542a926a11cd6d2a041ece36279ec1d317014f134e6c15d4c5555465b0c2bf2d60f7711964de5c09404584cb1629942a27f23af304e008d79d47aabb8ec73958c7c7be70dca0c7e580c623e702f0ed0affc846ccd95c88676497672b069683fe32a80b012c5bca38f3600c1d5f670252081404def4ec2828dc80ba5d86421b5017500d8f14417533f39dab7db8faefb6b7e36d240889b88d11e3fe417eb54c1e0d654137e96557d4a7bcab322d6f6e95fadc3f7bb495dccfab6c121b195e89eb75282e9a08716763cef2595f907a09eaf99df34a5a02b234bdf934986eb0ba1b55321d41bd56e9925734cd9a4213d239ba7c5c06126b673adef0fe3c7937211ae279caf5dcb31f8bffafeed57d5fb80a06623f68b20cf051ebd2abf6453469311a8fe6663385cf8442fac880fcf1d48943db5ef7823ee16c3bda0f657d7712c02304fff86d05a55560a74e0f6a9a80f69081f8cd3a6c1c4d62a2ec8e8863fbf194dc172728605c3c992d0d9ba56e1684767bc22bcb734ae6e92b6315ea5b15f08f299bd7ad35224603f30f3d1d7028e571223f83f5afe0ba6c5cf5681e5e5605e8ea1697fccaf428ee9ca8264e26b83ccfb87ea76a4b34,262144),(35,[6,34,35],packed 4 0x10da0e6300057c79691c6f7ae7e9a78c6bc88ea317150a7ce728fe77afe6b794467831c2a0631b18a248437ef763f169b8fc52bcb342589c83dc774b1aa06b4a0d50bfbe23ac109eb4bf358f108cb442e6689feb016a9de57cc65e79bcd78a77ea9dabd29a01ffd0e5c7f0cb6338296d633daab0f219b2a1c523620f7c6499b9d57e9a2795890161b34bbfd172ac172c9663ee9f77f67f0b6ba120a7ce5f2bb183455a65eca73f63d3d7b8931664806d53f695c807d185b6bf4671e22200af7e03fa31fbaae8b1bf047ae5b0de3bc65dbb25ac9b8f71baa10312c75cd140ac7ad256aed2e6ffaa4793939aadee9c16519c5103bc8e90feb4635d12785940ee8752c05869667a207b7c1da787390f6e21c20aa02e9ce41ded8e6014b4dd8d2fef7e,0),(36,[6,34,35],shared16,0),(37,[6,34,35],[0x69c31010816631e70c3841823c5638608388c02040b],0),(38,[6,34,35],[0xf3861c20c11e2b386202102cc6040b1c3041c4601],32)]:=⟨op,by decide+kernel⟩
lemma k18:KOk Bt Gt Pt [(32,shared6,packed 0 0x183f6c48ccb1c53da9de3ecedddefa75e811e5dcb184b156c19a7b732d17d1656e4f46ffc30c842880d20ef5b187640260a1c40a23525de793fe2e841bb59de3e55a6365c2f7a60b237b28d26183787c1fa44bd0b6e438dbfc99ea85738b053484f6c33c6c89129ecd06f5e858fbd5d6c2db6eac987df53eb1cb419f7305623cdde9a60cc42e710a8c21e9f66d831c76b778715b206c291dbbb247c32369107cd2841ddfe3e506735bbdebd9384174c16cd2325dc5ea804f7c91531f81108fed1a8fedf91658fb6250d44f08a2701449ffa28e0c463a908913baa2fab8f30eae1f67255ef9d11484da9484ba50456def13b6cd5ffd62ee1f5ed3b426f5d6d8443e2979aa83b486f45679b17715e66815c70084c90cbddd107efcee664d57fe758201536ce254e86dee9ff4351987e3c367020acbd1602dfcd923cabdb0f03be9a29e6009351332a1613a7046e6953a00845a3c85489b028eedc0483f2f508311126509f1a0037ee919,240),(33,shared6,packed 3 0x7cf889f2b7a36a0a290ada47765d648e61490877728c02f05d793d0d10e21db2aed9749bb6748d3f71f3438b6f37ba7094023f1a71e821a22612c7b88e6f9fb1d29c53bd29aeef8c2f3f229c632ea6c85f5c1d35d928d9556761d5f2f07ec8aa13dc00bdd327c1d8caa613e08b591a7dfe1a6d377b3fbcc738fc9e02f616ccfaff09c731be5da08b1081573930e403e6c61ef8b155861fec490de0e538bd053b13bfc8b9a0a258681e420348e276ebf99c0f23702254c2fbc229d92c467cbc6c1839329202e6d6d8878affde3cac0149b2d35f7b08345979075ffbae6dfdc3b7af878be0c481ad2b41c97a12d1a4dca4124db33f6d3d20f484f5b45c69210ac827dc54546010925a1c14c720c7cbb79afefff8fe7245d16db189ed1f4e0260408bb83575e45d691bfaf91db5a652f3a89121aa4aab762cf705be2b779e78b8ae276841ed9fb59c03145a3d7947db107fbeff8655cefb51077585bcd0733a4f4c772558fe65abaae006f993398f3f079f6585e9dcdbd108a7469bd4c527685f662df4cdfda5ff7d8e17560e2737c31a56872f4a1a86ba9786037be5ca9ca862319a10b8e236c67ab440dfbdff3bb28c337d689b90a7cd1e6ddd0ed7cdfdd986a497a5f562c7642285a91a0f05e9e3d6f49e29bc225862f1a8d843da4f853cec3afe7375f5084939298e5093e5f743ba01d4243f30e48f478ac8538a85cd0009513f89afe4145449533324d69b2cab4adf74fc3265d3551ffb11eed891dd9d070849c043a7a794df037a0c299ab5c811d52c0cc8a0f669f8f6c8b4ce08c518781237bc2611292d132163926fa1d66d363afc4cbbabcebabe318cc5df6828ba43fdea69d6d0aa8ce7f3586d5424a2b35086895ff4500426a70d52e4ca97ee9f9eeeda32a3e92cb72e995a3a029347ee1,0),(36,shared6,packed 6 0xaca71ca42fbdcada397e59a21714eae5726b45aefa875c69545b98f640edda7073af194e4e89b63971f25d3166fb97cd2d5b06b6249a540b8a591565cd444e5b96129586c0f7ec59937143a057d4659b94f2472e7420bd08d0819d8457e60e91368f1564ae48f3a6ceabb9c995a5ad03418657a4c76f96bd1eb17abd237e9740b3deff1bea77faa30eb44ea98966af8f2a1ea20c7c21345e66727ddd915a106da3b0b0b46ef856a8be4908f4e8e9bc667b180fe0e32aa2dc7ddd35be5f8dbdb6ecbd0780ae01a9393f130234456ae26770493060da9fa06e685e0784756ba78c1cb2e5828,0),(37,shared6,[0x4890d81dc31918981312923031308d0c8c0607068100a332c7e78060ea19812300c060b30c66120a419506030710c68140a418f640da1ac505c0c5926565854181c1a100c0e04025c4b0042c10060e2189131b03b860804141b0d62e148b022025ec81b58b8520ca8b43440281c0c78a60402140b],75)]:=⟨ot,by decide+kernel⟩
def Z05:=C Bt 2  shared6  2
def S7:=(N 9  shared5  (N 18  shared9  (N 33 [6,123,131] (N 72 [33] (I 20 (J 0) (I 52 (J 1) (I 28 (J 2) (J 3)))) (I 66 (J 4) (I 80 (J 5) (I 65 (J 6) (J 7))))) (N 40 [6,123,131] (I 80 (J 8) (J 9)) (J 10))) (N 17 [20,104] (N 33 [120] (J 11) (N 35 [3,123,120] (J 12) (J 13))) (N 50 [3,123,120,90,93] (J 14) (J 15)))) (J 16))
abbrev t7:=LC Z05 Gt Pt S7 0 11
set_option maxHeartbeats 800000 in
lemma c7:t7 0 11:=Tc ot [packed 6 0x2d3ad4287a96f0737068ca62292dcbe55fc2babd59255cc11fb1f244bdbd63abe95f7594ed73c37f2e2953abfd1748fc2dd6533749e9fc7f311664b06c8676e88f8e67f3e012fec6958c73a786a325131d8fb3d4a43e250a8412899964e3071d4a5a3d63c4875103d19207fc0f4773cb56475b6c59b33871ebba7dcff55ceb7892041700bd8f9e876dd33bebe,packed 7 0x175ab2125d3e538a817a88b58591fa885223c5625f2a29203b6014faa2e270096b4ff896f6f04694c47b0172d126483c3386eb653d99c11cb560a6acc9487213b5ff8ea779f51a80b2366c340f40ae0667cec91f74d764d353d3517c009845cac3e0672d53e9844b17951b2d2b70ee3af0d749bbf87b1caa44c34c26b18b7e3ebc5e31c60fd1091fe9e8ddf1504b7f2b3c9d8313bda6c0ac108d21b4b25fc95ab33e2c3547fa2ea22ed6e27b4e9d96c0e92c85d,[0x3406d0406c44068630901ab101aa9053c101a82b8414a120c80d88e04068520a68203541888150c612a101aa0845c09411880dc884588a240691214829c080d01b81a084584a441880d1482924682034292460a03406d07220358101b410a80d054068c4918494122406c2622c1],packed 4 0x3326334e82784d7d39204838f2370c109c98c6d18d059f41e2b7ca34c92ea10599057c09a32b540336c751dacda786820fd384f25e195c734ec4b086a4c4611f3a13e7a2e5b336bd8141d617be982d3e4ee3044f62c87578439d12c51dc2e5557959a0b9a56aaef60339d8de7f4a5935f60c259acb4bdde42a46aa19a09b997f2307cc84455a3955381420dab4baa2e8109c53d7df1c21ce5798eb4e5fe29e9ab3d724b095e567d5124d3489568993102fdc9dbbf2a2278b4720db94675069c31001601b1747360d09054fc77522a8b1bdaa8f99f593908be07b9a8c0c33df50a37586210fb3f7327e3402a44ec1634a87c5c79ed6fee2662551ebd61a53bb4bf87504d9d0df758a60d92435c535a04b95c9ebf86db7d302079f6df7bcd7c343c7df8457c80cd385903cb72e9c21459eb40bd64742bf4b38d49ffee8504d00531fc9ec012c583e321fb96cc2cca94314316bdafb70ba5709aafe88064668fe0f7b316f85af19145e0353f117236531f08433eb203e09f572931bc1e5ec4b2547aec08b48cf5ab225be3312215e17ca2a83bdb894fca89a6288c70064eb729c6370b1cd039a182b8a667ed6f2a46d04cef2067acb61a8aac1ea646447356d8f78bd75d3a8092f31bca90c2b7789903838e5808811378654c6def9ce290d8dbf4c045da4951fbec00ba3cdaf17f1b496777b96b43f4a24da8f508f62990bdb4510d918240edb11cbcc49d266aec6796c949fbeb3cdc52175dbaadf4fca093239bd37d85675ecb9fb6158e16d95d0ae41c25b8e53d9a0bcb23207176d597fb673b75ef96ffc90885b5f396e7313e5bf64240f502fee3f416ed72500e9c1cc08dd23d756cf1065c4c13af704dae2fa4aadb2a910d4c19baad290c69d25a627c25e1860746643319141492b3ef7090478bb7f9ff643c7ef4e091fba7fa701d232836e84b99689456c324ac7649d661bfe27fd2a18f2bcfc7cb3d1ff749cb150c53a1fc5744086b33cca07b223b01d6bbd2f25e768825df254c13e6ffb66f7e08118db2f806c58c868063572ee8bf29dc50875bdf8a8dc9216472909dbfd81c77e287359740760db12211f7db926ad001703a1d7d61236c0d0511acc28cd6f43af9af52d6e695d1dc68ae99361c13c4ae1a99dd33322b66508a3d3da394126edabb76b4c7b98869ab7db6cfebe50dfe152d73e9f52596647e06f7a1d8aabf299f4e70d2207d1acf98f00a2b852b4a8fdc1167f9f4f02787bd76c7763502367959fa8bf28699a0183af82d65356d4628c2b7334083b201095f8dac635a2acce8ec616fabcc53f2be78e1b5434d4ae2c8bd8e525418523042a1a96c2c599dcef1fd6ff2bec3f8b3edc8e11d724033d60b94afa9c950b24c0d1abd7cffbcb830e641385e750a2b14caa0d954843e41bb8cec1de5ef3c32d162e8747ab6d8b591469e40f6f4bac9a83e29a402a94f0fa466e7ac4f22610f110642848d1681a68e9a8832523bae4556eaee15b69208d050fcbdf391f6e139f15118f7b9d41c94077e06d693ef351b96b1a8cf0bb8b2fd0d9b7ca73615655b1afd39b2e59ebdbc818c1c,packed 7 0x255cf3921a7428d9e7bb2c8849dd9ffd9fa7eccace206072e1d3cb0e71e5c1775bb0fdc16d684dcdeaa19fc2522c1770ceaa73287048ca771c028ff9e73454794dcb630826e2ac405e09be2b82a5df9a248c81472ed58c48fa01792d787671bc1927fc67e66ac678c361cf7af8089d699b7ef2a4106d7105fd228d39d61b17b6b2023bb925b5093ee38c39336f3af0f1f5f5c01e993cc7825dff74549448f5619c00935d7a32001add95d7c416897ee6a0cf34d223f54b55a0ea466d700214ce74a7ff8c10b244711e0309b9fbbe5ac18b5309c1b11b1294aacfceb26c358608f906f9c9d09ab2679fcb78e9d516aba15669428cc9163bdfb2508979bc77f88ab397a4ca396ed4dd123e42f47ed499bcd05590b90956703f3a2a38b65c9b,packed 4 0x1a0b961f25807a84301c6a926dbe6529c499637c05caaf4b59724d72fa923bc3f21b5d8b6e7bc98ed46563616edf2571f30308c25341b25564f7cc44bea513d703569f18a16db78a7cf3c6b223ec01c5a3ba4e6d7dca7b7f4d906bd281180ab663ef68ffc28b1f89ad4df6bc179f4282975e962a4f7e2ed2b962afa10b229a9c3e9fd556e944aac0bb685263a5d01a2bb708f43d8af1fde6147c9413c95ca1d0654b3ed3c35946810a8c355fc6405c124535ff226c252015d835050d358bc81b140ce5b0c80c92a6214f826d5022,packed 7 0xdbc4a89a41fcd1eccfc9c5a4915efb551b178ecce64f2f1bd1885a13c03582e9af2398fea76ec20558738447ae96f60ab71818fc5b11bbf3210e03d45c2679c1d12bcb3e80792fc72ca463cad8c775493666dc350157a5972a073e2b93ffa0715112443e218e5322c6856b1ba1404bcfc147e7508b9fa0c18e9675a7024d6c2669fde56ea4f0e750e457b45a421e5380efa4e69d78f40409eeabad28e306cea4e605bb71f0e5dc11cdd3821488e909a5,packed 4 0x74f4da3eb8b23b2209cbe460c8b1d288905d4d284939d07281ea50ef4019ae27ff81a25bfe139f03dca0d097814509cb3376f254750c5271c3b805e00b47d807028a01034ef0d8609b2ecf578908029d3f8eade0524cb361ba7d8f120f44a0095ced32c85e085c86020f5c78be380640a708772101d60b5d3421190d81077e0da01801dac576e15b7b9c99aa1b499cba198f48501a79ee08b6c9b61b0d539a2a65fd301bcedcd23f7331fe4f1bb87f180a9f4aafd52a4245f8df82f44acf4ce9eda7c41dde4c8f30e199983a39021f589391a609d92fc63a54d70cd1fabcce4b4e7ce5be10e7cc306c041ec44f67e73dd10b623815227186701d102f8d8e385de161a330c0e00ae6f93b9c73de6ba823c2e6ff3a9b5269372cbfeb39a2a00efcc62ba86d846ceed252c42da8f2f14edea05ffa51f1a28f9c0d5e5bd6c32f78adbfed7c70504d2e73ca1bd9d6ae4b4fa92d6baf7fdf6bb652525a835945f547283d97db916a96c8cc3ee2db54ede376da912302eab6dac535b96d75c919198e282a900d97654e5988cefdde272e58cbe4aec231174ca20128557135c130a2df2df1086ebecf012905f345edf157905b8f61408db513fd6990bbc1c46e6edec4810218188b8848e3861bdec34149fd02c19bacbc8ab2c52d2fdb4a936006bb7fa9038655fa967fb90702d0ef6d8ce13827da117195a7b892c327b0060d65f1d58a77d969a1197cd58eb29beb851a70a3ca463dd6f605cf2413e329407207e3fe846f22d2fbbbf12f42469a54feba8932b15d8a39e830ca064b88182b59b5ef408a7fef02ba47cc98d8d5604e42e6122367620955a530658f2af2faa47ce21a846f411cba700c63674d2ece75a72b37e785452bd5fa4d66fbeff3fbc643f5170d25a9ce8dd7dffc7eff4ea11a358f69ea2ff17659b18e65eb5a9bff5531b843eff50082441e8cb161fe730a921bd5f8c45c03fd868d0d967bc77c534f9e9587e2b7b5b5fe5fbf59dd478299365e76f56c3163eef93123b4281bc37a11395cbc02158b5cb3356dc6749264cc9f2c9f0b0f32ff74138f416598fd927433455d16f85ccfad5f2b7c866059b0ac69581a024487bd6aa6fc03b660a3b98068406c3cabda872e2423d6d3c574aa2ee16ef1d62a3042e98dc33b7e23f31bdade5d212e7fb499fb98f58b16aeb5350c400a8407f789da2fe82af4a23c910a481f98d86bd75e66e9b933ddd481cad73ac3b750e9aade6cc6109340a17468cd2c6ecff34b273f14d33db32f6a0c2f3a981c33d94d31d26fa5837565dd9c2e8b5dc3eebd11676565ec8e33080ff9077409f86c9f4d9e5894244d16e3323870299c22f7f035db39cb0dd4c34f1aa0bd4def6207eaa3221d3f6562da736077d167f47b4bd712aed6e7fb35854f138f27101173fc5d7dcb1c97e22f60f976ebae1769abadd6,packed 6 0x4527f94812939cf5bf572cbfc0149ee6e98100981df3db966610b5d1b81370819c952835d6c0c7747d81ad8e424e33810eb789cf6a32175249e5b64536bc910549e85922bdc44db132d6ab8daf7356f83ae0f670d053a0666ac488c46e628ce0cb38200a5ca903c9e6bca955b9899e495f9beaa288ccc76ec4e9db36a0fc1ecd35f,packed 4 0x682b7c73e633fc6dc81925573abba1ce44f9ab10d33efaa7ec3b5866aa5a2e6a08a8f0099077c68bec0345ad7e74fec122da143e4f20564c888f27f5e1199f88a8da7f649ad3ab2462e51bb29241d4a595805d31863f8da56501def88150428d4b8d7fd5fe43a1ac9c716a1d7bc56b53853458f61366a8ab5eb8f563b549ff3cf0bb8d4ba0d15b42bc3be023345c002e3464744d2880d7e7cfa07ce9f45eee43dc2f960226c04786f3146a10b058987cde14f8a4504f3abcf05b6e08f95b771960bd5bfce4b2a4ac1e3e7348ec8c573d023ae95f79e3720f5f0d4cd7b85463d70a0141c215fd8c2ff18b0bb5352aa2250b94d165935e0994f3757551eeb63c7d528e1591253f4ffef4026ab199fc4daa7124a6961ee5b6895e35aa0f59f82b1d2183ead525b1852621fbf4d735b82e90c1368005c53eb6ee927098303b97f82cdf810ce0ecdfcd9c5969cffea93164ad0f74f592ea702af95cbc644df670b007d5608b5d8a0a522fc1b92cd24a05aff9d9524e13e53fa4d0dfc5add9dad1b431adcdb5c47a0efd0c157c4be26aa2ad6279207e7f8dd1870f134ca704862fb21c31a92e3d73d557a419936ffea6f73cf6a821ff2cfad22ba6c7981f507cb6fac6f5fad62bac762cd32bc2f3aab0b77c1b9c6b8ff89fd797ba4c7788288fbe4cee0bcd66b60d4d5cd4c44bfb1f7bae1606555e33f621dc9193472953cd0c58737233716c6266572aaa44ff0413d932d546c4e2532a7fbd0d98cd26d72d80c1ced08c001758b84310c574fd08522eaec1c9802b9bfca9a233f5bb11f26fd646301265f344650ea3064b15e44df9831c2fd075c8352dbbf8e30049974c73cb448567aebe7ccb93ff4eacf7f0e71ce216d23748412a35ccbb4d7d59d4663ab5392c180c609c714337e12976eaaa73735b7e0b1f55ef71d77dffe7a80cabecf71082cc54d4d45d3a6a9c8d3e967bc890c0fa6ca0f00fd09a4a22fa82117496ae25dc25c2688d098bb07c2e583d86a91d499effec7f8f9648f86275aef97c665eaeb962acd3a99beacd080389647ec62050cdc5546415686d86ed960df487c0dd5571cd43d8a021e37efb91caaa1015224da436af81a45ee9fd2ac3dc26dccc19168c1f30ea8a6659e2a2c9b21d7afcec74da3d8adeb639c42f52a772b52fd185178ea7dd6ac39fb0f4c389ccc168d29e7988995671fb7dfebe699bb40351527c24b7930914ecd28fecd1f9c6d412eb96f9d969a531c4029a90c9addb46015c05aaae6170d34a070889ef8,packed 6 0x6e7eeac59e3e037f17538f57291658991295f0eee392925b354a5e3167fa08c477551bd349e8e78e13423fd7ef03acd839e6e4f2b9bb1f47737ab7d2d8e242f23252d4ffda17a218c6afe5a3d6602a72846d74c2087af683138eb237caf60016f10b5944225e44d0329f8a2bf34b7877132c7748f678f5d2f748e52eac7034236461d3c0b65f5283b0bf06d1935e508725eaa7404ca53004a26c5e7faada7ef6ebf2767a2f6113ba810ab3869f6571f92400f641bd07d349c510d15cde693bfd043f3af7775a42cc997e5714fd2a8fdc1c6cabe54097b538fbfb9135c6bce7de5b9a32a8be56b705c81f6ad865cf487b225d6a65459931bf421a47c2660b4fe652345af3592a1bb092aa7ea219551f866b9f291f82e0efe44962f38b067b84c41d5dad8a789ec3972c8cf95b0f78996051ba39c4442a089a081d2c56eac1eaaacc07c3a2a90aa0651cac0c846890ab13c8b936ae78ae49d69133f5a6559c92f177c7965851ed912500c5baa25fa9fc619000d7763e5fefa5feb746f375bb56ac3c07692fec1dd5d4c55f32defda2e7c2b3d6986462174dd982e6f289fbf4009a4e62842ab7b1f1aca5544cf578f5dccba4edec80afd1c0e3246d6db98abf84c760e38ed5c625c097658a6586ff8ddf00af053aac17b6850a0ea22d2ec11ca75fd00607eb10f4fd37107d303af69060]
set_option maxHeartbeats 800000 in
lemma c8:t7 11 17:=Tc ot [packed 6 0xe4822ab495697d84c7628b3d9c1f31c82f3c535e37899aa74277bafe9977713bb38fe100a460ed85926510026d71ca4ebc406fee27bc2c71a9d54839a6c949479364e93a7397e67a03d703debe58e08222942d6eb93871794aa5cab4bcb6551eb1228f1a0417c6abc07d65da631e7ca00794be7f6c0c92863a3a0ac0fd38f49a39407af2c13fb635a6d3ff09a4587e1dca7386bb6cfbb0da23ba1e982ecd917a7eb39d2c2f81726f72d7549665c784cfcde4551675588fec3bbbb20038100bf0541329dddc3ec53dff8a0184ff077279189b3105b6e87678d0879f57b7b30097f91fb2156c9258fbe59b9a237a4a88cb0378fe78f7cd78412aee880c3443caf0d85f66c4969b25cc02512dbe7ba141555871b9bbe254e889f7756843e61e591970d14c0279a2c9e8971d4930ad6c4e6081599a177a1c25431a66d488c06753e2e601347c176d4d52ff0c24a3bc0d6003fcf749801a06f936ae57e066ec9304587ac0abb3a30ebbb1788dc1d70cebd9370918857e85e1bdbbdf534e3793f7af50555c2c89bf81aef831e5539f52aadf5a4500eed6c57665947e6c0b2b35926e547c2ac88c6bf760e7f6f43a8b264ed09558b76326bcea21f0a979dd75c2f04a8508ef0884d2a8f48b2273d3565a7963401a77c756d809a7c6ee03df7e64ce131aa5e831e8a786101178de2c52c21b2886009955ad09e9167535d46293970c68fdcb010c7c8666a9aaa52f74835348b19e27b7de9c7cca0f996a8b3925c5fc094dedbbe5596e461a6efaa3feda578fb11ca63de30ca8b31e5ccbd281b1943fc62602fb65b511aa59a378d74650d631a960dc70be91462c58523f813da73503ea6b2f47289a19dd9159aa9e24a70622176949d140a2ca628bab1bb2948849b4677fe5a227c1f6858df2ff60001bc79ba53a96dd07b414056fc9daa07a9de10c69b349990d231ad3e5be05405e74769b464fb93f579e21dc64624c548de03324fdef4f80aaa4a9e8bba7d23cbd1e62644a43b6614cc4c58be8d8af8b978b3aa772c23271c126f2c6db36da7b2ab3c751bcb48cec811d8d31c053605db26fc92538cb649bc3226a983531afc85e8aa4019d864c8dee0733cf6dfc40c6aa587a84082effda334e917e7da0f61696c3e96cfe1eead34c281c51a8756ac0f3558b13f0785214484b124d0d9a23db16e5ddffef2f7206e472294492b600f6fd320690df512097652e6bb26a37fb996c0396229bcf80874690a86ac9c537fca53b7c3d427fabf8e00a9f72e3d3b0220a79e9eebcb95dea7b082be5b507d52c09ceec928eafbea29657db4ba511bd2bcf15e4c0c7fc5ae945928b97bb9e51f9b879c948f07ae34e0ace62332342080e914a0a07db3353cbd151237cc49bed4c7b7fa7aa074c135daa52d79e3c686c703be0f457720ca5a3528f78ebabafa63f22b3a73e538796187b,packed 7 0x5abde52dc8505f2d23498ab1e83f88536203fd5d84ed863ab1ef3ea813c2deecb750c0efd6a17a08d4a72347d55a2cf149e4da37187656cd1ac1cb6e856e5ba5e6d1e236f37444063663579c624ef2b0a981c00cb9e7a0404545243c90c114bfa7d9c469e85a196ebcfb00cba2aa45b30dd5391dd8c6a2c87bec97cd860c49b4c54c4f3ad71d414b27612752ca504268e299651d53ea269f5af21ea53060374440bf8fa1feb799788641096bc0b4945d73236ec4c1bafedb47ff250e76b99d2af8aa8722e7865c598def996f79d29c8918d0f902624e842e4a6e70a9fb83322352b37b504b6b3792e2a79fc2307bd09faa4560c8a716dfb7df0f4142fc05ffe400b9c076da80c6960eb22209998d813e3ef360d6f83b7ca3207b5dd4799e56e45ad7ba9c7ce40bc67a84fa6c362f4ffc23a3fb7a660b8084eb944012ea5a19953f2fd36a0eadb7a0e5ed2fb893199a982387830a23759d165d7caa3d5c876c878bc8c950aa955b2e2e13b54f2395284a2dcf2ef2edf56135c30970034466263c03a1481600f6be03850ae5544c1c65ceffc5e3577d975f8f3c592711f45d6b62dfa761074779ad655ac0aac3e935a810424061eeca3ca85944f0cc85f28a4fb8c1a6c3d39813e9b96882dab476eb714d303847e18083d20abaa7b0ebe51d5335079f5ff504918c9104134a090811a1723,packed 6 0x8ec23d095dae4641e9cc692a023b5aa551f27d9bb7aaf9879131dc36afb26c8ece7b95971d866cf676ede75df1031d862a0c597a63351f4b3c36ac3b75c0ea169cd3bb83618fe5bc6145e817fb7a9f777ce5a14d41904033250c83112d79203a8afc108f2014fa63a321e86facd31a2f4a58ba110ad1416d90968aefbcb1b2014bf3a26238a96ff7648eba9cf3763e1db3eee22bc65f9b13c14d86366604fb0aa38e2f467165ce345f537f1f94794767a85167587a8dfcfcde8b89afa1e8a253c452486115448396de40d4ce1cf41892efdcc4b0217796707ea5ed20266ff493b06a07ce2bdd0e0313368576a8aaa9b30180a4aeeeb5913ac705ba5d8a2907b3d724a44c504c904d68d9d4cf61414638a75bbc1e86a65e80797b3d382da3d867a76c249c1ba33a1f3b305caa2db14192d2ed8ef9c687bc5b977656832f21c9a66b2c44bd9324f4f715f1eafb5d3f1e23a1f331196af5545d9432a51e6368b6021cbf2d12c0db5bd73fc020080f36ea4cfaefe3f13851cb37317ee41b53bbac6f2851f10c8b6f59e9b1b4b0f335ff33359ad7e2b5cb7631a60d7763e33497d8cc672fc82069f1d12d43d06bfc3c0b196d2d813bb742ac6056c843f384b8edca448eaf2bb00e456a793ea159511731c6d43fc9f70906d3924ecbf395db93433342e465335bc2314b583096672e6d143079c847b53271d554d9c100a7561bbe224ae176971f3e102a14a39bdd94d6b33fe2b6451f06500f4d930b0894aed11986b344206dd1634e4134c4ce22b755e4accfd0b79c76677b793de54871ac8fd452a9e59bd8d3a88a5f97505e744649392104c83bae87c42c698b328c4351efffecff5811a1a9c94c75e56b5bb53bfb9da35b794cf6a6dddcaf26f4ac261897bcf2f0c4ef25954155c2224febe3ed14f2715d73845b0536dfdd13ca147ecc235ebf06cc42eb785436a8b16d180e735f83aa2ac2f53dc881529550dfb533556cd10d3dfd523a854738bc9581ca016e8b39c14033697009cdb8dc387413741a9d17336dff4852f8ac5793e87e4f1b33183dba048be5a0eff9a86d340f7ae1a6c772c40e12c959597366b8c620deca14342ed3de,packed 4 0x648fb9f48deab5af6c55b66b260dddf8a7e9cc15334e2192c0d26dbcd883202c7c2c0f05f28e7a8b5186d95f29bd542e26772c8a6e2eea199d05b69515507709da9c4e608a05a402da52a8ca38ad530dcc231f992aa8e5d55dc37f3c2f7b03001b0c6a9b7aa56802ffb26c637d3f26f526951e7116854ce9330120b5751bb779e88450b0210db5473e1a78661b6af401db6686dbb5543a6dcf68b521326f7d0c809278f5dae52fbca8f0f8bfdcc4ad04fbd6e70180b7499ab5d9528a804fcbe92b6c2e4884d0aa56de71c669f0e88dd10e6a7e017b8f51507c89216c9fda4159a0a6d0fe2d971c9f2525966dbd02c7461eff6a9730561a44f260d6979c7cafc8f771f10092c3f0ff4e92a9752b7ba4277418a4b46b9e9a1139a6a5259a031610541542bdf095911058946387516764ec0c263ed651edccea06c9936c671b25a229c4748597eec643f170420f3b6e333c75c103d32fb83649214824be98ebad3d65c9be70695b2c2350c4d059665607be937a98626c501f89e52a491db6047a4ce516d10b8b78b6ff0eb3eb52290b80a3198f7438146f706522ee936b92e81c0cb4b4c64ead932e836fcc23543824606788ecf173dd389dc7cd4826d66a58ca70a89d758c3e1027d68b6c3eedc1d9acf52d05f117f4f35de0fa134f576adcacf63accbcf078e6f62fa8855828b6875b519e740518df37256eaef822a4ee8b9a8a9469d770416772463175ea5d9db27a820ab797ba22710a8e038ae0189c1caafea5d52048ca20f85262952b5797311fd36a3cf8e3e6838fa5071b41b4eda3256f8afe109b07527296580225ed0d102e88bba8db09e8a9800012884b08d050a7f53edfb96a1a030dd158492fa435fa8b51ca6c7646a654543811acdc33b6db701144a804c235bd701974cce8bde280b1a94bb59a32f81bb79418acf39f1f252df03e45dced95f59096cadf515247205b24594d2f6b545c7a0d013dc52e1abc977c40e93fef192aba9bd581497c47ba6b9b9fafe61135584192929244578fe2c5929f627ca09abc23ff3,packed 3 0x182da89fa1dc11ea04777a1ed6df22e4b3e9fca2cea6d9daa587825b0a932571c1d11eb346b5a85e127fa6e5aefe34397c380fab3dbe7aca0d58c4e1719bdb2591fa0126795a9c2a60276606dec41b077595684f89944c831cd5a656e0f9a56f9a625e2cfa67799bc048bd5ad5c5b5739a87ba4a7e4ff9fd599e81d4f2b0a2beb0f49a8b457dbacc7a676950b3eedb3c9d4849d8577753f3a728e069adbafd514a910f775bb91b1dedbf67368dab52a45638d2fab34555b19f49bd1e4cce455291aec88be56289e6ac356b9a6853e5ba61ae42c6145a257661e492b1d79f327191e6f7824c61fa4ee06a03ed3804c5fa50e6d5327e848239f47382b730ccac5cd6b8517782eb527673bffe9cb4a4d02716dc3b784e70b36c482f024942d5405f66b24a13d7ce493afdabb0f04b7799bfeb2363ea00baa47aa5bc790d5b663e678228fb72df8e2653e7c7de5b1525c4ec2401ff089a818382f73093ccb58cd39a8e4e13ef07592e861d25a1c6c3c763f2bf49ec9b5a692c561731398971408d678dc5fd40faa0dba8496527a698e5d08f5a2cac1f4a127eb8405792d63ecea2fa44592040f3f64f92657615c87ffde79eb0d5069f8c2ab2d5a7760422a2ebbffa6e200bb85574b5b2b73160eecb78b5a522048ca18a9123d226496687e085c2e13754b36f8249005692c712730db37c9dba7f1a5ffff2de0f2d592696219e13a3e185033825267b6eb19aeb846315f95adeacfbd81c57a893aee9ff21841e111c318d3dd289761997890ddad517365f03544241a68138e37fa4b1a592bf5bf97ca78260e72dfdc52a8a2b269c974dfe8553f2da73321e79e2b63cd8091d0f9de29405721476,packed 6 0xf5165c5006eb6011ab058db9e9e9126ef657195bc9960aaa75dda4f65fb8eebeadbef9b0fde94924e5f49a2527762c82095d77cd58849fb91ec6f666fce4ca399a6e23a3b206b3da98ca3bba4bb7dad153422ff04952e83a7a7c6ad82f4d9d8bab4170b32082d0a724814249970f7b2f75689e7aff68b159db3f2ada164b58c9d1e9413ad1d136d9a2e34fb041ea1c81ac404f19a18519af56ef4e33a8a7ad05fed37f3889200c8ee55020338dd9e4ec4c59643e9cfe3de9889ad8fd4c9317d2c034940c39bd0a26cb3ef6fe860bdb4a204c472239c8209293a031392b06d5d0a56671658f3cad2c2a13a28a4d4e50d9291ca09b30719fb6ee89449641d46a895c588b0ee5b4c96d43b859caa81fb0bf41e5fd9316ed6049e86860bd7e1719954d1156df9d7fdd52db33601308e6bbf1b04669262206dc2d8d914dd2e2d05a1ad777e2f277dd76c89fff819cd49ec87ee7d179830f91712e3794bb5181c4c58ad9fe63eaf033e406bad64e6e61bb990e3c125f2319de785c5b5eb5085302ca02383628fd236c99532bf5866669b634920d2d40040f1b6a98de24a02ef7c539789b9b5bf137e6fc643cd61fa1f46ae33d5fa15972f617a66a80d8858a1fd459cd426655a30c5d97c6605bef81887b157bc54f178c7f0998f67a7f422c43508bb1edd62a5269279cea0fafb066cc7293d984f8ff748ffe5f74487b118395ca6db37f373da27b4991aadd04a680ec4f145659b63aea93a1a8d27f141e8aa350277645d6137ccd20772ca565ae1f6b4feeff45337fa48b65b73e788738030e027e5db54e008a298969fec7835a4365f38e5daf43c627e0f71df9f3d34f9a15ac0b8d0f91607c58419d42bc4397b9455ba55b10d5fe30b537479a7d15dfe2a602a827845d05f0b8e494f7ac6b5cde65c1c8d2e5cbdadc14a99575914fb7e8d385559a08396e9ef505e6a1f3cd822cde7544cc91dee1c927312c7150c8d869fed38c884e9ced9109fc0b385ef638ea01a57361e7291f882faa5ee83bd6d2e22c3c8910a59319ff4be97f5e849acdc205fc8020887106afcecf2409c9a12beb79e722ead12a6c151b57cdedbdb742425b2adf16c5e6ceef83bce798594dcc24fcf0a9a6774efb42dac956127]
theorem Z32:FBO Z05 0 11:=Tz ot (Tm c7 c8)
def Z06:=C Bt 3  shared6  9
def S8:=(N 9  shared5  (N 18  shared9  (J 0) (J 1)) (J 2))
abbrev t8:=LC Z06 Gt Pt S8 0 20
lemma c9:t8 0 3:=Tc ot [packed 7 0x954b96d6ef4dfece89063aeeddf50da90b98f5ebeea215afe70c617af40b71940be4c366de860f8bc773adfd5cab4142dc9e39fec18421f48b0d546db5486d4c4ef1d318e3ec698871d8f2804dd1ad64dc5539ffe8f05ef0cc8f1aa5461e61191e7c98996fdd4309b50fe790ed2e1b1eaa4c2f231576954eac88b3012c09a68af84a19fe365fdb006ed68ae092ff901f0441330129aa1ef9f85631ed2d13654ba6f238fa93c34b9804c7989e2d57def98d54afca4a1d864541caa6e5e2da779f53a11a3144c1eb90f53e8c2247af7d978c924167aad2726a687258252a1b563ac85954b00a1a5cad044d26db56674febd1e2ba0c87120fc9877d135988e63b2619b928e76079b8c518f3d23cb6d68a68ae23be41b90c632724e225f62c0394e2ab2af53b34f5a28b2fa39c0a7c9d973ae48ee286148ca06d9b6c9d71ad643b5899becfc36783d4833b6308e11583a28dbaa399bd12de73dfd1b0915fb307e6cfc24e6d2e0005b7bec187820dbf8f792945614d1c48137b7c9cead84caf54cba98d51d48cd3d93e654e9180d62be083cf1d27ed2f5db24b3bfb3a1f28a322f11d91bb458afc108f1899be28ca2162659d4f32c754f90b695638302d3bd65fdcbc53813ede51674459789f7349405883374f92a9c053dbaa30165d6ba3f90408597054ebb8299a076dd011016855926e63f5787444192e36ca2bac5efc2ba2383715df8fde4f7c1c4f206ddf7c83736823630920f8f6985fbf94d397bc8682efc40ebb9431e1b8723e64b0ed90fa08bf1f577b12b88d513e7e752269f6e9a8143f5c8b2f2c37c1f565ea942ef09363234e4c70d20df0422a924f813808c9c223640de62b622ac66f09ca57a66ee9cdae553cb8ccc555c306785010661a5bd4c7322f4f1778dda6bc500b94385553362bb864c113bcc8e3acd9168f828d3cf36ec2a6e3cc083a82829ab5d1162ee96f31115d48b487fb1d6b1aa74bd53c9fad8388a50f169cffffd0ad9a9cfa3f7ad4c11091ae94332696244d83fda6b99db57ced3150e3dc425636f03a4f203ecd2e66fcfa09ebed3342b9d64268dd003566442afbd6bf72876f0183b34f072abc7d4623a9132437a7913adbdf7826ad57c,packed 6 0x957bcb931128926daec58d53fd4260edb3f4f3f0a8feee256a8b2476f2f64dd113587a1c1a7e39f96733e8e62bf79e5bfa0ff98acbaa8fbedafa6e53b824a4985a1b65cb3b8ced29085e9104eaddc1923b404f7ea4429602c358dc55e6187c118c769cfb2f65416c237f05e119016d723292a9033742912299c7cc3c6fdeb78362e3abcf0b547b48a7be42b3084e983e5bae1a1298dc87f18b9d1927c4f0ed4a9bde923c488dc880924e206b5f42bdfb0dcc1005a0daf5434d28c7969c7ff2f4c7ba847f5e5323b6b29b08dc5242d4cb2ecf26d5ee4376276cc70c171cb1d25579d3a4f43a293e01db495961238cd2ff7f17d71c2b324801f0538b20e112493aaf201c13647da944d57758fe3f10bda9c21c7e8271082be9add3e0e611b1f50e067a56153b73b45a39e3bc741d88385028fec28b866d27144c3addd97e11c9c1d5f638be6906be15ff546596cd76bcf25099aa8bcf67e9c6cb9278f34b093943586cfe00c3ae2e23646406d128cdefe0a5f91af0efadf6832e315a59afe293ac13c320a9a598a0f95026bec7f82806c7e2c5f1d691929f303bd271103effd18ec60a244ada19c84cc2cf74af83c7fbed03404baba58d8cc3ff4393e804ca0b2aadd2d996e65df9e848f7669c42327787525e8c4feedfc5420059f3cd46d975306786df497a5665ae27fff2b82e9327f03eda34ef87a19fbf736c5124d6dfd6a9f3356af6cb76b0a08ce48c684e0b76de8b8c72fcf7a863caf881d45c0a271b371c3f2734711b9d4312268ad267e,packed 6 0x22ecdf5726147d9a16234b1fc83d08277ca6d7355104515c0aa6007a3ad1b8e463354690382e3ac05f1aabe03c84a2618be7415613114487ff0a1585ecd960749d61e0d9e82ba23a31830a84cc34c634a7b2228029a2e15d317cb89bac5c2dd40a2660cf5f8b53a9269fc586ab686d368c1eb368ecdf7995d6a4910ec5795a655ac48264682a80377b4c266a7f7c706701a3ba18bdf1865291456f906edc1f8f2c198c7d6e45bde897d2fb975b7693c4c7905db669895d8415d57c5efe4056e46232d1a52d7f4ffa31ba1dc1903078c32058dc0900e1e9e2b6d334b63fc6f45b1c]
theorem Z33:FBO Z06 0 20:=Tz ot c9
def X6:=C Bt 3  shared6  5
def S9:=(N 9  shared5  (N 18  shared9  (N 40 [6,123,131] (I 66 (J 0) (J 1)) (J 2)) (J 3)) (J 4))
abbrev t9:=LC X6 Gt Pt S9 0 20
lemma c10:t9 0 5:=Tc ot [packed 6 0x769680f12d92139a3220096d7f3551764234b249579eabbbc1477764c8580bc037df15434bbdabdab45ed964fe94495a3b4f73277fc40e4de77aafa72a308d96c14041dd75f0153139685a602c1e286da6a0e8a2187d1838d0f410d82e5b611205ec7291a779d1d3ca9ebe667f6026042531f23a054fd2faf882cba3e7a0cd5bec68033608f0f6f53f7383d9146adf29e62189f25dcd0c324db640c5f8cb6f3d9554736e3793658290dd84ce3904c03e7dd05138e24477149eb90b362d05ce2181eb6707ddee,packed 4 0x34a7b0c480a78c82cd11940a56865728955b1af37c212a998a8eb079b6b1513e077cabb509ec46f84099246773402404d711f0be3d584cbe67cce022119a54b77f132181d459deadc84170e55a0eb2fdf076c56db43543a3ddd0c8d7edcdbcaf8d44377b157815b9afd9e584dd0c17902732a865cf6508360919572e613c4e3f055995bb221f8a24ddb3727016870354338327597cdac51ff179774773ad3cd2e2753c12313a675fd8e3121cb1e811ec9fdd33c301161a3aa2ee35eff4a8a829091a21ad990f960af205dd02902f557112061649daa4d35e63526998714236cec9ac70d0b97fa86ec5f86abf97753ee97627259ff50f24e5411d8e0ae9a83f575984801742284acd26d635594de2123250fef468c7fddf585da486ca99000cfdea52e0af30d5e0d0fceba2ded6d0c1f9948ce79929a63418c7f9b444469fd5880e033dbc42d5b6e7e51ee7916567a4dd1098de944090f47646130982049c5c9186a8df191804e9b244408a4a72f8804e0a2cbc937d5c22f3a390273c12787ed352fe65bd74c01b45b6aa8cb02bcccfd409488bfeecc6ef6b5836d297ced9eb5efe9a141a250e3818e8b24ae435c233baaee61c2aa9715d64616c25836a08bae48553982c584bdc545f1859f8bb1e75e12e0f7e47ffc03cd90386f0a49f7c025b6b3425667a6c45a87a0bc9906ea28d1b97467a7b7f8d473381cde445e1068f9f21548d33c118c9bf058e16651f1e0a34efbeb029c0591933c8a62ccc82496e3bb672d39eb662058a42894159c4486de3a5ac681af15fb3a058000d61e3ca517f3a39d451561d115308c83fb60a1cc4d1bdb1d8ddddd649e0c596e182029543fc2f7525e6d6a0b1134401315f331acb1cb4c0fc6c15ee0758401af36ded58d275b49ea4e2ddcdc761a620101a1ca5b9d44f04396d8ef1ff6c2ddb32d0a013c3b024a963b69ba40af71d23790a12b0795c5393bbd39c2ddb8a7d6cf3bd7fdf664ccbe2c6175230844ee609cc9e4ed001f656edcb90cb5fa29b808300d65bb51a66237bda0040f1dec94619555e7920429de542e9b5cbf10d02df2e23a5ebfb3e56c645aac04f3220de8946037e1e54548832e737b6f0d71cbfaeba02fb73ccf6ac5227e5848977a811470cd9ae3cbdd1a5ea0165da6272cc443cfe433749b362f30f9ab2f2fba1,packed 4 0x16fa2ad85e9fd29f52c69ee28f539fb9b25fc3705a98577c76b6c0365356b2a2f8fdba7d4ccff0593ecc06db46fabb83de2176cd10d5ec9cecb346dc987e5370ff045693bc6d43b825ea221e3cf18d3ff2a629f1a15d7ffdbaca96fd60162d7933756655660cd43d6f37041aea1c3096a5963ff94eb53d5819968b9c571b7bc02240fbf34d525934f15e7bc5fe540837c8f12c3080895ab9fb6db9492ac81d7c41049e56873e09947b4b67015679e33a71c42101667b86e1e587c9bc91f9b6650ec14d8f21267bc72c2d610877b499b42a41f32664c4178f28a0a7f28dd5a9cf0dd09143e6432b1daef84c4f310fda6e02ad89f944348374bcd5c52f5f7b9607fd24933483a4c7bbfaa5bb9b24261e3cd5b274e19db9ae1643d6235de7540641ae9c09280f53799d25d8cbafeb6b96e9a297705fa032d39db9a9436d6f498ea7ebd96c5b5cc79f8c52bd50696012f6f9965794a3c518f0737fe7ad5c2b7fc283abd0b97899bfb2a85eb05b996ed8e183fe2984d2a5f48b661508d8c4376799c1b98667bb9ca784f6b70e0738665d3d46724cfd770062dd1cdf7237ec9f7dd6fbdfb0d25f58e8737ea88332cf073ba1cd9ab99979edc75e9c25499d8bbdda9e856afda43974ce0783d0fd4e7c451a14267915dc53700411709ba08b71e0bbb9b61b6565fbdc2971f36276fe15a999b1c58d7527502ce155bdc632178b551e319b85923c3c9155dc68701e630972c827410bc6fd67e8968811c11bb26326277dc41d0d1dba77d91f596917ab74e572e1181177c22e58cc7929e68d6fa0c54f3c32fa2f03a3e8cb8a5ad845e9dffa729063612d3faa0941479ffe9538edc6287b5e1dc9be57b1e681c738cd65c,packed 3 0x1e5737635fad47c513b44ff3aa085655552f2befe52a9fca2223ac7758f4672e3a2bd88ba9b32d2548ea492caf0022c9e4424f73af2279d07574d9679c445ad5976add9db7707645f97c37d8273a023c653d812d7446745e87efc4c5537c1ac3396fa00d6ea281d7736ac54f30450541977a39eec3e2f6188737cf5d8bdc84c5e0d30d31d649bf1cf5b1c83708b547c3c9dbe080211f3b8fb00d0dadbd1cbe140eeb57f0d47fcaff089d429967eb7c6a79fbb84b20656160f29f724f3ca823ffcea5f8b5004478c452366ffd25e08ffcc0dcbea8b34f86c9d3a1257efda021a3c9febe308b5092c44d69f36c6595d4327a737e6cc298ffe537a96b2998488231d820697c3c5df0f82143f65651602fd740167296370bedcc663560b46f94ab99099b4f2a42b3b15ff4259b5e38c0af25578277e872ec3a5a4c3755e4ac5b580e8a33c91711e2692bf83ea5b8e92fb8f7cafefd75e6024937a485849c00f0e410a51cab931a63c2c1db6a3cb783e10ec5ce223fce71899808985d47969889168bf853908c4e96b779abf10b4d39604806c2314a86bf0735e499dc3bbce8735e1edaaa81f98dc19e5d9df37a3b59f8baaa4b6739c3c86c99f8d94b3ad41ed7d1edbccf6d447fbc456da38cecb392a340601afcbbf739ac54326a885b21cd48314bd24f29fed6f2d6f460a675d2a7ee053e2884c2ebbfdf8c1eeb14705fd10ec888afbb916e0a29d4605cc1605274b49c1449cfe9dd3080009595c0d0c5b647cfcd0ab7feee1ac0b244b965216d00aa2eb002e0ffe22533a93adc27695645166e416d394b2f0f8d49f1dc90c18d8d2e73e337bc9e88fb54a8fcb19ed307f628b7f40b810eae487be47697675675a1309e4950cf2db16fa3634da7fc8082abd5c5b5232d7f3794eb431d07693304f5b3da2092bc9a450da91ef2da1cdf8ab653e6c6ff7682c580ee6c10f034bdba5fa51c959d3845cba1e7667d19dbf1431e998fe3645f6ff53ffa433e65c21fc85bffcf0294db5b2b7fc7fa1fefdac14bd983ce295f8c939a7ee860b0d97522b7f08448702aef7f946f344192282a9e0b6b0bac160167afcdc2ae5b9cf94a44750c09e29f60ea3cfbee4c109a7b5b509e63e87eb56e9832da4fbd75a41aec91c82498c7e15aa19541fe1a804dc2c9a6397abc5c94bb870be806b437293c1b0f94b989e7f46ff94e7a8d62762b3146800a029ed85fc9a481e553fa350c4caa07db4d66b0c82a522763a407a496cede4a588f9f820bcd1f1b30bdb27085b3fc1c3c0db42e5e232ccc8fc7ea651d392ca8a1977b2f2c4491c44997a9d26ca83a927d9b4c4fa7dce4e9a0facc7bda9333dcfccd2fb92486c3b0b863d95e3084553e7a72acd32592ed6ddebdf47d704a3ec886f24bffb2f2b17f51e8e134898da8768434e3c89e8c94a86c4a9a1cda3b26a0e98e7958db4761b75303346bfbba7a6a778e7f6f2bf95d4924da1dd2609853e3c0d8f6708724a3fcbf5a54aea6a80d232f2975873da7bcf9cb98af2fdf39e10c0c5539e986ce3caa61bc155874c510a7ffcd3401e08966bd3adc112bb827a63a5be617616c1ac0c93e49c964ae1712c2517865cb221e711faf8174078b314ec373d152cc81c9571f99d987829f7b4931dba746ce9a100521024c63f8679e04856fa6d8b57838210ebc427d0e753d9efa0fd4a4e43891a9ba18329614a725c32382e4e0,packed 6 0xc171cfb16652451c1d486e34ce3e3000404acd438bd5e0c342b16b0cdab10e838464fcd0c77cfafef1c0477825e6ec2c3d95c87d806148f10b44e1d51ee5c3f105fa4f7dc115acd8a436009ba7a71e3176bf440d01361adfe88e4d1620d882d01fef5b9a57f25a0c9aa91e7c540a474588cb9dd79613f00c79345a0d2319d045887b5e07203b411a14f82a4b4afc7e58dbf64cc306be8225abc2822f8e11193b9105adfc4eab5abdb5fa92b85ae9ae79b5d8d1b4dc2788446f7abc2d00c9e8af81352e561d1f42c11fe334876ecdb090219b28a83979975d4bf2febdad7fc9d92b658b92d]
theorem XS:FBO X6 0 20:=Tz ot c10
lemma k19:KOk Bu Gu Pu [(32,shared2,[0x10a2e1d00e8e807274038ba01b1d00d4e806971401338a0095c50046e805c7402d3a0165c5002ce28015714009b920039c9001ae4800b7],78),(33,shared2,[0x3842870c3d4e14138f0a09a769960c38d08122cb0162cb2e087559c6204143081112db5960ece543c0191e00c4f0061747261e00a8f005278028bc0131e0094f00497b321063bd9908319ecc8418af66420c37],0),(66,shared2,packed 3 0x25e9f04b0f9d923601b08ee2117776ae40528a279d06fd266b9e0fd078f138832fa31d443ab6470f3224521cdce14560f30634f1c1a02a3cc087af68dccd95b07c2e9b1ee9e6e0a8a5df3efc1cae7e95c454f38af98ec4683c7b70f1c9f4f7449409e1aca635db135541396bb926cbd836d508147f3bf9c1b35fb1f584a56d8462ab04e62cf1670157b41c74a8f06415ffd4068af607e84a934abedcc9a914af8fd5d20aef2ae205fbb8c92bfc84b90786c54aede862ec3fd4e234f434bd3669ac16cb5baff1a2ce162c48133c8f458e8507da33cb2feeac697fe26d5363ec6fb95254535461c6b5c0099a29e134ed91bfa161854001aae8b158a7eca1bb4296c4f274cc5ddc84aefb1ab5e27befbd9e5727cae8594529f8caaa2e959c4688456b1daa7edf9c5e23da6b958af6c39abbbcd84d208aaeee676d16644fd096f123d999e330a4d1c2ab98dad027bc4741834af41f6012220adf076613b9bbdfe7d3910bc0c726593eba9ecea5861773f5c9482c3ac448ba03fd1aacf761575f2b5d0d583daa19817bae7f6b2261e01af97476b3e4bb11b1451ea30bd902a98fcbddb0fce24055a7cf12076fe13b2073d47f30127c2cb526505b2a763f2c505760421151935ef7674ed08829ff1c74043d0c7af4f3dc4c5ff08270013da3b6f8,131072),(355,shared2,packed 6 0x802fb283ea22b19f8166ea6750ab5fce9c0d46f43cc9104e7970f25803b292b5f2d851d6b9f5333fc121f5a68d202582b7b58e49fecda4922410859a9f5d1abaa9773ee00885fde57b2b16699d459c0870ebbbdd18e0d1d200e8ccd75b6fbbaf5f448cfda7302f4f4c37adff6594e770ec14cc0337c1349b6b3695d796a983942a7dbc9376456aedbdd599c074e50fd1f27196eaa12518cf2797be21c322453506d6200cebb5afa7600d4a532012e9,0),(227,shared2,[0xa1c30f5369960c38d08122cb30442ae45b04314c0cd090aa10c1b284364c8518b054218a6508c4354d430c194b4888161488c31830a7c2148ca988a31288c858c23094865223098944650d45c30e9330e348187081224b],3735552),(36,shared2,[0xe130605618c18290c021020a1b019436100ac370860984085058a116050141836a106204150c1b204314d420c04053054202e14480b0a02984a231815170c3a4c5ca3045722c3108a85730c5c8be11722c2382088c58202c4b852202d08052108c0908c611855c830c1330e348187081224b],0),(37,shared2,[0x81050d98302b0c60c148628419871a40c38409125804045720cd40a1c316530810a0b],0),(38,shared2,[0xc1815863060a431420cc38d2061c204892c2041436010d40a1c316530810a0b],66),(165,shared2,shared19,112)]:=⟨ou,by decide+kernel⟩
lemma k20:KOk Bv Gv Pv [(32,shared7,[0x4e9de18845b967042e2c2aad881aa6f4d0842d9b70391dc0e2770385c85958770351dc0d2770345dc0cc770329dc0c9740820919d020824574082090dc859387702d1dc0b27702c5dc0ac7702a9dc0a9740820899d020822574082088dd409c750269d40997150059c54015715004dd4c8e753235d4c8b7,0x19416c76505a9c842e962a0636395031a9ca818d2fc128e05d1d4702e4e8194707210bc59c1420b8d9c11ad31b9351c09e3a8e],4),(33,shared7,packed 0 0x3a9766a2ee9ee1e5a6b4fd17e8ceec1158ca455cf6848677aacdb13413bee16d71d07d76dfbc33be4f80d217aceb6f83e017bfb09b4c5686ed3c72cbc3a483a68a0166c66dd33eec32c6ddfc8119e94c2a49b7ce197b56a40164161b667c66ff363e31928cc15fc8491d99fa03362d2c433c397e967cbdafd064560bf4cfa77c225636006e838adf8ea5f900045f8374c1020c1b8957cdd62606e3eee78fe6b6eb505c924297d812f49215f8e99511928f1037429c6ee3f8dd0c7b44c414c7befdbff6475ece403feeb78a171808ce320151265c79836c7f8f5e8abe4e45e854b9cdf09e569d0c82167e5fd9e7d08ec9684b112543670dbf7f035440a3a56dad22293d0369a7bb435c8f9149dc69e2a1c9a83bd66ec3e751d4d3bb4ee45decd43dee459f5779d591e6dceabab391e2179fa07e54f3861090a82c9b82547d8098025f6651bedcf6e5ef7509c53a897a84bdbfa9f45d580b278c714dabd236ba739a8236a22bdc5a6c35b2b851a4f250e390a2b23ef026e68d0094f93fc60c125584dac6137abdeac56a4b0655adbd9cb62ef1939424e04a97193a10503bc6421f715a5267c36a508f9280e0341950250e5d588ea506318821e45f08c10d184ba3de3f9cd04f369045527d597269317f166228e733369628d47db9940e92a7076e1e78b71b91efeae40c82d9bdc2253f52878d3b70f815ffc6803660f21203b8aeb2371e0ad3c4c03204cb0c85103c79d6aafce1bf1c932518d68e6f4e7b6d842210ed95f8cf02723b21960ab52595e663cc89fb40fd9f09cfae0b332657b41aaf26b171ba0141112452e88ee11f022e5969d84513f0c8a97e89089aa53351522d26e4d9b7883155a58f65b75a5eb09b0f6efe4fe7417a20804958d91c92647fb17ad9e1b1d76ac6053a048fefef35ffd570dcd010d07cefb3296b363d0b9ee121bba3363a867c870639a76f88d0b6d033a8425ca16a7feb971faa8b78f8b470a52eecef97b49f1a84ce19efabe085b828dea8afccd06e9940adf85d6f293e73069b7bc0fb036ae9de9f508b4b5,0),(36,shared7,packed 7 0x7281b89cc3f58a21e9a13b25d42f6f5bf39916cd6a9e029646dda7b9ae0d18a0c71f53c67d0f13912db514811eac52ce5f2e031b803a17fe9bff2c54c59405e07403e341ebfaaf82ebd4025b6d558de3e0e12eaec238f8954824b7fdcbb58e8a3b875d05e69cdb783be5b6e25642b638ec33608e416557aeb75838543a2b241a3adf2fb04b7fae5294d0a23ab247723b4f05a9a0acb05d2879da81245137919298fb3780070e399e955eacce575a0b0fbd28ef57058ed609206b316959566325b0a770d2cb925972f5dc1cc0a808773e8426482a05aae555663efa30aabc5cfe3180423761b7c78e6ddfea6f116c79ecfa52ed4c3b187f2bfe89a91e82b645c467366294eba1c43f7e2d5c5219cc7349c9743d75fb7516eb7a70022c5b8fb837fed291ae96f140283812f1b674b01a7bd63d5ca7c55be0f30c7208f3c37d0c931c22342598a0078f4f0c2e955a2bfa05f2b684a23b899c00e22022aae237e35ec239cf4dbf7f3e5747b85e922fd4d42e3b400e78c82d9fe17ae266b4884e495dd3a276b1e107acbfedd60a113609feab67c9c2736dc9ba457d1a49479adf5b5f1e050908bec4398b6383d8155b0f38c40e66d1de3094d9e41f86e6c196592f3bc9628800bfffc2d5680d5cdcf786ee02b88c1d3bc2d8d2e68a74c5554cfe96a4764a95d281cfe4d1d43be2df154dfa4e77610cfa5d68f68784fdd226ffd651e56f0f74e13d6d7fd2a1f033e20d4476d7aeb2db56d0927ba9ee72d6c726e7affba445396f08f3263306103f06252ca5bf5905dff802e21e7b004521d9d479c8f8113dced80f770e3773417c467f65ff2d0cdca1a2c29566bdd9787b4fab8051599,0),(37,shared7,packed 7 0x14d1ede84e9d793c7832e51edeb18fdbd8755ae39f5de5b7d6eb126629ef22f8c94b787cc3e35316eebcb7932f8df609e309747d8553dbe928998675b691b55dadb73405afc8e737ad737776543ff7e062e36e847a8a7da507a0af7d25575f1664690253e416fd14b8fa8f0b6f362f93bd8835b4039e305531626b363e01b18e908618847cb01715f3b5573a84e0d13c61441320e2bd2916198011c788985508d7e660ae864fa780e9ee5cea03052bb035aeb9c8d7eb34e8e1a244538616d25fe6ef019cba025b335c1c2ce1e102cc5a49f9048428620d16b033c497f8c5d81d3ea9eb7adacd935f0dc04a6c353a865350194989eb144d98d373363b479d521a336580aea0fc6ad6e89ffad0d6efb18634e1dadcd5342e7eede,34)]:=⟨ov,by decide+kernel⟩
def Wn:=C Bv 2  shared7  2
def S10:=(O 1 4 [0,11] (O 2 4 [0,11] (O 4 4 [0,11] (O 8 4 [3,9] (O 32 4 [3,11] (O 64 4 [3,11] (N 33 [1,2,6,8,7] (O 9 5 [3,7,15] (O 34 5 [0,7,15] (O 36 5 [0,7,15] (O 65 5 [3,11,19] (N 66 [3] (J 0) (N 67 [3] (J 1) (N 82 [3] (J 2) (I 70 (J 3) (I 80 (J 4) (N 18 [3] (J 5) (N 3 [3] (J 6) (J 7)))))))))))) (N 35 [2,4,8,6,10] (N 69 [1] (J 8) (N 81 [1] (J 9) (I 80 (J 10) (I 67 (J 11) (J 12))))) (N 49 [1,2,6,8,7] (N 3 [3] (I 84 (J 13) (I 80 (J 14) (J 15))) (N 82 [3] (J 16) (N 10 [3] (J 17) (N 98 [3] (J 18) (J 19))))) (N 41 [1,2,6,8,7] (J 20) (J 21)))))))))))
abbrev t10:=LC Wn Gv Pv S10 0 0
set_option maxHeartbeats 800000 in
lemma c11:t10 0 12:=Tc ov [packed 7 0x216ff910f456f75cd86f1a4bcc2bff7d0507f8b82464f2c9fd57e90680b6f094353e2841d52a0e577f7f4ecf57276ab54c5b6ba42cfc331a0c78922867f875072ff2d358f5451ac6e9d63439606bc74956065685f1a84cc8d6ad2727010fd46a89a1fa14b7db0eb309c03fc9a15dd5011ff8783fdce3fa46a98d70edb37644d2751555760824a5d75f15aaf73d88dbeff9fb884b5be36edb86ff14412b5c99d6dc151c848191c22df8110f25d2fac67adcdd7f5a97c73e43a037b523c6fde6087cf210e684be695981f7c49e6abeda327c442a458ce1592b7bc5c07e99b61839eacc3215315a25ef6241d04226,packed 4 0xd375a3742028f8ba28229f08a42233a7345a21a4e8eb3cc8fe40202e8f3026c1474c8b99cab307c99885454c19e390cb2f52769c0ba0c16759ae9d39dfc7185266b5ed40685b02330ef1277748b299e5cdca96fbf8c3441e675f96063292cdacdcb5a8aebe16e0a043207947e8b0e8496856c6b983be9fd61a3ea14c00914268dc350149d9a748de5d274c62e5befbd798102597b3b32b33674ccfd201cbd4ca871aefc6f5c7ca1ea14f42694442ccc120883a6cbe5ed84a24eac8624df74148a32b4db4d2d6c53eab42fe93cb37a61e52f22bc09e4a447195ba10988cd23e0c2bd82475ced83060bdbb84389ef8a61857796eb1e71b79d0b6eeb7eec1dba96a75790b7f5c1144e8f5d1df5f10729e0805ccf68edfc43eb83feaf5f60695439005fcb5854f4b62e4d87a651816e7c9f4ab77845440700bb6a1a6efd48a1181bb4a94b2c66d4c5d77e97abf9ebe598c5c585a5a2440988740d8f9fa9e12a74220b0d76e3eb18763784623096102b0c24a309dbb5013bb0cc6943ca318e2c43cf6b8f1a8f92e7112b9750bbaf2f752d749629d2a9cd4549af7637177abfed202d32f499dcba6ea330e74e8aa75fd461cd4aea5,packed 4 0x6faa5d92f420b8603b19a069fa1ded75f8ebf46870c8828d13dc6e0b0231de950648699c99c1cf9894d232b138e10c3404fdc94605d7514bd665fba2579288cd349af6efc65afd982868f71218791fce868a659c9ee6a5c2261d5a6732a57a0f1292c6695378a52fb728133b5def48ce2183bf68002e1681dcf7d27cc6fb6a59383a481d115c4532d4c2d84a5b04a4848619cea64c91bd3a0b5a33a28ebbb87c51fe87c2be64418c8e7c0911b25135b86b2287694ba017ab5543cee7c3cedf6b0d4508ad00cd850c6a68e0c993100d7502a86576dd29d79663497f4dcfbe4b9e426365dafbaa79ccae23086bacf1cdac191584e3bda03c83837445bd2faa42e1986e532d74300801698c1e802085213222ae21205f4e31bfc3d504de26d9b7da3750b8ccddb4086e6f5bade971f56b26e6d4bbc42e069f39b0f98e2b3324e843e33c9dc959177f51a2f38b77bd8ff62f87ec442b993360df84228acbde21637fdb99e4e1b877dc77a563ea7fb19add499f964a397227f0c850ce387a037abee077e3b879a61e9bb306f4324f586a548a70f1943e6aa1421886df41e00c62191df55cfdc0681d92bb52ffa4ac97644f8d5fdf95639431ab43a06718f25b282a2ab6c566419bca66fd029bc59d7b118ecf52ebb9ce3e00ce769be574a3ebbce5a24c6713a9d796b5663cffba8083a61b4ec66c17e257d02985c5de7782977d0ba894e227643b4c8e9c28cd38b56c695a629e32f787449177e9b4466a3993e431a4b17e563da37cdc7d0e49c9e11d1a35c85d26880dfe32584530b07af8deb284826c83824a36d72254e53f56e8daba7cf2ca2708f51c7b305a04a39174cdfa3cf49a45ca52abc4b64cd768ea9c36dc30e52deff4541fd8730343e0ae05ce32c41d76bef68bb660f1848f0747971f511e280730b0d31d5431fec73a28350c0a9672da246ec433ac3a6f7c1028bf6f1e070ed5beb6110f1b5d034de30257cf329ce61c0858b413ed81199542306a1f90eddf59d262b20135f4d3d6c15d86649ebb7542814201e83fcf2e7de4f6a6ae65aa1a502999389086febddece5f29227c6455cde72bf7980345ff11c5ff2860943f0cf62f533d67f2e4d910c5a2674513a97e6930a6c1feec555c61392d95be23618953c3e7e9918ebf5e1682f7cae4f372a,packed 6 0x6700637e015059ba97d3a645e7877896211d7224a3e7cb88fedf43f9f99b3d992c86124285f6bbe035c77681cdb32f163b5e9f1f9f4df624462da7d7ba03f5ded8ffcdabcef3569df2a60d25621389f6491aab03c667d5a2ec41f518abb5920f59613a026c4237d9ff012c0e80a405eb570c8aa1a486f8750cbb77,packed 2 0x1049a561dd9a0dd9368862b4424c153c652946c6d78a311dc7fd4e522b02591d8bf791a446860f8afd4fb8f371139424f94287254cbc9a39823fa40bd35946d924e92626914effa21f01388fffeb62e7dd85589f9573820f00a9db0fa4f3339614ba4394b580bb8fc717bdfd836aa88437790d746528332ba36c66b3898ead5f3b6dd65060d1d77f67366ca73171e90de85f72a01dd58,packed 7 0x812c8458def9282f12aace7063089aa9d10a745c4224b0e6053e2779774b32e1944bc888d9783041d88a824b1c29044e79d8d194acc43d2117cc10ccf6f27434a709eb3c4e591d96d2b6a0f7196bfeb8349261a7e92ddf851a641a5c0d93556d500f635d4be40ab2539202ba2a73f823cc9504b584deb14914a818612f5c7eb7be2f361ee1b98d2ed10a558e0423de17ce40896322619a3d96e2df2788f3597a9062c265b4939c54189b626d17f8b103e3a81deb74ec86e525627247a542252af6d219dd3668084c74c65b7ee5e779ad79ae2dae3b9e090a355b6cb246f925454fa9842a9d8a277350029b8dec1d0a49967e84e78defc62abe97194c4a72dced134cbd303d040b30917d0116805ff60e1db6cdf5e4b74c77e9212d35148e67399bbd7ca434c56753dfd6250d19e5ce109b495bb13ddd1d88d2be3bbe55f728fcaed2958,packed 4 0xa71f7cddbf7c72bb75d94a5cc3ff427ee8eba5176cd6ccdf4c640b5881fa4b21dc7297a699bb061b75e1cc9fb26a74425016805fbfb209912030460bf8a2d9271e93f8ef45381401d21104ab87c1b536fb74b0a019978bf22910b706a8e0db29b340512c7f8c5a76ea87e4c75c9b64890a42236366b22ecaf06b4f6a2b3750b6752a5f53c5179d8508ddfdd4df6ed96eba343337d8bb3d8d22005c250b9f566ecbe213c672ac8c73127bb3f3bbdc13ed753a7daceb2119d6c8512ef6f910dedb2b2b8a4febc5bd5c407cce94e0136a457c6dba483955455a54cfd52539c31ded7384e39bdcb36ea6ee84f62b9f8a75d81951eb9e0872f5e0690c647863bff5d7978462b8738bf9259facf1af173f70dd9998f702fd40a2a25eba9d8391582ded2d17689016c4603457cfba4709024b155bf1e37b541c7b6b950f569444f2835ebb10b54a6f41dd451be3259eecd9ba5cfd94f60acb860aef96aa5cdd60e7e6cf6bedd0adb3f605d95a91d3c8a5fc6414dd7c83924756fc1128859f0484279,packed 2 0x205ab883ff01f3ba579e7c646fd7272b20bfba8d2da0abe1bd6c76a5575bff9c5876dfd82af473b8fbc7c59ad26b4f56d63af06b793907d0c527c1d9d9fbd3795d485f10ab3d1802015ca5c395c13be5addef262ada8700ff390dd2a035e6afb3085dff02a1cae0664cf9b5295abbb6e33aa1d61d61979c690e5e9108ba7ebb9d15db6e3261d396d6ba6f3518be9d9180db542a62e622a6f0029cfad33be92b7761d2dfe01aa8e45baee6fbaeeb11e3e75435025072c09ebc02277306b2c052c464da8da0724f20a6fcdda324cebcc97d46181bf496e04d692272db270a7c3eee4db48cffea059e9ed5f9d0b3435506325355e9cced302a8428798ff6a597d5b0f183207f29c9c8d3a5cbf5909f75ef5241d50c6045056b3c7d93e0a1d927704b897e4a82792dfb49db20a0d81b41624923d6dbb88da1bf025af48d12fdd10d7b5e3e8c4d40510bb2725e87435f4e68b9c8f8bbb0f5249056db6beeb3df19e76cb01f1d8c08419827e110654a5103c32d75706e91f804714aa53e69153fe6b62976d3d5f0deb5e84147286b66a5ffb4f66e389a62d7c21afd44edcc96a9b9201de82844d63ee10f6416f7ccc892d50e1f0bc56f22a73828145b6736ed662410f8faf0ebd8e31b0fad7b961699d1f819d3f588bb3cae13c34fcc339f8552e6f47bd1b27ee2a7fb888d67ac2b9c3570b949b07043246700840c867e8698355da14,packed 6 0xf23474442475c3a9ae8e433ac3dc8ef57c00ec8d736e124eddecf32a973721a34548d73b538a431cbf790b92a57305b58686ea18abab8bbc62cd8029d6fd56503a195abda211f9ad179d764b0d1dd57b5b679ffde153b52727bda0e56f4ef65d7351a7a1a89f13415733fdc175684889422fba36d886169bf36387a2ad23b1dc5fb6d2bea6aa4e5ed36c1ac7ef6b89039d0c4541c7908362635473904a2863b7339ac0bb1cc22f80862fc22e2409f6858fcb75459a9c29d098086b1369daacd0023cf79860c49f04f1fe51fd,packed 4 0x382447f6887fc26cb0021f3c2233028c06048a5b45dd312c226d70b476b76be24abd7fb6c6bd5bf326f33ff1ad5ddfd5e368f39e3d0184bf74df6025c4187c3c8ac1455d519239c54ddedd3586d3fe16da0e715458c4d15c3017b5789eb72c1abbab3648a571a71e85750c8869e8c9e767a86da4c3d24f950e026488e7ba8cbee8d55488deb59b1177094ab6ae883f9fb6adc28bcea72ada6d181676499340569348079eda442ead60b86b44cb72d12487d1005af273baf5b897bf738408c5abb4e38b7113d5b3560a1a526c9f61f42c5f5bb0fd48a7fac2ae362fa4801bde67a62314df9f496b852a596bed3f9315b7a9248a4ff9de5344e43ab87728d957ded3361adb2b13f875be96236f8df8fff218351733d66ca4bbe761ff9c3660e304480262187e9428092c3eaeecdc4ab3690f00c16f8745582c725adbca9d709060f61f2f21e6a198f90fd07170790e7cc41668f2ac324340dbe7a428ee1c143abaf48e4d6d6eede52e1caab2bea230bff7c2193181f1151a1e94e74e037a0cb64c96d0d85e0e10298ed4d5a4aa9b40a9998fcdbb0ab4f05902b0285e967240fc55a4e9f95efc87cbce42871ed24cd2b80c7793eb12566425d884f12ab5d7cd8cccaaf6964e5f739e7f184e381d8eb2706d1fd06adaafece723c8e031dc5d4b1a04fc34cbe6233bd3d57a7c226b1561ee7c575b9fef77b5a39c98850797bcc0d099d6bbf423d005261e264df16ba073a8f5ccef4b66dcbcb11954d7e47cdede2f975d809843841a648675ee694208042df1d9e9bf41df680f02b7812f4d0d2000223032426a4271829ac4ac9def7c944d928b959697fc1677c6db5cc6cc7e596ca30276c54e466877a742cfcadecfa34b51f13e97e55444bc37357ac7d9a8b5d3d37f453666f2c98f66d2019dbe42ca7286bdfafec49bef8646c2e481af84942f731adda83cf08d2b4a7ca67bf14f3b2af5d2946d513432b72863503a65f6d3f02bcd9bfd9be6d0a9f228b7fd5cf577b5ba2da0c895c06a5e2b2acfa2dd17a277af1138ff9bf02ff8013cbc6fdded5132c3bae8b94bf727ff9892cab04d4a747a0e79ac9813bcbbc349ebd4c6822f34fa7e0f4573e07bb7a81921f00ec5453b96021d65cee40a0fb9c1069c13edb4803d1110964472,packed 2 0x139cbf6c483bb2c39a46d1fc76c0b25a0db909cc1ca6f5bad6bf3521d627953c86cb83be79d12be1891aedfd60c4dd7c001470b8a5e9de5707a5374e0ad5e6e238f14f991432cb3baab72f702a5c4f400495a74484de78d3c0d1c07ffa46b7f612dfebc711bed4c00c414f5e2e63a67f021f5bc61af38108b5a417c01c700845ef7ab5070adbb85ddfb7d4a20,[0x69820344c589a145a70218ec3010a71096284513044158212c20ada71a60e61032068a20a88cb04558c2129603449580d119606461105603542c0431d2240429c425904068c2688e234819188610a80d449010c71291240431cf1c0425c52f3811477180893888b]]
set_option maxHeartbeats 800000 in
lemma c12:t10 12 21:=Tc ov [packed 4 0xc4ecf9bdc8e9df2a30b678998a61cab76b4a484f86d51b12fcd79d120c50a8268f50fb13b249b8c569b0bb7b64abe8566f22dbe4227060a66b71ec42269413e5418c8df1e4b4ac3badde4c97cf306beb29c70a68424a5a57caccb9280c63a8b5e9629d21effde90dbf234b6f45967f98a2184f182f112afa240fee070f86ea7dfd84d1e1239324834de092ecde3435a8cf0df87ec7aa473497dbfab1dbb9ad1b9a1d0166e08bd4ce8a1d7e0193926b39948bb81add719a1281c22ae96f471fdf936c8f9474e0f273e0b103cf1860331c476a84858614b287046a5b4f28b8578569c37799a3147dc4ed34ef85934a7281e6cad15aabbb397b91536045392c911d47a5184a08e019d5e663206c9ce21345bb7f663ecb3a0e5aad1914a7eaf502b472d21e9f8ede66be0f9488d2837ea540bf1c5595cdc339a10dc86bf9f9802c65188f29b6c962ffc1aae3772a09eb6749c92ef4cc0ab953735f0fdec8250d7d2555b6e6a637be3f5ecf9674d30799ce04bfd13c6b898dc84fc525b6114eab9e78e617fd886a86e26e9d8d987cd0926d42b267e8fc4e45a94ccc55f00e5ea4378f61602e33507a1e9147aefa021990a83b51b8e5598c2d3eb1f58ac2c11d0fc8f410facbbb683f13161b508782e9c33cc01f6d072fdcfb0ee3c441bf722de1e7b26c088b010554315eaf0dc3def12bf8d3ed9a2588266b3f5bad2349e2db54cf9b96978e0c4ec4de6c686d9bc0c5e453a3c3a6862ae91a7f6852fb490a03657b82f43a4cada25130234767db34c351f8ff9e2f686790499b70931f520d82d6ec11c316be8c9b2d776549e618aef62a886434eb74767455ee15a78636d925ee0ce65f0ea49a3969f131f0010087972603642257b67abca6c96f8540988399ceeb35b364054caa4695bbfad53b58b84bbe11691bc4599f36a42071b844f31dfafdda7932c4d12e525391bc1dafc95ba5ba5350f87c792556687a2315091c86e0c607f9246460e3404cfd0a37f8ee4445d59323f2c81479e9fbc62affca592b03b15ef7c55b61823904fe0392e199e91de2a4254fa2443bbf20b5bfcf77989907542f6bb88e6a9611833e8091934f794a27676836b74f077a84324b0c361568745bc3ea2925c99d17fc528754b8304d813843cdd09dd840f4bad61a4e55418c797fadc14df8f9ec1cb6526ef625a5461335de3e263971dab11f235204cc32231aaf9abdcfb78d24fac08f9d9c3aa047bcf0c6158877f1b857e540097bc74dc6ea327c6c6054b08d7adf71948d5ebb5c8b53f39647c49a6b5efb0d80cc4816c608cc4b5876fa632d20fe14b0cf58,packed 4 0x187b097cc325131af52b6c813fd078523354be7c455008cf2ba2b50ecd4561234c6cd422894e190aff92523cc8b0ef594361c2cb5c38120458aa29b8e7e52fd79d0e4391e9dd4230bd1cb3601ea71baef43863f9616e9e3b12a290593b2737a3107fce1c49e76402dbbac8c79750ff55d55d07f3fd1c4ee5480d7cf552dd25fc55b15d2cb6d50942afe9da13e9929958037a01ba2bbf67c5fb71256d78c5f4ab8fb0b2804ca95c1de94bd8a66c7b9f1d26529a241db46dfed9a06d591b9037106650f9e6d342d1b09fd278834517b813e6538d514946a1cff530c0b636e5f5bd8b4ab67cd1ae7443bcd449f631675b331f421697fe26d7cf6294382635c30b6c2d,packed 4 0x504bab03a014a6b5d5ff4e7a2f141b2283415482b806b042bf9c39116ee1ed7fe568e0148fa82c3bc573a66cc8026afa8bb2fd0bfbaf64054a35ec6b8d8cf3a8c9aa6ca492e754609bdf82a1329cf02303cadc57de3fb44b2a58e5ba6cb8b92d7604c006bbacc0c5f02b248d90a0584772a,packed 4 0xc16a46d771889e3cdec7aa7d57c96a908ae1e1614acd0079bd778117ccc0dd16e94ac85af1f78e94fa9c3159055275b5c91f37b97f75e9fdfecf317ad42141262a378190ddcf0f5bf082651ca929935bbfceea633315109369ca239d5138489a6c70e57f42e22952732ada491bd28c56653f5546c5d29f6913a55b62c7c2a3280161331a31a15c5e2d0a1280e6b175d49f6f0b8cbb7e2e20ad635be22b66da616171bed85182e09cb6d9985797ad639f2662dbea2cdd866332aab38a99a34ea87199db339f2e1f27bf54f654913f8323284be6fd1d3b09782be80344bc9c147c2b07ec9c745a7a56fc68ff65523d3df6eed85ff1b4f434ab19a6f0486b70052072554a24d6771c15c9df779db83447486e3a259311ac454491feccd4d5d15d9980afa0790aa819b32527bb5e1d9ca10106387600b25bbc6bc50bbbb92216b2742ad1aac230bd7879f13f1b3ceebc7dd9eb3ad7994a069b6e2a2050a55e0dce6f3449d54cf55f9afb6a134830801ac2ae3f69c70b23d9de9a44406bfb2d6309c11691c5072f73a0b5caecccd0ddd639e1778c2511d4787b0c2fdfe421bc416231945dc0c237455beb0438445a5c44d02445bf4dbcb2a6d1440c4664026e973f940ead67f1727a958ff6cf92cf05a1c48097826ba93e2230cdfeaa829a82df7ab4c35efb2121abf18e8783cbae5181008445341afc4db2c14475169fa41c57a6e1075f1387df4b62a674be0a4d9bcc9c3df7b42233c3e2122a2adfed98d6f20c711053ec9a33d88788ee9944bb8e0f3ecdfed395dd2999bec95479c2bac44f619912b86574e4844ed0a1a3028880ee5ae33cec440b4d83c6cd69c52f702270294f233f4077d1de952a79b5769b6876d32675606cb58094c3b183d51d600c106d9e682bcd32cf6682714194ac1eb0340e3a381102709be3d4bb991b1f465d0b9357f8ca619b56a0958e5d4b7fa141b90b5fa7185f402a55fbfbb0350f1c5959d58a221a1eba7bd8d42a224f4841df1593f47b59413da25a4c14eb6bd4cac7741a18d0716e1cde2f573e37e0b9ed29754f92a0bb5ba085813885be7cd4f3fa4782f45b97ad58f7d700006854f00c5b632f6cbf67827dbd373f58415f155ea651d24ae939a61ce9f9989b1a0a515b3b7dc3e84c9033aff1d428f417afe9429e1283e6aee706595a0164dc4598b76e34c79c13fa2f0e65a989124da52336f96a364cca2fc0c4152c45f853484d4cc153ce16cc043718acae63e401e21c6bf78527f8809b15609c4573f48234c8345660f9e54bf98e696747a4cc3d25a02a5e8684d00e68a1a856bb5ba6243d2dfc5fbcd39,packed 4 0x1610bbef64ecdd4412538fc133cdcaf6c75c002e5a3877fcb61f8a3d04b054032380e904ccc3c8b4140d11b2a4bbbf54afd5b0cb34cf7b76f06d8cfbc92e2b0ebc1da4116609d04a51d2a7ae39635b76f3d9c3bb2f0d84ac94f1b52119164d5fd5dd36680462ef591c3c6957046933b7a21405a55a5b1bdefe3c9334aef98ae391d5031923dde41f5b88de05ed12cac51dc8bccdf0f8b7c8e1fae288ad280c74e2faebe51ecdb8c7550d0982a5f7f19a05a4db868be2d3022acbea705323941e4f8dcd128ed3f7f1a4264d59045f048210b2add0c1375c5a8198183fe3bac0256e6e543bfdddb168f43befed71ef00600331d02c921f430fb3ae4e8e254a6e9375460d6ee63086acf1183b031ae38b1c490c4f7d8ad8a9dc34fe5a592195998cc13ddfeda848e09f9055aef175cb997eb8a5f22b7ab86fe1052e638d3c728e9dfefca09525f29ce1847dd1fa63b12d1134c67b81869a05b8eee545f6b00e8d73c5f7f1c54ec9619e8ee7cf27e1c692e1,packed 4 0xfda28575f5edcd1762487d304622d37ba0a7769d60c5ea8ba7c0ee1804e89e68912330813adfe1ef22aafa0dee7f142c47ada836e0aaa76c0381a7d2bad9c6fcc5f90abf4fffb6a293ccef2817cd661074a253159424d7d586babde04364d6688e0bb90b939a9b19b86e8355cdc7480d8be89518848c508bfd59210cf4b33270a280cbda7bafa0ddbddd1a2603a24f7db7730ff2bddb1682f5d1b042113753050b40a839993d1cdd25d534680165ec58bbde2a204ac425e76a4bff5251b18c5b942052e1e275520bb3cd4f8e46dcd22b8e3688e896eaa,packed 2 0xae1506e4594b7ccb51012edfd83a88369ea2df6727ab545532291c92bc52a56f86de1dd6b0933bb56cabb1afee1d72597bf247d1292b063eaa9fcdcec386fbfc85d9a2a0bd42c18b0643388259b8089a92bfa0f186bba8424ecfafeb1194f2251b4a97fe9194fec70c88c555b2479584aa6f03bf61b354e65ce579a79368b37a47d4024a3d3d4da821f44bda1921f207d957172fe27d0e93037b233437fec43597fdf3cc2dd4435190482638c0ab0ea4918cf1ef87062ce35219cb2fba1cf42c58cf6e0b1805949ea6f62d6bc6d8,packed 2 0x6752f3204b35d122305676fd01039d862aaefdbedb0c90c87cd7ab7e552a0fad81b064b1021da1705ccf5ef4427d0ea7f2efe2fd027a3cda7fbb5f7b62f0f3f6400cb98cf04529f8a1c75d5b23081a3bdab2cdae858ca9c61b5af0344884f1d002e5bee816589a0bfdb832f439e431061edbdbe751fc42bc1112fcfca0154f336e6bdea0f2f7cb094497958322fcba4d33df73ba04b162f7bb0d829700be78eccbd95540eabd70eaa6c7d7138087d6d2e9c8d0939164802158202c00a7a881ed0256436a85d86bbeddbbfc631df64463cf8ca4a582144d39fe773fdf943dd34a531bf29623885cefe618f20ac8106a02c2695dad131485bbdf62a414dba9ac70bffd3aabbe89a0833903ff50611d07ede85485ac1c8eb029afbe9a536bf9139932a2c6ca9b84157362d8e6cb967d608c19f7615fa7de69b2be125ee3b7dde2f8c41eaf12ddc3865b6e57826d5a4820bc3fdb64d15eb6473536f92a2622187d3110b3f2542a45bad7cb4883a001276f13bb24c9daae6b6067d60eb791d5cc61ebb013eecd1adab09652a6a29ab6327e0a47a2653ac83f9aef72bcb2d3cfe60d37bb46ad0523dd5e7c969e3bf7aa467ac715ecf672423bd2762bb6082d60e0540f6e92e62f08219b3266082333f84903979352348f4c477f4bb613f3be41c7415e11197f312cff1a1635bae15c9b051ea9c22cd6d1ab4c85e66aea127367570a4c1c03610ed9130c41d119f4a7f1fd46a4ab74a97fb7258026d092f67147d00272ed4c900b26e2c59bf0a753c0173b3cca23a4047734402f69e0217524e77c30aca34d4f449ff99fa017dd113a46141fc17d3d9bf0ac8da67d4cf84b4e6062d23899f805eaec08f249cb52c702b968405e5f1b1cecc840ed808970c6bb518d37a75a331e91780fcd27edbbb5b669dc323de654348ae829b992227c23c00d3a92431c9bd43cd7e18fbc76f186ee3d0c49e2,packed 6 0x1caabd1231b155f85bd92ff2a9fd1f99c3db0d33c699e8bce6b65da098bf4bedee94d48f9cac0dbb294eea486eb033c30940206ec73d0bb19319519eb4065b3ea3c5fe2d3f13200cc1a47ac00653969d074a736c149122c3d65b332ee9a8884552653776524c48b1397e27730b91bbb037d4d208be2a728ce85fa3603ca7c1105b2a6e17217f106d0da62ed30ee0409e27a45e6e86162cda9efb6232f069cc082f897a5656a293598b1ad3cc8b283902c5610059b4c26f9c929af28f6e2e109a32c9ae46ef00116f10d29f0830dd00f9bf9f2046a9c0f7941ff7c838dda56d1208933e02443f94f1fc76daf36c592211602bb1e11b5f9604db2ceb88745e4217c2cd36781953572fc00a59f953a7e60ad18e6be95f5d3b5b43d41b7f3a7570527088f84b1112960d36ee3929b93c104bc24c3f4d9550595877ae08c168406cbc0121da34ccce779f14a199170e5e4e3d19cf50c1012e6b3e76f699fe67a976cfb7ccb79e133f89027340683d2ffe75f7c9f4e48722e7b2d8ccaa0d7fda39f99e573dd9613529105926767ce99d5ec81debe52b8825d3de375d00b2892fe72308b2b6ed1b29545fa4132ad791d0e2be0b4715baeeb10ee9083b7464e137702600630393f89b327a0d5ec8f634893b339d608e8f6da61d4433db1b32ba6f6d7afeaaaeed53e31cedce26e7bd8889b9929f9f5c19c337c0e43463dea5bda178543a36c91de5dd08642c06556c6f92586d1dfbf2f19b22f115c049b10dc57fb0d808bf5956cf35ed11de1298e30fa787340b35d8d73578bbbab4a1a677934bdf8af3eb32c15021a30c2d212b5935468f0f384856dd29eaf4f7392be6bd55e6ead49bf904336f3d69388c785bd6eed5c3f156b83e4cbd11428621363e97c7c1f793db00e9ec2fdc7751bc3ae8a0]
lemma c13:t10 21 22:=Tc ov [packed 6 0x1ab6021b81397f8c9f9a61ec32195c05d2c98d51b85c4567af3d45508fef0c750e5adc5fe4185f918c21944e5156b1651d02663e2cf9991878396a59f5867efb639e0923c0f6118565c822c8f13e5b103e639d848e130ffd67c25994d5e584b6c9f2c14fef1dc6a6ad862177393c506231fdfa52b216032a9ce06ed6b5771a0f44a59dadb4ca09498194eced7ca0fef721809f05fa5c7152d84c3737fae99bd14498d0077c36cb90f220e15be3ec95562e5f99d595b4563a55ea00c631db9f187d3c6dbab6d8efc66e6439c7161a8c7aa5c0a9e863f993971c6f0405ad4357b3d21c2dab5e150684ea4fba4260ccb6fbdc0b9e3d0e7e7cd1921308361b87a35febd9bd5dc35010d663b512ec7416945f625df5ab5ac3019f35bdc6fa4263d75bb39d546163a1bef09f472962e447b91e458a916073b0ff7a14d55a022a125d7e9b7ff40b26e9688b09c47314019ca24a21714060d7d11372ecfeab250821b0c2d5d6fef4da7294fb131cc4fb6ffc1ec2ed8655084b664b55d5ab2d32f8ecaf1b4443942a34643ee1a670d0614e0cecb0a80a5180bc4c50f2bb972065e909adb278d5903981c5ee81e57d7c513ef6b6f7a5c0901b8323c1e83d140b38edb009c32cc57e3f0d37bd873e59d454542c4355778e75c45cd441fc759c42e53a4ab2ed8f91c023aa705e3764b7679fd3a434d47135355a2a3bcab6e0f96ece169c1df3df6f93ee12518783184146d3b0f6e58f46df07f8c0ab87bed3c224753c3072efccdb2014a022b258fa080ffe4257708d35d305a6dfbdfaf9e1e70903e1dc12f77cf739567e21cc8d92166da21eb5bf805896d4323e016ef0a838f7c7dc1a653ad33a9385b102eb66df3a4ce877fd9adb298ad89fb09e944cb06bd0a1eb11389611250a1738b49306d1364561b883d4b6494155ac8e6063967012a5d6b875d03bc1f590dd483538539cd2de8be4368c11f626152a55a928390f76b6130da43fd532255abe6cf7a76d736bf1b5434c8437b7183070c5edf9c7f990b03ad91cb6f4fa59db414ebf3862e549043da19708dc544c21f86ced296eeeff4baefe10e38a2c821eded88cf790e2e074f6e197da224a31981882453b517bdfe2e11ffc7b4d3b7ba04f3f3e8d4e01496fad25bfc1c8faae6bfcb7a6147a787b3b4bffd520ca43956445a7f6885ac75d6a7e4a85e115f9e6a36ab3d189b3dda880eb781c3544f7e8ebd527006cead81e8cca57864c3b0366e51537a36fef29b599c21215a78cef432ec74df58071a7ea24d5039cf7d3462ac296f849678995ba34456d71c5a93a486e40c97ec6dfff32caccaea257eb31fff]
theorem Z0i:FBO Wn 0 0:=Tz ov (Tm (Tm c11 c12) c13)
def Wo:=C Bv 3  shared7  11
def S11:=(N 33 [1,2,6,8,7] (N 66 [3] (J 0) (N 67 [3] (J 1) (N 82 [3] (J 2) (I 65 (J 3) (J 4))))) (N 35 [2,4,8,6,10] (J 5) (N 49 [1,2,6,8,7] (J 6) (J 7))))
abbrev t11:=LC Wo Gv Pv S11 0 0
lemma c14:t11 0 8:=Tc ov [[0x1064d062c06c04b0255081ae0c1230324882588c02b2015a09198406942488c3068c8056832683163120919c482868246512a26884a094c206862148320a8a24880d88c18309203642128493082a03452a880d304a2504c14880d3880d504c18884918c08b],packed 7 0x6cbe6ef207f2ad95e1312326222cf05e787a33bf3faa9e344a5db490f28216a6bdd026fe1b29eb5d1e355c3188170bdd848be8b651105c7d7015c3487789a44d612aa7de7a4c8188f296bfdfeff635f20b309fa5c4ab5a5db10970ecd2d54c1443a80ccc9130e3a52f4bdcdd2a34fa,packed 7 0x52874c5d086cabb974042962908b8f0b72ced0cfe229aa25b32875470a1d95a94304d0e77f9409a52bd9dfbb95013a1665b11c8dcd19d52f7235267be059a4ee7fd861cc74d59de1e31dd5d3ce4443969ccfc05d0b4a28bbf879ba2e66371f8a22d2fba2fc5b24336842a3365d8a191f16ee973e715b561d0d83d2ec1c007c547864076a50b69bf499633b8e1bd8c8b019e3f7aa7ee173bfaf620a9a77d4695c4e81e031d8996f29c4bd28138d07571fe28615e,[0x191b0c8d84ac11826c4c36266104a3626450d898640c8c222999338248a826088a30991303248819448c2626c0c81960922634c4888aa0889608c2606c0692222a8203582309853142035120c922224c268862034521913289893],packed 2 0x14978cd30fa8602ff24fd29d081841a9dbed1de18dd53753f1a6f4618ac3675a166ccb3112eded075d31aa8e300b8f86fa20b3a8410e7a4be6c69ad3b7b13b9cafae22c37abf1619cbae7dbbd4ea6205ab2fd3e60743915212ba71238893679047e21008eaec737dadfcdd265a88a6d356de388cf36f3ad3b52f4d02cbcbeb764534eb3826f39c4a48f593e04531a140115ac1a7d5dddf80061aad65b185337c0e8bed5d63f945d46a39598f581648df34324e6ecd0a73eec870cc68d1fbcb82d01d764cdce188da6169c8729e7bef16ddb3e04feef2010abc0ca9734e198b67a6383e6681080e0d0bd4b7075781029b932a10050594f041be1313b6ff272b2134c546c01ce38529853d79907b2fdcfb0ecb323142107d41082eb98e1162f1edebed14b712bad28c4bb40c5416eac66e2ea83ac14a0dc89cda268f567c391e8ae777f7a464899a1249616c8efd6b396182cce97fbf8ebd5a8fa2e53741f1fd5a346a4f009421a2534ca2e1ae0e04c8d248acee8882ec07e0f9bbdda812a2b83a0fa26066f52162ca874d3993a2b0201f2a0fdf44d05eca3c6077b21437b5d03aac1162888c52899d41036365627c3bce02ed4381237be71054b1f59bef2effafca7eb2b41df2ff6f0682c909fdafe66c28f61973a8d65361fefb9e1a3d7fe2479dbd5355421342ad10fa51d90e8eba703977d22401d1809ff7c189dd270c7df1bea821bf3781416db05e7723b2b47f3d7473c18573e586dfb863be6ab9fe48860b8043f2acae32df496a066274006a3a7d390b0b21c68c28bcad6f8be80954e65b17f3dedc0218f7a7a96e215172fef6c0dc2a9d010d8f7ea57e4ee6f97793c7a61e6d765c9cbaae59e3d1309cca1da03056bb2a81b03e0b3961b03f978bb89636edffce3103c37c052f65d2dbf2a747f4217b82a8aae60184a8b75df6284ccb8670500f990b2c3765cbcf54b4ea82f997fa4acf382add55acdfdfd6445c2f83bfb26ca6b069a6f92196c14b3a16baca72103d226e9786b3cf475e10269bf5d810c9b164204e913245995f583cec1db53879d20e68aef52d7b72f3b77e799b0b60b2fced5ab48c8f23894a85cd4d29bf77bf0ed388092529dd43f,packed 7 0x1297e4c9b5e76b88d88f592c51fa407e7ad6bbfff5b54205cc0d4cbeb8a2284f52212b63a1bf3d0fb5fd7fee2be88312a047fa652f1b840c786321eb4a1531a15dc9fb27e8b954c5b9070d6312f46679543d2646f89271fde3300728fc16e9bbfa026c66f4a84dd409673766b0561c408b9b8a8236ddf3d0f4abff2f218ced1c0036335048626c6b388df868289e22be0db241e6af2eae728ea28ac65e5f397403f2ad77dc01e883a6c0f343ff8ac2aed0536f9f9d0af828ea22ddb0712a94e31021fb33ca60fe8ff0db0fbe4c62bb839336b01a2df3cc97b9a4b45f2fd42563fb4ce4f75f16b120c31b8779be56739eb0b265d71caaacc5ae6a73382a6ce94420b2e280915683700de2feb7c149b57eecb7fef747db5487f263064a483b37ee70b6b4adee43ffc90ecfa4eaef8afc50bf0d3fa9419aeca741a4e19b5333b49d70cafa2187e56b44db32db1b9a5c00fd83a,packed 2 0x10dbf406748aefdc3e63522419d47ac0125296f72283030d706537eb85ac6bb47ae4b920e9adb281c5474f3f571983879ec3e658d0fcd7e9311df922d8cfef8ddb47ec8c9ce9832bcfafdad0ce1c3a64a40c8af4eced74a4447f360ff3f2f4d428f092e5e521c05d965cf70f94fbf8a766b6bf44b80ef6cc326ba5b04c36ac5d2b49a782a9b4d94aa15f35121b3f331b0ce8040603cc2ac72ffef822d1dd9eee4eb1643323e333e1b4bb34b42c9f66a63c943c64e63563e4ef756f8f4c84e24b54ec5a894aafe018312aa1b9a9ac1d0f3f1ce3deca21c16bdaf8946c091816354ade36115864b3bd368e8f19b636746816576f9ee59144d403be4d9c4623dd46e32cdeb378fc9b26cfad675f24de033a8347f83df5c5314878ad31d9c2e10a60929137e3eec95ab60fbb4a67bc6dc8a8b9708a41ba1f76e199ed60be5893c403a6e9ddcf25e3d9d963aad7ea1e8f2e16859aa37e3e9a0c255c2aaca8905dd30095b3250c0193c27bbdfc6702e95add4e35b5d3f24284b33575ae40d0688f2689844d43f4bfd22dabdedfa96ee34726521faa8716e81587fb44db1622e49626dff630443cf1e7f3e93e478fc820c2f1529ca4ba9d08e45551e833f3314ab22a592d8db612094c348bd788052ccacd72944e5653e219e321fc00bd21dcedb5a6ea7ce6bd205eebfe6171c0c17ef90513781827d896e15819bf7061f4a1133cb1411b6196b5b9d5c68ce9a6fd09ae05d2df74ee362899444432a1a8540a92fa4a6a467eb599b4d0bb3247eb0fe42d291b6527cd0499c5459fe63d9f69729867e75e688103ef03f5e41d9465def26066f74c1f165be175cc3604e3dd0e5d619c288c6127d2d642cc145374e3fc86404147a65061bdcbd2e19d2ae42473dddfd500e82167e5f56653b1f0691e2d6130e1e8c159f54c741222ed98435be7eb,packed 7 0x24a176306dcbb0232b41f2edc29d5edd0c56a0c9bc3cc93f0175d43715d76fd7fc5629d4666794bbcb25174b11a63df6ab8c1803c96ba2e4da893c85c975932aa75abb8903af9ea8fdb120f1bcd64d6ec27b8ae0151f82604b8745550984a99b6f16e5bcf6dba138ed6c16217a9dd7b766fa359eb763f7f59fc0abf13a89bd56bd65e8a9a26851e3ae29eea0da51e35097d04a1ccdf671e85be3c6b3bd0e60a8fb2a7fe58b2fab8a00a226f3146e00c453338fb0dc3811c3a6c7897b647d6310e363248e3fec2c3cd91344c7f974ccb8d51e65a3934d835c990384488563cf74f5ff226481de109b63c46e145ebb1ee238db13a4e6b1872edbd7383aa4361ba53bbabbd21095c41e6b2e2aaa55d0a10eeb576b903b4f1797ea8ad7f3ef812aed8ce8c5ce877100142525544f2ab1a6e96874f2e63502b0db6a6f0dac906bdb15d9faa9ad21609f973e967f25317183018baef428013beaa1cf166141e197cfb3786ed99c1b7e9aaba303dbfd0283bc6aa09d98235772171989e8990165f9a5af95fa1b845c75c5adbb50ea7e0f4b13fb0f9b49a03c13847bd761fde1c93100bab3960251fb599c0838d9fa4e312ffe433a304c3dbd1719d506fee39e1934b7796a74684337e0b9a1daf67d86db0a773b36f3c38b6aff3f909cc54a8ad8a23a9f85362890bf015910272471939b164b4d6c377ea3a02842f1d2d363e6395cfb39df3343bb5a66691e6ba743dc9e5606d12d8b9fbb89ffe7e098005a2e4495f63bb023d0bf56d49d41141427cf969733e4cfaf0a8a08a4c32bf1b30db47c18c1d4cc87660e5d4df3330d640de4d02d5ef115c8997763682b6f2a67898600695ff3c9afc0a863cc8925271b67e282be02add0ed7aea431b412cff7c79cac2a80f3fe451b61e57207fc331f0a91630ba618174722a083bd79aca91ef2811ff81aea1f2b78c80c56b746410a64233b2c9c85d68727c68ea8c91773584b16b6980262141702c8ab1d7d6eb5f410ec7d7b7ce553c800a5a7e8b25984b7ec4c7864f382492b4618905cb2c1159df5247962cc0f51696b8aba7c3f302fa2d9b808cdf446bf7bed63ee1b46d2de94b8afd0257d587f413ee3cb4c990e20b64a27b633a7e90965f31575e18d8501310bd7432362be121fa876872112c95344e1b339974601ea28e8d74e0e1f09b2c235ac1f0f39e2e51d209e40b2c1624f79995d0686754e7d642a2a225d2339a41afedcdccacab6cf6a14200ca5d9b64ccee87599500eb33dc6e569cc5ebb9]
theorem Z0j:FBO Wo 0 0:=Tz ov c14
def Yr:=C Bv 3  shared7  7
def S12:=(N 33 [1,2,6,8,7] (N 66 [3] (J 0) (N 67 [3] (J 1) (J 2))) (N 49 [1,2,6,8,7] (J 3) (J 4)))
abbrev t12:=LC Yr Gv Pv S12 0 19
lemma c15:t12 0 5:=Tc ov [[0x402b4193418b18480565105212b82308a3048c0a92230c1a3032036420a80d308a203522185388c08b01a034c2c880d1482aa880d0c9a2034a21892288c183],[0x542911291324c502a44944448a3c101a6902a488a24501a48912289840a942488c228924248194482a054a203452c8806e052203462c104a2482590832148190a815124a20672230462064611252341],packed 7 0x3763e1932b05b4ba0ec945b50740e9d170eb6f0f65e0a0ded4b133e53d8052e6b6c4e6eae9fc144a85e9f70497ca52e7fbe935f269f3ecc7fdb642a2843b06ad1b77a472ba65b3b7cef8758ed3d48fc59ac5acd894c8d742539df0d09b4cc4010bd5c45e0853f72678d576d3b0235672de5c4138abb8d43ed2cf0379d213caae96307fdab5fa20200fb42c259c036082935c6c53c2d84993ec7acc01fb135d33b5103902c73a3a027bc6561946d4d3e573766b2f3a1b3a68327751cc17e58e8ccf5f610968fbde340821d5cb58deb53a8ee33123e33dcac6634112d5c0462ac64d8f32729e663047e5af5437915346fb60bb09125ddb066d1bd0b05e765fc50d729cba12ec0e9bf4998ece2a57304cad083764af5f5808f08bf55271bd8bc5f9ab20055fd76b357e6b86f43f96501f40af2c29cbe1d5f43d69c031cf7a1b5d65f4af82cf09585eb38e4b4c48b327f3a3326e57e169e48385c36d50a77a259e55f57663fa7d3e4ec52990b23f570aa6270479a484d70ec0b9b3acbc081fcda3b98d913c769a34ce3947d684594c1992c7a395f95c9a4f73bd1cbf17c42f0b60c307ffb25c4eb45bea319976dc76e6938b38e84659cda6bcf48abb1ba0289ad0d85ba2449b0b47e550f3e6b1fdab2e59815e6739310f0b55cc54893d29fbaad84221634f8eff5ff27dfa7e5070dcda3c7ad5c246bebb130564c31a0b784c38b5f32608311bed6fcff3e36c9150a0c5aeb5692faf5b13f04f1e0c44fb2173aac684be079ce31cf8626c67573cac045a7ed9a77b30fa9006d754dd5f34c5073a71baf5b6504a9165ba1ba16e3d91a0bca8da6876cec559eb865691901d91a9aefb4795ba2fd12916b0e54807d4f5093e80b38ec868f21ce8fb2c44da6aaca35906e4045984607b7d9f53dce0d907b053ef7a74a3234f568568dee1a9267dc6d1c24dd2e92fce3082c1c822f65d877663d9ebf96d923cbaf1665a351fe7adb6b12e41cb6a45413b6c7ec75dd8c8b600c4391509ff07cb0e6c3fc67d2461b32aeef63f5a4730e2fbc92f081926806b197f83920dda597fd77a2913a6dfb34747a698173330b2953f8abefdfa489da6530281ba05f195e28f8560,packed 7 0x74fb635b0d4dc2523d094af76b7936da0d5f91564fa488f295f63c3df09dbf903da6d7df16c1ec78e754690b114582ac3743a80ff711fdfb317c0bc0bd185d6070cb18df040344e600a747a0618461af6c0ebc805852b8330b0866ef270c15e3be09cc93ce8a70232d6c350681826afb22e869941a87222523f51f925d22f4ce34606c7292a280830b1b9867edf17ec3c0d8b2957620708886ec166c3bde35e9bc97b5e8372aef85491346b7cd05deccc14233a1e4ab7a548f90586a23be965072908c18ea296e2c7d3b3e92d624cafe85c5680e3fe2b7c2d5aa4a66413127a55668410fb405a826ffe5e077fdb76da007e0dd0869867bde02206376afd451d8920afe1a73dd4542dd9a4af8fd7ff6966c02631d1b05b2899155c07361a67a5ecb258d8a655312e78cda6eb294ee88fd15883671d7e0f478748d22867d3b170b9319fb7b988bf21b60b627485286896634b30f251cbc2707e21254bc49f0b591296f2d42a15802e51251dbe4cdb797fef11b11e74b9b29efb030e73124a1640441f02382ed25c731ebb66e0bb5bceef83652c999178cff0265b00a2247369636e94eeda7828564162c1bb305800eabb2aefb7cc2b5ebca8e07586ad098ff6195b6bd444462225eb8023cbb03edb255ae71c7bb739e02b086a20319a612dbd7a76397450695fd79c29a2eafd5161ea3a3a896d0c3f22bbe453bc6ea7be41e12f68de734f9d2944be61bb0ac11515e57339ef0f80d9b72271291d39791f5c8664c00cd96204f4fe53d58484796eeb6326eb216d5feee5c023e3313b8df2ebe910e9c99bea15340bcc22045afba9e8a1b257225f2b03a47991d7d14e9b14eed85eb1aba5ca92d,packed 7 0x33b79fd4743612483f0b8e81f7561820bba353ec7e65ead759cc8e34814087ce9b33ea759ee12c0ed4b7050d756ca34d891e19cb7f4ebed42a6203e69f5a1f8801903b481401ad23ac04835f84272cf4bf18248a959c16daebbb3cff145cb7f100becb2db62e748ef76aa1d4117726e55ef7e6d882471a68591b761074640627134cf8bd7612e48da8de2901ae554bb736110920b012fb4f6a9455691bfc0f54c6d774a48da6750ca7ef05206de438acebb6ffdd5e27dd3e699e45c07b4dfc2ca80930ac866ec692c29973f74de73552bf273641b74b4a3fd7948ae23a6bd0ca1e1d6979017900fef4b13c141c483eb42b53836db8c7951d0d6c3a59728e021c2f10c7608227ecd4992858ca26dad5176954f738ad75473cc9929c34b4655c2a129001016e62389991237032515dc951922c7ae0fd3cfc79d77c3bcdd6ed7c360b9ff553622edc6e84329256d99c48e7f2be93f3e439a1ba1c87fe377c86e3d7d05e1c0dc2c2f546626f456b384e76346af0d9ff864767c661fb7188079960de3c4d08367e3e7f1e10200579af874f1d89a24b1e6b7f4fb9817a98f178896539cebeb7da231b8b6f0ecbae72ba78b415e0df169d50b91f06d08c2384671a5334e031eadfeeb64a856e0bc3b7ba4cc250df3d012e281fa1b1b771e1c63c458ffa4d4c53e9ad70aad4f6bf339f67cc2c74feda2adb127de3ee1c429459b54f8809917ba2c3ae3eb2c6a3e7e099b3f6faaa74183b83ea54bafbf1e6d0ccf719784544e399b3ed330a9ce652dd65b665c5d583cad37d0b5dfb0a257bc7468cf01ab5ee3f2a837f69cc3b2747e2b02f9f766542b16eacd9dba0f246106e240b8306278218fad897f6d10e4f23f1da461df660d6808ebc4f3d94dba5c595eeba3284264a8ce5f285ef66aedab8bce55d3451baf23dd1d8e55289318b9bbe91f724a9e453d72c957803735eed6955362b893644aa1d13dca142f0297d92a3c1f9be62fc25944ccedc8a80d3ea901317110b0accbfc473bc99c55bad2bc5cdcc9bfe61c1e93613ac65367d98706f96f594acf6a97b6531958da50c1a6003593b9bc17ba1eb0f2cc407cc5700fb9d2fce7962db932da76d2ec19a68894081c5c09f4973c59ce055905500129c28a61e74dced5c90acad8117d0f8ad9d916f359874ff3b3a747092c3894ed487914b98e87ab78e61da71ee80a266a5bf0c8622e6f9322843164e7b583297627c09fa55203fa42f3a31499e9fe428e57ff64e97e92c49ff11ba026d7129c89b172d4864641453d7823294f060e91451d1bb816b67d83d4d6396848e8a2c6f9]
theorem X9:FBO Yr 0 19:=Tz ov c15
lemma k21:KOk Bw Gw Pw [(32,[4,5,10,34],[0x420b9b503475032750317502c7502a750297412677512667512657512637501c7501a750197412577512567512557512537420e7420d7420b7],2228224),(33,[4,5,10,34],[0x709082e6d82842f07842e87630d4c0b8f4c0b4e070930ecf0422d9641874c0e8f4c0e4e070960e42171630a8459308956a607478407270384b07162c830c620999e0b394255714af1c98dda29085a6f8247e089f8217e051f8127e045f00c7c029f0097548877588867588857588837],0),(66,[4,5,10,34],packed 3 0x5a32ef96457bac2fc6c98625436e93ff32c8588f64fdfb183b39a9e95510e80fa34129492aaf052bd3ecf8e19c599f03fe4b46250acdb5009b6f93ae40dd92e0e8e1d349c085f05dc6180d9b058eeac9dec0869f39faeea672d5d95919261f360920f54170db87201b45273644620712359ac50b698bd553ab1e24859b0abd5595062edc2e55c2355b6ecc2ddfeee869c524e01aebcfa110fdae1dcc1256e0827cb653f83ce53d902535af006d3284373841ab6bd5f72bc,0),(355,[4,5,10,34],packed 2 0x2c6a8ef8fecf73ef55940dc574c542d704f5f2b456b388c0e7cdf82ab6e1dbd423a57ab88cdb7d81f277fcc779590cd689c877d012cb44607aa16411f6e822c5db5a9ecdf74c81b16bf1ba6796499267032eec3c932a2db168956d91c957e4dcea0c88e97b28f63d148f1ae685f82d6cd1cd440f1059ca5377ba3fd9ccd3df71fb40e25f1962a90ee4500ed6dc7a49210e458400be84a9a1378cdf49cda41f290044f6aabbe4da1480a11e4817a8e106e5afb7e5aec1b8acd294fc4c10a1de5cb148506e7e36bcdf2fd4f3d5338319658becf9ebc67734095a885205509d68d1e3ed96a6ecc74b1ffdc6ce7aac019131735002aa0b672bf34a44246bac8b563ccb7d5fa543cc50f4a24f51f47b123cc0ffa3a91575adb84258c205f03ddc9bbd7ae7adba478e7c6be95cd4c0244866fb0db51b3ef3590a56349093126fa49c5428e5ca20a351bfe49bd519793f3964c2e39ecabd7b3e38ef9c89b7c7393e874c29fc9fdcebb7323681021df6358444790fd28d1043249ff61df21fe60a562d09b34af3697e81d35ac319da25f15c8a621d30056544bd5ddf3ac4f0ae5a958f5c73aa2d6d03e861d0cce68849880dc84daef9f95d2b80157a0e7960e30e79f3fe2cc0a995e22836e6ae7654c64ccb81ca9cb1a4e4b673b1269befcb0adac229430c5db66f91255f82692fee41bb9abd02c8f88ceac6c89ed07956f8db28c0fb9a65f6cf5915eb10037b019175c167f76a536717a2722c116a7c685de7edb851330ec37aacf71a132cd57211df2254d3ad29e38905c1c59abc3aa5861827975e4d1a5df3c8488892a8656e1e2585f137ba90046ab5db557666bde0e21d6b0c273da7aca3e0634cb3a5d0c4e535083a2e3afb04647cfe7e1beedccd676d0770137047bb38513d772190fc0d3591c8491c3eab89cb9989aef3d2c259c4cf914c583a0f760bb06be291,0),(36,[4,5,10,34],packed 7 0x9fe53f294d91985daf1f23d118f8c355e84c0d223a51ad7a8e712c86a2b076d21e6556062f67485363ec4b9b538b9348b98bf72661b72efd235758a681a9df22e754804ef5823a21677db8d300e42f9ae05c4c5d02d30ba98a473b81c1bd3af321dd48f19fcaf4902e427a54d3477c7cf66295eabf8f86639c1804a3a30fbbde1f57ad2b3edfe22c0ee35a60e752597019fdc649310368588d2924efa361763fbaa86ffd68706cd878cc520d1849df84e3ac4d7b17932a5b3e59e4f94726bf5657035b77886b5099a20c150ae3b5cc38cc2477cca9ad93b9ee92e0,0),(37,[4,5,10,34],[0xc618842e2c42c100908286c4080b106183640c106046883304c84282c050840460d8030208a04c13004d1367821168b],0),(38,[4,5,10,34],[0x10b0402420a1b08402c418306c046098609c106421416108142101408026098d1367821168b],62),(165,[4,5,10,34],[0x3186210b8b608215a1050d842196082a60da0c3084226098d93210a0b108286c2118360a844c131b26421416084282c84421716420a1b81620c211836324d0a183702364c1510b042281304ca0acd1367821168b],52)]:=⟨ow,by decide+kernel⟩
def Ys:=C Bw 3 [4,5,10,34] 7
def S13:=(N 1 [1,2] (J 0) (J 1))
abbrev t13:=LC Ys Gw Pw S13 0 10
lemma c16:t13 0 2:=Tc ow [packed 2 0x545c38f94a68032e7354221775ebd62718eec2f64ddf6afcbd8f759e2b58d4d3cf712aaf3c81f3c920883d81f2ad965cff8b31d69c555770d8c361c68ae954f9b1bc0c991ef59c483ff5e47ebef1e882cda838f6c7599e6fff292545fe4c3d4943d9a5a2713af7b92ca9a438a7514e88ec4ef21761be1718def3082f65d54d8845c0ef2dd5970465425b71d643c138b654ba132a94a5e9c1aeb7cfcce49c0ab08956cba6a5f57765eb2ef7ce3cbb190d3ef848e31ac0edf14600ed4b5f6d5c16c5cff76fb8c4db548a3d1a278a2efae912a2ed4d74f4398ad19404e6f6c1624377bb443225828eeb2ae39e2a24c00940d2dc8b0f8f3cf9858c1c3468e1030982b5d7248574560f9a514c77d5e0abcea8acd5e560baa3e3f61483b7cab78065736a644702962a09202925d117e1425c5ea4f835d1d821de18f06e13e21a5f0d3cc0665756b4c24e1fba57d13b2c863cb2f5a86841dfdbfd382db8b048ca1dfe0c853296667bbdff4a39f79925eafa0d5bbfff4f0225f51ae90de05d451f915e7ce823128422cda51bcdacd7016e1c16cf7295b0a00aa99bb283bd20fcd93252ce60b3f6764c82e0f5a,packed 2 0x2e61213ccbaf68917f60a8a40130c42adaa0cfbea2a75b87197cdf24399239603ea979c424efeb73f29f4a336b6ea3fdbc9f6e22ad9559c55d0c8a124e824428c94a5e3dfa176bcf9201727623069ea60ca346a2f780d383d686db91c0d5850798e26699b1d4b873a426ab61bef775d65a726310782fa03a21490e9dd33c8e338ca19ca71f6df1db640eb509384c102c2f5977fa6efee6ed6a7381d2a213b72decedb4d2b6d629269bb37c280f8b51b01d8271780e1e92250fa9cdcc5e7206f1cfcc2c2a5616b78ea8d78ed84e7a416518da339f28a2466368cdaf444924f5c766ad5a7135844c0e5fd4b99d4f06ffa5ad7cb30a3dfa13e5c9fe4444ad346f676457ade26765d0c6e6495b52de557fafe199c98e026a9f837b40ebf1b8123bcce4276daaff2fa6bb17f93d5ca7954a4d7a8ab33f9e2afa760e3c1da39593d8dd38810287b4da5cb6f7752fc17475771809090af2868f877b297a603112fed231a6fca6a1310dae1d6b9cd4f88eeb929b73ccc9f35aad9436bcfe5a9de39710e72397e8bf807ca5d085c4389f895dbba1652797419c335c43a835ae6bdd00ea33948674978964a0b8b0f36d0e5c26bceec139bcd4bda4e6d1be8cfdb34052493d3b7c4044c76c1297ec9b6580198365b3026ef7ffb3c133ac0e78e4e225d5a2dee644d95b60b3612121e7591fb2a8998e0c809cd4a10232eb3b02ce041bcf8e93a91affcc9b215d600ef6e9e11b2d272850dc4cb29b6fbf936b9ca5b3044700f05dec9bf4b5e657e52e1f8e54ddc9fae4adcf5b6d0cb9e504707d5e86a0040869f0853f385c07be856e861c0cd88356fc51c533758967b7935c1cf422b5df649362a35e508df8f7f8ca40482364bcea8cafc1b5f3594a2dc345b2cb9e4072984f534ce3e38b7469cb9300f6527a106e85c8ca5e2cd9c47dc7207bab2a4e3ce80fdcbac3d358f1fb72bda6148d57cb147a20240ea05a1505bb46c0fa99fbae0e5ced59]
theorem Xa:FBO Ys 0 10:=Tz ow c16
lemma k22:KOk Bx Gx Px [(32,[4,8,9,34],[0xcd7589b543874326743257431674315738c408286102225b19099f84ca7f0eca7e2ea64ce3a964a0df0e8397c5d072f4bb2133a0e5dc70cd320e5f8741cbe2e941ba5d4c99dd9371d94f69dd9355d94f4ddd9335ca1c30e5b5434754327542c7542a7542575423743167430e769960c38d08122cb2103877,0x2506e37653ce7653],54),(33,[4,8,9,34],packed 0 0x23b98b30562e061186d9473cce6c4027a8b2409b7a8efe912c3020874e3319d0acd7caeab0dd5e266e4a9b4a3d75c4add7c17372449d00edc547dc957bcf4115e46b99d578e32b90b29b0d59847d79c56130ab46cc6c8a39f27e9ce95b605e19d1966ebff1757e82350eadf981e27a6454baac7f62b8be27ee9e6b2d339ed7713847c7e55d01ab624215b66888f477553644a566bd4be3c7316ad4ae85aa19c36cc76fc601d998e4c0e7de81d7c03d00977b8ee82b00b3cbf1c31bdfba945f1f5885f92048a2956fd734fab8b7ba0f23876c943e60c01af77929b3c7b3aedc45ce934874f62c0b4ceaac8a910921ea9cd10f84dca03cddccd18966568379a600b15e65a8456df983200cb6fe0959ea205dddf2d50740f2da06e3c71d7363fef878dfa4814eb3,0),(355,[4,8,9,34],packed 2 0x7494a4207e1925722fe68a259c7d0324a5c31ce94a67becedd9a144e0c11346698ae45a55ff9c6caa9269235ec1b834857b3dd4097df4715542456db34d58d10b1bbf0022347c1670f5f55433f8c5bbe2cb0d02f466f26305f0bfea8437b59527090acda44f95fa40aa076dba4908d1697dee042711176670b9b45a86c42d9a0110fbbc6ad173509a6df42df0a62cde05ba71c4562c354ed7e7c262fe31ad2e7729b037f,0),(227,[4,8,9,34],packed 2 0x26f4e15dfa8bfaa9ab7475d60606f7f3f4f2e81e0f07d07e8f6f6e8a39e3b48071d4ac1a2657a60aeb2e7f1f26bebaf38362f9b46388b3abeb09c311c7711ff12e2e9797f3f86982d3b11ea78ed3bf8e7b8a437117be7ab56f77470eecd9f87418d4dcfa924c087af15f42be71c6e217f3c3d6a9d4403abb7cdeede6cc3f8bdaf27b2a23478d94aceab909a9e7510d157a145faf52fa79c9beb3ed06582d072598c665c4dbcc7376adb9b5c57d2984d15b7f8bd512f1273dc7544bfff331396534e819361a5fc23630decd1aeb51aca8c32828129c5acefd1186af7b817840463160d8874d9a862931e1a6671ef54a48a0016f09611e2978111e7a86fc2e9230d545f315c360d8d1d730fa95131331145173dd53c7f3d12acbbb506f831fe70c19ce9eddba86d97448710a92c82da662d665b1f95bb702772f63070ec8f1adbc1e57655f34502d3e828ee499d75fb7ed38212121717aba4a2eaefeee08a07d9240dc534d00e935bb294cedd9695f7771f03397769eceb2981a722218e8f48e2e234dde36d1134b394158e9f9a979e0d49fce36ddec99ae80d4f65ac6e2aa8183fcbd0bffbfba733059422147e3db13faa6731d46086e,983040),(36,[4,8,9,34],shared17,0),(37,[4,8,9,34],shared18,0),(38,[4,8,9,34],[0x18302b0c60c148628419871a40c384091258408286c021720cd40a1c316530810a0b],66),(165,[4,8,9,34],shared19,98)]:=⟨ox,by decide+kernel⟩
def WA:=C Bx 2 [4,8,9,34] 2
def S14:=(N 9 [1,2,7,6,8,13,14,12] (N 18 [3,23,20] (J 0) (J 1)) (J 2))
abbrev t14:=LC WA Gx Px S14 0 6
lemma c17:t14 0 3:=Tc ox [packed 0 0x43043daf64e100ac62fff359713e364e60d54d87408b566a7600980865e070029a1e690586897fe14a107e1870a973549abc97a9095a6c6e6664ff37198191111f1004dea72cd0b4a7f3f10fb01521099d5ba024863ea10f72f37a1743393aea669f0d49cdd88b4958f1afdefe478cb451fe6b8c0baccdc524c1ec9d475dab9f55f3a8dc7567b04af68a365bd91ed3caaa7eb75d929062c52680fb13c9d58d01da3eb5f06e2cd44e480f0f1ca7988b288c56f975cd25d771e18cf5e75866829d017d2514bf043546bbc4789b235987d7af39f2eaff3e03537fadf8b19f255f77431bbc45332048635719dfac453bc792d3e2ef5e01c65670da1e24e2193ad9224c3b132c20efd5185158de6b60b84dad8a43ad8bf4304d688a84d70d50bdbc15add92a180247ba8295f5809dbe69e3ad75191ca1aa6f20fdfcab7454f715714b4196f8429c401c85b15958cc266a4a0ef1a0d1f1ef5db801946db1257c3815b70387f82c75e1dbde21a4d290c2a9f0e990cdb8c69e88c1a696f72fb6692cb6193fac288319728e59aa90642d9f0446f1b1e86091f29b3a8f81e4cbbe46e6182fb8013a552bc68ebb715c369bcdd82cd40da28fa04768de5a73edab2f483f5b38426a3836b86312758547fd297efa0360324262b5102a46b61337a33d7b1fea4cdb789ec18a4ff059ea525e03a4bc3e6c84770855e2c7eeeb8ee2425aa2050c7ff67774f8228e67a80d65758364035a8d4076e3a54eea30135301dd75291b39c49946380bb6fffa26a6d4ad25a8b0e08195f4db1fc97d0cd174d064ac295206244a195a043b47ea938265d37960425bc2bf7c6bfc3e3a8fb99a563c2a38dd2efa4ddac34cbbc25f75a66b74fc0e14a91499bd65f8327f7c3570807e7cc1e08976ec8e9ecf67db4760c94c76bed1bd45a1b68c5052b3163b650ffcfde5d2fb0e8827ffbccce57f59f811dd25a2c50e4b016dc6a193ceb0d715943a7e4b1abed7503b9133536e0e853b012c8f735bfa908e2954a797378b196baf823f44044d0d07ca4e342aae7858cf2cfdc1f761b5e816a31450ae5b0cdff6c9afc0321e2f9e570dfcf3ee343f33cd1e1b51ac1ef5ad5597d01661a9c5b76e3725cd9b320a141da3e46157f7fbc8499a99fb5ae498af868c7cdfc6c4418e9977fe1a9e5542ca08e774240c189c264486482b8dd8f182dc5ee7ae7f0ad3c4239465d6b9778602493ebfb18620943828db4e35ea0f0d57297fec53de3af4bfb53994c1a32344997b68ea3cb13f0a87323a68f22522494d2282a151ed5ee0541a0f4f9f81f393f1f2addfd25c084c518a662a2e060443fac7d91258d4611def759614f0ae5af7ed90cc860f11eecfdf0fcf64a1a036a349ba8e0f9c7925fb33929cc15d33261fe318a70827905d1bbda50b080d551b96cc9cd947ffdd6d319186b52a69d0b4a1a5928938bbc515e2299146786a085d5741ad528cf80a186761b1c9a936d65e98d53b52aa219ce98e3e515a66163e4cf71e6267d70d6a1ca84acf9154aad84b63dadadcdeca2d01bd855f839ead0a567c886a285feda6b321b2cf1d18b821cabc9eee3caa0d2fbae2e2c4ddfcfe53fea8aff6e1781f5810103b74657adad74f83610880e998c18a064dd3f0f2ce2b8ae0aaae74ef333fc9e761739631df00cb25402ddc959fe4cf04fbd43ba691262bdde6232f5f96b454d78859e70d74aa557f410a029e3b19ea2e4314ce35f9baf229002974a4e1c96f9752f5113cb7f2ae3ac112440b33b9e288ee2419841f0e7def229242f491171f1bd41f5c9b1b545ca0d8dfa44488f2e9253fddea330aa1537bdf9d6079f2fc581038063485ac8ece45323f944a49a123bfb9a5b2995bc22741c2e5355a0c059511d81354f8deccc5bef3a69f23ed3d0ee727998ad8398640e26c9face50f7943efa3dc06cbdc36d41568c3ebeac41092c535bb1b949af902aef02a2692d420ba3b546121d9bd7f1cbd978e34ed64614b90b2742c44c475855e2f2cc79df821535a919b846463dbb8a5087a167ecbf5661db388b99da8d59b987cd2bda0de87a9b653e7e1631683d54d4bda7fb,packed 0 0x27122f18a69f1c0000b31c0e31e92e58dcf87107bc8f5188c176320239c6d9792664d8a036c8b3836c4884cf95407a7382e23b02d6144b277786ec06b444a0c6005802b5dce9eaa04e88e2b6ae3e302928df026ab447a541b1df42da5a09d2a67b01c0ea19484294f4747945fb2f80a5523f2f1ff6327280006ac686f7d9fb4c04fab64353056775f9da4e04a20454872440377b7ce750187d495ea38e4157ede7849f3774fc610af0fadb432771045c2a28c50203f30863b9402a14b48a17a8e4b7c7bcf4c5b5b4029bd9fd3a25819334a244c9d9fd5347d9769f089808d043a49afc280517b8c0e278201cfaf0cfd91f3534624d5f42152f9389676d2d7f1ac9ab92f02cac9c51baa6826dbc99b98d0450316963712f53777c17c1eb2f0b2ac9bc462e3ff19939700b39af247429c3da59b7943c228e4ed9125eb29daedefc2157f3e78d520e57b740464eef5c02a5154a8cafd85c88ed30430d6a3d0ba2f6dff7bcdfb10427d16a3ccbb2458887afc2ac3dd0e3ff8fa407d31265f326f8b7f31e85ca001e12d0e1b6a9bacbbd794d4b66296139a701368356fb84deb52d9250837e82c569001833f6b2ffbedf1f0731d1c72a6001c4ad998b5f892f8280aeaab552b999aee2a13366668dccde474d10c748e9fea75925e0239f3a37739667ca58194923fc75f9f409ae6277ff314921470bcd1ec50a684c089e32abf1ee19b1682d71c38421799ed98fd96bdf14ae14ec833ef712b2e015f5ff107ec3b2d61f8c874a61f802526be45a184fbbed05964acb524029536d3a383ffd3ae6ebc6d1d336c7ce17679452499489a401b18b75625fe138c6151e6dc774324eef0393721c1e14e02f1adcc1080a0cb83978622a0c6557893cfec37aec9854973e348c5794951448fb6a05800ac0875410144ddd499622dd6cab15d2d1708a4e1bb09c3ff293a3903d7394ae9a938202099f8a22ccba35f97663028a5db72f8629d6482d3ef6e66d6485ce02460545131678496259f9da747709af306674d28ae476429de2e8b6f8bbd89227e1f03388457ac221f8c99cfd575451e4cf9555602d87d1edca7d82cb8eaa87ce35982b91a710584bb697b34c51300a2e2bc6169eade51db04f62669451a58892afaddc15a298f89042ad26fb4868658ae2d08e8e21c9b8a9a54e1ca03755165613623eed17f181bed3723759739a27423f5,packed 6 0xb04d43f5368d02f80580c99e2cc36aafccff51a88155cab7cecf5a1c5ead6f593603f6d22ac946553a432650df17f78a0b01c6d96180dc3a860d24991c49a32183654a409792ae66ebbe92e32b358782c855437068920dda33daa7f132abe1f324eebab11a7c6541a3187b742332c6e87f99eb30ba53790b449879c603116e69a75ae7c54ab940b1d099be3844fb]
theorem Z0v:FBO WA 0 6:=Tz ox c17
def By:Z4w:=⟨5,2,66,[12,12,12,8,8],[7,27,29],[0x4688,0x4650,0x3888,0x3850],2⟩
def Gy:=[7,27,29,31]
def Py:=mP By
def Bz:Z4w:=⟨7,1,32,[5,5,5,3,3,3,3],[7,121,122,124],shared10,8⟩
def Gz:=[7,121,122,124,127,123,125,126]
def Pz:=mP Bz
def BA:Z4w:=⟨6,1,24,[3,3,3,3,3,3],[7,56],[hx0,hx1,hx6,hx4,hx7,hx8,hx9,hx5,0x2b80a,0x2b811,hx14,0x2b842,0x23a42,0x23a50,0x23a11,0x23a0a,hx10,hx15,hx18,hx19,hx13,hx20,hx2,hx3,0xa11d,0xa12b,0xa0ec,0xa0e5,0xa163,0xa15c,0x852b,0x851d,0x855c,0x8563,0x84e5,0x84ec,0x10363,0x1035c,0x1031d,0x1032b,0x102ec,0x102e5,0x1115c,0x11163,0x110e5,0x110ec,0x1112b,0x1111d,hx11,hx16,0x1d842,0x1d850,0x1d811,0x1d80a,0x1ca50,0x1ca42,hx17,hx12,0x1ca0a,0x1ca11,0x14ec,0x14e5,0x1563,0x155c,0x151d,0x152b,0x235c,0x2363,0x22e5,0x22ec,0x232b,0x231d],7⟩
def GA:=[7,56,63]
def PA:=mP BA
def BB:Z4w:=⟨4,1,24,[4,4,4,4],[7,11],[0x688,0x681,0x4c1,0x4c8],2⟩
def GB:=[7,11,15]
def PB:=mP BB
def BC:Z4w:=⟨6,2,42,[6,6,6,4,4,4],[7,57],[hx0,hx4,hx5,hx14,0x23a50,hx10,hx13,hx3,hx11,0x1d850,0x1ca50,hx12],4⟩
def GC:=[7,57,63]
def PC:=mP BC
def BD:Z4w:=⟨5,2,54,[10,10,8,6,6],[7,27],[0x4688,0x4681,0x3881,0x3888],2⟩
def GD:=[7,27,31]
def PD:=mP BD
def BE:Z4w:=⟨7,1,22,[3,3,3,2,2,2,2],[7,120],shared10,8⟩
def GE:=[7,120,127]
def PE:=mP BE
def BF:Z4w:=⟨3,1,18,[3,3,3],[7],[0x88,0x81,0x42,0x50,0x11,0xa],3⟩
def GF:=[7]
def PF:=mP BF
lemma b4:cB [(By,Gy),(Bz,Gz),(BA,GA),(BB,GB),(BC,GC),(BD,GD),(BE,GE),(BF,GF)]=tt:=by decide+kernel
lemma oy:Ob By Gy:=gB b4 0
lemma oz:Ob Bz Gz:=gB b4 1
lemma oA:Ob BA GA:=gB b4 2
lemma oB:Ob BB GB:=gB b4 3
lemma oC:Ob BC GC:=gB b4 4
lemma oD:Ob BD GD:=gB b4 5
lemma oE:Ob BE GE:=gB b4 6
lemma oF:Ob BF GF:=gB b4 7
lemma k23:KOk By Gy Py [(32,[4,5,11],[0x239b90eb66071cc0d398197],6),(33,[4,5,11],[0x194b4c86d87028f8127e08be031f014fc09746a67],0),(66,[4,5,11],[0x329698cb090da259251654163ca8297e43a9886d2c0d1e1418ba93023d47047a4e08f45e081c4c703894e07125e21e011f004fc017],0),(323,[4,5,11],[0x6486c1484d8510c43712c12128942220a82250d8a61ba3c8753],0),(195,[4,5,11],[0x2545e43a9864322a86d148a62a4c43645150d1262868aa50352d1069910d886d2b1e43a9c188607111c0e21381c417],131072),(36,[4,5,11],[0x1921b610521302385098100c4b04828442215140f21d4c293021c87530a0608436442a22140b240b140a23040b4509c43],0),(37,[4,5,11],[0x1841484dc87530144b14990509c43],0),(38,[4,5,11],[0x112dc8753610521301443],0),(39,[4,5,11],[0x610521301443],66),(165,[4,5,11],[0x11610a84d12c0bc8753044221509a294980a84e0c43],46),(166,[4,5,11],[0xc211610a84d12dc875301509949a0c43],90)]:=⟨oy,by decide+kernel⟩
lemma k24:KOk Bz Gz Pz [(32,shared8,packed 3 0x6c03c0083b812a636a9074131bc4fb378e247c6f877ca2438e45fb5ee7b60755a91c33b2c2db114817ebe393031d73aa28ae038737da8523b9e925b56753a4c33c843228432ba537d4ebd2aaa16f4e64b88aef1b23049aef6353a3c98b33d31f58c4d70f9b1b4c9dc29e4674b32bb8864ed7da1ff3cc1abbbd3c8fa276b062aef25bacf0560036ef570bf6dfe0e82c28f401c9d0f149ef977363c8a7e48f7b4d1a608495a6ec7fac34e2c5e3603e12ecd27ff64b72eb1654b6ee79a526b45228051d4d7b9de658084764d84c7b48b2da19b022368a9855f1a29caf96c30bb114d3017a4a4592d427a233d2ed5c7a98a742c76f7f1726875b687cec29e684f3eb290e40baa642257c563e54d4b7d,18),(33,shared8,packed 0 0xab0e1ee207473c9dd76eee0fea4ce2fdcecba745935d81eb2d37c89d63ec97f7db763780eaa0ec53f5bb8a08600348a8fd3afa909e8b7fc149a77bc9ed661c0a4f42c85997e3327b0d016c89351470a991c483f32d57cc1515693d9c3913c55671561e4022663b66bdd022016b7c08bce50fb0c9d36e6b472a052f47479150f97c75b5ce80a0ea5064005b7f6bda2dc4cfcc2314e9a9947b9ead8eadd9339e6e88ecdc3b0c9f7909684765f0e3c392abfe665b3745e83d9589867578f388b629c4c131076e4db072ee60a9d4e4e1385ade5b7793afdfc8fee98f75c2341659fae8e17aad4f05064cfc0be6a82f5400adf439625bd8dcb3380af52d70bd33e8f57ddec0923f8f698c992de413d11d28cef9ece5734d23abeaa650cbd7faf623ac36235f6195a721bbb4f9f1cc7df7af2cf3bfbcadadc13e38fc2d433680f04f0732bd4a14959ce75a451f8629401e5c5fea9da9d731f55c779e0ee235a6b09438b8c7e96b814122c4e6e2ee8ac65a0d9832986cbae5cc075efc9c7709cc441ae6eb8b9dcf22b905900891271fd480ed0653ce38851f97c3d69921a7fd4983ed6a03fd78ff54717ad306fa26c6dff25122227243a277ba2c72c4ce00cc24b9580e9fea7dac44ca890ac089d331fd0284de5f5d4c4f94308ff5e0340b745f90063f249e5b59a60de35466b230f635ac3cf057361e8fc673fbad2863b0da16f1f5beb24fcd1263a0bd9dbbe1708f7356ebca9016203930fab89e1fda4b0c61b2fdf086a628c903b92ba0e12967dee47e50b1dce5436afe02a7fa7f88251873d44d3ffaf62cd5f317ef5777bf79c67db91ca2a76a7866579825de9f85fa2e33764c438e053728eab951142e20213ee60dd6c02240a6507815d1c9a95b0f22adc0405d21b5049b24431e182d4a4ea00afdea960f663e82d72c9a5c2b72d94aa46dbc199ecac095c78fca697385ba7159779d18d86fc68a0f602dfacc16304e386556c8a7c54e0fe6a6aa65acc9c0403037ab1f03e375dbdf20da66f9fa27b6ec1241a78713969ea1de717b0e3be16b2efc22d3d11ad22fe78f4d2fe932f4be59b72969a439a20b5022ce6a1aafd64d7a18bcec166c15a2a3e429907c9d1fdb8ea56571dc6f5a5866f57e5c2db2b92ae129893e1c5821ff811c852d222999f837d45125e788fb0aaf929df7482386ba15714d00f7608fc76abd623d9d9fec13deefbb00a52760771c146ee8f6cf986a3d9c5758ec0d2b4d45abc738597ba784403d86b91d6114b58a59a3d2f90fb45392184b22310528e998465063bb7cdfa95e205b438c53bce7d637754d0339a8a38d9312897d898d499055a0244239eb4adf590109f9358652b277498798424c2ccd203f201fd38d6b2ac2f15faecff368e2d53b13d834714c8f453342b1c467143fef8e1179d7d6e9c745d62c5dd8826ba4bc0b5d0646ed2af958a962335cbd282d212e98d264174010574542cfa663728cc9f4a1795bb955d8d6efa649a2ad38223d989d5ba253a251b0824957016d7ac17d6fa6b821c2a00eab764c2598b5fad9d286f607cd12ee1fda0f991791624d75a547f697d9ac0cdb7d0f09c9baa0ff26b6c3c3f87cb44e151f1883c7999abe29da7b044562321ba2e6a91d5a97342a5b1c83b136f3e333f3e4e29298ef55839e6ff211cfa5732e2ef394038b9a234f5257a6c22b599befb2dfee48b43bf2a8bb2e07e70b3295980a18a9aa070e77a75973cd48ed693285a1309d57b81123c1c6b8271f3285988389d3fb959eed18598dba2ff31a1952085b9c1d67148b2681ffe23a0b560500733944e9cd2bf4309c6af11,0),(323,shared8,packed 6 0x1930cc4278b5d757ff314d9aab4f89ead1036c61a191b311fa75117f9dc01e17b43763083b1e18ee111effb333f21465f975965d5566d5ffad82a8deeef2adbcbc45789f0fe0571f9b5cb730598ea8358f5a410f647baa5d5897a314d15a813a88d7323d65944487e6f55214c0f59dc1490b5aac57b8ecf52edbfe62a5b41d8ee1c56d564795a37dc37658d84e763d29ddc427a250e73ecdfd20021a9801ad5e9c021d6c1a752acb56605d4aa29d57027fb2790b731cefdd1b8b2f69a9378ad406f04146f3a1e3b3656ae5b2578c9ee3adb9d713121a88e6a42bf099943436af8ed69a138680c523db72cb6093514111c434de1b927f5e9e76ab481e80f99e031b61cb69c9db92a70e83e1ff114219cc2196645c48f4e9aba6963c2c8cba11ed1069e1aa960572b356de8b6c78c817a87833c4c3a967e6d21d36913fad3ab71d0f43bf048d472eb87aee62ecb51192adbbf849e82bfd75c8a1ccc490338d64aa2c3252bfdf49d5e16c9ebe93c1f86ac35afe9e2f37f83822baae167a0a9cca8ab4f8e8bbb22a74c61679c95d2bbe2d1cb2842096b8002567623a3467311601383ff9de7e77a6e49f63777e1e715e44dee5f44370255ad73b757063597f7b9178fb39f803a1c62aeadc006d994e3cdb4d9aa938a722e73977ef3717c970e9f70a1f06c86de1cec964531eb55bfcfc13ead95b8dc23ac97f7732794fb4ba2548a0c110779afce230f31aadbb38ab53298164e837d0a5ff731c88609a15bae25762c7d1cf972cf8486dd5f8e5c76f5a,131072),(195,shared8,packed 6 0x3ebc1add7959667a5ccd5ca2dc9559d6caed7eb3de918f46f6a7949fb4c30d91fe44d7747b52ff8b311eda561b7a571fdea4be8740419d221a7f8f186ff7a99e7f8931f12b00f7b29d629e2dd7db40922132f397177e898bce4e46eed5d3573ca7eb05d6ef9cea924b743851eb78428ca6e5e37d0581ce1a6ebf453566d9f8f47f54b85abab7a11faa4c6bed5fe78ab8231c7e1b5fd5be368ae531d55e9027e71338def10989e6770d49cecc409fad91571f7608281e9ac752661de5b9d10acbcc53d3e44eb0d7a6c750d1cf09c5e67709b318a3277b428e0ab897d3c4c654640783fbfdbce281e4b9e88a5bb84a81d0e1cb98232f6b7f0595f787474e9c517b9fc15b2d84549a0b4850a8026ad0dc2880fbecc3f3b09141394cc6038b45dfe4b574073c92f200b15db4452ff11b8ed9483f0a1ea7b122bfb5bdfed6e5e25cd530c9cf45cca5c3b51dc4ad948ef31d6309bd9040e2d2998a3b0f54d03442689e4ce40c35bb2c5f7bbb686d1be45c5aadb20f5cef344efd583c4b5effed75cb092d4c1c584ee141b5b805abee743afe5a3e9cc33dd4aac644fc892679f5f40b54733a9ecd3b4e256074e7c69f58c5e3ff747d35190436ddf30674f8e22aa31c779bad4cf8c544ca657338e1847759aa9e5699eed57d5309b984607ce1ce018c5d15e847d9231b936813a2a5ec179d500d7334faf1f623a0091ca286d63c5289d5303dce3c023f08ad3861e50b3893872fe763ac45682760a46556d94a89e401759491a58120c1ff75d20fdefcab823e30d093f4b720525c4ae4951e37c327c66a16c5ff93ed28345697d9164c257e2634be89f4bd27,983040),(36,shared8,packed 6 0x36c0b41dd2771931941c82fa05de19bf6f26e389c434af2af3b980bec86138edc10f0eda80ecd08fe8ac94f5ca7b470fb6366b00d7082aa33e1a0a26078b1e0612dbbe035183bdb53b9cfa132bac19dba2eeab2505c3d57eb5ca1eec7f8de4b77edb474f2ff52806540726bb34890aae32511c0ea505f40fb6729fe33f6b88f8bea117e5d856ad0152b806031b0858fad5581b5eaf340d9c3b935508a8268e16f35b3a3e2c1e2a0681ece5752fc95caf1147dbbbe27bffd69f82c72f6b3ecfac2cdbf71cd931ca26a359383458dc64e3e2acdaea2aa4f6788d7ac2f0d21f07ee59b6fe8b84c9960721faba4dbd686c686f34f2b68b1010c7c65a39e481ac94456adf9254fdebb2362fe64f3a3126f8d6c8cb05fd34c36b74c7eee1af8bd355e6ce051f4119047f4835825c696bf753875232372b1ada2cb96b16da3b291c53b65bcbf80f2dc4405603b4fa95dcc379a47f420b34e547945a60f430861fab364cc0bc29132334eeb2a964a309900c58e2f42cd92eb5c66c587370269cbbd4bdc84cc1a57c6ec4ba48981a94f165de84a096696c1ece0123971a2ee,0),(37,shared8,packed 6 0x1c56e51922558251c5a67c8d7ee1bf755327c82582f87685e5e662b4c596b0322b9af59474e03827ae013e9eecdeed0ed61aab353b5b2452e6004c24baf3ac933abdd9ecd85b8ecb61b2c5ab6caa8c8795049fd1a6d3e4ed3bde5f709cde404f78e7a1240469e4957deb553dcec0dce203f39fcfaeb002a3e4014a6c715e7243eea3ebd1ab,32)]:=⟨oz,by decide+kernel⟩
def WP:=C Bz 2  shared8  2
def S15:=(O 1 4 [0,9] (O 2 4 [0,9] (O 4 4 [0,9] (N 8 [6,12,42] (O 9 11 [13,4,0] (O 10 11 [13,4,0] (O 12 11 [13,4,0] (N 16 [18,102] (J 0) (N 48 [120,90] (J 1) (J 2)))))) (N 24 [12,24,96,36,48] (J 3) (J 4))))))
abbrev t15:=LC WP Gz Pz S15 0 0
lemma c18a:t15 0 2:=Tc oz [packed 3 0x876428ceb0519e9afb03a79f6428ddac0819a682cc0c054f69eb0df51ee98c2cbed2415fc17baa4af5a827f4aa8e16736e9901bae60cc31b484ecb42568ef0ba9159c2fb020763ddc5d65786f0ec2410b25a97b21c1b0f444724e904911b98c3be16cb38d2f27864eb85b1175a603d854dfaab71c743a0df79c5de48f2a8611e0e23376d97c7d475859a0539d8db11b66f45915b15a1ec72f07107b809e529815fd7cee31225f266c0f117b415a451fc65f5d5a3b4d84771ed4a8210b54003e2b9afb9228d8785a07c14afe2926f2b5d911461f48f7eceae457f3857319abc7837a7333310ae4e0c85fec245b2f066ce8f2419f54c38d457047fde7eaa01095583ee74bd02cc62b6320ab4721d1dd1fde5d166c767f8034e9f439fc5f666cd76aaf059d8b52593ac7eab725324e75db76fdfb47606888cd73a3007061bdb0bd4d5b4a3388794ae7cf6d214045bad3e74bc8ff2963c3df45bc48c69f33,packed 6 0x44720486a66ada83534b6737d107757f3f2b020d9b672cb2287130b5a52becc4c455958ddd969528e9fe00f477395b6fd476bd548e207a25da71f06a90f303346cd08da2304102275632a09adad8380d3122c4f153f02a3e096f6991f2ac1eb7ab5424d841c711ff201a52eee9ff4198fd44eb8e28d9f6ab1a1ee45ba6e2fe0130ca8e04c120dbb66b271d678178813e846bdd99f852e1d261726075132199128dd4d4946ae83b550ad5811e24bf5249228ceec36a399f95346623a1f01cff0d1af581a7c75ad0d6188e42cc1658ab7472ee6b3e882c60cc7df766b4f4a530bd6c2a3afd585a3f9758aa54329cb371aa9ddd65eae799558d6dd7536f5798c515d9ad31ff4de22fe516ae89a97d8f4eeab10b2b363c08d3fa110beb1b72f1c2b6ebaac07134df798f3970ef7e15fc0b74760048df2d57d3df6550755aabf2cc5b76d518908416d3f1a6cdeea6e4a0817ca42cc7ade612fedbbe2f76b24c3b398c3ce7df49f50bb42c4517628a4dc6477b89f99c2c43b9532fdfe15c48ff214172d00978cb572721f19549bbc4b8e789a3c11dfa8de3d4908a4577d1e805dd2f51b3a61d36abd2568c71c8453d33baf908dc68c7151a225291982962822fc7150664f6185d0bb7dcec4e1cda8cf9cf76aeb4e48e22082215940a44f6ab9a74c8e3dc911997fff9909fcbc4e73923116dce4aca2718aaa86bea1af7ffa92ec6b801bfa7d892cc3593c92d7c4f8f2ec00ef01509c27eb5fc64863ecfb45d688dfe6979d50dc3e3c013368cc0e4122afddb72b9ead45da75d652c7e55a783c6dba8b37ccfff920ea98d5c7d9ebbea1e58e8255eaba731244e4e35a0b87351857c711f92bb729f00b0172363369d4542741e7bb257419296eda74e632e689e6fa988f4b35558cf894c76f1daec56b2cc71bfae9fef558f6d893b67b3fd57fb46904412a06e723a5fdf75e92476bdc730eec05881d57a0eacd446db35f738b61dddef16a5350488149e808c643bafafa1f5353fe7b9250f7751188740d1ea24214ee5796e83c06c34959921c43a767119648cf0981a98342a52f2ba0bfd2b9300974ce2a743ccb16acda2b4bd94d676c31097042fb5d75de1fed686aa28bc08d250e31f7a40a26c0aa1e660bc3d6b3a93cd504ba542b5d3a399df3c64077ca4f489481e08dcd214c457adc507968952d85f624190508ff8b6caf775139d280a8ed06f21df80befef8d20327c356ef1af105ea4ed3bf6aed1504464f92a46edf130860e8762123c284259bf62bb58cfe49e7df604ab22921a1f742f05104ba59d41d3f13151435eae7165478f33f1e7a3577de189aa02552eda4efa91a5970c4800d3a5583c752e25370511a4171d6bcbfb6e805de22d612511c919d7169e175080125a47bbd4154b501f1a389701b8441d2e7146c05628506a846cb97aeaeaebec567d7cf7a1e1fcb2adfdb2b2436d3bddec4d3d25f8df]
lemma c18b:t15 2 3:=Tc oz [packed 3 0x3b579267c096adf157067023d71351c5623d3db5d9316d8884a2af86be9b15706cbcfd21a3de4dc1c3c83c74cabac8fbb8e0fae2cf38edf98c5989c5771cfe5dd58d3790e3767ac54a3d109f2d56b0be2a0531cb3f84e0e2e1367b1f3f9d1e7aacbdb1972efa1fa2e36d55c498a5b69be3464f42927995af5813456a5d4e715f867b4d4d579502fc5bd663720918e80f691b58c0916c08c8dc241481d6caa1adc6cde5560da0878c4180e134d190e406c4fe6805111f261009d198df5c7bad30d0423487f77bb9fbf9263e42c13cba353e70447fd8a8317a4b0feff47e898064e57870460dfac90eea7be975b9b545b7acd8b1c906ade763343b87d09919f6c055a80a77198d0a703df35835a8d451a2acb6069671194e42dbd58a44816ad806e20c5e84141a513c670420997a541dc75261fec671adbb109136800ec93c5f7c6e555f6d077914e618043ef5b3eae9bf06c69bff0391cd814fde93d05a23f2ea0fab88d35d11652a9a73bcc75b7f87c65fbe3d9dfb1cc3431e91f4aa479d2228bcd99bccf1f887f4971bc88b21a76a2d75416842583b859cca0a23124ba46122d91bf3182813fae35a675776537d54c700e61af9dc56fdedff8045c02b0f7989ec017976f79cb0f3f1fbf5d605e7bdf4746c41001a6be3a5beca6ebc2338d8e693675e02a32075119fc44cb0051d81c14374f5f5db01de8f7890419ceb8a9d71f65032fa9c1d7d882783eb868b51af4407f77da662053f8517ed5d124e21f8397a3b8ad1ec2d5e02fa4864d5eb55c47648772790651e7286d40b4ea5e7951b44cdcf134a4f7edc889272055753b3973c3715e102e227fb6f83d5312e515f25ea72c113c41e59926cbf2ebdac440387a7ac8beac8c9290b92601c65c6dc73a4da59f6500e8e991b797fee5e053b29b7c274f0ea42d369a0a935bdd6e59444977a8dd93e6b0046bb9cca5f1d515b59f3e8e83da2dc004b71c2ea4890eb0ed62eb9b88ad23e661cab5fb89cd7e3f08a88938cec24dccaadc0336767b0bd957640173cd8a81b9a7bd8a05831f2f2cf9acc2389430a9a416eaacbb274424e5d0341d1537d1b51f9d88b7cbcff9b4f022f3601feb6f0933417eeb4d8d2154e74a0bdad40fdea7057492763589c8522229bd1dc07649f8d890c842a663ae529eb08bc06c977af87de048fb500a193eb6a45e504517f65a6d3519a0a397bcec8a58e65501f56e252c8c474cc37d4f93f2e55cbc833979a58e717381ebe0f1c1967bcb57b34fbf16aa54b4859f8791b990588cc5b15287794fb496640749697f09381ee4c128ec6fb8377a0f40529ab228440ecf46a0cd074c98dfd01bf2fcbbdda697feb6a9a239213a5136d59e9a333c808ddb2c6b0f44aa86d06c696b50c4b6b3364741c41bf7f386f38ffcb6b534cb7dcaf263dde0ff14a97b34b9cc7061cadb42eff6c77036a51f191cba2f9a67086b0bc0c8dc2eb6daf22b58ae5f72445cc25ea52bef232eb543b95c340ce9d71af44a6d6104767984e6eedc2055b8748dbe3eedb4f0381424211492f7bc91d68c3f2bd92f8e337764c84abbf74a550a5500c031562007818a341ca35f918831c6d683ed618f9585339289453616c557edb6f136dd2e14e1659ac1f9d7b2feac6c85dd6dac14d0965172a40ed3290334b59d17a4b2f455fc2f22088eca3]
lemma c18c:t15 3 5:=Tc oz [packed 3 0x2eeefa0264ef35ba84e7fb51994e43c450b68cea261c4f8b46ec635d8ddb2d3630f191e78317d0a6d62827d1a6e3a89236bfb36888233a1a11b7c331a3ca55efce46a935569a8de31650ef89d5fb76ce2ed26c4461d255a949238e7cf126297de32ab27c3ba3ac45398d48d983ed96da03e109a6c96673ac7798a62e8c9c8cc022636da19f76301560cabe64b0203dc34069e982c16c8c2564dd08eb2cb92b2598a29262bf486ee98fed56eee459829d99205de78a9de6b47aae2deaa63f04f42d441439da33b643d2f4c9d6a128d6be5130039e5d0179e78dc5bfd780930291f4e58126195e262a535d780c5036799d23c1173c98edf6b1fbf4d5b367a3f8a6f8a64796532817b2c30e60d0868da01958b53fcabff6479641f71e218a9e53b143558453da74c87d4e377be0ee3710a361f28fba773d74884241bd5b40d2f8d18a867624ada93e596d147e1d69253d46770a0af42a3c29184de55b5435fbd8808ee366da6ec2010c4ff48156b291014131a60685148ff0dba06d9178727c87f1ce5a6bcd3e89f8bce0d1ff4db29b84e552145943b150d1b14c19039ca774517013dd2f6ba3a7cc743892b141ec3ef7ccb35e4b78e5dccb56b072ee94b8d76d1ac4700ce05a4c9878f95281564701c6b684035047b79e0b0d86f3890c98c8e83fba032e55995dae585ad8b49a20b316cd1cf30178019d84f15caf9d99fbf2fd81926bb753b564bd5409585f9aab1d15428bae8a71f3e5323b97d39c4886c413d9e9bfc7332f060f15fdcb3a9c67cd03abe3a25658463f082d62e45a1a4556c9db54cabdb164684b0b50f6d2341f6e223ff2e86515370a361ce61f2a3bbaef93df71069387dc13c8a1860198614f08bf1f27914a638df7f9ec5a00fcc0b6f0ce2cd60a243ff405d80dfc44e54e96b8f587aac68bd7acd377bacab4b0fcb2af5f28bc2a355b3e9610c2967076ceaae545c993f2060d3f14df0c7d7692c4fc4a73ecf3d63644e604e80073e0583325b864b8532795ccad839ec7e87dbfb91039d93f3cca78ca00fb8833ab4ec50496d09114a17776b3d20fc9d6ae8099869b21e79f8699a1aed3388d6b2ed36e445270bab2d5ddd0bc7f8f6907e3cb4599cca849801ac579bcb0856517c7b2e95b85348f1594d63adb97cefbec118b8cb1b00330773cbfbf1cdc9733bee46bea24a54e845525f061a26a423b6bf7acd19dc88339efd810fc52af5670edb23e3f2caa933cf507bce57172e898a89a7e53283e6546bd8d55778cbf17ab32d8b32cca3d1ecd84ed403f2fbf912edd140b4c4de4b2d8f8bcb2854253c15021f08e6dc8d9f19085c9d569426bae986e9cc9f9792cbe0702d6260f6925af53bb295f80dd699cb410abd531429d757c236204ca32bbd5e0b47c9723c4b430624a2d2f7025a6a85c2fa8dc68facb2ea4bba9e5f302c872ea89ce3c6f4204ffff6438098b399dbd9956e2f6ba2c9251cf3a3c355994c355f3a18dce1759e4d3f3f8cd203c529f53286c82bb73c1d156fb081d02bb96f45f2d54ab2036e2ece4745b36ecc6029843073102c2bf89a4b5f624dba2c14294778002460ae36da2bc4b336ba917bb6d378a8e9e2d702ebf7c6f436d406bc673e081bf04d269fa4f384b2ad2b31d14b61eacd46b06acc794b97f80f188d8dc3263e5946d95317a836ac1f3dc20d0753f5b4ec2b41a6bbe9e5f167339209cf93e21982e5fe94b39cb3a499b5cab0237049d81ef5453bb14bd7677b36c851ade4b62a0912eb495cdc99b0297a314a77e04e0e3b43407622c6054abd6ce6668b0dd3822c94b241482241c07ec64f9748d8743e21211456200e6aa00cfc32ed2edd3e055b19f8959ed52e611f970e14d245feec8a3b989fa78cbe7c6abf9f8c60776c649b65059c561cdae0e0e30d2817c9dc78d9f05838d8bdd21d842f310007eeeabe4a9d52bb4db9829e88ec10716cb12a2406c739bac03f9fdb28d963afba175a8d74cc98d1fe7bbaf5273168cd28bfbdf634cf66a84a8da8b1c4b15fa1d458d048ffe3fdef3beb93cfd772946446e60e47e4375fc726a66f964819a0e557e08d32c18e827c8af26eac9bdc5999af78e480442c960af57c981a3327ed790d2d67a32834c3dd9abcd11673ce54cdfc837357de299e8c3795a941d287ed07da5e3d8e34d4cfc7b4804284c259ee982ff6d8dbdef15efa05caa617aa044650656ce0e58b2e89df605f02df444fe26025fd7c718777b7f49fef8729390e99515eb0152db16b519bc3a602b34a9c89a8ba262408cc6a02179d2217d47d8b5f6e81a315071d8b5e72b80ce0a6b3f1c5568f2e61863c4290b3c36b156ee5edfb94644c2a12fd4be66c03b1e42694bccbe4eba6dc1f7e28e4966027969af87c209d99fd012e8dcbcf45f3d5386906795a5023c6d5b83dcf3db6dae810d1bfcce6eca50378145ffaa14488631f0044fc7485e1a11c16968d1261f640338e3cc06c0f69194891e3560970c136ae1fbff7f43d267b9b79ea7f8223a94f73c,packed 3 0xbf3fe7271ed5add21787802757adcb666c71ca4f1cb349a3dd7e46e5d8baf1fdeadc62a16d416ca0161abb849abd7417e77f3dd1fadb556375daf20775a9082a605b7ae610bafc326f9112c19fdf1884eaa42dc07e6fc2edfe82dc2418674762cd5855b8279f2af3185ed38028a460a30629905010b316cd8457ba76c58f5bf4f24d56b0858bb366fb1ce3226a33c99f463e2abf22c2b8e0516b990d52aa30fcac1f2fecdfad2a69911e97657d9581b972b4c86296fe308bdb51cfd9ddd2192cec6e9503991ad003b0cc500e940fefe8249eb161f2c87a3361aeb246a88b7bba1575e361dbf739afae6682c8796f8ad4ebd0f0b1ec1d8990bfedfad3a4735d940374b8f115f33a8d406a1bcbf2f0493f1db927090c425d99b717d92ed1130fc8c3bfa5c9de15ce2fca5f06b622d832b1e803c079d3d28aed36afa7e25d8386cad47c4e54260f9804a4e93af168d52a9a32ac33c275ca3f8104837e53d2c38440a01fedf8cf0a1dbc4f64b43ed12a044ebe177c27b5f7a81377d96e8bfd522980eb3706b6f2097157fe6e86c6c6edad805463c4b34334cd77b1e074be84ccb85a61d887d4a72512a92a35c0c01a2f982fe2195731bc3471d8e542f9f56265ef1b4185de69e0b271397d8348e475d506cc2ce39247ad003a89b00b8ba46123b247b3ca23fb3900be32da81bf5bab9186c8819813c05564d35548a7e600e3df5a8c2d4cf585295711bb80a8788dc12c82a1a3641e417dfaa5124bda951d73397428fefaf184065a2b6407fed984c7278943664346bdf]
theorem Z0K:FBO WP 0 0:=Tz oz (Tm (Tm c18a c18b) c18c)
lemma k25:KOk BA GA PA [(32,[5,11,34],[0x217470217270217170216c70216a70216971306671306571306370215c70215a70215971305671305571305371304e71304d71304b7],1572864),(33,[5,11,34],packed 3 0x1e0aa781b83072c777d9eea1ea848c525ec2924764c83ba964ed344a077d375224560057345e1c1d8e58763fe447ca346c44fc19182b55b5253bc751f76178a0cd415676c7e6b3136c326866a8ec2efe54ca1dc94b5830ebde322807ce9fd3f150b1a235ad2650438d66db67044a8d2e2c630940ad644ae62e5081757be1be48f8270ebe22f47fd83fcfbd586a856bd427d3871e2c74d068ebfcd532daf9f1021bd28195c8d29bc2850ad148986e7dc6ef814222b5a1be66811c10cf81634cdd3e6568d5c755619d6f35e1faa0ff452416c9d778821d46cc22f36181bc78f563408207c567e32b93dd64f93ab3c33eae9b4cdea4332ba73443633c7b48696cf9abe9c00ae62b86db81a71e7934dedaa3a99e2cb514fb062de23fa7379403117894794bb65f10d3c27a172a4ddc7742a882e3ec38d2ffb4af06a975100aecb395bc69ebd700e272b3d451bdcd26e30fad168ddf23f122c876879578a61d11c7326c936483f83fc22b019e19525847aaf33e6e3ebfdd47a03a83037abf6276e5dedac6f9d2adbe9cd2520071c4e8e5395c8aeb0ea22f48536f69c66cdea738d1c5da4f83c490c0378f30fa74e85cb22e0453eb6c4909d99619da8633abc4e437a373fb025951255d8d694f51a22a2b24e080927cd902f1b9fecacba415081c76d7dd319948c20ee704e45f0cec76e1f7fb1d328389cf5ced010b8d1c3571dd7bb,0),(66,[5,11,34],packed 3 0x7597c5a7e6a88e70e8b8af4f2a9c08f993b402700f0ee43ea11430f189b897d70f8c51abb5655ad0de99f8b07b005cf38366b93d9531a239b220fbcd4166163a6d61411cbbdd4603ad646b3a738532cdf8048b0586b3035911aaa24dbd9a08458be2195de1334d1e8a198b44d6132afbf4f201599787b8197277facee544f9d4091fb3fa02d1b63deeaaca5551c9990d992ee35c7aa27603ce635d58f478b43697dd93b4f84fee38fb08f38c490bda627db250c4a660dd9ddb7b9ba15f6984bcaea6996688387c74753d51551b4824d19b6fcedbd3103dfc0d72ac76cfb2a8e42290270131e13395436cf41bd2c8cdedee2f068f73cc3d0b03203663056cf45dbfde60665c4bf0f44f14675cfb191b3bdfc0e4eaafb8ce24b257f3cffa6cc28aeb622354621524d261de20314a5d942d3f00c312478ef89a9b00d1f27839bb484dd4eac44f13725b2d1f79b9501c5b363c55fdb965b62bb5ca6778a858c18aada2f9671142ecb95520299a7e12ab2c06f3edc35b2fc4d153313a09e10dda5f1a1fb28b10e19fdfd3f542a0006db7a22a79e6e9e9b2feb3456b8079d571d776cf6df18675fa64c2be63d766d03e694f8b6c310cdf27bb028450bd5cc76f6114fb3deda6e2f08056ca14784e89d80db06d027b4276baf2fa05339e6985d3b6314111295ffa9d57fe1ac267f91d5e81091c507df54e19de92b850ae777e5ad583c0df7d24a80e689975c04f29e68ed91ad81f03666b2d29741f9c5203c04940787d5c135fdeb11939360c289673286ad54bdfd7dac49ef5e88545cc349a505cf77b5e057c806a1315be683f1498f765a58c5d2cd3effdc44ff76d742c32823a2b4d571cd3e4cd411323e52559e706d2f60c01270ca6032852dfce241d4256ab995b40eecec96a1d318993082484b4d9c661af1b7f72854f2d4a0bfba1e6e01ce116f7c5717f3d13173a325071ee0c79457c31db09c5724eead8040891e99531563fe89f1ba550fe6733d3a5dae86b12dde925257e8785390d013b734f0a6cbb9d65a18504bbd1e0d862e548a23122d9c61fa60be32688c6bb7bcddf454d03d5f112bb102455ab396e7a1f584df7fff6ae4a2db820da90435a2736c3e75fb57992e01b1d71e9e248d85a164ee6764336284e49f62f4067eda875e5281ce84b1278cb196150f0bbb6197aa2fbd2bfd46d9e48d6d8df788eb554faf329b758a27be3449693bca410841ee92e3f273d2c17dbec9e1e3d1062f679b1683087e8dd2d7dc18450bb6edc623043acd6dccb8a61f70f105ca8f0bfcebcffdf7ed54cbce30241738c4ca8410f6c6079738e25e953cd161cbf7e2c370b356000680e9616c43cec5aaae21303f90051941b95615ee50c6253a911471105aef9388a2c496b3a34e1ed1f4a770defd49ca8be8b974c3322fa7b66ae81462d2496f8ee4c1c32b5b5820ec5e144fa24dc534b233759b67495657b92b6ddf77deb3c1f9603b459027855bedd99735bd85f28ea8ede385c968f1a8dfa0b1430a855f3c5738b02599d487adc391f1293f4bdb444d602c65f6a7db50aac066b10c6f0cdbb581eb53d1fca8104d87fcec5a4c9c680162b42865f8e974decc077a3d908eab4c5ed1965e7e1a3099c849510baed7fb784958b836307f7f04a5a8d61fdce4b7fe0a3a38b4d1ce83f3af3d88bb77a8c5abd12ed41e5fa58f5f54a90c8e774f483468f1685613963a441475ddd44b3a76baa8f6b8a398fa6cc865554ab8067e0ed494cd86bb054624b56d91b454a556d7c0768c9673ce47e43d10579cc940515ef6c7189d47e16fa1510ef2787c152e5c572e1d4d88c320620dfd05fdc30dc113142452ec0ae974a709f545d24c24a2800540aa422ad4d4a3ff2bc5161338b95634e6dca3cdf6c2c45f814eb7653409320cd3ef1a27e388449efb18c2ec51e91637af5b5bb7484a6292913d2a2f55f0cf93dab360058151b40a6c0c830b797e796329a8a0a9faaa66e98fba2372a45740988a69c3101755cb2d246ff8c8b76d3ac5a87100978c6a2ee2b5b83ac7e94acad6aaf896965b6bfbf4d5865d24b8a1b88c3259265585420d069c757bfe728e4b74a15d07e6c730ea5248784e5717653a4284e7b342be24e4b764e1804b2ebe7d23c19a7eaa00b2efba35d9a08b4ebb45d1e1529ef3349f61fa14f2bfea173a4af7,0),(67,[5,11,34],packed 3 0x87626cf14e9a5ef9e3ee015267d6f50b36b62922b9aaf67d7dc53b3e1adb7be2d330dd50ba199a84c30d634f7d61459dfbaa7d6a9fa06aa3a7863442b5a7b50453866b957d14ac14ba531288f230f487ccaef164663fb426f056bb13d419cd23ddba8b15984fd23be9359edfbb44f24c7d286a1fbb449bd2a3859047456257348f44a84c74bb61c8805dcb609806b8d79c9a10d353f0d3342a4d3a932e3fedcf2f2cd6e382faf242e5cd998b7f85786d0350a40c4a7bb20d0733010d8c16a7deba137fd69e4a1c8d46d78d550da0717b5b1e0565b1e2883ce1ef736e0bc7dd9ae2a1fe5467babda4,0),(36,[5,11,34],packed 6 0x1e3e28eb776be3df9f00b7d08316def4000560f0c1c372175d81b92874de101792faca23a71baf5e62497ec931a464987a3f765bc33e2f02d8e3f639ece6223d5744f1b2e5b3cd69e5ea9a5e3cc00bf32c26da4990ac3a5ae998d968aa86004a25bbb4c55af6887b3746890b210eda8c5bd1f347e5c8f00fa6bab02faa86c71,0),(37,[5,11,34],[0x23460e04042c36008c1c344060e08091258021420c6870a4305c83201c290c18261720c690141c18b29983464101160b],0),(38,[5,11,34],[0x20d0e14860609983464101160b],24)]:=⟨oA,by decide+kernel⟩
lemma k26:KOk BB GB PB [(32,shared3,[0x0],1048576),(33,shared3,[0x1a4c7844a7844978446784457a4437],0),(66,shared3,[0x311acc9c7a8967b43ab81c3c2d1e804f4017],0),(67,shared3,[0x188d2188c858485623348a59626a14b687574307],0),(36,shared3,[0x1118110d320227c8d0b],0),(37,shared3,[0x88c8581],0),(38,shared3,[0x88c8581],0),(39,shared3,[0x88c8581],0),(40,shared3,[0x1],24)]:=⟨oB,by decide+kernel⟩
lemma k27:KOk BC GC PC [(32,[4,12,17,18],[0x1905f1c5d305d3840af3097312b625ad8c575e611445b6d0b87403474032760c5d00b1d00a9d82976399d0395d038dd0071d0069d81976359d0355d034dd8ce740cd740cb7],2359296),(33,[4,12,17,18],packed 5 0x3703de07b13bfc9964865dd204bae560bd0f76e577c8c2b0623f8768cc5a06d88bda228da3f73e6ea380f7e68fb4128e161891df0904330313d8265d12964c4f952248df319e30f4a598b2837dc4b484ae5d1d96af05516ac04f6e7b82781cab1fe6cc4f5779ef9ee5b6d4719ea229f9512869be7baaa9e3858cd8e1b7f1b97fa31078a31c0b7d0fc53dc1b9456d179576912c4ed05608fe67ddcc708e1c5260da84a65d2dd98f690000e4a12ff7965ea87bbc7f7685cd49d3d18d9b13c0c4727efa6ad97fbd10918c3cfb753a453e6db103d44ee768357c51e46b7bc922b893da3c5b08b3617e7104cdc252c733f0ebe31de6a733eaa43b6fdb9f34d741d4e079c81f69d906ceaf19bfbfe1878f29f14200d40156578210fdca3ee1ad04282c7b748b400b99cf8850e87269d414e688f0ed4390a32a88d7b492f1e62d9f9c092c038d576a500e37257d2f44ac1472bae8ad1e49b0f376ebcdcd0cf03e021c21f7d72ccb5d21b36cb6d8029722e8b91783cec0bad3410f785e6508ab2bb88a33bc41d2a089e69da777deea6c9aaea7aaa230723627e4b34707d7e5066004a674f4ec5551091719a6b927ba1c83c9310c47cbe1071ac27d03bef0a5902ee65db2ce7d77882021e50341be343b626b36140c0eaef28425bc26b442ad165d6052dc6eea7b6fdeaeda20af12d82bc2405504541780f65b20adecce4f6a6a701a9161bdf255061f5433e66b3fa60ae25f5c5231062e02db09decb9912a6e182821e35d8d1de029b5b44abca3037061712031569fff8e211c5134d4d77c1fd4838044cf870bbcc18b978b43aeae8965a2d406df2c11dfde9f94aeb18b8eb719e7ef48b27afde76bf8b6a2f61742fe2d5b3c7300f3c31e9d039f8a1d1d5212589b4f819e55868b1db79281567a3386a36ef3dc0097483966cdc1958088b25d51e2b724452173c40d07c13453727d8035e18fa09ed6dbfca1826f8441dcd285afa9f0ed1966813109156bffe3e40bac978fbb,0),(67,[4,12,17,18],packed 2 0x24751bde1897b6685ef5ca56226b9341a6c09c0357ad9b9e28772f765b3e7fe7f27734b44c138b804b0cfbf1b8988f9f38f9b2f718792e583aa4a5f56f6fdaf537e7a162f129f45d9c72716d53a6996ef64ef6457abd765aaf8688374095abf7d47f9ac0be68cf30941501532bbc0c058435b62878d8d7770d04a73b7dd4ac427cdba788aae3e14416a3ec47d0b8c6ecbe003bcb5b89e6729159440c85f9f39995653ca44d9d0508dd8a663bb6a9d554463d513bf97b03db3b0f7b4df5bea572931647e4ac987a4c2165e030d7adc0c426ec85f54e9f89688ecf1ebb6dccba483985ee617e58fdbc3e9c4efdca11b45a4b1f906a5d0e3c401175806b0b43c6dacf8aec2afeeb21f2f55e418c43f5ec732860737e,0),(36,[4,12,17,18],[0x384320500908292c20d802520a4b104c212c4a184a188270815863040408360ac6198211015cc3104c010826c4584a184258943104c20da050ac41a10521805010880382008440ae6180205724c0108b916094240a1144a1502e418304c0502350dca3453211653],0),(37,[4,12,17,18],[0x14841496010826840ac304133106841486009c83453211653],0),(38,[4,12,17,18],[0x15081586010826009883420a43],42)]:=⟨oC,by decide+kernel⟩
def Va:=C BC 2 [4,12,17,18] 2
def S16:=(O 1 4 [0,5] (O 2 4 [0,5] (O 4 4 [0,5] (O 8 17 [0,5] (O 16 17 [0,5] (O 32 17 [0,5] (N 10 [1,2,3,5,4] (N 20 [7] (J 0) (N 17 [7] (J 1) (J 2))) (J 3))))))))
abbrev t16:=LC Va GC PC S16 0 0
lemma c19:t16 0 4:=Tc oC [packed 1 0x16365f03168312f572c92f2fa960906f98b580928993466892fcd4729de8f5edcfae4e80e3fd96094edaf6a277f8d78e8acb8197a3cacb72876c168699f5ad108e100051c2c97a44e108ad219bbca437777cc4e980b2ed6c465d52dfba420050e7f7e71c458b0e89492253113c55a239b23135708a5eb952b001138362e9ab4b64c8c0b1f88c179cb6e9d599a85c9054e3eddb63a5a30bc5ca60899b5b9155709a1cc6269a3a1387298be95fd6f05920e0fc7b9dc825cde5e4fa059df445be6b8265838074840d013ae7bcb112f90bdda03cc6ae2682d7248ad9996b7b4faf268ba0c9566d64adceb3470389b11ec9d3bc31cc584d4cdb9d309396656131cae0fbfdc8c5116aa2ba7000fc260f19a4a0c3a2d18f10c4e387509439d10730fa968cefdeafee02649d506138fb70cf7936f35633dea6ff8b623c18c4518f82d1f9283ed618e16afa66a33831e21b9887ec40e3bedd580dfc6fc3ac2236fc486f2777c672a9512c54832780c4f1ca3491f5f2baa4179c450fbb5c65bd483992faa6866a0468903613e9de6e3c794e39c90b3,packed 1 0x763d9fa4dd98c47ddca733b3d4f26774bd0e47b3fe369953fd4aa391ad0a6b135f7c7e3227d69e52c9d79f029b3850441b4b01bed0ff2ba18db3506049033d6b251bb5711a6981f5a01666d9d3821cd28a60db80b05f4b27bacda848b6be66706215182bd6171417306aced99ebd2519ca2534b01a2e9a5fb62aa22435c030956a5a4adc68616f508814578a2405ba1671a742a24941ed1a067f3a8aaeeca0c2dff2ed3a16b1c369e89b115aa5cdc05cedf96b2bd63a7e9e1111853da34436eb524da3d0e185ee4254da1eb5df4510e47e98186ea9bb4c7cabb3a068d5b0bf6261b9feaaddb10ab82cb60f9594b61810c51a7ba1fdb66fb59ce5f419ec7ea23fa796b7766316960948c3c7e45aadc4d560c16d2642d464a45aba92b9e826bb6f531111e13dad0b7957b2fc758f2cb7e41854cadf0c3073178e0bdb3bee8af27aa586a05a08a3a61b113aa40d266d29ef6211cd03a77f2b952c7ba77b914b9efae0e2d378601b4e3ba88c0099941bba94f6ecd65e3e90e69779f8f978415911849b0f05e535b2f5b7a7f0ff1ccf8b28f0d6944ab52739263ba6805f3fa40de9ce51c3cdba1fe2e3a26175745e06fb54bf94556ea98c8dd5da2a1b4a92cb4c2ba9f61ec564a6d326b10c5647038d81835318ffcf9a0608a786414b004c46b4c86a3906ab9cd37fa3e8a7fc60f69874e080796d3f8665592a034962b20ff947d97356b7beb2d42e06e744fd39029447a205ce413ef6a22fe41055dd3a001d726a56ebff1985e173cc3c008e0188,packed 1 0x69c756e42f0b42440198c470302615a7a0b532075a621ebaf807a61d215368ac8183e8928cf36626840eda160a0025bdfca3b10999f33827d9578fab8ba7654933ea0c7c9318de6290d206e4fa9801d32572741c29a62c556c005d43d5c08a39ed6ca2f8b6832cce07c27361bd6c10e75199c401e35bbe43b423a5297fc97073f74d2b66b71c6ceb0209d9e3306f01464c6f869d4a2e93d67ba203b4a2c0eca441b9d20503c241c5607fad1805f6256dd47665da5256bd944645e9e89bd1f796a0c27bcc89a73d72becbbf7d88ca5fb4cae4b6d2870bac2f83af1c6ea131a661fef96cabc5358faf513f84aaa301f87b13054efa2ebcfb4b81986aff298320842c0bf99f73a742cb764a372794d980b4c872128858ece4831a0b8fdc53b1dac3b9d5d3efc650e7588adeead84ea85d7c35b42d5e903209dca9187f99c8d975bd58d39b751bead94942cec08ff6e9d9889238025aa9c5b192bca5f55a87457b14b83ecb17201557da06b3f0f2a6b30233c6405e743f2aa96a5b99b17ddbb0668fc1f33ca7ecad3beb9506b6b5b675431da368a85ce443c755c499915095cadedca7dcaf2154f5f88ef6965e389e840791fd1c6118595cbf986bed883f3b349d553e0f9f8e84f7a919fe43fc3f9c287d58c6c690ef8558047da7d64e34ea2b368626f4a449ac637db31e3f961198d6149d68a55878834f706c90d1395d32ea402b7a20e37ecdaae76af2526d5e4d2baa66a610b83728e8543643c715881d2a24c05820604fd1e6ba927b5bc07bc8bb2900cf409dd8e199a854dbb25b880c5ede354f37f4beab3e7ee910b7b155dd6c00684f32ba178bf4fa3a16d6c076ce0a8169f0ccb9dff85fcc8511022c32e5dc41054f67226deb8e1084ecbae3acd1e19ea8edccdcdface5715282ffba27bcd8ad23c6b06a0c14b428502ee4f4412e9a6a0fce4e2807e40625059a004821d9d5e2228aae8b4587535d74554fdca56c9eb9bbcd6046e591bedfa81676cbb3c1b36957c9419,packed 1 0x3473ffb65d9ec61db4161a047f517b70e3a646bd2ffa532962fe0bc365cdc0029b3e900bde3caff9ab10f058970781330ac284a1a38139797690a22a1d3c0ecf7607ff8a64515533a8043b094e947d3028cbb4aa61f1674ce8c022c400fb132bd8aaa96e53ee38d9e65558740f589583dc76dc113bf64f009135f3a9be61a9c406f4951ffc3250ae8053f09a285466231d409f95a4ec44b03464e9ce94c4de1e5fb693338c16a7a468a1bd41895d8bcf09ed2b6e106e95d433a1990fab553f816b6aad2b47d0532c547e2f1108538e813f7f786e03e50e75c7077e4cfe5042227818247d2a6988ebcc03123e46a89b70aed5e1d9483fb1e1b40116757fd85f28d8dc1ce877c6a5f3ec5a2db645fbcceb2fb486b32d0f65bd92a0a812ea9b725315ecdb490459e61c2642818b131750f15a283f31e4a09dda5ba971fb186ceeea77c561a56ccfc18bb1f88f2f9c858e60af5d983f9db7805dc996d55449ffc23c7b107be276c7069994495e0508b0f25bca4821a5dd4eba430c6298cf8789014543fc6fb114b27f4dc12776cbbf9b50f57d1a6c446377020c4e74972b15ac0e97320a7da88c1b3b578b5f21824ea328f98ad7b2b6c563d47b519035b05d8d29dad736b46d2d2e026f316afc78b999c36e92564cf0dd513bbd3f6b14579beffc292a54e54620f69b8d13a1a977010f32bba0d13c1637051615121e5aed268ec8dddeeb3360e49da2fd6e2b2f0b5371734d875f27502b7b3d1a74a19955972edf12fcf923978956f2b730d2f9e44ac76629d9d08caa23da77d912b4a1a4b198f2248cf825e46a6f3b4abe514375f22d5b2a3f9f2e288d2513358d1461dfbc605d99c23a7e556c280fb9c9e40f8428cebe39bbf0b6f2537b423ae4585af8f845eb800c7e279733387bf52ff40ee5f049dfc50df8e69c0e1fd328d116d1d7a620864ecf02f16dab82a579395ee89b6907169fee8aa97a9d3d0c50bb7cc42ed940b3392822e33b11c4c8bc2cbfb7804ffec672284b3ca5c29dec361ca7a315f10a]
theorem Z15:FBO Va 0 0:=Tz oC c19
lemma k28:KOk BD GD PD [(32,shared4,[0x45b2984b3b204aba9849ba10473a1045bda1dad01c74069d0197],1048576),(33,shared4,[0x5a1dac371f1e07a781e5e058731d1e8127a045cc6c7a029e80973199cc657],0),(66,shared4,[0x1c4b2c8ad84360747a1c9e871735c1e06c7a1a9e869735a1e00473589cd617],0),(67,shared4,[0x710d22b6146322a8da1d2c456a23151516148a689258a300a9d8da1d2c328ae0c438191e8627a185e8407],0),(36,shared4,[0x22b611146323181184c36c8044e44082731a0b02844c2251408068da1d2c5161259122b5128b0211046d0e964560608a4622452c2e59c044e4413141324621271430022723041922134505c43],0),(37,shared4,[0x1844518c041282d6874b008060c43],0),(38,shared4,[0x463611120b01443],0),(39,shared4,[0x611120b01443],54)]:=⟨oD,by decide+kernel⟩
lemma k29:KOk BE GE PE [(32,[4,17,20,34],packed 3 0x2f6b0f9aa0c052e6561bd89d6c34e9b5d5f68db92f65b22c93a15f3273f73503cd3d4eab35e345c644a64be8994cf8768f15336aef1661e8acdaa9321225b83e19fb7b1b939723fc485c596a410f5bfd624b1443141482f690af8656e3a9014a150e4cdd68df74b79e0f1995206b3f8574fa51af125fe6e39e4bfc29c62aaa004bde3d2b89812284daf5c566887143a3bf174f1500f67f15d143398,1310720),(33,[4,17,20,34],packed 3 0x5763c16a04da82aa3da61c4e6a7859dedb7e0703d486c4e1d42e51ed8f4b8688850ad760a9b60ae9fedaa4fcdf9276c2d754be6a34a9dc47b2d441cdcd908557d0912f21e6034d93aebae9af43c0b85f2df0b62f99cd1f9dfbf5a2a514d67c2ce7a1cd869374c1adbbb9a673874aaa086a072d1ed3635bc004186a11073f1256ca7b6dcd79b275bc1f631818b602ba522ba2125c1a6ad9c2bec5d893679d2530fb378aa574b84262d4c63aee275af21b0ffee606e1ae8ccecfd66db79ef71fc6d9dbadbb6b342631a11e4f6973f51bec5ef658253faaff6098379690c5fa6672af9043bedb0bcdb97ce94349ab3f8546e355372b5fece759f7f3819653b51a5adb7de76dc9b0f9e973d7fc2db3bcf242f02617e5b214a68f87ef77f1c1ce19cb80df2f17be0ebeff117099df96431404fc822127643afc0c5b09e3fb7b53bfc282cd9101e493a8e2951fb574ebde4a248f6ed3503f915cdef270e58b692e91b1a7a269b6dae63f0f8c1a39ba21e17a7bb1001c33af5c67a27510b1399eb4e685d48ee8a0ae91bd64b236cc2985259e2ba8d5e1ad80d4bca3d63660db31d7d7c6a91921eeb916a2dfca6ff5510368c038d8ea3475aba580487fc0cdbb2066c287070d2707761fc9ef6e3b0ecc899ff4e9ea48c5e1df8b7102c35fda80b079378be8849f6b1e6cab5fdca3bde7c845b0de5370870e2c6427e2354b70c3a4bd6f7fff7441d023883019d4793bcf5f8c0b410ec0523d64f926c34cccbf1d632fccb4620a47661a9173985338cc75721075c388fe1432c3f4d17fa557b2527f3ecdcd99cf6a25ea817f0444322ff27d24ae88ffe36dd31874ac7d61a2536e4d7df,0),(67,[4,17,20,34],packed 6 0x31558a6f7a3f82ba90e9708b6e56b01dc6b6cba8021119ffa811282269dddfe1107fa7f068a49f33ed1447714156e7f4d2c9366e5b53cb77512aa6f58ec637474321eb6dd5776bb17468f758f4ec861c6d161b24a7be5c36758a8bea5f0aad0640ec647c747597907e626b0cbf6687a01c4aafba937ed8dd02577dac9f15eb3ebf97485baeea4b0a902c21986e41d9a0be19c629e27f833ee389a6db47ebed5b5524601406c68d3dfadcf4e48d876e5ba5e4feb5daa9221ef0b8a6ed5048f043cc3883496690467c183a6a7d2697a00f98bd765fe9ddc2c432c06c83830aefb446b93dc1002b3dfeecd15e78ec4f4f65769efadc230d6220ea84b9708ee7d7ae82b3a4206cf741eb278a0b2960e45302db06bddf4c2e8842c612f9d014d3d762d28dfa841171299c6549f41b929d4d809e5dc48098e1ab68c049cef6d45b6bf36100133a318221ec3cfcf011ab8f3d57d00ec7e6457791a23c0b567fd4545f33f5b3ea8144c1ab5cd53c9b2d26fd03566fee11f4e2d032b049333680bb29c119cc996890ed68c7a54f6f362a837dc0137b30e458b9864b7c3ad0703f4fe25f07829fefc5c20ebfcb6f64358edf6445a751808c85742419ca4d470762e895123816763d9ccdbbb5394d12f5f6c0b83c45c42f5fcbe00586691dd7dd5df22fa079ea5142934f5cdd30a45d21d9e093d18cae1600b9fe4442d42012bea69f4cd0bbe546bf2f2e3f9535b0796f3970dd64515732df5a3a8c3a718a97f44ae6f16f6d61e2e5093be9248c7c7300324481f1a627f9c2aab343d403d03fd5fc3e03c06354c4f829327083dfa4235c7f1f5cd31f78eb538b0a2cd610d29f52f204f31592b71a78db3cf2d7ea8550b9a2d0acf941f6727a5dd4f15284bb7ea09ac5ac3553557acfe132878a6df998d134446b921b5df96a16911bae076d13278d6fbcac25627cac14a93ae1bbcdd0b93f262305fc97fd468cfdaa03704bdbf08c59710b6eff5a6d336f2b0b511ec4783f82ddc22687d03ed2f8eba5df8a0d6f73d3f25886b73978be5a20cee2bbee2c41ce9c405f1f4048b22543ba18479a711dbaf04579d3793a5096b7877cc8e5df7032ef424b86c4446a8204cfb11e252ed40a0ff259da1a3290f675c00afdc1f1592f,0),(36,[4,17,20,34],packed 6 0x4d9290af8c28130842a4a2aa21b201f2e6bbc7f479115b2f2d60398e3eaf036b7856d5fc93f00f99ce8d2055704fe52912b60f6bd4279b62b6e955d881f49584efff0066e8c1b4c81fefe5d80bd39f07bfce2b0fd96cac8d0811c23b4909cdf953e75f1424dee3d84c1f33f0e33b444f0906c8a54820c6fd13e57849d1a0f04c03329b7928222f912985ae39582ab9587b76c3a7427c8a1457656c1eba36fe986a9f8aad0fe4029d144b9872045d95d21e44eb3559b23a0cb35c4507557b00ec679b3225674fdbdae93f303c8e182e7dc908b8e73f0cafe92b510db390af91469cf91dbed00ae0ca9752c4847db190139eae9630b17592a786162d5be7c3aab7258cfd2853c4a83fd82d1a75310c49bb2140c41335c8c596bec6624c0b8d7e6887fa52f0ff273646c37013312638aa862840904c30ccfc2ab,0),(37,[4,17,20,34],packed 6 0x13c3a25a7d2f2b0fbd91029937a30a437028cda5a72f40d9ba238773503d0c6cd9de3d65880428372a0de07bebcec0a492935edd0ca427186172ca0f8d372832f6674386a1ee858c06ba5b0aa115114e5b55ba2514d41314348a6c2e3a499fa332c84cb1a5d9163232017c9fb363d09c1655912d608dd1615270b23,20)]:=⟨oE,by decide+kernel⟩
def Vp:=C BE 2 [4,17,20,34] 2
def S17:=(O 1 4 [0,5] (O 2 4 [0,5] (O 4 4 [0,5] (O 8 20 [5,1] (O 9 20 [0,5] (O 10 20 [0,5] (O 12 20 [0,5] (O 16 20 [5,1] (O 17 20 [0,5] (O 18 20 [0,5] (O 20 20 [0,5] (O 32 20 [5,1] (O 33 20 [0,5] (O 34 20 [0,5] (O 36 20 [0,5] (O 64 20 [5,1] (O 65 20 [0,5] (O 66 20 [0,5] (O 68 20 [0,5] (N 25 [1,2,13,14,12,24,25,26,97,98,96,36,37,38,48,49,50] (N 42 [3,7,10,123,120,130,127] (J 0) (J 1)) (J 2)))))))))))))))))))))
abbrev t17:=LC Vp GE PE S17 0 0
lemma c20:t17 0 3:=Tc oE [packed 7 0x91550a4149e05f5638ab8df640495a2408d29b0dd7fe65aa668a57dbc3da7b76f512077df0c35a00acabafe8973a38cd0d70f3544595a4440127facd36271d3e5f5483647a1f687ff8a8f1c3528468799fa4805eab7ca46f229e5e51f63eaabf18ba59f0884bf4aace32c0e6de6415d4f4966083cf1b8d888c10db0da882959c5e1bca951d58d70f595cf1bab23d4b6e2a7f49331397c40d3b48d19007469ac8bc3d1aa509be8c1e90ccfb46bca16756b2a60689b24b73275940ea1cfba26ef94bdebcc70010b64698674998550cfbefac78857ee1e430df84135b115ae91fafb9b57be3917016c5c330d1127924a25dae0842babde8e27adeec4dfb26fb12381287d4caf6907a5adf420e46697d16ff079560dbdb618a3f4f8d41e11d9744357576cab986ab23f5e4fb5153854b6b2e552a75d83fd5e0bc4259690b65ed968521ccad6a74a09bb365e9b2fba52139f24a90b3957d99bb28f7a796d4920f1d54c92371bde05c33740bab29872e73c4c219b5182f7de879c972815226315f1bb765870bc865b21bba6207c073b71702bbbc5a88b1ef09cb32f3493c718734f033a895efcd7111f41ecf6623e9966e0d7115b4aa2f6aac2068c1a5994456d8397499698a32e20fe9ad8b33714554814b6282ea8c8a5bc529a87d7a7ef9e8b0963be8aeacab5fb8872e38f26be3f680e0c093c88532aa46ca33581320786b52ab9a110ecac7d1a3cac4156dc203b412740e2073e28a05a14bd9ba662b72255a4453b0722331c2f7960bd044fa8a80cb50d7add6ff95475b1011f2ee6ea4c01fa2f670f56f2d4c6c1e2cbf5faab9ea44a2bf40f7f14843fe78bb9d304e01d12310b73b7e4e723cd000b22989060e3a069c373368904c0eaaa68aeb1ea00c2b1daeadac86ebf07ef2cb075a3b7c0095fbfd6ca0466,packed 6 0xdc78975e2c5b46c7efbf08127483b4e95525f47778e69d1f49fa72f787a4dc42db74a1df7305545dce5500925ef76501a629c1e125fab0b5c4b03dfa9b5e172d390801723846c2020ce6eabc45e376538490f9cb786278bc874c9376a2f6eab8a4373a01c0995469850a2287df380ecf0c54fedaf810634095fba5e596e68c8950ff81e816ed1939fab88444bcd5d4d556344e047d6f042e4d6a0483e20cba0d97651ec0f2d65ec7eca92618f30e5fda5f1bd46426c1c490b31be8f9b4929bffac91f2f521688f2131ea8410582b3fe32164b088e79d176ad1848f9686b782813b512294b1892ac1520592f448090f8118ffc272b4c0cade56f5dfc433a7b3a62c8e6d4865cfd0d499091ded6e109fa005cf122764f8941b0696ba2bb489cd5c9a6ddc2f83979aedad6bd8fb1086ead5caafeda3367481f3eab30f7166b1c29bbfcb3f9f3d1fcc5cc048cfa35ded14d813e89ca8d46b22410d85dffb1f28775fa949e6802af6ce67b0d9a1e32c33c38bf2666d8e19da7eb02b10747214f45ed1540e1fa067d5298ecc08515c5988582a8eee5278eab728d9e9c563548e095b9564c828295b3179e359fc4086ba712be9541b7d41a6e670536fb18c1141810f42cd36feaa6c41aebc5f4be0d93c279bb73591b17e69bd1d30852074d7b1db36cb213f1da58b6ef5dd7091c42cfb38b1ca64e65dd2b4f7d6d8147c9463fe240a31b83dfa1287694dfa4aa01119b9955ca0834d69a5a7b636f03ca26993f85586dac376c43d3573a4250d156eb316865f8aacc4c9b1ccac5d948a24e99228b58042690142eb738ca671e89049ad4a692823df6b61402e14b82db868e6056f5faf05d3fa4e28e59d64ea6e303dab112f01f6ba7c8cee9f763caed2fc0812d35d76413e30cbd9a7768e3aaf8c31dedcf2d4e3e4af06c51ec7c761908adc201d1c9f141dc2c36f54fd60f945197f24cc992426eed4d4a36779ef7e97ca10d6d1822907df97f3ffb2534d4f6c43aabcbd30ef6acf4348ba3df79383ec507650f2ca79a40018a694e3bfcf886cdd18d96c43341d58a2e298d74bdda13c91dbc7f97a06731c5ff1e4b250c238c00282b7dea37ecc8487cb7013b7a8bb74b6477f13d0937bd22df6f6034b0d825645776cf0f0d14dc09566547d3993a7482d300e6f6005bbcc3094236ed78ae980034d06dd,packed 6 0x25803457f3702d21e858ce0c8faf169cb0e08c331cab7f0cf9dfcaccdb3e6b7fb4de2ab85d1ce56129ee2d70c282edd3074392ff2ee249a25fa4c800e17b1933a154fccff7773898e05755ff74a4f2ff0392e2dd73ed4bc5ca8a276f074cfdb1d560a861f416ca53e99f2f305626f16fbc2eb0acc162d02376a575006e0a011e9e5d34f8afa5aa9150e6e4f120a4e9575e83de8081e121d714f3d5fdb3b21f3912b6cbed064a142d7ba706c221f21fe1a1adef2d9345c5bcfa5a02d88cfbf588c4bb45114010e6]
theorem Z1k:FBO Vp 0 0:=Tz oE c20
lemma k30:KOk BF GF PF [(32,shared0,[0x0],1179648),(33,shared0,[0x21e7875e1b7],0),(66,shared0,[0x899e257811e237809e017],0),(67,shared0,[0x440c78814e8852e107],0),(36,shared0,[0x8b268852e287],0),(37,shared0,[0x8c9a214b],0),(38,shared0,[0x1],0),(39,shared0,[0x1],0),(40,shared0,[0x1],0),(41,shared0,[0x0],18)]:=⟨oF,by decide+kernel⟩
end UCC
namespace UP
open Finset UnionClosed UC
open List (not_mem_nil nodup_cons getElem_mem mem_of_getElem contains_eq_mem getElem_map)
open Option (getD_some isSome_iff_exists)
def mkWf (ms:LF) (ws:LN) (wo:Nat) (a:Fin 12):Nat:=
 match Z3N ms a with
 | none=>wo
 | some i=>ws.getD i 0
lemma Z1y (ms:LF) (ws:LN) (wo:Nat) {a:Fin 12} (ha:a∉ms):
 mkWf ms ws wo a=wo:=by
 rw[mkWf,(Xw ms a).mpr ha]
lemma Z3d (ms:LF) (hn:ms.Nodup) (ws:LN) (hlen:ws.length=ms.length)
 (wo:Nat):ms.map (mkWf ms ws wo)=ws:=by
 apply List.ext_getElem (by simp[hlen]);intro i h1 h2
 have v0:i < ms.length:=by simpa using h1
 have v1:i < ws.length:=by simpa[hlen] using v0
 simp only[ql,mkWf,Q7 ms hn i v0];simp[List.getD_eq_getElem?_getD,v1]
lemma Zy (f:WF):
 ∀ (l:LF),l.Nodup->∑ a∈l.toFinset,f a=(l.map f).sum
 | [],_=>by simp
 | x :: xs,hnd=>by
  rw[q4] at hnd
  have hx:x∉xs.toFinset:=by simpa[qM] using hnd.1
  simp only[List.toFinset_cons,sum_insert hx,List.map_cons,List.sum_cons];rw[Zy f xs hnd.2]
lemma Z4n (ms:LF) (hn:ms.Nodup) (ws:LN) (hlen:ws.length=ms.length)
 (wo:Nat):(∑ a:Fin 12,mkWf ms ws wo a)=ws.sum+(12-ms.length)*wo:=by
 have v0:ms.toFinset.card=ms.length:=qT hn
 have v1:ms.toFinsetᶜ.card=12-ms.length:=by rw[qu,qCf,v0]
 have v4:Disjoint ms.toFinset ms.toFinsetᶜ:=disjoint_compl_right
 have v3:ms.toFinset∪ms.toFinsetᶜ=univ:=by
  ext x;simp
 rw[← v3,sum_union v4]
 have v5:∑ a∈ms.toFinset,mkWf ms ws wo a=ws.sum:=by rw[Zy (mkWf ms ws wo) ms hn,Z3d ms hn ws hlen wo]
 have v6:∑ a∈ms.toFinsetᶜ,mkWf ms ws wo a=(12-ms.length)*wo:=by
  have v2:∑ a∈ms.toFinsetᶜ,mkWf ms ws wo a=∑ _a∈ms.toFinsetᶜ,wo:=
   qh rfl (fun a ha=>Z1y ms ws wo (fun hm=>
    (mem_compl.mp ha) (qM.mpr hm)))
  rw[v2,sum_const,smul_eq_mul,v1]
 rw[v5,v6]
lemma VD (ms:LF) (wf:WF) (wo:Nat)
 (hwo:∀ a∉ms,wf a=wo) (X:SF):
 (∑ i∈X,wf i)=(X \ ms.toFinset).card*wo+∑ i∈X∩ms.toFinset,wf i:=by
 have v0:X=(X \ ms.toFinset)∪(X∩ms.toFinset):=(qSu X ms.toFinset).symm
 conv_lhs=>rw[v0]
 rw[sum_union (disjoint_sdiff_inter X ms.toFinset)];congr 1;have v1:∑ i∈X \ ms.toFinset,wf i=∑ _i∈X \ ms.toFinset,wo:=
  qh rfl (fun i hi=>hwo i (fun hm=>(qSd.mp hi).2 (qM.mpr hm)))
 rw[v1,sum_const,smul_eq_mul]
lemma ZR (F:SS) (ms:LF)
 (wf:WF) (wo W:Nat) (hwo:∀ a∉ms,wf a=wo):
 (∑ X∈F,(2*((∑ i∈X,wf i:Nat):Int)-(W:Int)))=
  ∑ K∈ms.toFinsetᶜ.powerset,∑ A∈pF F ms.toFinset K,
   (2*((K.card*wo+∑ i∈A,wf i:Nat):Int)-(W:Int)):=by
 have v1:∀ X∈F,X \ ms.toFinset∈ms.toFinsetᶜ.powerset:=fun X _=>
  q7.mpr (fun i hi=>mem_compl.mpr (qSd.mp hi).2)
 rw[show (∑ X∈F,(2*((∑ i∈X,wf i:Nat):Int)-(W:Int)))=
  ∑ X∈F,(2*(((X \ ms.toFinset).card*wo+∑ i∈X∩ms.toFinset,wf i:Nat):Int)-
   (W:Int)) from qh rfl (fun X _=>by rw[VD ms wf wo hwo X])]
 rw[← qj v1];apply qh rfl;intro K _;have v0:Set.InjOn (fun X:SF=>X∩ms.toFinset)
  (F.filter (fun X=>X \ ms.toFinset=K):Set (SF)):=by
  intro X₁ hX₁ X₂ hX₂ heq;dsimp only at heq;have hK₁:X₁ \ ms.toFinset=K:=(qF.mp hX₁).2;have hK₂:X₂ \ ms.toFinset=K:=(qF.mp hX₂).2
  calc X₁=(X₁ \ ms.toFinset)∪(X₁∩ms.toFinset):=(qSu X₁ _).symm
   _=K∪(X₂∩ms.toFinset):=by rw[hK₁,heq]
   _=(X₂ \ ms.toFinset)∪(X₂∩ms.toFinset):=by rw[hK₂]
   _=X₂:=qSu X₂ _
 dsimp[pF];rw[sum_image v0];exact qh rfl (fun X hX=>by rw[(qF.mp hX).2])
lemma fIS (F:SS) (w:WF)
 (hsh:(0:Int)≤ ∑ X∈F,(2*((∑ i∈X,w i:Nat):Int)-((∑ i,w i:Nat):Int))):
 F.card*(∑ i,w i)≤ 2*(∑ X∈F,∑ i∈X,w i):=by
 have v0:(∑ X∈F,(2*((∑ i∈X,w i:Nat):Int)-((∑ i,w i:Nat):Int)))=
  2*((∑ X∈F,∑ i∈X,w i:Nat):Int)-((F.card*(∑ i,w i):Nat):Int):=by
  rw[sum_sub_distrib,← mul_sum];simp[sum_const,Nat.cast_sum,Nat.cast_mul]
 rw[v0] at hsh;omega
lemma mPF {F:SS} {M X:SF} (hXF:X∈F):
 X∩M∈pF F M (X \ M):=
 qI.mpr ⟨X,qF.mpr ⟨hXF,rfl⟩,rfl⟩
lemma Z4 {F:SS} (h0:∅∈F) (M:SF):
 ∅∈pF F M ∅:=by
 simpa using mPF h0 (M:=M)
lemma Z2 {F:SS} {M K:SF}
 (hK:K∈F) (hKM:K⊆Mᶜ):∅∈pF F M K:=by
 have v0:Disjoint K M:=disjoint_left.mpr (fun a haK haM=>(mem_compl.mp (hKM haK)) haM);have h1:K \ M=K:=sdiff_eq_left.mpr v0;have h2:K∩M=∅:=disjoint_iff_inter_eq_empty.mp v0;simpa[h1,h2] using mPF hK (M:=M)
lemma Z6 {F:SS} (huniv:univ∈F)
 (M:SF):M∈pF F M Mᶜ:=by
 have h1:(univ:SF)\ M=Mᶜ:=by ext x;simp
 have h2:(univ:SF)∩M=M:=univ_inter M;simpa[h1,h2] using mPF huniv (M:=M)
lemma XV {cf:Cfg} {tP tN:Nat}
 (hok:VW cf tP tN)
 {ms:LF} (hn:ms.Nodup) (hr:ms.length=cf.r)
 (hwl:cf.ws.length=cf.r)
 {F:SS} (huc:iUC F)
 (hlow:cf.mS≠0->∀ X∈F,X.Nonempty->cf.mS≤ X.card)
 (jC:∀ t∈cf.tg,t≠0->¬ Z3r t F)
 (hgF:∀ g∈cf.gS,Z3L ms g∈F)
 {K:SF} (hK:K⊆ms.toFinsetᶜ) (hk:K.card=cf.k)
 (hcp:cf.uC≠0->
  ((pF F ms.toFinset K).filter (fun A=>A.card=1)).card≤
   (if cf.uC=2 then 3 else 2))
 (hbot:cf.mS≠0->(cf.k=0∨cf.fE=true)->∅∈pF F ms.toFinset K)
 (htop:cf.mS≠0->cf.k=12-cf.r->ms.toFinset∈pF F ms.toFinset K)
 (hno0:cf.fN=true->∅∉pF F ms.toFinset K):
 (tP:Int)-(tN:Int)≤ ∑ A∈pF F ms.toFinset K,
  (2*((K.card*cf.wo+∑ i∈A,mkWf ms cf.ws cf.wo i:Nat):Int)-
   (cf.W:Int)):=by
 let wf:=mkWf ms cf.ws cf.wo
 have v0:(ms++K.toList).Nodup:=by
  rw[qV];refine ⟨hn,K.nodup_toList,fun a ha b hb heq=>?_⟩;subst heq;exact (mem_compl.mp (hK (qp.mp hb))) (qM.mpr ha)
 have v1:K.toList.toFinset=K:=by ext x;simp
 have v2:Z3Z cf ms K.toList wf F (pF F ms.toFinset K):=by
  refine ⟨v0,hr,?_,?_,huc,hlow,jC,fun _=>hgF,?_,?_,?_,?_,?_⟩
  · rw[q3,hk]
  · exact (Z3d ms hn cf.ws (hr ▸ hwl) cf.wo).symm
  · simp
  · intro g hg A hA;exact projFiber_op huc (hgF g hg) (Yg ms g) K A hA
  · intro hms A hA
    obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf;by_cases hXe:X=∅
    · subst hXe;left
      have v4:K=∅:=by simpa using hXK.symm
      exact ⟨by rw[← hk,v4,card_empty],by simp⟩
    · right
      have hcardX:X.card=K.card+(X∩ms.toFinset).card:=by
       have h1:=(qSu X ms.toFinset).symm;have h2:=disjoint_sdiff_inter X ms.toFinset
       calc X.card=((X \ ms.toFinset)∪(X∩ms.toFinset)).card:=congrArg card h1
        _=(X \ ms.toFinset).card+(X∩ms.toFinset).card:=qCu h2
        _=K.card+(X∩ms.toFinset).card:=by rw[hXK]
      have:=hlow hms X hXF (qNe.mpr hXe);omega
  · simpa[v1] using hcp
  · exact hno0
 have v3:=hok ms K.toList wf F (pF F ms.toFinset K)
  v2 hbot (by simpa[v1] using htop)
 simpa[hk] using v3
lemma ZD {F:SS} {M:SF}
 (hFM:∀ A∈F,A⊆M):pF F M ∅=F:=by
 ext A;simp only[pF,qI,qF];constructor
 · rintro ⟨X,⟨hXF,_⟩,rfl⟩
   rwa[inter_eq_left.mpr (hFM X hXF)]
 · intro hAF;refine ⟨A,⟨hAF,qi.mpr (hFM A hAF)⟩,inter_eq_left.mpr (hFM A hAF)⟩
lemma VE {cf:Cfg} (hok:VW cf 0 0)
 (hm0:cf.mS=0) (hk0:cf.k=0) (ht:cf.tg=[]) (huc0:cf.uC=0)
 (hfne:cf.fN=false) (hwo0:cf.wo=0)
 {ms:LF} (hn:ms.Nodup) (hr:ms.length=cf.r)
 (hwl:cf.ws.length=cf.r)
 {F:SS} (huc:iUC F)
 (hgF:∀ g∈cf.gS,Z3L ms g∈F)
 (K:SF):
 (0:Int)≤ ∑ A∈pF F ms.toFinset K,
  (2*((K.card*cf.wo+∑ i∈A,mkWf ms cf.ws cf.wo i:Nat):Int)-
   (cf.W:Int)):=by
 let wf:=mkWf ms cf.ws cf.wo;let FK:=pF F ms.toFinset K;have v3:iUC FK:=fun A hA B hB=>by
  obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨Y,hYf,rfl⟩:=qI.mp hB;obtain ⟨hXF,hXK⟩:=qF.mp hXf;obtain ⟨hYF,hYK⟩:=qF.mp hYf;refine qI.mpr ⟨X∪Y,qF.mpr ⟨huc X hXF Y hYF,?_⟩,?_⟩
  · rw[union_sdiff_distrib,hXK,hYK,union_idempotent]
  · exact qq X Y ms.toFinset
 have v1:(ms++([]:LF)).Nodup:=by simpa using hn
 have v2:∀ A∈FK,A⊆ms.toFinset:=pFS F ms.toFinset K
 have v4:Z3Z cf ms [] wf FK FK:=by
  refine ⟨v1,hr,?_,?_,v3,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp[hk0]
  · exact (Z3d ms hn cf.ws (hr ▸ hwl) cf.wo).symm
  · intro hms;exact False.elim (hms hm0)
  · intro t htm;rw[ht] at htm;simp at htm
  · intro hms;exact False.elim (hms hm0)
  · simp only[List.toFinset_nil];exact (ZD v2).symm
  · intro g hg A hA;exact projFiber_op huc (hgF g hg) (Yg ms g) K A hA
  · intro hms;exact False.elim (hms hm0)
  · intro hu;exact False.elim (hu huc0)
  · intro hf;rw[hfne] at hf;simp at hf
 have v0:=hok ms [] wf FK FK v4
  (fun hms=>False.elim (hms hm0)) (fun hms=>False.elim (hms hm0))
 dsimp only[FK,wf] at v0;simp only[CharP.cast_eq_zero,sub_zero,hwo0,mul_zero,zero_add] at v0 ⊢;exact v0
lemma ZS {F:SS} {M K A:SF}
 (hA:A∈pF F M K):A∪K∈F:=by
 obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf
 have v0:(X∩M)∪K=X:=by rw[← hXK,union_comm,qSu]
 rwa[v0]
lemma Zd {α:Type*} [DecidableEq α] {S:Finset α} (h3:3≤ S.card):
 ∃ x y z,x∈S∧y∈S∧z∈S∧x≠y∧x≠z∧y≠z:=by
 obtain ⟨T,hTS,hTc⟩:=exists_subset_card_eq h3;have hnd:=T.nodup_toList
 have v0:T.toList.length=3:=by rw[q3,hTc]
 rcases hL:T.toList with _|⟨x,_|⟨y,_|⟨z,_|_⟩⟩⟩<;>simp[hL] at v0
 rw[hL] at hnd;simp only[q4,qC,qNm,qs,not_or,
  not_false_eq_true,List.nodup_nil,and_true] at hnd
 refine ⟨x,y,z,hTS (qp.mp (hL ▸ qG)),
  hTS (qp.mp (hL ▸ by simp)),hTS (qp.mp (hL ▸ by simp)),
  hnd.1.1,hnd.1.2,hnd.2⟩
lemma Zq {α:Type*} [DecidableEq α] {S:Finset α} (h4:4≤ S.card):
 ∃ x y z w,x∈S∧y∈S∧z∈S∧w∈S∧
  x≠y∧x≠z∧x≠w∧y≠z∧y≠w∧z≠w:=by
 obtain ⟨T,hTS,hTc⟩:=exists_subset_card_eq h4;have hnd:=T.nodup_toList
 have v0:T.toList.length=4:=by rw[q3,hTc]
 rcases hL:T.toList with _|⟨x,_|⟨y,_|⟨z,_|⟨w,_|_⟩⟩⟩⟩<;>simp[hL] at v0
 rw[hL] at hnd;simp only[q4,qC,qNm,qs,not_or,
  not_false_eq_true,List.nodup_nil,and_true] at hnd
 refine ⟨x,y,z,w,hTS (qp.mp (hL ▸ qG)),
  hTS (qp.mp (hL ▸ by simp)),hTS (qp.mp (hL ▸ by simp)),
  hTS (qp.mp (hL ▸ by simp)),
  hnd.1.1,hnd.1.2.1,hnd.1.2.2,hnd.2.1.1,hnd.2.1.2,hnd.2.2⟩
lemma Xi {F:SS} (hq3:¬ Z5g F)
 {M K:SF} (hK:K⊆Mᶜ) (hk2:K.card=2):
 ((pF F M K).filter (fun A=>A.card=1)).card≤ 2:=by
 by_contra hgt;obtain ⟨A1,A2,A3,h1,h2,h3,h12,h13,h23⟩:=
  Zd (S:=(pF F M K).filter (fun A=>A.card=1)) (by omega)
 obtain ⟨h1p,h1c⟩:=qF.mp h1;obtain ⟨h2p,h2c⟩:=qF.mp h2;obtain ⟨h3p,h3c⟩:=qF.mp h3;obtain ⟨x1,rfl⟩:=qC1.mp h1c;obtain ⟨x2,rfl⟩:=qC1.mp h2c;obtain ⟨x3,rfl⟩:=qC1.mp h3c;have v7:x1≠x2:=fun h=>h12 (by rw[h]);have v2:x1≠x3:=fun h=>h13 (by rw[h]);have v3:x2≠x3:=fun h=>h23 (by rw[h]);have hm1:x1∈M:=(pFS F M K _ h1p) (qMs _);have hm2:x2∈M:=(pFS F M K _ h2p) (qMs _);have hm3:x3∈M:=(pFS F M K _ h3p) (qMs _);have v0:x1∉K:=fun h=>(mem_compl.mp (hK h)) hm1;have v1:x2∉K:=fun h=>(mem_compl.mp (hK h)) hm2;have v5:x3∉K:=fun h=>(mem_compl.mp (hK h)) hm3
 have hX1:insert x1 K∈F:=by simpa[singleton_union] using ZS h1p
 have hX2:insert x2 K∈F:=by simpa[singleton_union] using ZS h2p
 have hX3:insert x3 K∈F:=by simpa[singleton_union] using ZS h3p
 have hc1:(insert x1 K).card=3:=by rw[card_insert_of_notMem v0,hk2]
 have hc2:(insert x2 K).card=3:=by rw[card_insert_of_notMem v1,hk2]
 have hc3:(insert x3 K).card=3:=by rw[card_insert_of_notMem v5,hk2]
 have v8:insert x1 K≠insert x2 K:=fun heq=>v0 (by
  have:=mem_insert_self x1 K;rw[heq] at this;exact (qo.mp this).resolve_left v7)
 have v9:insert x1 K≠insert x3 K:=fun heq=>v0 (by
  have:=mem_insert_self x1 K;rw[heq] at this;exact (qo.mp this).resolve_left v2)
 have v4:insert x2 K≠insert x3 K:=fun heq=>v1 (by
  have:=mem_insert_self x2 K;rw[heq] at this;exact (qo.mp this).resolve_left v3)
 have hu:(insert x1 K∪insert x2 K∪insert x3 K).card≤ 5:=by
  have v6:insert x1 K∪insert x2 K∪insert x3 K⊆insert x1 (insert x2 (insert x3 K)):=by
   intro a ha;simp only[mem_union,qo] at ha ⊢;tauto
  have hc:=(qL v6).trans (card_insert_le _ _);have hc':=hc.trans (Nat.add_le_add_right (card_insert_le _ _) 1);have hc'':=hc'.trans (Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1);omega
 exact hq3 ⟨_,hX1,_,hX2,_,hX3,v8,v9,v4,hc1,hc2,hc3,hu⟩
lemma YA {F:SS} (hf12:uN 12 F)
 {M K:SF} (hK:K⊆Mᶜ) (hk3:K.card=3):
 ((pF F M K).filter (fun A=>A.card=1)).card≤ 2:=by
 by_contra hgt;obtain ⟨A1,A2,A3,h1,h2,h3,h12,h13,h23⟩:=
  Zd (S:=(pF F M K).filter (fun A=>A.card=1)) (by omega)
 obtain ⟨h1p,h1c⟩:=qF.mp h1;obtain ⟨h2p,h2c⟩:=qF.mp h2;obtain ⟨h3p,h3c⟩:=qF.mp h3;obtain ⟨x1,rfl⟩:=qC1.mp h1c;obtain ⟨x2,rfl⟩:=qC1.mp h2c;obtain ⟨x3,rfl⟩:=qC1.mp h3c;have hm1:x1∈M:=(pFS F M K _ h1p) (qMs _);have hm2:x2∈M:=(pFS F M K _ h2p) (qMs _);have hm3:x3∈M:=(pFS F M K _ h3p) (qMs _);rcases hKL:K.toList with _|⟨k0,_|⟨k1,_|⟨k2,_|_⟩⟩⟩
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 swap
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 have v3:=K.nodup_toList;rw[hKL] at v3;have v2:∀ z∈[k0,k1,k2],z∈K:=fun z hz=>qp.mp (hKL ▸ hz);have v8:x1≠x2:=fun h=>h12 (by rw[h]);have v7:x1≠x3:=fun h=>h13 (by rw[h]);have v4:x2≠x3:=fun h=>h23 (by rw[h]);let ms':=[k0,k1,k2,x1,x2,x3]
 have v5:ms'.Nodup:=by
   rw[show ms'=[k0,k1,k2]++[x1,x2,x3] from rfl,qV];refine ⟨v3,by simp[v8,v7,v4],fun a ha b hb v0=>?_⟩;subst v0;have v9:a∈K:=v2 a ha
   have hbM:a∈M:=by
    simp only[qC,qNm,qs] at hb
    rcases hb with rfl|rfl|rfl<;>assumption
   exact (mem_compl.mp (hK v9)) hbM
 have v6:({k0,k1,k2}:SF)=K:=by
   ext a;simp only[qo,qb];have:=qp (a:=a) (s:=K);rw[hKL] at this;simpa[qC] using this
 have v1:∀ n:Nat,n % 8=7->Z3L [k0,k1,k2] n=K:=by
   intro n hn7
   have h1:n % 2=1:=by omega
   have h2:(n/2)% 2=1:=by omega
   have h3:(n/2/2)% 2=1:=by omega
   simp only[Z3L,h1,h2,h3,↓reduceIte];simpa[Z3L] using v6
 apply hf12 ⟨by decide,ms',v5,by simp[ms',Z4Y],fun g hg=>?_⟩;simp only[Z3Q,qC,qNm,qs] at hg;rcases hg with rfl|rfl|rfl
 · have v0:Z3L ms' 15={x1}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3] from rfl,Yh,v1 15 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h1p
 · have v0:Z3L ms' 23={x2}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3] from rfl,Yh,v1 23 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h2p
 · have v0:Z3L ms' 39={x3}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3] from rfl,Yh,v1 39 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h3p
lemma Xj {F:SS} (hf8:uN 8 F)
 {M K:SF} (hK:K⊆Mᶜ) (hk3:K.card=3):
 ((pF F M K).filter (fun A=>A.card=1)).card≤ 3:=by
 by_contra hgt;obtain ⟨A1,A2,A3,A4,h1,h2,h3,h4,h12,h13,h14,h23,h24,h34⟩:=
  Zq (S:=(pF F M K).filter (fun A=>A.card=1)) (by omega)
 obtain ⟨h1p,h1c⟩:=qF.mp h1;obtain ⟨h2p,h2c⟩:=qF.mp h2;obtain ⟨h3p,h3c⟩:=qF.mp h3;obtain ⟨h4p,h4c⟩:=qF.mp h4;obtain ⟨x1,rfl⟩:=qC1.mp h1c;obtain ⟨x2,rfl⟩:=qC1.mp h2c;obtain ⟨x3,rfl⟩:=qC1.mp h3c;obtain ⟨x4,rfl⟩:=qC1.mp h4c;have hm1:x1∈M:=(pFS F M K _ h1p) (qMs _);have hm2:x2∈M:=(pFS F M K _ h2p) (qMs _);have hm3:x3∈M:=(pFS F M K _ h3p) (qMs _);have hm4:x4∈M:=(pFS F M K _ h4p) (qMs _);rcases hKL:K.toList with _|⟨k0,_|⟨k1,_|⟨k2,_|_⟩⟩⟩
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 swap
 · have:=K.length_toList;rw[hKL] at this;simp[hk3] at this
 have v3:=K.nodup_toList;rw[hKL] at v3;have v2:∀ z∈[k0,k1,k2],z∈K:=fun z hz=>qp.mp (hKL ▸ hz);have v11:x1≠x2:=fun h=>h12 (by rw[h]);have v10:x1≠x3:=fun h=>h13 (by rw[h]);have v8:x1≠x4:=fun h=>h14 (by rw[h]);have v6:x2≠x3:=fun h=>h23 (by rw[h]);have v4:x2≠x4:=fun h=>h24 (by rw[h]);have v5:x3≠x4:=fun h=>h34 (by rw[h]);let ms':=[k0,k1,k2,x1,x2,x3,x4]
 have v7:ms'.Nodup:=by
   rw[show ms'=[k0,k1,k2]++[x1,x2,x3,x4] from rfl,qV];refine ⟨v3,by simp[v11,v10,v8,v6,v4,v5],fun a ha b hb v0=>?_⟩;subst v0;have haK:a∈K:=v2 a ha
   have hbM:a∈M:=by
    simp only[qC,qNm,qs] at hb
    rcases hb with rfl|rfl|rfl|rfl<;>assumption
   exact (mem_compl.mp (hK haK)) hbM
 have v9:({k0,k1,k2}:SF)=K:=by
   ext a;simp only[qo,qb];have:=qp (a:=a) (s:=K);rw[hKL] at this;simpa[qC] using this
 have v1:∀ n:Nat,n % 8=7->Z3L [k0,k1,k2] n=K:=by
   intro n hn7
   have h1:n % 2=1:=by omega
   have h2:(n/2)% 2=1:=by omega
   have h3:(n/2/2)% 2=1:=by omega
   simp only[Z3L,h1,h2,h3,↓reduceIte];simpa[Z3L] using v9
 apply hf8 ⟨by decide,ms',v7,by simp[ms',Z4Y],fun g hg=>?_⟩;simp only[Z3Q,qC,qNm,qs] at hg;rcases hg with rfl|rfl|rfl|rfl
 · have v0:Z3L ms' 15={x1}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3,x4] from rfl,Yh,v1 15 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h1p
 · have v0:Z3L ms' 23={x2}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3,x4] from rfl,Yh,v1 23 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h2p
 · have v0:Z3L ms' 39={x3}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3,x4] from rfl,Yh,v1 39 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h3p
 · have v0:Z3L ms' 71={x4}∪K:=by
    rw[show ms'=[k0,k1,k2]++[x1,x2,x3,x4] from rfl,Yh,v1 71 rfl];simp[Z3L,union_comm]
   rw[v0];exact ZS h4p
end UP
namespace UP
open Finset UnionClosed UC UCC
open List (not_mem_nil nodup_cons getElem_mem mem_of_getElem contains_eq_mem getElem_map)
open Option (getD_some isSome_iff_exists)
lemma YB {cf:Cfg} (hok:VW cf 0 0)
 (hm0:cf.mS=0) (hk0:cf.k=0) (ht:cf.tg=[]) (huc0:cf.uC=0)
 (hfne:cf.fN=false) (hwo0:cf.wo=0)
 (hwl:cf.ws.length=cf.r) (hW_pos:0 < cf.W)
 (hW_sum:cf.ws.sum=cf.W)
 {ms:LF} (hn:ms.Nodup) (hr:ms.length=cf.r)
 {F:SS} (huc:iUC F)
 (hgF:∀ g∈cf.gS,Z3L ms g∈F):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 let wf:=mkWf ms cf.ws 0
 have hsum:(∑ i:Fin 12,wf i)=cf.W:=by
  have:=Z4n ms hn cf.ws (hr ▸ hwl) 0;simpa[wf,hW_sum] using this
 refine ⟨wf,hW_pos.trans_eq hsum.symm,fIS F wf ?_⟩;have v0:∀ a∉ms,wf a=0:=fun a ha=>Z1y ms cf.ws 0 ha;rw[hsum,ZR F ms wf 0 cf.W v0];apply sum_nonneg;intro K _;have v1:=VE hok hm0 hk0 ht huc0 hfne hwo0 hn hr hwl huc hgF K;simpa[hwo0] using v1
lemma YC {cf:Cfg} (hok:VW cf 0 0)
 (hm0:cf.mS=0) (hk0:cf.k=0) (ht:cf.tg=[]) (huc0:cf.uC=0)
 (hfne:cf.fN=false) (hwo0:cf.wo=0)
 (hwl:cf.ws.length=cf.r) (hW_pos:0 < cf.W)
 (hW_sum:cf.ws.sum=cf.W)
 {F:SS} (huc:iUC F)
 {ms0:LF} (hn0:ms0.Nodup) (hr0:ms0.length=cf.r)
 {p:LN} (hpLen:p.length=cf.r) (hpNd:p.Nodup) (hpLt:∀ j∈p,j < cf.r)
 (hgF:∀ g∈cf.gS,Z3L ms0 (Z1J p g)∈F):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 let ms:=p.map (fun j=>ms0.getD j 0);have v0:∀ j∈p,j < ms0.length:=fun j hj=>hr0 ▸ hpLt j hj
 have hn:ms.Nodup:=by
  rw[qN];intro a b hab
  have ha:a.val < p.length:=by simpa[ms] using a.isLt
  have hb:b.val < p.length:=by simpa[ms] using b.isLt
  have v2:p[a.val]< ms0.length:=v0 _ (qd ha);have v1:p[b.val]< ms0.length:=v0 _ (qd hb);simp only[ms,ql,List.getD_eq_getElem?_getD,
   List.getElem?_eq_getElem v2,List.getElem?_eq_getElem v1,qt] at hab
  have v3:p[a.val]=p[b.val]:=
   Fin.val_eq_of_eq ((qN.mp hn0)
    (a₁:=⟨p[a.val],v2⟩) (a₂:=⟨p[b.val],v1⟩) hab)
  exact Fin.ext (congrArg (Fin.val:Fin p.length->Nat) ((qN.mp hpNd)
   (a₁:=⟨a.val,ha⟩) (a₂:=⟨b.val,hb⟩) v3))
 have hr:ms.length=cf.r:=by simp[ms,hpLen]
 refine YB hok hm0 hk0 ht huc0 hfne hwo0 hwl hW_pos hW_sum hn hr huc ?_;intro g hgg;rw[show ms=p.map (fun j=>ms0.getD j 0) from rfl,Zu ms0 p v0 g];exact hgF g hgg
def Z4o:List (LN):=
 let s:=[0,1,2,3]
 s.flatMap fun a=>(s.erase a).flatMap fun b=>
 ((s.erase a).erase b).flatMap fun c=>
 (((s.erase a).erase b).erase c).map fun d=>[a,b,c,d]
def Z4p:List (LN):=
 let s:=[0,1,2,3,4]
 s.flatMap fun a=>(s.erase a).flatMap fun b=>
 ((s.erase a).erase b).flatMap fun c=>
 (((s.erase a).erase b).erase c).flatMap fun d=>
 ((((s.erase a).erase b).erase c).erase d).map fun e=>[a,b,c,d,e]
def Xk (pS:List (LN)) (r:Nat) (gs ws:LN):Option (LN):=
 pS.find? (fun p=>p.length==r&&p.Nodup&&p.all (· < r)&&
  gs.all (fun g=>ws.contains (Z1J p g)))
def Z3e (m0 m1 m2:Nat):Nat × LN:=
 let ws:=[m0,m1,m2]
 match Xk Z4p 5 [7,11,19] ws with
 | some p=>(1,p)
 | none=>
  match Xk Z4p 5 [7,11,21] ws with
  | some p=>(2,p)
  | none=>
   match Xk Z4p 5 [7,11,28] ws with
   | some p=>(3,p)
   | none=>(0,[])
def Y5 (x:Nat):LN->Option (Nat × Nat)
 | []=>none
 | y :: ys=>if Z5o 6 (Z5r 6 x y)==2 then some (x,y) else Y5 x ys
def Xl:LN->Option (Nat × Nat)
 | []=>none
 | x :: xs=>
  match Y5 x xs with
  | some pr=>some pr
  | none=>Xl xs
def Z3F (m0 m1 m2 m3:Nat):Nat × LN:=
 let ws:=[m0,m1,m2,m3]
 match Xl ws with
 | some (x,y)=>
  let p:=Z1K 6 (Z5r 6 x y)++Z1K 6 (Z4X 6 x y)++
   Z1K 6 (Z4X 6 y x)++Z1K 6 (Z4X 6 63 (or7 x y))
  if p.length==6&&p.Nodup&&p.all (· < 6)&&
   [7,11,52,56].all (fun g=>ws.contains (Z1J p g)) then
   (0,p)
  else (2,[])
 | none=>
  let a0:=Z1K 6 (Z5r 6 m0 m1);let rx:=Z1K 6 (Z4X 6 m0 m1);let ry:=Z1K 6 (Z4X 6 m1 m0);let rz:=Z1K 6 (Z4X 6 63 (or7 m0 m1))
  match rx,ry with
  | [x0,x1],[y0,y1]=>
   let cands:=[a0++[x0,x1,y0,y1]++rz,a0++[x1,x0,y0,y1]++rz,
    a0++[x0,x1,y1,y0]++rz,a0++[x1,x0,y1,y0]++rz]
   match cands.find? (fun p=>p.length==6&&p.Nodup&&p.all (· < 6)&&
    [7,25,42,52].all (fun g=>ws.contains (Z1J p g))) with
   | some p=>(1,p)
   | none=>(2,[])
  | _,_=>(2,[])
lemma XW:
 let s3:=(List.range 16).filter (fun m=>Z5o 4 m==3)
 s3.all (fun m0=>
  let s1:=s3.filter (m0 < ·)
  s1.all (fun m1=>
   let s2:=s1.filter (m1 < ·)
   s2.all (fun m2=>
    (Xk Z4o 4 [7,11,13] [m0,m1,m2]).isSome)))=true:=by
 decide+kernel
lemma XX:
 let s3:=(List.range 32).filter (fun m=>Z5o 5 m==3)
 s3.all (fun m0=>
  let s1:=s3.filter (m0 < ·)
  s1.all (fun m1=>
   let s2:=s1.filter (m1 < ·)
   s2.all (fun m2=>
    !(Z5o 5 (or7 (or7 m0 m1) m2)==5)||
    let res:=Z3e m0 m1 m2;let gs:=if res.1==1 then [7,11,19] else if res.1==2 then [7,11,21] else [7,11,28]
    (res.1==1||res.1==2||res.1==3)&&
     res.2.length==5&&res.2.Nodup&&res.2.all (· < 5)&&
     gs.all (fun g=>[m0,m1,m2].contains (Z1J res.2 g)))))=true:=by
 decide+kernel
lemma XY:
 let s3:=(List.range 64).filter (fun m=>Z5o 6 m==3)
 s3.all (fun m0=>
  let s1:=s3.filter (m0 < ·)
  s1.all (fun m1=>
   let s2:=s1.filter (m1 < ·)
   s2.all (fun m2=>
    !(Z5o 6 (or7 (or7 m0 m1) m2)==6)||
    let s4:=s2.filter (m2 < ·)
    s4.all (fun m3=>
     !(Z5o 6 (or7 (or7 m0 m1) m3)==6&&
      Z5o 6 (or7 (or7 m0 m2) m3)==6&&Z5o 6 (or7 (or7 m1 m2) m3)==6)||
     let res:=Z3F m0 m1 m2 m3;let gs:=if res.1==0 then [7,11,52,56] else [7,25,42,52]
     (res.1==0||res.1==1)&&
      res.2.length==6&&res.2.Nodup&&res.2.all (· < 6)&&
      gs.all (fun g=>[m0,m1,m2,m3].contains (Z1J res.2 g))))))=true:=by
 decide+kernel
def Z5d (x:Nat):LN->LN
 | []=>[x]
 | y :: ys=>if x≤ y then x :: y :: ys else y :: Z5d x ys
def Z4U:LN->LN
 | []=>[]
 | x :: xs=>Z5d x (Z4U xs)
lemma Z3G (x z:Nat):∀ xs:LN,z∈Z5d x xs↔z=x∨z∈xs
 | []=>by simp[Z5d]
 | y :: ys=>by
  dsimp[Z5d];split_ifs
  · simp
  · simp only[qC,Z3G x z ys];tauto
lemma Z3f (z:Nat):∀ xs:LN,z∈Z4U xs↔z∈xs
 | []=>by simp[Z4U]
 | x :: xs=>by
  simp only[Z4U,Z3G,qC,Z3f z xs]
lemma VF (x:Nat):∀ xs:LN,(Z5d x xs).length=xs.length+1
 | []=>by simp[Z5d]
 | y :: ys=>by dsimp[Z5d];split_ifs<;>simp[VF x ys]
lemma XZ:∀ xs:LN,(Z4U xs).length=xs.length
 | []=>rfl
 | x :: xs=>by simp[Z4U,VF,XZ xs]
lemma Z1z (x:Nat):∀ {xs:LN},xs.Nodup->x∉xs->(Z5d x xs).Nodup
 | [],_,_=>List.nodup_singleton x
 | y :: ys,hnd,hnx=>by
  rw[q4] at hnd;simp only[qC,not_or] at hnx;dsimp[Z5d];split_ifs
  · exact q4.mpr ⟨by simp[hnx],q4.mpr hnd⟩
  · refine q4.mpr ⟨fun hmem=>?_,Z1z x hnd.2 hnx.2⟩
    rw[Z3G] at hmem;rcases hmem with rfl|hy
    · exact hnx.1 rfl
    · exact hnd.1 hy
lemma VG:∀ {xs:LN},xs.Nodup->(Z4U xs).Nodup
 | [],_=>List.nodup_nil
 | x :: xs,hnd=>by
  rw[q4] at hnd;exact Z1z x (VG hnd.2) (fun h=>hnd.1 ((Z3f x xs).mp h))
lemma Xm (x:Nat):∀ {xs:LN},xs.Pairwise (·≤ ·)->(Z5d x xs).Pairwise (·≤ ·)
 | [],_=>List.pairwise_singleton _ _
 | y :: ys,hp=>by
  rw[qJ] at hp;dsimp[Z5d]
  split_ifs with hxy
  · exact qJ.mpr ⟨fun z hz=>by
     rcases qC.mp hz with rfl|hzy
     · exact hxy
     · exact le_trans hxy (hp.1 z hzy),qJ.mpr hp⟩
  · refine qJ.mpr ⟨fun z hz=>?_,Xm x hp.2⟩
    rw[Z3G] at hz;rcases hz with rfl|hzy
    · omega
    · exact hp.1 z hzy
lemma YD:∀ xs:LN,(Z4U xs).Pairwise (·≤ ·)
 | []=>List.Pairwise.nil
 | x :: xs=>Xm x (YD xs)
lemma X_ {xs:LN} (hnd:xs.Nodup):(Z4U xs).Pairwise (· < ·):=by
 have hp:=YD xs;have hnd':=VG hnd;clear hnd
 generalize Z4U xs=l at hp hnd' ⊢;induction l with
 | nil=>exact List.Pairwise.nil
 | cons a as ih=>
  rw[qJ] at hp ⊢;rw[q4] at hnd';refine ⟨fun z hz=>?_,ih hp.2 hnd'.2⟩;have hle:=hp.1 z hz;have hne:a≠z:=fun h=>hnd'.1 (h ▸ hz);omega
lemma Z3H {F:SS} (huc:iUC F) (hq3:Z5g F):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,ha3,hb3,hc3,hu⟩:=hq3;let U:=a∪b∪c;have haU:a⊆U:=qU.trans qU;have hbU:b⊆U:=qUr.trans qU;have hcU:c⊆U:=qUr;have hU3:3≤ U.card:=ha3 ▸ qL haU
 have hUne3:U.card≠3:=by
  intro heq;have h1:a=U:=qS haU (by omega);have h2:b=U:=qS hbU (by omega);exact hab (h1.trans h2.symm)
 let ms0:=U.toList;have v3:ms0.Nodup:=U.nodup_toList;have hlenU:ms0.length=U.card:=q3 _
 have v19:ms0.toFinset=U:=by ext x;simp[ms0]
 let ma:=Z3M ms0 a;let mb:=Z3M ms0 b;let mc:=Z3M ms0 c;have v8:Z3L ms0 ma=a:=ZH ms0 v3 (v19 ▸ haU);have v7:Z3L ms0 mb=b:=ZH ms0 v3 (v19 ▸ hbU);have v9:Z3L ms0 mc=c:=ZH ms0 v3 (v19 ▸ hcU);have v5:ma < 2 ^ U.card:=hlenU ▸ VK ms0 a;have v2:mb < 2 ^ U.card:=hlenU ▸ VK ms0 b;have v4:mc < 2 ^ U.card:=hlenU ▸ VK ms0 c;have v38:ma≠mb:=fun h=>hab (by rw[← v8,← v7,h]);have v41:ma≠mc:=fun h=>hac (by rw[← v8,← v9,h]);have v39:mb≠mc:=fun h=>hbc (by rw[← v7,← v9,h])
 have v40:[ma,mb,mc].Nodup:=by simp[v38,v41,v39]
 have v12:∀ m∈[ma,mb,mc],Z5o U.card m=3:=by
  intro m hm;rw[← hlenU,← Xs ms0 v3 m];rcases qC.mp hm with rfl|hm
  · rw[v8,ha3]
  rcases qC.mp hm with rfl|hm
  · rw[v7,hb3]
  rcases qC.mp hm with rfl|hm
  · rw[v9,hc3]
  simp at hm
 have v1:∀ m∈[ma,mb,mc],Z3L ms0 m∈F:=by
  intro m hm
  rcases qC.mp hm with rfl|hm;· rw[v8];exact ha
  rcases qC.mp hm with rfl|hm;· rw[v7];exact hb
  rcases qC.mp hm with rfl|hm;· rw[v9];exact hc
  simp at hm
 have v24:=XZ [ma,mb,mc]
 rcases hsL:Z4U [ma,mb,mc] with _|⟨m0,_|⟨m1,_|⟨m2,_|_⟩⟩⟩<;>
  simp[hsL] at v24
 have hst:=X_ v40;rw[hsL] at hst;simp only[qJ,qC,qNm,qs,
  List.Pairwise.nil,and_true] at hst
 have hm01:m0 < m1:=hst.1 m1 (Or.inl rfl);have v13:m1 < m2:=hst.2.1 m2 rfl;have hm_mem:∀ z∈[m0,m1,m2],z∈[ma,mb,mc]:=fun z hz=>
  (Z3f z [ma,mb,mc]).mp (hsL ▸ hz)
 have v6:∀ z∈[ma,mb,mc],z∈[m0,m1,m2]:=fun z hz=>
  hsL ▸ (Z3f z [ma,mb,mc]).mpr hz
 have v28:U.card=4∨U.card=5:=by change U.card≤ 5 at hu;omega
 rcases v28 with h4|h5
 · rw[h4] at v5 v2 v4
   have v0:∀ m∈[m0,m1,m2],m < 16:=fun m hm=>by
    rcases qC.mp (hm_mem m hm) with rfl|hm'
    · exact v5
    rcases qC.mp hm' with rfl|hm''
    · exact v2
    rcases qC.mp hm'' with rfl|hm'''
    · exact v4
    simp at hm'''
   have hp3:∀ m∈[m0,m1,m2],Z5o 4 m=3:=fun m hm=>h4 ▸ v12 m (hm_mem m hm);have hcl:=XW;dsimp only at hcl;have v17:m0∈(List.range 16).filter (fun m=>Z5o 4 m==3):=
    qB.mpr ⟨qR.mpr (v0 m0 (by simp)),by simp[hp3 m0 (by simp)]⟩
   have v16:m1∈((List.range 16).filter (fun m=>Z5o 4 m==3)).filter (m0 < ·):=
    qB.mpr ⟨qB.mpr ⟨qR.mpr (v0 m1 (by simp)),
     by simp[hp3 m1 (by simp)]⟩,by simp[hm01]⟩
   have v18:m2∈(((List.range 16).filter (fun m=>Z5o 4 m==3)).filter (m0 < ·)).filter (m1 < ·):=
    qB.mpr ⟨qB.mpr ⟨qB.mpr ⟨qR.mpr (v0 m2 (by simp)),
     by simp[hp3 m2 (by simp)]⟩,by simp[hm01.trans v13]⟩,by simp[v13]⟩
   have v42:=qE.mp (qE.mp (qE.mp hcl m0 v17) m1 v16) m2 v18;obtain ⟨p,hp_some⟩:=qc.mp v42;dsimp[Xk] at hp_some;have hpf:=List.find?_some hp_some;simp only[qA,qBi,qD,qE,
    qCm] at hpf
   obtain ⟨⟨⟨hlenp,hndp⟩,hltp⟩,hmemp⟩:=hpf;refine YC Z42 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    huc v3 (hlenU.trans h4) hlenp hndp (fun j hj=>hltp j hj) ?_
   intro g hg;change g∈[7,11,13] at hg;simp only[qC,qNm,qs] at hg;rcases hg with rfl|rfl|rfl
   · exact v1 _ (hm_mem _ hmemp.1)
   · exact v1 _ (hm_mem _ hmemp.2.1)
   · exact v1 _ (hm_mem _ hmemp.2.2.1)
 · rw[h5] at v5 v2 v4
   have v0:∀ m∈[m0,m1,m2],m < 32:=fun m hm=>by
    rcases qC.mp (hm_mem m hm) with rfl|hm'
    · exact v5
    rcases qC.mp hm' with rfl|hm''
    · exact v2
    rcases qC.mp hm'' with rfl|hm'''
    · exact v4
    simp at hm'''
   have hp3:∀ m∈[m0,m1,m2],Z5o 5 m=3:=fun m hm=>h5 ▸ v12 m (hm_mem m hm)
   have v29:Z3L ms0 (or7 (or7 m0 m1) m2)=U:=by
    have v21:=v0 m0 (by simp);have v20:=v0 m1 (by simp);have v26:=v0 m2 (by simp);have v22:m0|||m1 < 256:=lt_trans (q5 (n:=5) v21 v20) (by omega);rw[Z3m (lt_trans v21 (by omega)) (lt_trans v20 (by omega)),
     Z3m v22 (lt_trans v26 (by omega)),Q3,Q3]
    ext x;have ha':=v6 ma (by simp);have hb':=v6 mb (by simp);have hc':=v6 mc (by simp);have h0':=hm_mem m0 (by simp);have h1':=hm_mem m1 (by simp);have h2':=hm_mem m2 (by simp);simp only[qC,qNm,qs] at ha' hb' hc' h0' h1' h2';simp only[U,mem_union];constructor
    · intro hx
      rcases hx with (hx|hx)|hx
      · rcases h0' with rfl|rfl|rfl
        · left;left;rwa[v8] at hx
        · left;right;rwa[v7] at hx
        · right;rwa[v9] at hx
      · rcases h1' with rfl|rfl|rfl
        · left;left;rwa[v8] at hx
        · left;right;rwa[v7] at hx
        · right;rwa[v9] at hx
      · rcases h2' with rfl|rfl|rfl
        · left;left;rwa[v8] at hx
        · left;right;rwa[v7] at hx
        · right;rwa[v9] at hx
    · intro hx
      rcases hx with (hx|hx)|hx
      · rw[← v8] at hx
        rcases ha' with rfl|rfl|rfl;exact Or.inl (Or.inl hx);exact Or.inl (Or.inr hx);exact Or.inr hx
      · rw[← v7] at hx
        rcases hb' with rfl|rfl|rfl;exact Or.inl (Or.inl hx);exact Or.inl (Or.inr hx);exact Or.inr hx
      · rw[← v9] at hx
        rcases hc' with rfl|rfl|rfl;exact Or.inl (Or.inl hx);exact Or.inl (Or.inr hx);exact Or.inr hx
   have v10:ms0.length=5:=hlenU.trans h5
   have v27:Z5o 5 (or7 (or7 m0 m1) m2)=5:=by
    have hc:=Xs ms0 v3 (or7 (or7 m0 m1) m2);rw[v29,h5,v10] at hc;exact hc.symm
   have hcl:=XX;dsimp only at hcl;have v17:m0∈(List.range 32).filter (fun m=>Z5o 5 m==3):=
    qB.mpr ⟨qR.mpr (v0 m0 (by simp)),by simp[hp3 m0 (by simp)]⟩
   have v16:m1∈((List.range 32).filter (fun m=>Z5o 5 m==3)).filter (m0 < ·):=
    qB.mpr ⟨qB.mpr ⟨qR.mpr (v0 m1 (by simp)),
     by simp[hp3 m1 (by simp)]⟩,by simp[hm01]⟩
   have v18:m2∈(((List.range 32).filter (fun m=>Z5o 5 m==3)).filter (m0 < ·)).filter (m1 < ·):=
    qB.mpr ⟨qB.mpr ⟨qB.mpr ⟨qR.mpr (v0 m2 (by simp)),
     by simp[hp3 m2 (by simp)]⟩,by simp[hm01.trans v13]⟩,by simp[v13]⟩
   have v23:=qE.mp (qE.mp (qE.mp hcl m0 v17) m1 v16) m2 v18;simp only[v27,qBs,qNt,Bool.false_or,qA,
    qOr,qBi,qD,qE,qCm] at v23
   obtain ⟨⟨⟨⟨hcase,hlenp⟩,hndp⟩,hltp⟩,hmemp⟩:=v23;rcases hcase with (h1|h1)|h1
   · refine YC Z43 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
      huc v3 v10 hlenp hndp (fun j hj=>hltp j hj) ?_
     intro g hg;have hg':g∈[7,11,19]:=hg;have hm:g∈(if (Z3e m0 m1 m2).1=1 then [7,11,19] else
      if (Z3e m0 m1 m2).1=2 then [7,11,21] else [7,11,28]):=by
      simpa[h1] using hg'
     exact v1 _ (hm_mem _ (hmemp g hm))
   · refine YC Z44 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
      huc v3 v10 hlenp hndp (fun j hj=>hltp j hj) ?_
     intro g hg;have hg':g∈[7,11,21]:=hg;have hm:g∈(if (Z3e m0 m1 m2).1=1 then [7,11,19] else
      if (Z3e m0 m1 m2).1=2 then [7,11,21] else [7,11,28]):=by
      simpa[h1] using hg'
     exact v1 _ (hm_mem _ (hmemp g hm))
   · refine YC Z45 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
      huc v3 v10 hlenp hndp (fun j hj=>hltp j hj) ?_
     intro g hg;have hg':g∈[7,11,28]:=hg;have hm:g∈(if (Z3e m0 m1 m2).1=1 then [7,11,19] else
      if (Z3e m0 m1 m2).1=2 then [7,11,21] else [7,11,28]):=by
      simpa[h1] using hg'
     exact v1 _ (hm_mem _ (hmemp g hm))
lemma Z3I {F:SS} (huc:iUC F) (hq3:¬ Z5g F)
 (hq4:Z5h F):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd,ha3,hb3,hc3,hd3,hu⟩:=hq4;let U:=a∪b∪c∪d;have haU:a⊆U:=qU.trans (qU.trans qU);have hbU:b⊆U:=qUr.trans (qU.trans qU);have hcU:c⊆U:=qUr.trans qU;have hdU:d⊆U:=qUr
 have v3:U.card=6:=by
  have h6:6≤ (a∪b∪c).card:=by
   by_contra! v1;exact hq3 ⟨a,ha,b,hb,c,hc,hab,hac,hbc,ha3,hb3,hc3,by omega⟩
  have hle:(a∪b∪c).card≤ U.card:=qL qU;change U.card≤ 6 at hu;omega
 let ms0:=U.toList;have v2:ms0.Nodup:=U.nodup_toList;have hlenU:ms0.length=U.card:=q3 _
 have v11:ms0.toFinset=U:=by ext x;simp[ms0]
 let ma:=Z3M ms0 a;let mb:=Z3M ms0 b;let mc:=Z3M ms0 c;let md:=Z3M ms0 d;have hsa:Z3L ms0 ma=a:=ZH ms0 v2 (v11 ▸ haU);have hsb:Z3L ms0 mb=b:=ZH ms0 v2 (v11 ▸ hbU);have hsc:Z3L ms0 mc=c:=ZH ms0 v2 (v11 ▸ hcU);have hsd:Z3L ms0 md=d:=ZH ms0 v2 (v11 ▸ hdU)
 have v23:ma < 64:=by simpa[hlenU,v3] using VK ms0 a
 have v21:mb < 64:=by simpa[hlenU,v3] using VK ms0 b
 have v22:mc < 64:=by simpa[hlenU,v3] using VK ms0 c
 have v25:md < 64:=by simpa[hlenU,v3] using VK ms0 d
 have v32:[ma,mb,mc,md].Nodup:=by
  have h12:ma≠mb:=fun h=>hab (by rw[← hsa,← hsb,h]);have h13:ma≠mc:=fun h=>hac (by rw[← hsa,← hsc,h]);have h14:ma≠md:=fun h=>had (by rw[← hsa,← hsd,h]);have h23:mb≠mc:=fun h=>hbc (by rw[← hsb,← hsc,h]);have h24:mb≠md:=fun h=>hbd (by rw[← hsb,← hsd,h]);have h34:mc≠md:=fun h=>hcd (by rw[← hsc,← hsd,h]);simp[h12,h13,h14,h23,h24,h34]
 have v4:∀ m∈[ma,mb,mc,md],Z3L ms0 m∈F:=by
  intro m hm
  rcases qC.mp hm with rfl|hm;· rw[hsa];exact ha
  rcases qC.mp hm with rfl|hm;· rw[hsb];exact hb
  rcases qC.mp hm with rfl|hm;· rw[hsc];exact hc
  rcases qC.mp hm with rfl|hm;· rw[hsd];exact hd
  simp at hm
 have v5:∀ m∈[ma,mb,mc,md],(Z3L ms0 m).card=3:=by
  intro m hm
  rcases qC.mp hm with rfl|hm;· rw[hsa,ha3]
  rcases qC.mp hm with rfl|hm;· rw[hsb,hb3]
  rcases qC.mp hm with rfl|hm;· rw[hsc,hc3]
  rcases qC.mp hm with rfl|hm;· rw[hsd,hd3]
  simp at hm
 have v24:=XZ [ma,mb,mc,md]
 rcases hsL:Z4U [ma,mb,mc,md] with _|⟨m0,_|⟨m1,_|⟨m2,_|⟨m3,_|_⟩⟩⟩⟩<;>
  simp[hsL] at v24
 have hst:=X_ v32;rw[hsL] at hst;simp only[qJ,qC,qNm,qs,
  List.Pairwise.nil,and_true] at hst
 have hm01:m0 < m1:=hst.1 m1 (Or.inl rfl);have hm12:m1 < m2:=hst.2.1 m2 (Or.inl rfl);have v8:m2 < m3:=hst.2.2.1 m3 rfl;have hm_mem:∀ z∈[m0,m1,m2,m3],z∈[ma,mb,mc,md]:=fun z hz=>
  (Z3f z [ma,mb,mc,md]).mp (hsL ▸ hz)
 have v1:∀ m∈[m0,m1,m2,m3],m < 64:=fun m hm=>by
  rcases qC.mp (hm_mem m hm) with rfl|hm'
  · exact v23
  rcases qC.mp hm' with rfl|hm''
  · exact v21
  rcases qC.mp hm'' with rfl|hm'''
  · exact v22
  rcases qC.mp hm''' with rfl|hm''''
  · exact v25
  simp at hm''''
 have hp3:∀ m∈[m0,m1,m2,m3],Z5o 6 m=3:=fun m hm=>by
  rw[← v3,← hlenU,← Xs ms0 v2 m];exact v5 m (hm_mem m hm)
 have v0:∀ x∈[m0,m1,m2,m3],∀ y∈[m0,m1,m2,m3],∀ z∈[m0,m1,m2,m3],
  x < y->y < z->Z5o 6 (or7 (or7 x y) z)=6:=by
  intro x hx y hy z hz hxy hyz;have v7:=v1 x hx;have v6:=v1 y hy;have v10:=v1 z hz;have v29:x|||y < 256:=lt_trans (q5 (n:=6) v7 v6) (by omega);rw[Z3m (lt_trans v7 (by omega)) (lt_trans v6 (by omega)),
   Z3m v29 (lt_trans v10 (by omega)),← v3,← hlenU,
   ← Xs ms0 v2 _,Q3,Q3]
  have v7':x < 2 ^ ms0.length:=by rw[hlenU,v3];exact v7
  have v6':y < 2 ^ ms0.length:=by rw[hlenU,v3];exact v6
  have v10':z < 2 ^ ms0.length:=by rw[hlenU,v3];exact v10
  have v41:Z3L ms0 x≠Z3L ms0 y:=fun h=>by
   have:=Q2 ms0 v2 v7' v6' h;omega
  have v42:Z3L ms0 x≠Z3L ms0 z:=fun h=>by
   have:=Q2 ms0 v2 v7' v10' h;omega
  have v38:Z3L ms0 y≠Z3L ms0 z:=fun h=>by
   have:=Q2 ms0 v2 v6' v10' h;omega
  have hge6:6≤ (Z3L ms0 x∪Z3L ms0 y∪Z3L ms0 z).card:=by
   by_contra! hlt6;exact hq3 ⟨_,v4 x (hm_mem x hx),_,v4 y (hm_mem y hy),_,v4 z (hm_mem z hz),
    v41,v42,v38,v5 x (hm_mem x hx),v5 y (hm_mem y hy),v5 z (hm_mem z hz),
    by omega⟩
  have v28:Z3L ms0 x∪Z3L ms0 y∪Z3L ms0 z⊆U:=by
   rw[← v11];exact qUs (qUs (Yg _ _) (Yg _ _))
    (Yg _ _)
  have hle6:(Z3L ms0 x∪Z3L ms0 y∪Z3L ms0 z).card≤ U.card:=qL v28;omega
 have hcl:=XY;dsimp only at hcl;have v36:m0∈(List.range 64).filter (fun m=>Z5o 6 m==3):=
  qB.mpr ⟨qR.mpr (v1 m0 (by simp)),by simp[hp3 m0 (by simp)]⟩
 have v31:m1∈((List.range 64).filter (fun m=>Z5o 6 m==3)).filter (m0 < ·):=
  qB.mpr ⟨qB.mpr ⟨qR.mpr (v1 m1 (by simp)),
   by simp[hp3 m1 (by simp)]⟩,by simp[hm01]⟩
 have v40:m2∈(((List.range 64).filter (fun m=>Z5o 6 m==3)).filter (m0 < ·)).filter (m1 < ·):=
  qB.mpr ⟨qB.mpr ⟨qB.mpr ⟨qR.mpr (v1 m2 (by simp)),
   by simp[hp3 m2 (by simp)]⟩,by simp[hm01.trans hm12]⟩,by simp[hm12]⟩
 have v33:m3∈((((List.range 64).filter (fun m=>Z5o 6 m==3)).filter (m0 < ·)).filter (m1 < ·)).filter (m2 < ·):=
  qB.mpr ⟨qB.mpr ⟨qB.mpr
   ⟨qB.mpr ⟨qR.mpr (v1 m3 (by simp)),by simp[hp3 m3 (by simp)]⟩,
    by simp[hm01.trans (hm12.trans v8)]⟩,by simp[hm12.trans v8]⟩,by simp[v8]⟩
 have v9:=qE.mp (qE.mp (qE.mp hcl m0 v36) m1 v31) m2 v40;have v35:Z5o 6 (or7 (or7 m0 m1) m2)=6:=v0 m0 (by simp) m1 (by simp) m2 (by simp) hm01 hm12;have v39:Z5o 6 (or7 (or7 m0 m1) m3)=6:=
  v0 m0 (by simp) m1 (by simp) m3 (by simp) hm01 (hm12.trans v8)
 have v34:Z5o 6 (or7 (or7 m0 m2) m3)=6:=
  v0 m0 (by simp) m2 (by simp) m3 (by simp) (hm01.trans hm12) v8
 have v37:Z5o 6 (or7 (or7 m1 m2) m3)=6:=
  v0 m1 (by simp) m2 (by simp) m3 (by simp) hm12 v8
 simp only[v35,qBs,qNt,Bool.false_or] at v9;have v18:=qE.mp v9 m3 v33;simp only[v39,v34,v37,qBs,Bool.and_self,qNt,Bool.false_or,
  qA,qOr,qBi,qD,qE,
  qCm] at v18
 obtain ⟨⟨⟨⟨hcase,hlenp⟩,hndp⟩,hltp⟩,hmemp⟩:=v18;rcases hcase with h0|h1
 · refine YC Z46 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    huc v2 (hlenU.trans v3) hlenp hndp (fun j hj=>hltp j hj) ?_
   intro g hg;have hg':g∈[7,11,52,56]:=hg
   have hm:g∈(if (Z3F m0 m1 m2 m3).1=0 then [7,11,52,56] else [7,25,42,52]):=by simpa[h0] using hg'
   exact v4 _ (hm_mem _ (hmemp g hm))
 · refine YC Z47 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    huc v2 (hlenU.trans v3) hlenp hndp (fun j hj=>hltp j hj) ?_
   intro g hg;have hg':g∈[7,25,42,52]:=hg
   have hm:g∈(if (Z3F m0 m1 m2 m3).1=0 then [7,11,52,56] else [7,25,42,52]):=by simpa[h1] using hg'
   exact v4 _ (hm_mem _ (hmemp g hm))
end UP
namespace UP
open Finset UnionClosed UC UCC
open List (not_mem_nil nodup_cons getElem_mem mem_of_getElem contains_eq_mem getElem_map)
open Option (getD_some isSome_iff_exists)
lemma Zz {r:ℕ} (M:SF) (hM:M.card=r)
 (f:SF->ℤ) (t:ℕ->ℤ)
 (hk:∀ K⊆Mᶜ,t K.card≤ f K)
 (hsum:(0:ℤ)≤ ∑ k∈range (12-r+1),((12-r).choose k:ℤ)*t k):
 (0:ℤ)≤ ∑ K∈Mᶜ.powerset,f K:=by
 have v0:Mᶜ.card=12-r:=by rw[qu,qCf,hM]
 have v2:∀ K∈Mᶜ.powerset,K.card∈range (12-r+1):=fun K hK=>
  qMr.mpr (Nat.lt_succ_of_le (v0 ▸ qL (q7.mp hK)))
 rw[← qj v2];refine hsum.trans (sum_le_sum fun k _=>?_)
 have v1:Mᶜ.powerset.filter (fun K=>K.card=k)=Mᶜ.powersetCard k:=by
  ext K;simp
 have hc:(Mᶜ.powerset.filter (fun K=>K.card=k)).card=(12-r).choose k:=by rw[v1,qCp,v0]
 calc ((12-r).choose k:ℤ)*t k
  = ∑ _K∈Mᶜ.powerset.filter (fun K=>K.card=k),t k:=by rw[sum_const,nsmul_eq_mul,hc]
  _≤ ∑ K∈Mᶜ.powerset.filter (fun K=>K.card=k),f K:=by
   apply sum_le_sum;intro K hK;have hKm:=qF.mp hK;rw[← hKm.2];exact hk K (q7.mp hKm.1)
lemma Z7 {r:ℕ} {ms:LF} (hn:ms.Nodup) (hr:ms.length=r)
 {ws:LN} (hlen:ws.length=r) {wo W:ℕ} (hW:ws.sum+(12-r)*wo=W)
 (hWpos:0 < W) {F:SS}
 (hnonneg:(0:ℤ)≤ ∑ K∈ms.toFinsetᶜ.powerset,∑ A∈pF F ms.toFinset K,
  (2*((K.card*wo+∑ i∈A,mkWf ms ws wo i:ℕ):ℤ)-(W:ℤ))):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 let wf:=mkWf ms ws wo
 have hsum:(∑ i:Fin 12,wf i)=W:=by
  have:=Z4n ms hn ws (hr ▸ hlen) wo;simpa[wf,hr,hW] using this
 refine ⟨wf,hWpos.trans_eq hsum.symm,fIS F wf ?_⟩;have v0:∀ a∉ms,wf a=wo:=fun a ha=>Z1y ms ws wo ha;rw[hsum,ZR F ms wf wo W v0];exact hnonneg
structure Z5j (b:Z4w) (mS:ℕ) (tg:LN) (k:ℕ) (tgt:ℤ) where
 cf:Cfg
 p:ℕ
 n:ℕ
 hb:cf.ba=b
 hk:cf.k=k
 hm:cf.mS=mS
 ht:cf.tg=tg
 huc0:cf.uC=0
 hfe:cf.fE=false
 hfne:cf.fN=false
 htgt:(p:ℤ)-(n:ℤ)=tgt
 hok:VW cf p n
lemma Z4q {b:Z4w} {mS:ℕ} {tg:LN} {k:ℕ} {tgt:ℤ}
 (c:Z5j b mS tg k tgt) (_hms:mS≠0)
 {ms:LF} (hn:ms.Nodup) (hr:ms.length=b.r) (hws:b.ws.length=b.r)
 {F:SS} (huc:iUC F) (h0:∅∈F) (h1:univ∈F)
 (hlow:∀ X∈F,X.Nonempty->mS≤ X.card)
 (jC:∀ t∈tg,t≠0->¬ Z3r t F)
 (hgF:∀ g∈b.gS,Z3L ms g∈F)
 {K:SF} (hK:K⊆ms.toFinsetᶜ) (hk:K.card=k):
 tgt≤ ∑ A∈pF F ms.toFinset K,
  (2*((K.card*b.wo+∑ i∈A,mkWf ms b.ws b.wo i:ℕ):ℤ)-(b.W:ℤ)):=by
 obtain ⟨cf,p,n,hb,hk',hm,ht,huc0,hfe,hfne,htgt,hok⟩:=c;rw[← hb] at hr hws hgF ⊢;rw[← hk'] at hk;rw[← hm] at hlow;rw[← ht] at jC;rw[← htgt];refine XV hok hn hr hws huc (fun _=>hlow) jC hgF hK hk
  (fun h=>False.elim (h huc0)) ?_ ?_ (fun h=>by simp[hfne] at h)
 · intro _ hko
   rcases hko with hk0|hfet
   · have v2:K=∅:=qa.mp (hk.trans hk0);subst v2;exact Z4 h0 _
   · simp[hfe] at hfet
 · intro _ hkt
   have v0:ms.toFinsetᶜ.card=12-cf.r:=by rw[qu,qCf,qT hn,hr]
   have v1:K=ms.toFinsetᶜ:=qS hK (by rw[hk,hkt,v0]);subst v1;exact Z6 h1 _
lemma Xn {b:Z4w} (tag:ℕ)
 {F:SS}
 (hno:¬ ∃ w:WF,0 < ∑ i,w i∧F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i))
 (jE:Z4Y tag=b.r) (jD:Z3Q tag=b.gS)
 (hws:b.ws.length=b.r) (hWpos:0 < b.W) (hWsum:b.ws.sum+(12-b.r)*b.wo=b.W)
 (tfn:ℕ->ℤ)
 (hfib:∀ (ms:LF) (K:SF),ms.Nodup->ms.length=b.r->
  (∀ g∈b.gS,Z3L ms g∈F)->K⊆ms.toFinsetᶜ->
  tfn K.card≤ ∑ A∈pF F ms.toFinset K,
   (2*((K.card*b.wo+∑ i∈A,mkWf ms b.ws b.wo i:ℕ):ℤ)-(b.W:ℤ)))
 (hsum:(0:ℤ)≤ ∑ k∈range (12-b.r+1),((12-b.r).choose k:ℤ)*tfn k):
 uN tag F:=by
 intro ⟨_,ms,hn,hlen,hg⟩;have hr:ms.length=b.r:=hlen.trans jE;have v0:∀ g∈b.gS,Z3L ms g∈F:=fun g hgg=>hg g (jD ▸ hgg);apply hno;refine Z7 hn hr hws hWsum hWpos ?_;exact Zz ms.toFinset ((qT hn).trans hr) _ tfn
  (fun K hK=>hfib ms K hn hr v0 hK) hsum
lemma Z48 {b:Z4w} (tag mS:ℕ) (tg:LN) (r:ℕ)
 (tfn:ℕ->ℤ) (hc:∀ k≤ 12-r,Z5j b mS tg k (tfn k))
 (hsum:0≤ ∑ k∈range (12-r+1),((12-r).choose k:ℤ)*tfn k)
 {F:SS} (hno:¬ ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i))
 (huc:iUC F) (h0:∅∈F) (h1:univ∈F)
 (hlow:∀ X∈F,X.Nonempty->mS≤ X.card)
 (jC:∀ x∈tg,x≠0->¬ Z3r x F)
 (hbr:b.r=r:=by rfl) (hws:b.ws.length=r:=by rfl) (hWpos:0 < b.W:=by decide)
 (hWsum:b.ws.sum+(12-r)*b.wo=b.W:=by rfl) (jE:Z4Y tag=r:=by rfl)
 (jD:Z3Q tag=b.gS:=by rfl) (hms:mS≠0:=by decide):uN tag F:=by
 refine Xn tag hno (jE.trans hbr.symm)
  jD (hws.trans hbr.symm) hWpos (by rw[hbr];exact hWsum) tfn ?_ (by rw[hbr];exact hsum)
 intro ms K hn hr hgF hK;have v0:K.card≤ 12-r:=
  (by rw[qu,qCf,qT hn,hr,hbr]:
   ms.toFinsetᶜ.card=12-r)▸ qL hK
 exact Z4q (hc K.card v0) hms hn hr (hws.trans hbr.symm) huc h0 h1 hlow jC hgF hK rfl
abbrev Z5k {b:Z4w} (tag mS:ℕ) (tg:LN) {t0 t1 t2 t3 t4 t5:ℤ}
 (c0:Z5j b mS tg 0 t0) (c1:Z5j b mS tg 1 t1) (c2:Z5j b mS tg 2 t2)
 (c3:Z5j b mS tg 3 t3) (c4:Z5j b mS tg 4 t4) (c5:Z5j b mS tg 5 t5) :=
 @Z48 b tag mS tg 7 (fun k=>match k with|0=>t0|1=>t1|2=>t2|3=>t3|4=>t4|_=>t5)
  (fun k hk=>by rcases k with _|_|_|_|_|_|n;exacts[c0,c1,c2,c3,c4,c5,by omega])
abbrev Z5l {b:Z4w} (tag mS:ℕ) (tg:LN) {t0 t1 t2 t3 t4 t5 t6:ℤ}
 (c0:Z5j b mS tg 0 t0) (c1:Z5j b mS tg 1 t1) (c2:Z5j b mS tg 2 t2)
 (c3:Z5j b mS tg 3 t3) (c4:Z5j b mS tg 4 t4) (c5:Z5j b mS tg 5 t5)
 (c6:Z5j b mS tg 6 t6) :=
 @Z48 b tag mS tg 6 (fun k=>match k with|0=>t0|1=>t1|2=>t2|3=>t3|4=>t4|5=>t5|_=>t6)
  (fun k hk=>by rcases k with _|_|_|_|_|_|_|n;exacts[c0,c1,c2,c3,c4,c5,c6,by omega])
abbrev Z5m {b:Z4w} (tag mS:ℕ) (tg:LN) {t0 t1 t2 t3 t4 t5 t6 t7:ℤ}
 (c0:Z5j b mS tg 0 t0) (c1:Z5j b mS tg 1 t1) (c2:Z5j b mS tg 2 t2)
 (c3:Z5j b mS tg 3 t3) (c4:Z5j b mS tg 4 t4) (c5:Z5j b mS tg 5 t5)
 (c6:Z5j b mS tg 6 t6) (c7:Z5j b mS tg 7 t7) :=
 @Z48 b tag mS tg 5 (fun k=>match k with|0=>t0|1=>t1|2=>t2|3=>t3|4=>t4|5=>t5|6=>t6|_=>t7)
  (fun k hk=>by rcases k with _|_|_|_|_|_|_|_|n;exacts[c0,c1,c2,c3,c4,c5,c6,c7,by omega])
abbrev Z5n {b:Z4w} (tag mS:ℕ) (tg:LN) {t0 t1 t2 t3 t4 t5 t6 t7 t8:ℤ}
 (c0:Z5j b mS tg 0 t0) (c1:Z5j b mS tg 1 t1) (c2:Z5j b mS tg 2 t2)
 (c3:Z5j b mS tg 3 t3) (c4:Z5j b mS tg 4 t4) (c5:Z5j b mS tg 5 t5)
 (c6:Z5j b mS tg 6 t6) (c7:Z5j b mS tg 7 t7) (c8:Z5j b mS tg 8 t8) :=
 @Z48 b tag mS tg 4 (fun k=>match k with|0=>t0|1=>t1|2=>t2|3=>t3|4=>t4|5=>t5|6=>t6|7=>t7|_=>t8)
  (fun k hk=>by rcases k with _|_|_|_|_|_|_|_|_|n;exacts[c0,c1,c2,c3,c4,c5,c6,c7,c8,by omega])
def ck2 {b:Z4w} {tg:LN} {k p n:ℕ} {cf:Cfg} (hok:VW cf p n)
 (hc:cf=⟨b,k,tg,cf.tB,4,0,false,false⟩):Z5j b 4 tg k ((p:ℤ)-(n:ℤ)):=
 ⟨cf,p,n,congrArg Cfg.ba hc,congrArg Cfg.k hc,congrArg Cfg.mS hc,congrArg Cfg.tg hc,
  congrArg Cfg.uC hc,congrArg Cfg.fE hc,congrArg Cfg.fN hc,rfl,hok⟩
def u2 {b cg pt xs tg ws} {kf pn:ℕ} (hk:KOk b cg pt xs) (i:ℕ)
 (hi:xs[i]?=some (kf,tg,ws,pn):=by rfl)
 (hpt:pt=mNP b.r b.pS:=by rfl)
 (hc:C b (kf % 32) tg (kf / 32)=⟨b,kf % 32,tg,(C b (kf % 32) tg (kf / 32)).tB,4,0,false,false⟩:=by rfl):
 Z5j b 4 tg (kf % 32) (((pn % 65536:ℕ):ℤ)-((pn / 65536:ℕ):ℤ)):=ck2 (gK hk.1 hk.2 i hi hpt) hc
abbrev NG (F:SS):Prop:=¬ ∃ w:WF,0 < ∑ i,w i∧F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i)
structure H2C (F:SS):Prop where
 hno:NG F
 cl:iUC F
 emp:∅∈F
 full:univ∈F
 low:∀ S∈F,S.Nonempty->4≤ S.card
lemma pm1 {P:ℕ->Prop} {a:ℕ} (ha:P a):∀ x∈[a],x≠0->P x:=fun x hx _=>by simp only[qC,qNm,qs] at hx;subst hx;exact ha
lemma pm2 {P:ℕ->Prop} {a b:ℕ} (ha:P a) (hb:P b):∀ x∈[a,b],x≠0->P x:=fun x hx _=>by simp only[qC,qNm,qs] at hx;rcases hx with rfl|rfl<;>[exact ha;exact hb]
lemma pm3 {P:ℕ->Prop} {a b c:ℕ} (ha:P a) (hb:P b) (hc:P c):∀ x∈[a,b,c],x≠0->P x:=fun x hx _=>by simp only[qC,qNm,qs] at hx;rcases hx with rfl|rfl|rfl<;>[exact ha;exact hb;exact hc]
lemma h2_a {F:SS} (c:H2C F):uN 12 F∧uN 16 F∧uN 26 F∧uN 27 F:=by
 have nf7:=Z5l 7 4 [0] (u2 k0 0) (u2 k0 1) (u2 k0 2) (u2 k0 3) (u2 k0 4) (u2 k0 5) (u2 k0 6) (by decide) c.hno c.cl c.emp c.full c.low ((fun x hx hne=>by simp at hx;exact False.elim (hne hx)))
 have nf8:=Z5k 8 4 [7] (u2 k1 0) (u2 k1 1) (ck2 Z29 rfl) (ck2 Z2a rfl) (u2 k1 2) (u2 k1 3) (by decide) c.hno c.cl c.emp c.full c.low (pm1 nf7);have v2:=Z5l 12 4 [8] (u2 k2 0) (u2 k2 1) (u2 k2 2) (u2 k2 3) (u2 k2 4) (u2 k2 5) (u2 k2 6) (by decide) c.hno c.cl c.emp c.full c.low (pm1 nf8);have v0:=Z5m 16 4 [12] (u2 k3 0) (u2 k3 1) (u2 k3 2) (u2 k3 3) (u2 k3 4) (u2 k3 5) (u2 k3 6) (u2 k3 7) (by decide) c.hno c.cl c.emp c.full c.low (pm1 v2);have v3:=Z5l 26 4 [12,16] (u2 k4 0) (u2 k4 1) (ck2 Js rfl) (ck2 Jt rfl) (u2 k4 2) (u2 k4 3) (u2 k4 4) (by decide) c.hno c.cl c.emp c.full c.low (pm2 v2 v0);have v1:=Z5l 27 4 [16,26] (u2 k5 0) (u2 k5 1) (u2 k5 2) (u2 k5 3) (u2 k5 4) (u2 k5 5) (u2 k5 6) (by decide) c.hno c.cl c.emp c.full c.low (pm2 v0 v3);exact ⟨v2,v0,v3,v1⟩
lemma h2_b {F:SS} (c:H2C F) (v0:uN 16 F) (v3:uN 26 F) (v1:uN 27 F):uN 32 F:=by
 have v7:=Z5m 28 4 [16,26,27] (u2 k6 0) (u2 k6 1) (u2 k6 2) (u2 k6 3) (u2 k6 4) (u2 k6 5) (u2 k6 6) (u2 k6 7) (by decide) c.hno c.cl c.emp c.full c.low (pm3 v0 v3 v1);have v8:=Z5l 29 4 [27] (u2 k7 0) (u2 k7 1) (u2 k7 2) (u2 k7 3) (u2 k7 4) (u2 k7 5) (u2 k7 6) (by decide) c.hno c.cl c.emp c.full c.low (pm1 v1);have v4:=Z5m 30 4 [28,29] (u2 k8 0) (u2 k8 1) (u2 k8 2) (u2 k8 3) (u2 k8 4) (u2 k8 5) (u2 k8 6) (u2 k8 7) (by decide) c.hno c.cl c.emp c.full c.low (pm2 v7 v8);have v9:=Z5l 31 4 [30] (u2 k9 0) (u2 k9 1) (u2 k9 2) (u2 k9 3) (u2 k9 4) (u2 k9 5) (u2 k9 6) (by decide) c.hno c.cl c.emp c.full c.low (pm1 v4);exact Z5n 32 4 [30,31] (u2 k10 0) (u2 k10 1) (u2 k10 2) (u2 k10 3) (u2 k10 4) (u2 k10 5) (u2 k10 6) (u2 k10 7) (u2 k10 8) (by decide) c.hno c.cl c.emp c.full c.low (pm2 v4 v9)
lemma h2_main:∀ F:SS,iUC F->∅∈F->univ∈F->(∃ S∈F,S.card=4)->(∀ S∈F,S.Nonempty->4≤ S.card)->
 ∃ w:WF,0 < ∑ i,w i∧F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 intro F closed empty full ⟨S,hSF,hSc⟩ low;by_contra hno;let c:H2C F:=⟨hno,closed,empty,full,low⟩;obtain ⟨_,v0,v3,v1⟩:=h2_a c;apply h2_b c v0 v3 v1;refine ⟨by decide,S.toList,S.nodup_toList,by rw[q3,hSc];rfl,fun g hg=>?_⟩;simp only[Z3Q,qC,qNm,qs] at hg;subst hg
 have v6:S.toList.length=4:=by rw[q3,hSc]
 have h15:15=2 ^ S.toList.length-1:=by rw[v6];decide
 rw[h15,Xv];simpa using hSF
end UP
namespace UP
open Finset UnionClosed UC
open List (not_mem_nil nodup_cons getElem_mem mem_of_getElem contains_eq_mem getElem_map)
open Option (getD_some isSome_iff_exists)
lemma Q0 {ks:LF} (_hn:ks.Nodup) (_hk:ks.length=7)
 {F:SS} (huc:iUC F) (nq3:¬ Z5g F) (nq4:¬ Z5h F):
 let K3F:=(ks.toFinset.powersetCard 3).filter (fun K=>K∈F);let K5F:=(ks.toFinset.powersetCard 5).filter (fun K=>K∈F);let K6F:=(ks.toFinset.powersetCard 6).filter (fun K=>K∈F)
 230-96*(K3F.card:ℤ)+60*(K5F.card:ℤ)+116*(K6F.card:ℤ)≥0∧
 30-12*(K3F.card:ℤ)+12*(K5F.card:ℤ)+24*(K6F.card:ℤ)≥0∧
 72-2*(K3F.card:ℤ)+46*(K5F.card:ℤ)+90*(K6F.card:ℤ)≥0:=by
 intro K3F K5F K6F;have v0:∀ A∈K3F,A⊆ks.toFinset∧A∈F∧A.card=3:=fun A hA=>by
  obtain ⟨hAp,hAF⟩:=qF.mp hA;obtain ⟨hAs,hAc⟩:=qP.mp hAp;exact ⟨hAs,hAF,hAc⟩
 have h46:∀ {A B:SF},A∈K3F->B∈K3F->A≠B->
  4≤ (A∪B).card∧(A∪B).card≤ 6:=by
  intro A B hA hB hne;have hA':=v0 A hA;have hB':=v0 B hB;have v22:(A∪B).card≤ 6:=(card_union_le A B).trans (by omega)
  have v5:4≤ (A∪B).card:=by
   by_contra! hlt4;exact hne ((qS qU (by omega)).trans
    (qS qUr (by omega)).symm)
  exact ⟨v5,v22⟩
 set D4:=K3F.offDiag.filter (fun p=>(p.1∪p.2).card=4);set D56:=K3F.offDiag.filter (fun p=>5≤ (p.1∪p.2).card)
 have hD_part:D4.card+D56.card=K3F.card*K3F.card-K3F.card:=by
  have v11:D56=K3F.offDiag.filter (fun p=>¬ (p.1∪p.2).card=4):=by
   refine filter_congr fun p hp=>?_;obtain ⟨h1,h2,hne⟩:=mem_offDiag.mp hp;have h4:=(h46 h1 h2 hne).1;omega
  rw[v11,card_filter_add_card_filter_not,offDiag_card]
 have hD4_le:D4.card≤ K3F.card:=by
  have v24:Set.InjOn Prod.fst (D4:Set (SF× SF)):=by
   rintro ⟨A,B₁⟩ h1 ⟨A',B₂⟩ h2 heq;dsimp only at heq;subst heq;simp only[mem_coe,D4,qF,mem_offDiag] at h1 h2;obtain ⟨⟨hA,hB1,hAB1⟩,h1c⟩:=h1;obtain ⟨⟨_,hB2,hAB2⟩,h2c⟩:=h2;by_contra hne;have v23:B₁≠B₂:=fun h=>hne (by subst h;rfl);have hA':=v0 A hA;have hB1':=v0 B₁ hB1;have hB2':=v0 B₂ hB2
   have v17:(A∩B₂).card=2:=by have:=qCa A B₂;omega
   have hle_i:2≤ ((A∪B₁)∩B₂).card:=
    v17 ▸ qL (inter_subset_inter_right qU)
   have hu:=qCa (A∪B₁) B₂;exact nq3 ⟨A,hA'.2.1,B₁,hB1'.2.1,B₂,hB2'.2.1,hAB1,hAB2,v23,
    hA'.2.2,hB1'.2.2,hB2'.2.2,by omega⟩
  have v1:D4.image Prod.fst⊆K3F:=fun A hA=>by
   obtain ⟨p,hp,rfl⟩:=qI.mp hA;exact (mem_offDiag.mp (qF.mp hp).1).1
  calc D4.card=(D4.image Prod.fst).card:=(card_image_of_injOn v24).symm
   _≤ K3F.card:=qL v1
 have hD56_le:D56.card≤ 2*(K5F.card+K6F.card):=by
  have v25:∀ p∈D56,p.1∪p.2∈K5F∪K6F:=fun p hp=>by
   obtain ⟨hpo,h5⟩:=qF.mp hp;obtain ⟨h1,h2,hne⟩:=mem_offDiag.mp hpo;have h1':=v0 p.1 h1;have h2':=v0 p.2 h2;have h6:=(h46 h1 h2 hne).2;have huF:p.1∪p.2∈F:=huc _ h1'.2.1 _ h2'.2.1;have v7:p.1∪p.2⊆ks.toFinset:=qUs h1'.1 h2'.1;by_cases h5eq:(p.1∪p.2).card=5
   · exact mem_union_left _ (qF.mpr ⟨qP.mpr ⟨v7,h5eq⟩,huF⟩)
   · exact mem_union_right _ (qF.mpr ⟨qP.mpr ⟨v7,by omega⟩,huF⟩)
  have v6:D56.card=∑ U∈K5F∪K6F,(D56.filter (fun p=>p.1∪p.2=U)).card:=by
   rw[card_eq_sum_ones,← qj v25];refine qh rfl fun U _=>?_;rw[card_eq_sum_ones]
  have v8:∀ U∈K5F∪K6F,(D56.filter (fun p=>p.1∪p.2=U)).card≤ 2:=by
   intro U hU;set S:=D56.filter (fun p=>p.1∪p.2=U);by_cases hS:S.Nonempty
   · obtain ⟨⟨A,B⟩,hAB⟩:=hS;simp only[S,D56,qF,mem_offDiag] at hAB;obtain ⟨⟨⟨hA,hB,hABne⟩,_⟩,hUeq⟩:=hAB;have hA':=v0 A hA;have hB':=v0 B hB
     have v26:U.card=5∨U.card=6:=by
      rcases mem_union.mp hU with hU5|hU6
      · exact Or.inl (qP.mp (qF.mp hU5).1).2
      · exact Or.inr (qP.mp (qF.mp hU6).1).2
     have v1:S⊆({(A,B),(B,A)}:Finset (SF× SF)):=by
      rintro ⟨C,D⟩ hCD;simp only[S,D56,qF,mem_offDiag] at hCD;obtain ⟨⟨⟨hC,hD,hCDne⟩,_⟩,hUCD⟩:=hCD;have v2:∀ {X Y:SF},X∈K3F->Y∈K3F->X≠Y->
       X∪Y=U->X=A∨X=B:=fun {X Y} hX hY hXYne hXYU=>by
       have hX':=v0 X hX;have hY':=v0 Y hY
       by_contra! hnot;rcases v26 with hU5|hU6
       · have v4:A∪B∪X⊆U:=qUs hUeq.subset (qU.trans hXYU.subset);exact nq3 ⟨A,hA'.2.1,B,hB'.2.1,X,hX'.2.1,hABne,Ne.symm hnot.1,Ne.symm hnot.2,
          hA'.2.2,hB'.2.2,hX'.2.2,(qL v4).trans_eq hU5⟩
       · by_cases hYA:Y=A
         · have hXA:X∪A=U:=hYA ▸ hXYU
           have v13:X⊆B:=fun x hx=>by
            have hxU:x∈A∪B:=hUeq ▸ (hXA ▸ mem_union_left A hx);have v27:x∉A:=fun hxA=>by
             have v9:Disjoint X A:=by
              have:=qCa X A;rw[hXA,hU6,hX'.2.2,hA'.2.2] at this;exact disjoint_iff_inter_eq_empty.mpr (qa.mp (by omega))
             exact disjoint_left.mp v9 hx hxA
            exact (mem_union.mp hxU).resolve_left v27
           exact hnot.2 (qS v13 (by omega))
         · by_cases hYB:Y=B
           · have hXB:X∪B=U:=hYB ▸ hXYU
             have v14:X⊆A:=fun x hx=>by
              have hxU:x∈A∪B:=hUeq ▸ (hXB ▸ mem_union_left B hx);have v28:x∉B:=fun hxB=>by
               have v10:Disjoint X B:=by
                have:=qCa X B;rw[hXB,hU6,hX'.2.2,hB'.2.2] at this;exact disjoint_iff_inter_eq_empty.mpr (qa.mp (by omega))
               exact disjoint_left.mp v10 hx hxB
              exact (mem_union.mp hxU).resolve_right v28
             exact hnot.1 (qS v14 (by omega))
           · have v4:A∪B∪X∪Y⊆U:=qUs
              (qUs hUeq.subset (qU.trans hXYU.subset))
              (qUr.trans hXYU.subset)
             exact nq4 ⟨A,hA'.2.1,B,hB'.2.1,X,hX'.2.1,Y,hY'.2.1,
              hABne,Ne.symm hnot.1,Ne.symm hYA,Ne.symm hnot.2,Ne.symm hYB,hXYne,
              hA'.2.2,hB'.2.2,hX'.2.2,hY'.2.2,(qL v4).trans_eq hU6⟩
      have v15:=v2 hC hD hCDne hUCD;have v16:=v2 hD hC hCDne.symm (union_comm D C ▸ hUCD)
      rcases v15 with hCA|hCB<;>rcases v16 with hDA|hDB
      · exact False.elim (hCDne (hCA.trans hDA.symm))
      · subst hCA hDB;exact mem_insert_self _ _
      · subst hCB hDA;exact mem_insert_of_mem (qMs _)
      · exact False.elim (hCDne (hCB.trans hDB.symm))
     exact (qL v1).trans ((card_insert_le _ _).trans (by simp))
   · rw[not_nonempty_iff_eq_empty.mp hS];simp
  calc D56.card=∑ U∈K5F∪K6F,(D56.filter (fun p=>p.1∪p.2=U)).card:=v6
   _≤ ∑ _U∈K5F∪K6F,2:=sum_le_sum v8
   _=2*(K5F∪K6F).card:=by rw[sum_const,smul_eq_mul,mul_comm]
   _≤ 2*(K5F.card+K6F.card):=Nat.mul_le_mul_left 2 (card_union_le K5F K6F)
 have v3:K3F.card*(K3F.card-2)≤ 2*(K5F.card+K6F.card):=by
  by_cases hm2:K3F.card≤ 1
  · rw[Nat.sub_eq_zero_of_le (by omega),mul_zero];exact Nat.zero_le _
  · have h1:K3F.card*(K3F.card-2)+K3F.card=K3F.card*K3F.card-K3F.card:=by
     have ha:K3F.card-2+1=K3F.card-1:=by omega
     calc K3F.card*(K3F.card-2)+K3F.card
      = K3F.card*(K3F.card-2+1):=by rw[mul_add,mul_one]
      _=K3F.card*(K3F.card-1):=by rw[ha]
      _=K3F.card*K3F.card-K3F.card:=by rw[Nat.mul_sub,mul_one]
    omega
 generalize K3F.card=m at v3 ⊢
 rcases m with _|_|_|_|_|_|m<;>try omega
 have v5:4≤ m+6-2:=by omega
 have h4m:4*(m+6)≤ 2*(K5F.card+K6F.card):=
  (qY 4 (m+6)▸ Nat.mul_le_mul_left (m+6) v5).trans v3
 have h2m:2*(m+6)≤ K5F.card+K6F.card:=by omega
 omega
end UP
namespace UP
open Finset UnionClosed UC UCC
open List (not_mem_nil nodup_cons getElem_mem mem_of_getElem contains_eq_mem getElem_map)
open Option (getD_some isSome_iff_exists)
structure Z5e (b:Z4w) (tg:LN) (k uc:ℕ) (fe fne:Bool) (tgt:ℤ) where
 cf:Cfg
 p:ℕ
 n:ℕ
 hb:cf.ba=b
 hk:cf.k=k
 hm:cf.mS=3
 ht:cf.tg=tg
 huc:cf.uC=uc
 hfe:cf.fE=fe
 hfne:cf.fN=fne
 htgt:(p:ℤ)-(n:ℤ)=tgt
 hok:VW cf p n
def ck1 {b:Z4w} {tg:LN} {k uc p n:ℕ} {fe fne:Bool} {cf:Cfg} (hok:VW cf p n)
 (hc:cf=⟨b,k,tg,cf.tB,3,uc,fe,fne⟩):Z5e b tg k uc fe fne ((p:ℤ)-(n:ℤ)):=
 ⟨cf,p,n,congrArg Cfg.ba hc,congrArg Cfg.k hc,congrArg Cfg.mS hc,congrArg Cfg.tg hc,
  congrArg Cfg.uC hc,congrArg Cfg.fE hc,congrArg Cfg.fN hc,rfl,hok⟩
def u1 {b cg pt xs tg ws} {kf pn k uc:ℕ} {fe fne:Bool} (hk:KOk b cg pt xs) (i:ℕ)
 (hi:xs[i]?=some (kf,tg,ws,pn):=by rfl)
 (hpt:pt=mNP b.r b.pS:=by rfl)
 (hc:C b (kf % 32) tg (kf / 32)=⟨b,k,tg,(C b (kf % 32) tg (kf / 32)).tB,3,uc,fe,fne⟩:=by rfl):
 Z5e b tg k uc fe fne (((pn % 65536:ℕ):ℤ)-((pn / 65536:ℕ):ℤ)):=ck1 (gK hk.1 hk.2 i hi hpt) hc
structure Z5t (F:SS):Prop where
 hno:¬ ∃ w:WF,0 < ∑ i,w i∧F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i)
 huc:iUC F
 h0:∅∈F
 h1:univ∈F
 hlow:∀ X∈F,X.Nonempty->3≤ X.card
 nq3:¬ Z5g F
 nq4:¬ Z5h F
lemma pn {F:SS}:∀ x∈([]:LN),x≠0->¬ Z3r x F:=by simp
lemma pq3 {F:SS} (nq3:¬ Z5g F):
 ∀ x∈[34],x≠0->¬ Z3r x F:=fun x hx _=>by
 simp only[qC,qNm,qs] at hx;subst hx;simpa[Z3r] using nq3
lemma Z5u {F:SS} (nq3:¬ Z5g F) (nq4:¬ Z5h F):
 ∀ x∈[34,35],x≠0->¬ Z3r x F:=fun x hx _=>by
 simp only[qC,qNm,qs] at hx
 rcases hx with rfl|rfl<;>simpa[Z3r]
lemma pc {F:SS} {a:ℕ} {t:LN}
 (ha:uN a F) (ht:∀ x∈t,x≠0->¬ Z3r x F)
 (h34:a≠34:=by decide) (h35:a≠35:=by decide):
 ∀ x∈a :: t,x≠0->¬ Z3r x F:=fun x hx h0=>by
 rcases qC.mp hx with rfl|hxt
 · simp[Z3r,h34,h35,ha]
 · exact ht x hxt h0
lemma Zf {F:SS} {M K:SF}
 (hnK:K∉F):∅∉pF F M K:=fun h0=>hnK (by simpa using ZS h0)
lemma Z49 {b:Z4w} {tg:LN} {k uc:ℕ} {fe fne:Bool} {tgt:ℤ}
 (c:Z5e b tg k uc fe fne tgt)
 {ms:LF} (hn:ms.Nodup) (hr:ms.length=b.r) (hws:b.ws.length=b.r)
 {F:SS} (hucF:iUC F) (h0:∅∈F) (h1:univ∈F)
 (hlow:∀ X∈F,X.Nonempty->3≤ X.card) (jC:∀ t∈tg,t≠0->¬ Z3r t F)
 (hgF:∀ g∈b.gS,Z3L ms g∈F) {K:SF} (hK:K⊆ms.toFinsetᶜ) (hk:K.card=k)
 (hcp:uc≠0->((pF F ms.toFinset K).filter (fun A=>A.card=1)).card≤ (if uc=2 then 3 else 2))
 (hfe_mem:fe=true->K∈F) (hfne_nmem:fne=true->K∉F):
 tgt≤ ∑ A∈pF F ms.toFinset K,
  (2*((K.card*b.wo+∑ i∈A,mkWf ms b.ws b.wo i:ℕ):ℤ)-(b.W:ℤ)):=by
 obtain ⟨cf,p,n,hb,hk',hm,ht,huc,hfe,hfne,htgt,hok⟩:=c;rw[← hb] at hr hws hgF ⊢;rw[← hk'] at hk;rw[← hm] at hlow;rw[← ht] at jC;rw[← huc] at hcp;rw[← hfe] at hfe_mem;rw[← hfne] at hfne_nmem;rw[← htgt];refine XV hok hn hr hws hucF (fun _=>hlow) jC hgF hK hk hcp ?_ ?_
  (fun h=>Zf (hfne_nmem h))
 · intro _ hko;rcases hko with hk0|hfet
   · have v2:K=∅:=qa.mp (hk.trans hk0);subst v2;exact Z4 h0 _
   · exact Z2 (hfe_mem hfet) hK
 · intro _ hkt
   have v0:ms.toFinsetᶜ.card=12-cf.r:=by rw[qu,qCf,qT hn,hr]
   have v1:K=ms.toFinsetᶜ:=qS hK (by rw[hk,hkt,v0]);subst v1;exact Z6 h1 _
lemma Y6 {r:ℕ} (M:SF) (hM:M.card=r) (f:SF->ℤ):
 (∑ K∈Mᶜ.powerset,f K)=∑ k∈range (12-r+1),∑ K∈Mᶜ.powersetCard k,f K:=by
 have v1:Mᶜ.card=12-r:=by rw[qu,qCf,hM]
 have v0:∀ K∈Mᶜ.powerset,K.card∈range (12-r+1):=fun K hK=>
  qMr.mpr (Nat.lt_succ_of_le (v1 ▸ qL (q7.mp hK)))
 rw[← qj v0];refine qh rfl fun k _=>?_;congr 1;ext K;simp
lemma Z4V {F:SS} {k uc:ℕ}
 (hs:(k=2∧¬ Z5g F)∨(k=3∧((uc=1∧uN 12 F)∨(uc=2∧uN 8 F)))∨uc=0):
 ∀ {M K:SF},K⊆Mᶜ->K.card=k->uc≠0->
  ((pF F M K).filter (fun A=>A.card=1)).card≤ (if uc=2 then 3 else 2):=by
 intro M K hKM hKc huc0;rcases hs with ⟨rfl,hq3⟩|⟨rfl,⟨rfl,hf12⟩|⟨rfl,hf8⟩⟩|rfl
 · exact (Xi hq3 hKM hKc).trans (by split_ifs<;>omega)
 · exact YA hf12 hKM hKc
 · exact Xj hf8 hKM hKc
 · exact False.elim (huc0 rfl)
lemma Z4a {r:ℕ} {b:Z4w} {tg:LN} {k uc:ℕ} {tgt:ℤ}
 (c:Z5e b tg k uc false false tgt) {ms:LF} (hn:ms.Nodup) (hr:ms.length=b.r)
 (hbr:b.r=r) (hws:b.ws.length=b.r) {F:SS} (ctx:Z5t F)
 (jC:∀ t∈tg,t≠0->¬ Z3r t F) (hgF:∀ g∈b.gS,Z3L ms g∈F)
 (hcp:∀ K⊆ms.toFinsetᶜ,K.card=k->uc≠0->
  ((pF F ms.toFinset K).filter (fun A=>A.card=1)).card≤ (if uc=2 then 3 else 2)):
 ((12-r).choose k:ℤ)*tgt≤ ∑ K∈ms.toFinsetᶜ.powersetCard k,∑ A∈pF F ms.toFinset K,
  (2*((K.card*b.wo+∑ i∈A,mkWf ms b.ws b.wo i:ℕ):ℤ)-(b.W:ℤ)):=by
 have hc:(ms.toFinsetᶜ.powersetCard k).card=(12-r).choose k:=by rw[qCp,qu,qCf,qT hn,hr,hbr]
 rw[← hc,← nsmul_eq_mul,← sum_const];refine sum_le_sum fun K hK=>?_;obtain ⟨hKM,hKc⟩:=qP.mp hK;exact Z49 c hn hr hws ctx.huc ctx.h0 ctx.h1 ctx.hlow jC hgF hKM hKc (hcp K hKM hKc) (by simp) (by simp)
lemma Z1A {r:ℕ} {b:Z4w} {tg:LN} {k uc:ℕ} {fne0:Bool} {t0 t1:ℤ}
 (c0:Z5e b tg k uc false fne0 t0) (c1:Z5e b tg k uc true false t1)
 {ms:LF} (hn:ms.Nodup) (hr:ms.length=b.r) (hbr:b.r=r) (hws:b.ws.length=b.r)
 {F:SS} (ctx:Z5t F) (jC:∀ t∈tg,t≠0->¬ Z3r t F)
 (hgF:∀ g∈b.gS,Z3L ms g∈F)
 (hcp:∀ K⊆ms.toFinsetᶜ,K.card=k->uc≠0->
  ((pF F ms.toFinset K).filter (fun A=>A.card=1)).card≤ (if uc=2 then 3 else 2)):
 let KkF:=(ms.toFinsetᶜ.powersetCard k).filter (fun K=>K∈F)
 ((12-r).choose k-KkF.card:ℤ)*t0+(KkF.card:ℤ)*t1≤
  ∑ K∈ms.toFinsetᶜ.powersetCard k,∑ A∈pF F ms.toFinset K,
   (2*((K.card*b.wo+∑ i∈A,mkWf ms b.ws b.wo i:ℕ):ℤ)-(b.W:ℤ)):=by
 intro KkF
 have v0:(ms.toFinsetᶜ.powersetCard k).card=(12-r).choose k:=by rw[qCp,qu,qCf,qT hn,hr,hbr]
 have v1:KkF⊆ms.toFinsetᶜ.powersetCard k:=qFs _ _
 have v2:(ms.toFinsetᶜ.powersetCard k \ KkF).card=(12-r).choose k-KkF.card:=by rw[qe v1,v0]
 have hle_tot:KkF.card≤ (12-r).choose k:=v0 ▸ qL v1;rw[← sum_sdiff v1];refine add_le_add ?_ ?_
 · have v3:((12-r).choose k-KkF.card:ℤ)=((ms.toFinsetᶜ.powersetCard k \ KkF).card:ℤ):=by
    rw[v2];omega
   rw[v3,← nsmul_eq_mul,← sum_const];refine sum_le_sum fun K hK=>?_;obtain ⟨hKp,hKn⟩:=qSd.mp hK;obtain ⟨hKM,hKc⟩:=qP.mp hKp;exact Z49 c0 hn hr hws ctx.huc ctx.h0 ctx.h1 ctx.hlow jC hgF hKM hKc (hcp K hKM hKc) (by simp)
    (fun _ hKF=>hKn (qF.mpr ⟨hKp,hKF⟩))
 · rw[← nsmul_eq_mul,← sum_const];refine sum_le_sum fun K hK=>?_;obtain ⟨hKp,hKF⟩:=qF.mp hK;obtain ⟨hKM,hKc⟩:=qP.mp hKp;exact Z49 c1 hn hr hws ctx.huc ctx.h0 ctx.h1 ctx.hlow jC hgF hKM hKc (hcp K hKM hKc) (fun _=>hKF) (by simp)
lemma Z3g {b:Z4w} (tag:ℕ) (tg:LN) {uc3:ℕ} {fne3:Bool}
 {t0 t1 t2 t3_0 t3_1 t4 t5:ℤ}
 (c0:Z5e b tg 0 0 false false t0) (c1:Z5e b tg 1 0 false false t1)
 (c2:Z5e b tg 2 1 false false t2)
 (c3_0:Z5e b tg 3 uc3 false fne3 t3_0) (c3_1:Z5e b tg 3 uc3 true false t3_1)
 (c4:Z5e b tg 4 0 false false t4) (c5:Z5e b tg 5 0 false false t5)
 (hsum:∀ n1:ℕ,n1≤ 2->0≤ t0+5*t1+10*t2+(10-n1:ℤ)*t3_0+(n1:ℤ)*t3_1+5*t4+t5)
 {F:SS} (ctx:Z5t F)
 (hcap3:uc3=0∨(uc3=1∧uN 12 F)∨(uc3=2∧uN 8 F))
 (jC:∀ x∈tg,x≠0->¬ Z3r x F)
 (hbr:b.r=7:=by rfl) (hws:b.ws.length=7:=by rfl) (hWpos:0 < b.W:=by decide)
 (hWsum:b.ws.sum+5*b.wo=b.W:=by rfl) (jE:Z4Y tag=7:=by rfl)
 (jD:Z3Q tag=b.gS:=by rfl):uN tag F:=by
 intro ⟨_,ms,hn,hlen,hg⟩;have hr:ms.length=b.r:=hlen.trans jE|>.trans hbr.symm;have hM:ms.toFinset.card=7:=(qT hn).trans (hr.trans hbr)
 have v3:ms.toFinsetᶜ.card=5:=by rw[qu,qCf,hM]
 have v1:∀ g∈b.gS,Z3L ms g∈F:=fun g hgg=>hg g (jD ▸ hgg);have v0:b.ws.length=b.r:=hws.trans hbr.symm;apply ctx.hno;refine Z7 hn (hr.trans hbr) hws hWsum hWpos ?_;rw[Y6 ms.toFinset hM];simp only[show 12-7+1=6 from rfl,qSg,sum_range_zero,zero_add];have v7:=Z4a c0 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v5:=Z4a c1 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v4:=Z4a c2 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inl ⟨rfl,ctx.nq3⟩) hK);have v2:=Z1A c3_0 c3_1 hn hr hbr v0 ctx jC v1 (fun K hK=>by
  rcases hcap3 with rfl|⟨rfl,h⟩|⟨rfl,h⟩
  · exact Z4V (Or.inr (Or.inr rfl)) hK
  · exact Z4V (Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,h⟩⟩)) hK
  · exact Z4V (Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,h⟩⟩)) hK)
 have v9:=Z4a c4 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v8:=Z4a c5 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);dsimp only at v2
 have v6:((ms.toFinsetᶜ.powersetCard 3).filter (fun K=>K∈F)).card≤ 2:=by
  by_contra! hgt;obtain ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC⟩:=Zd hgt;obtain ⟨hAp,hAF⟩:=qF.mp hA;obtain ⟨hBp,hBF⟩:=qF.mp hB;obtain ⟨hCp,hCF⟩:=qF.mp hC;obtain ⟨hAM,hAc⟩:=qP.mp hAp;obtain ⟨hBM,hBc⟩:=qP.mp hBp;obtain ⟨hCM,hCc⟩:=qP.mp hCp;exact ctx.nq3 ⟨A,hAF,B,hBF,C,hCF,hAB,hAC,hBC,hAc,hBc,hCc,
   v3 ▸ qL (qUs (qUs hAM hBM) hCM)⟩
 have hcomb:=hsum _ v6;simp only[show (12-7:ℕ).choose 0=1 from rfl,show (12-7:ℕ).choose 1=5 from rfl,
  show (12-7:ℕ).choose 2=10 from rfl,show (12-7:ℕ).choose 3=10 from rfl,
  show (12-7:ℕ).choose 4=5 from rfl,show (12-7:ℕ).choose 5=1 from rfl,
  q2,q1] at v7 v5 v4 v2 v9 v8
 omega
lemma Z1 {M A B C:SF} (hM:M.card=6)
 (hAM:A⊆M) (hBM:B⊆M) (hCM:C⊆M) (hAc:A.card=3) (hBc:B.card=3) (hCc:C.card=3)
 (hAB:A≠B) (hAC:A≠C) (hBC:B≠C) (hnu:¬ (A∪B∪C).card≤ 5):
 (A∪B).card=5∨(A∪C).card=5∨(B∪C).card=5:=by
 by_contra! hno5;have v2:∀ X Y:SF,X≠Y->X.card=3->Y.card=3->(X∪Y).card≠5->
  (X∩Y).card=0∨(X∩Y).card=2:=fun X Y hne hX hY h5=>by
  have hcu:=qCa X Y
  have hlt3:(X∩Y).card < 3:=by
   by_contra! hge3;have v1:X∩Y=X:=qS inter_subset_left (by omega);exact hne (qS (v1 ▸ inter_subset_right) (by omega))
  omega
 have h12:=v2 A B hAB hAc hBc hno5.1;have h13:=v2 A C hAC hAc hCc hno5.2.1;have v6:=v2 B C hBC hBc hCc hno5.2.2;have v0:∀ X Y Z:SF,X⊆M->Y⊆M->Z⊆M->X.card=3->Y.card=3->Z.card=3->
  (Z∩X).card=0∨(Z∩X).card=2->(Z∩Y).card=0∨(Z∩Y).card=2->(X∩Y).card≠0:=by
  intro X Y Z hXM hYM hZM hXc hYc hZc hZX hZY hXY0;have v3:Disjoint X Y:=disjoint_iff_inter_eq_empty.mpr (qa.mp hXY0);have v5:X∪Y=M:=qS (qUs hXM hYM) (by rw[qCu v3,hXc,hYc];omega)
  have v8:Z=(Z∩X)∪(Z∩Y):=by rw[← inter_union_distrib_left,v5,inter_eq_left.mpr hZM]
  have v4:Disjoint (Z∩X) (Z∩Y):=
   disjoint_left.mpr fun a ha1 ha2=>disjoint_left.mp v3 (mem_inter.mp ha1).2 (mem_inter.mp ha2).2
  have hZc':Z.card=(Z∩X).card+(Z∩Y).card:=by conv_lhs=>rw[v8,qCu v4]
  omega
 have ha12:(A∩B).card=2:=h12.resolve_left (v0 A B C hAM hBM hCM hAc hBc hCc
  (by rw[inter_comm];exact h13) (by rw[inter_comm];exact v6))
 have v7:(A∩C).card=2:=h13.resolve_left (v0 A C B hAM hCM hBM hAc hCc hBc
  (by rw[inter_comm];exact h12) v6)
 have hAB4:(A∪B).card=4:=by have:=qCa A B;omega
 have hle_inter:2≤ ((A∪B)∩C).card:=v7 ▸ qL (inter_subset_inter_right qU);have hABC:=qCa (A∪B) C;omega
lemma Z1B {b:Z4w} (tag:ℕ) (tg:LN) {uc3:ℕ}
 {t0 t1 t2 t3_0 t3_1 t4 t5 d5 t6:ℤ}
 (c0:Z5e b tg 0 0 false false t0) (c1:Z5e b tg 1 0 false false t1)
 (c2:Z5e b tg 2 1 false false t2)
 (c3_0:Z5e b tg 3 uc3 false true t3_0) (c3_1:Z5e b tg 3 uc3 true false t3_1)
 (c4:Z5e b tg 4 0 false false t4) (c5:Z5e b tg 5 0 false false t5)
 (c5_l1:Z5e b tg 5 0 true false d5) (c6:Z5e b tg 6 0 false false t6)
 (hsum2:∀ n1:ℕ,n1≤ 2->
  0≤ t0+6*t1+15*t2+(20-n1:ℤ)*t3_0+(n1:ℤ)*t3_1+15*t4+6*t5+t6)
 (hsum3:0≤ t0+6*t1+15*t2+17*t3_0+3*t3_1+15*t4+5*t5+d5+t6)
 (hd5:t5≤ d5) {F:SS} (ctx:Z5t F)
 (hcap3:uc3=0∨(uc3=1∧uN 12 F)∨(uc3=2∧uN 8 F))
 (jC:∀ x∈tg,x≠0->¬ Z3r x F)
 (hbr:b.r=6:=by rfl) (hws:b.ws.length=6:=by rfl) (hWpos:0 < b.W:=by decide)
 (hWsum:b.ws.sum+6*b.wo=b.W:=by rfl) (jE:Z4Y tag=6:=by rfl)
 (jD:Z3Q tag=b.gS:=by rfl):uN tag F:=by
 intro ⟨_,ms,hn,hlen,hg⟩;have hr:ms.length=b.r:=hlen.trans jE|>.trans hbr.symm;have hM:ms.toFinset.card=6:=(qT hn).trans (hr.trans hbr)
 have v6:ms.toFinsetᶜ.card=6:=by rw[qu,qCf,hM]
 have v1:∀ g∈b.gS,Z3L ms g∈F:=fun g hgg=>hg g (jD ▸ hgg);have v0:b.ws.length=b.r:=hws.trans hbr.symm;have v11:∀ K⊆ms.toFinsetᶜ,K.card=3->uc3≠0->
  ((pF F ms.toFinset K).filter (fun A=>A.card=1)).card≤ (if uc3=2 then 3 else 2):=
  fun K hK=>by
   rcases hcap3 with rfl|⟨rfl,h⟩|⟨rfl,h⟩
   · exact Z4V (Or.inr (Or.inr rfl)) hK
   · exact Z4V (Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,h⟩⟩)) hK
   · exact Z4V (Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,h⟩⟩)) hK
 apply ctx.hno;refine Z7 hn (hr.trans hbr) hws hWsum hWpos ?_;rw[Y6 ms.toFinset hM];simp only[show 12-6+1=7 from rfl,qSg,sum_range_zero,zero_add];have hk0:=Z4a c0 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have hk1:=Z4a c1 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have hk2:=Z4a c2 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inl ⟨rfl,ctx.nq3⟩) hK);have v5:=Z1A c3_0 c3_1 hn hr hbr v0 ctx jC v1 v11;have hk4:=Z4a c4 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v3:=Z4a c5 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v2:=Z1A c5 c5_l1 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have hk6:=Z4a c6 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);dsimp only at v5 v2;simp only[show (12-6:ℕ).choose 0=1 from rfl,show (12-6:ℕ).choose 1=6 from rfl,
  show (12-6:ℕ).choose 2=15 from rfl,show (12-6:ℕ).choose 3=20 from rfl,
  show (12-6:ℕ).choose 4=15 from rfl,show (12-6:ℕ).choose 5=6 from rfl,
  show (12-6:ℕ).choose 6=1 from rfl,q2,q1] at hk0 hk1 hk2 v5 hk4 v3 v2 hk6
 set K3F:=(ms.toFinsetᶜ.powersetCard 3).filter (fun K=>K∈F)
 have hK3_le:K3F.card≤ 3:=by
  by_contra! hgt;obtain ⟨A,B,C,D,hA,hB,hC,hD,hAB,hAC,hAD,hBC,hBD,hCD⟩:=Zq hgt;obtain ⟨hAp,hAF⟩:=qF.mp hA;obtain ⟨hBp,hBF⟩:=qF.mp hB;obtain ⟨hCp,hCF⟩:=qF.mp hC;obtain ⟨hDp,hDF⟩:=qF.mp hD;obtain ⟨hAM,hAc⟩:=qP.mp hAp;obtain ⟨hBM,hBc⟩:=qP.mp hBp;obtain ⟨hCM,hCc⟩:=qP.mp hCp;obtain ⟨hDM,hDc⟩:=qP.mp hDp;exact ctx.nq4 ⟨A,hAF,B,hBF,C,hCF,D,hDF,hAB,hAC,hAD,hBC,hBD,hCD,hAc,hBc,hCc,hDc,
   v6 ▸ qL (qUs (qUs (qUs hAM hBM) hCM) hDM)⟩
 by_cases hle2:K3F.card≤ 2
 · have v8:=hsum2 K3F.card hle2;omega
 · have v7:K3F.card=3:=by omega
   obtain ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC⟩:=Zd (by omega:3≤ K3F.card);obtain ⟨hAp,hAF⟩:=qF.mp hA;obtain ⟨hBp,hBF⟩:=qF.mp hB;obtain ⟨hCp,hCF⟩:=qF.mp hC;obtain ⟨hAM,hAc⟩:=qP.mp hAp;obtain ⟨hBM,hBc⟩:=qP.mp hBp;obtain ⟨hCM,hCc⟩:=qP.mp hCp;have hnu:¬ (A∪B∪C).card≤ 5:=fun hu=>ctx.nq3 ⟨A,hAF,B,hBF,C,hCF,hAB,hAC,hBC,hAc,hBc,hCc,hu⟩
   have v10:∃ U∈ms.toFinsetᶜ.powersetCard 5,U∈F:=by
    rcases Z1 v6 hAM hBM hCM hAc hBc hCc hAB hAC hBC hnu with h|h|h
    · exact ⟨A∪B,qP.mpr ⟨qUs hAM hBM,h⟩,ctx.huc A hAF B hBF⟩
    · exact ⟨A∪C,qP.mpr ⟨qUs hAM hCM,h⟩,ctx.huc A hAF C hCF⟩
    · exact ⟨B∪C,qP.mpr ⟨qUs hBM hCM,h⟩,ctx.huc B hBF C hCF⟩
   obtain ⟨U,hUp,hUF⟩:=v10;set K5F:=(ms.toFinsetᶜ.powersetCard 5).filter (fun K=>K∈F);have v9:1≤ K5F.card:=qr.mpr ⟨U,qF.mpr ⟨hUp,hUF⟩⟩
   have h5_mul:d5-t5≤ (K5F.card:ℤ)*d5-(K5F.card:ℤ)*t5:=by
    simpa[mul_sub,one_mul] using
     mul_le_mul_of_nonneg_right (by exact_mod_cast v9:(1:ℤ)≤ K5F.card) (sub_nonneg.mpr hd5)
   have v4:(K3F.card:ℤ)=3:=by exact_mod_cast v7
   rw[v4] at v5;rw[sub_mul] at v2;have v8:=hsum3;omega
lemma Z4b {b:Z4w} (tag:ℕ) (tg:LN) {uc3:ℕ}
 {t0 t1 t2 t3_0 t3_1 t4 t5 d5 t6 d6 t7:ℤ}
 (c0:Z5e b tg 0 0 false false t0) (c1:Z5e b tg 1 0 false false t1)
 (c2:Z5e b tg 2 1 false false t2)
 (c3_0:Z5e b tg 3 uc3 false true t3_0) (c3_1:Z5e b tg 3 uc3 true false t3_1)
 (c4:Z5e b tg 4 0 false false t4)
 (c5:Z5e b tg 5 0 false false t5) (c5_l1:Z5e b tg 5 0 true false d5)
 (c6:Z5e b tg 6 0 false false t6) (c6_l1:Z5e b tg 6 0 true false d6)
 (c7:Z5e b tg 7 0 false false t7)
 (hsum:∀ m p5 p6:ℤ,
  (230-96*m+60*p5+116*p6≥0∧30-12*m+12*p5+24*p6≥0∧
   72-2*m+46*p5+90*p6≥0)->
  0≤ t0+7*t1+21*t2+(35-m)*t3_0+m*t3_1+35*t4+
   (21-p5)*t5+p5*d5+(7-p6)*t6+p6*d6+t7)
 {F:SS} (ctx:Z5t F)
 (hcap3:uc3=0∨(uc3=1∧uN 12 F)∨(uc3=2∧uN 8 F))
 (jC:∀ x∈tg,x≠0->¬ Z3r x F)
 (hbr:b.r=5:=by rfl) (hws:b.ws.length=5:=by rfl) (hWpos:0 < b.W:=by decide)
 (hWsum:b.ws.sum+7*b.wo=b.W:=by rfl) (jE:Z4Y tag=5:=by rfl)
 (jD:Z3Q tag=b.gS:=by rfl):uN tag F:=by
 intro ⟨_,ms,hn,hlen,hg⟩;have hr:ms.length=b.r:=hlen.trans jE|>.trans hbr.symm;have hM:ms.toFinset.card=5:=(qT hn).trans (hr.trans hbr)
 have v9:ms.toFinsetᶜ.card=7:=by rw[qu,qCf,hM]
 have v1:∀ g∈b.gS,Z3L ms g∈F:=fun g hgg=>hg g (jD ▸ hgg);have v0:b.ws.length=b.r:=hws.trans hbr.symm;have v10:∀ K⊆ms.toFinsetᶜ,K.card=3->uc3≠0->
  ((pF F ms.toFinset K).filter (fun A=>A.card=1)).card≤ (if uc3=2 then 3 else 2):=
  fun K hK=>by
   rcases hcap3 with rfl|⟨rfl,h⟩|⟨rfl,h⟩
   · exact Z4V (Or.inr (Or.inr rfl)) hK
   · exact Z4V (Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,h⟩⟩)) hK
   · exact Z4V (Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,h⟩⟩)) hK
 apply ctx.hno;refine Z7 hn (hr.trans hbr) hws hWsum hWpos ?_;rw[Y6 ms.toFinset hM];simp only[show 12-5+1=8 from rfl,qSg,sum_range_zero,zero_add];have hk0:=Z4a c0 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have hk1:=Z4a c1 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have hk2:=Z4a c2 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inl ⟨rfl,ctx.nq3⟩) hK);have v6:=Z1A c3_0 c3_1 hn hr hbr v0 ctx jC v1 v10;have hk4:=Z4a c4 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v8:=Z1A c5 c5_l1 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have v7:=Z1A c6 c6_l1 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);have hk7:=Z4a c7 hn hr hbr v0 ctx jC v1 (fun K hK=>Z4V (Or.inr (Or.inr rfl)) hK);dsimp only at v6 v8 v7;simp only[show (12-5:ℕ).choose 0=1 from rfl,show (12-5:ℕ).choose 1=7 from rfl,
  show (12-5:ℕ).choose 2=21 from rfl,show (12-5:ℕ).choose 3=35 from rfl,
  show (12-5:ℕ).choose 4=35 from rfl,show (12-5:ℕ).choose 5=21 from rfl,
  show (12-5:ℕ).choose 6=7 from rfl,show (12-5:ℕ).choose 7=1 from rfl,
  q2,q1] at hk0 hk1 hk2 v6 hk4 v8 v7 hk7
 set K3F:=(ms.toFinsetᶜ.powersetCard 3).filter (fun K=>K∈F);set K5F:=(ms.toFinsetᶜ.powersetCard 5).filter (fun K=>K∈F);set K6F:=(ms.toFinsetᶜ.powersetCard 6).filter (fun K=>K∈F);let ks:=ms.toFinsetᶜ.toList;have v5:ks.Nodup:=qv _
 have v4:ks.length=7:=by rw[q3,v9]
 have v3:ks.toFinset=ms.toFinsetᶜ:=by ext x;simp[ks]
 have v2:=Q0 v5 v4 ctx.huc ctx.nq3 ctx.nq4;dsimp only at v2;rw[v3] at v2;have hcomb:=hsum K3F.card K5F.card K6F.card v2;omega
lemma YE {b:Z4w} (tag:ℕ) {F:SS}
 (ctx:Z5t F) (jE:Z4Y tag=b.r)
 (jD:Z3Q tag=b.gS) (hws:b.ws.length=b.r) (hWpos:0 < b.W)
 (hWsum:b.ws.sum+(12-b.r)*b.wo=b.W) (tfn:ℕ->ℤ)
 (hfib:∀ (ms:LF) (K:SF),ms.Nodup->ms.length=b.r->
  (∀ g∈b.gS,Z3L ms g∈F)->K⊆ms.toFinsetᶜ->
  tfn K.card≤ ∑ A∈pF F ms.toFinset K,
   (2*((K.card*b.wo+∑ i∈A,mkWf ms b.ws b.wo i:ℕ):ℤ)-(b.W:ℤ)))
 (hsum:(0:ℤ)≤ ∑ k∈range (12-b.r+1),((12-b.r).choose k:ℤ)*tfn k):uN tag F:=by
 intro ⟨_,ms,hn,hlen,hg⟩;have hr:ms.length=b.r:=hlen.trans jE;have v0:∀ g∈b.gS,Z3L ms g∈F:=fun g hgg=>hg g (jD ▸ hgg);apply ctx.hno;refine Z7 hn hr hws hWsum hWpos ?_;exact Zz ms.toFinset ((qT hn).trans hr) _ tfn
  (fun K hK=>hfib ms K hn hr v0 hK) hsum
lemma Z4c {b:Z4w} (tag:ℕ) (tg:LN) (r:ℕ) {uc3:ℕ}
 (tfn:ℕ->ℤ)
 (hc:∀ k≤ 12-r,Z5e b tg k (if k=2 then 1 else if k=3 then uc3 else 0) false false (tfn k))
 (hsum:0≤ ∑ k∈range (12-r+1),((12-r).choose k:ℤ)*tfn k)
 {F:SS} (ctx:Z5t F) (hcap3:uc3=0∨(uc3=1∧uN 12 F))
 (jC:∀ x∈tg,x≠0->¬ Z3r x F) (hbr:b.r=r:=by rfl) (hws:b.ws.length=r:=by rfl)
 (hWpos:0 < b.W:=by decide) (hWsum:b.ws.sum+(12-r)*b.wo=b.W:=by rfl)
 (jE:Z4Y tag=r:=by rfl) (jD:Z3Q tag=b.gS:=by rfl):uN tag F:=by
 refine YE tag ctx (jE.trans hbr.symm) jD (hws.trans hbr.symm)
  hWpos (by rw[hbr];exact hWsum) tfn ?_ (by rw[hbr];exact hsum)
 intro ms K hn hr hgF hK;have v0:K.card≤ 12-r:=(by rw[qu,qCf,qT hn,hr,hbr]:ms.toFinsetᶜ.card=12-r)▸ qL hK;refine Z49 (hc K.card v0) hn hr (hws.trans hbr.symm) ctx.huc ctx.h0 ctx.h1 ctx.hlow jC hgF hK rfl ?_ (by simp) (by simp);intro huc0;by_cases hk2:K.card=2
 · have h:=Z4V (Or.inl ⟨rfl,ctx.nq3⟩) hK hk2 huc0;simpa[hk2] using h
 · by_cases hk3:K.card=3
   · rcases hcap3 with rfl|⟨rfl,h12⟩
     · simp[hk3] at huc0
     · have h:=Z4V (Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,h12⟩⟩)) hK hk3 (by simp);simpa[hk3] using h
   · simp[hk2,hk3] at huc0
abbrev Z1C {b:Z4w} (tag:ℕ) (tg:LN) {uc3:ℕ} {t0 t1 t2 t3 t4 t5:ℤ}
 (c0:Z5e b tg 0 0 false false t0) (c1:Z5e b tg 1 0 false false t1)
 (c2:Z5e b tg 2 1 false false t2) (c3:Z5e b tg 3 uc3 false false t3)
 (c4:Z5e b tg 4 0 false false t4) (c5:Z5e b tg 5 0 false false t5) :=
 @Z4c b tag tg 7 uc3 (fun k=>match k with|0=>t0|1=>t1|2=>t2|3=>t3|4=>t4|_=>t5)
  (fun k hk=>by rcases k with _|_|_|_|_|_|n;exacts[c0,c1,c2,c3,c4,c5,by omega])
abbrev Z1D {b:Z4w} (tag:ℕ) (tg:LN) {uc3:ℕ} {t0 t1 t2 t3 t4 t5 t6:ℤ}
 (c0:Z5e b tg 0 0 false false t0) (c1:Z5e b tg 1 0 false false t1)
 (c2:Z5e b tg 2 1 false false t2) (c3:Z5e b tg 3 uc3 false false t3)
 (c4:Z5e b tg 4 0 false false t4) (c5:Z5e b tg 5 0 false false t5) (c6:Z5e b tg 6 0 false false t6) :=
 @Z4c b tag tg 6 uc3 (fun k=>match k with|0=>t0|1=>t1|2=>t2|3=>t3|4=>t4|5=>t5|_=>t6)
  (fun k hk=>by rcases k with _|_|_|_|_|_|_|n;exacts[c0,c1,c2,c3,c4,c5,c6,by omega])
abbrev Z1E {b:Z4w} (tag:ℕ) (tg:LN) {uc3:ℕ} {t0 t1 t2 t3 t4 t5 t6 t7:ℤ}
 (c0:Z5e b tg 0 0 false false t0) (c1:Z5e b tg 1 0 false false t1)
 (c2:Z5e b tg 2 1 false false t2) (c3:Z5e b tg 3 uc3 false false t3)
 (c4:Z5e b tg 4 0 false false t4) (c5:Z5e b tg 5 0 false false t5)
 (c6:Z5e b tg 6 0 false false t6) (c7:Z5e b tg 7 0 false false t7) :=
 @Z4c b tag tg 5 uc3 (fun k=>match k with|0=>t0|1=>t1|2=>t2|3=>t3|4=>t4|5=>t5|6=>t6|_=>t7)
  (fun k hk=>by rcases k with _|_|_|_|_|_|_|_|n;exacts[c0,c1,c2,c3,c4,c5,c6,c7,by omega])
abbrev Z1F {b:Z4w} (tag:ℕ) (tg:LN) {uc3:ℕ} {t0 t1 t2 t3 t4 t5 t6 t7 t8:ℤ}
 (c0:Z5e b tg 0 0 false false t0) (c1:Z5e b tg 1 0 false false t1)
 (c2:Z5e b tg 2 1 false false t2) (c3:Z5e b tg 3 uc3 false false t3)
 (c4:Z5e b tg 4 0 false false t4) (c5:Z5e b tg 5 0 false false t5)
 (c6:Z5e b tg 6 0 false false t6) (c7:Z5e b tg 7 0 false false t7) (c8:Z5e b tg 8 0 false false t8) :=
 @Z4c b tag tg 4 uc3 (fun k=>match k with|0=>t0|1=>t1|2=>t2|3=>t3|4=>t4|5=>t5|6=>t6|7=>t7|_=>t8)
  (fun k hk=>by rcases k with _|_|_|_|_|_|_|_|_|n;exacts[c0,c1,c2,c3,c4,c5,c6,c7,c8,by omega])
abbrev Z1G {b:Z4w} (tag:ℕ) (tg:LN) {uc3:ℕ} {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9:ℤ}
 (c0:Z5e b tg 0 0 false false t0) (c1:Z5e b tg 1 0 false false t1)
 (c2:Z5e b tg 2 1 false false t2) (c3:Z5e b tg 3 uc3 false false t3)
 (c4:Z5e b tg 4 0 false false t4) (c5:Z5e b tg 5 0 false false t5)
 (c6:Z5e b tg 6 0 false false t6) (c7:Z5e b tg 7 0 false false t7)
 (c8:Z5e b tg 8 0 false false t8) (c9:Z5e b tg 9 0 false false t9) :=
 @Z4c b tag tg 3 uc3 (fun k=>match k with|0=>t0|1=>t1|2=>t2|3=>t3|4=>t4|5=>t5|6=>t6|7=>t7|8=>t8|_=>t9)
  (fun k hk=>by rcases k with _|_|_|_|_|_|_|_|_|_|n;exacts[c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,by omega])
lemma h1_a {F:SS} (v1:Z5t F):uN 1 F∧uN 2 F∧uN 4 F∧uN 5 F:=by
 have v0:=Z4b 1 [34,35] (u1 k11 0) (u1 k11 1) (u1 k11 2) (u1 k11 3) (u1 k11 4) (u1 k11 5) (u1 k11 6) (u1 k11 9) (u1 k11 7) (u1 k11 10) (u1 k11 8) (fun m p5 p6 ⟨h1,_,_⟩=>by omega) v1 (Or.inl rfl) (Z5u v1.nq3 v1.nq4)
 have v4:=Z1B 2 [34,35] (u1 k12 0) (u1 k12 1) (u1 k12 2) (u1 k12 3) (u1 k12 4) (u1 k12 5) (u1 k12 6) (u1 k12 8) (u1 k12 7) (fun _ _=>by omega) (by decide) (by decide) v1 (Or.inl rfl) (Z5u v1.nq3 v1.nq4)
 have nf3:=Z1B 3 [2,34,35] (u1 k13 0) (u1 k13 1) (u1 k13 2) (u1 k13 3) (u1 k13 4) (u1 k13 5) (u1 k13 6) (u1 k13 8) (u1 k13 7) (fun _ _=>by omega) (by decide) (by decide) v1 (Or.inl rfl) (pc v4 (Z5u v1.nq3 v1.nq4))
 have v2:=Z4b 4 [3,34,35] (u1 k14 0) (u1 k14 1) (u1 k14 2) (u1 k14 3) (u1 k14 4) (u1 k14 5) (u1 k14 6) (u1 k14 9) (u1 k14 7) (u1 k14 10) (u1 k14 8) (fun m p5 p6 ⟨_,h2,_⟩=>by omega) v1 (Or.inl rfl) (pc nf3 (Z5u v1.nq3 v1.nq4))
 have v5:=Z1B 5 [1,2,3,4,34] (u1 k15 0) (u1 k15 1) (u1 k15 2) (u1 k15 3) (u1 k15 4) (u1 k15 5) (u1 k15 6) (u1 k15 8) (u1 k15 7) (fun _ _=>by omega) (by decide) (by decide) v1 (Or.inl rfl) (pc v0 (pc v4 (pc nf3 (pc v2 (pq3 v1.nq3)))))
 exact ⟨v0,v4,v2,v5⟩
lemma h1_b {F:SS} (v1:Z5t F) (v0:uN 1 F) (v2:uN 4 F) (v5:uN 5 F):uN 6 F∧uN 8 F∧uN 9 F∧uN 10 F:=by
 have nf6:=Z3g 6 [1,4,5] (u1 k16 0) (u1 k16 1) (ck1 Z2Q rfl) (ck1 Z2R rfl) (ck1 XR rfl) (u1 k16 2) (u1 k16 3) (fun _ _=>by omega) v1 (Or.inl rfl) (pc v0 (pc v2 (pc v5 pn)))
 have nf7:=Z1D 7 [6,34,35] (u1 k17 0) (u1 k17 1) (u1 k17 2) (u1 k17 3) (u1 k17 4) (u1 k17 5) (u1 k17 6) (by decide) v1 (Or.inl rfl) (pc nf6 (Z5u v1.nq3 v1.nq4))
 have v7:=Z3g 8 [1,4,5,6,7,34] (u1 k18 0) (u1 k18 1) (ck1 Z32 rfl) (ck1 Z33 rfl) (ck1 XS rfl) (u1 k18 2) (u1 k18 3) (fun _ _=>by omega) v1 (Or.inl rfl) (pc v0 (pc v2 (pc v5 (pc nf6 (pc nf7 (pq3 v1.nq3))))))
 have nf9:=Z1B 9 [1,4,5,6,34] (u1 k19 0) (u1 k19 1) (u1 k19 2) (u1 k19 3) (u1 k19 4) (u1 k19 5) (u1 k19 6) (u1 k19 8) (u1 k19 7) (fun _ _=>by omega) (by decide) (by decide) v1 (Or.inr (Or.inr ⟨rfl,v7⟩)) (pc v0 (pc v2 (pc v5 (pc nf6 (pq3 v1.nq3)))))
 have v16:=Z3g 10 [1,4,5,8,9,34] (u1 k20 0) (u1 k20 1) (ck1 Z0i rfl) (ck1 Z0j rfl) (ck1 X9 rfl) (u1 k20 2) (u1 k20 3) (fun _ _=>by omega) v1 (Or.inr (Or.inr ⟨rfl,v7⟩)) (pc v0 (pc v2 (pc v5 (pc v7 (pc nf9 (pq3 v1.nq3))))))
 exact ⟨nf6,v7,nf9,v16⟩
lemma h1_c {F:SS} (v1:Z5t F) (v0:uN 1 F) (v2:uN 4 F) (v5:uN 5 F) (v7:uN 8 F) (nf9:uN 9 F) (v16:uN 10 F):uN 12 F∧uN 14 F∧uN 17 F:=by
 have v8:=Z1B 11 [4,5,10,34] (u1 k21 0) (u1 k21 1) (u1 k21 2) (u1 k21 3) (ck1 Xa rfl) (u1 k21 4) (u1 k21 5) (u1 k21 7) (u1 k21 6) (fun _ _=>by omega) (by decide) (by decide) v1 (Or.inr (Or.inr ⟨rfl,v7⟩)) (pc v2 (pc v5 (pc v16 (pq3 v1.nq3))))
 have v3:=Z1B 12 [4,8,9,34] (u1 k22 0) (u1 k22 1) (ck1 Z0v rfl) (u1 k22 2) (u1 k22 3) (u1 k22 4) (u1 k22 5) (u1 k22 7) (u1 k22 6) (fun _ _=>by omega) (by decide) (by decide) v1 (Or.inr (Or.inr ⟨rfl,v7⟩)) (pc v2 (pc v7 (pc nf9 (pq3 v1.nq3))))
 have v17:=Z4b 13 [4,5,11] (u1 k23 0) (u1 k23 1) (u1 k23 2) (u1 k23 3) (u1 k23 4) (u1 k23 5) (u1 k23 6) (u1 k23 9) (u1 k23 7) (u1 k23 10) (u1 k23 8) (fun m p5 p6 ⟨_,_,h3⟩=>by omega) v1 (Or.inr (Or.inl ⟨rfl,v3⟩)) (pc v2 (pc v5 (pc v8 pn)))
 have v10:=Z3g 14 [1,4,5,11,12,13,34] (u1 k24 0) (u1 k24 1) (ck1 Z0K rfl) (u1 k24 2) (u1 k24 3) (u1 k24 4) (u1 k24 5) (fun _ _=>by omega) v1 (Or.inr (Or.inl ⟨rfl,v3⟩)) (pc v0 (pc v2 (pc v5 (pc v8 (pc v3 (pc v17 (pq3 v1.nq3)))))))
 have v6:=Z1D 17 [5,11,34] (u1 k25 0) (u1 k25 1) (u1 k25 2) (u1 k25 3) (u1 k25 4) (u1 k25 5) (u1 k25 6) (by decide) v1 (Or.inr ⟨rfl,v3⟩) (pc v5 (pc v8 (pq3 v1.nq3)));exact ⟨v3,v10,v6⟩
lemma h1_d {F:SS} (v1:Z5t F) (v2:uN 4 F) (v5:uN 5 F) (v3:uN 12 F) (v10:uN 14 F) (v6:uN 17 F):uN 25 F:=by
 have v9:=Z1F 18 [4,5,14,17,34] (u1 k26 0) (u1 k26 1) (u1 k26 2) (u1 k26 3) (u1 k26 4) (u1 k26 5) (u1 k26 6) (u1 k26 7) (u1 k26 8) (by decide) v1 (Or.inr ⟨rfl,v3⟩) (pc v2 (pc v5 (pc v10 (pc v6 (pq3 v1.nq3)))));have v12:=Z1D 20 [4,12,17,18] (u1 k27 0) (u1 k27 1) (ck1 Z15 rfl) (u1 k27 2) (u1 k27 3) (u1 k27 4) (u1 k27 5) (by decide) v1 (Or.inr ⟨rfl,v3⟩) (pc v2 (pc v3 (pc v6 (pc v9 pn))));have v15:=Z1E 22 [4,14,17,20,34] (u1 k28 0) (u1 k28 1) (u1 k28 2) (u1 k28 3) (u1 k28 4) (u1 k28 5) (u1 k28 6) (u1 k28 7) (by decide) v1 (Or.inr ⟨rfl,v3⟩) (pc v2 (pc v10 (pc v6 (pc v12 (pq3 v1.nq3)))));have v18:=Z1C 24 [4,17,20,34] (u1 k29 0) (u1 k29 1) (ck1 Z1k rfl) (u1 k29 2) (u1 k29 3) (u1 k29 4) (by decide) v1 (Or.inr ⟨rfl,v3⟩) (pc v2 (pc v6 (pc v12 (pq3 v1.nq3))));exact Z1G 25 [4,5,17,18,22,24] (u1 k30 0) (u1 k30 1) (u1 k30 2) (u1 k30 3) (u1 k30 4) (u1 k30 5) (u1 k30 6) (u1 k30 7) (u1 k30 8) (u1 k30 9) (by decide) v1 (Or.inr ⟨rfl,v3⟩) (pc v2 (pc v5 (pc v6 (pc v9 (pc v15 (pc v18 pn))))))
lemma h1_main:∀ F:SS,iUC F->∅∈F->univ∈F->(∃ S∈F,S.card=3)->(∀ S∈F,S.Nonempty->3≤ S.card)->
 ∃ w:WF,0 < ∑ i,w i∧F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 intro F closed empty full ⟨S,hSF,hSc⟩ low;by_contra hno;have nq3:¬ Z5g F:=fun hq=>hno (Z3H closed hq);have nq4:¬ Z5h F:=fun hq=>hno (Z3I closed nq3 hq);let v1:Z5t F:=⟨hno,closed,empty,full,low,nq3,nq4⟩;obtain ⟨v0,v4,v2,v5⟩:=h1_a v1;obtain ⟨nf6,v7,nf9,v16⟩:=h1_b v1 v0 v2 v5;obtain ⟨v3,v10,v6⟩:=h1_c v1 v0 v2 v5 v7 nf9 v16;apply h1_d v1 v2 v5 v3 v10 v6;refine ⟨by decide,S.toList,S.nodup_toList,by rw[q3,hSc];rfl,fun g hg=>?_⟩;simp only[Z3Q,qC,qNm,qs] at hg;subst hg
 have v19:S.toList.length=3:=by rw[q3,hSc]
 have h7:7=2 ^ S.toList.length-1:=by rw[v19];decide
 rw[h7,Xv];simpa using hSF
end UP
namespace UH
open Finset UnionClosed UC
open List (not_mem_nil nodup_cons getElem_mem mem_of_getElem contains_eq_mem getElem_map)
open Option (getD_some isSome_iff_exists)
open scoped Classical
abbrev SS:=UC.SS
abbrev SF:=UC.SF
def ly {α:Type*} (G:Finset (Finset α)) (r:ℕ):Finset (Finset α):=
 G.filter (fun A=>A.card=r)
lemma ZU {α:Type*} [DecidableEq α] (s:Finset α) (p:α->Prop)
 [DecidablePred p] [DecidablePred (fun x=>¬ p x)]:
 (s.filter p).card+(s.filter (fun x=>¬ p x)).card=s.card:=by
 have v1:s.filter p⊆s:=qFs p s
 have v0:s \ s.filter p=s.filter (fun x=>¬ p x):=by
  ext x;simp only[qSd,qF];tauto
 rw[← v0,add_comm];exact card_sdiff_add_card_eq_card v1
lemma mLy {α:Type*} {G:Finset (Finset α)} {r:ℕ} {A:Finset α}:
 A∈ly G r↔A∈G∧A.card=r:=by
 simp[ly]
lemma Zg {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (r:ℕ):
 ly G r⊆M.powersetCard r:=by
 intro A hA;obtain ⟨hAG,hAr⟩:=mLy.mp hA;exact qP.mpr ⟨q7.mp (hGM hAG),hAr⟩
lemma Z3h {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (r:ℕ):
 (ly G r).card≤ M.card.choose r:=
 (qL (Zg hGM r)).trans_eq (qCp r M)
lemma Z3J {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (f:ℕ->ℤ):
 (∑ A∈G,f A.card)=∑ r∈range (M.card+1),((ly G r).card:ℤ)*f r:=by
 have v1:∀ A∈G,A.card∈range (M.card+1):=by
  intro A hA;exact qMr.mpr (Nat.lt_succ_of_le (qL (q7.mp (hGM hA))))
 rw[← qj v1];apply qh rfl;intro r _;change (∑ A∈ly G r,f A.card)=((ly G r).card:ℤ)*f r;have v0:∑ A∈ly G r,f A.card=∑ _A∈ly G r,f r:=
  qh rfl (fun A hA=>by rw[(mLy.mp hA).2])
 rw[v0,sum_const,nsmul_eq_mul]
lemma YF {α:Type*} [DecidableEq α] {M e:Finset α}
 (heM:e⊆M) {r:ℕ} (her:e.card=r) (s:ℕ):
 ((M.powersetCard s).filter (fun T=>e⊆T)).card≤ (M.card-r).choose (s-r):=by
 have v0:((M \ e).powersetCard (s-r)).card=(M.card-r).choose (s-r):=by rw[qCp,qe heM,her]
 rw[← v0];apply card_le_card_of_injOn (fun T=>T \ e)
 · intro T hT;obtain ⟨hTm,heT⟩:=qF.mp hT;obtain ⟨hTM,hTs⟩:=qP.mp hTm;dsimp only;rw[mem_coe,qP];refine ⟨sdiff_subset_sdiff hTM Subset.rfl,?_⟩;rw[qe heT,hTs,her]
 · intro T₁ hT₁ T₂ hT₂ heq;dsimp only at heq;have heT₁:e⊆T₁:=(qF.mp hT₁).2;have heT₂:e⊆T₂:=(qF.mp hT₂).2
   calc T₁=(T₁ \ e)∪e:=(sdiff_union_of_subset heT₁).symm
    _=(T₂ \ e)∪e:=by rw[heq]
    _=T₂:=sdiff_union_of_subset heT₂
lemma ZE {α:Type*} [DecidableEq α] {M e:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (heM:e⊆M)
 {r:ℕ} (her:e.card=r) (s:ℕ) (heG:∀ A∈G,e⊆A):
 (ly G s).card≤ (M.card-r).choose (s-r):=by
 have v0:ly G s⊆(M.powersetCard s).filter (fun T=>e⊆T):=by
  intro A hA;exact qF.mpr ⟨Zg hGM s hA,heG A (mLy.mp hA).1⟩
 exact (qL v0).trans (YF heM her s)
lemma Zh {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (r s a b:ℕ)
 (ha:∀ Q∈M.powersetCard s \ ly G s,
  a≤ ((M.powersetCard r \ ly G r).filter (fun e=>e⊆Q)).card)
 (hb:∀ e∈M.powersetCard r \ ly G r,
  ((M.powersetCard s \ ly G s).filter (fun Q=>e⊆Q)).card≤ b):
 a*(M.card.choose s-(ly G s).card)≤ b*(M.card.choose r-(ly G r).card):=by
 let Cr:=M.powersetCard r \ ly G r;let Cs:=M.powersetCard s \ ly G s
 have v1:Cr.card=M.card.choose r-(ly G r).card:=by
  dsimp[Cr];rw[qe (Zg hGM r),qCp]
 have v0:Cs.card=M.card.choose s-(ly G s).card:=by
  dsimp[Cs];rw[qe (Zg hGM s),qCp]
 rw[← v1,← v0]
 have h1:a*Cs.card≤ ∑ Q∈Cs,(Cr.filter (fun e=>e⊆Q)).card:=by
  have:=sum_le_sum (s:=Cs) (fun Q hQ=>ha Q hQ);simpa[nsmul_eq_mul,qY] using this
 have h2:(∑ Q∈Cs,(Cr.filter (fun e=>e⊆Q)).card)=
  ∑ e∈Cr,(Cs.filter (fun Q=>e⊆Q)).card:=by
  simp only[card_filter];exact sum_comm
 have h3:(∑ e∈Cr,(Cs.filter (fun Q=>e⊆Q)).card)≤ b*Cr.card:=by
  have:=sum_le_sum (s:=Cr) (fun e he=>hb e he);simpa[nsmul_eq_mul,qY] using this
 exact h1.trans (h2.trans_le h3)
lemma ZV {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (hc:iUC G)
 (r:ℕ) (hr:1≤ r):
 (r.choose (r-1)-1)*(M.card.choose r-(ly G r).card)≤
  (M.card-(r-1))*(M.card.choose (r-1)-(ly G (r-1)).card):=by
 apply Zh hGM (r-1) r (r.choose (r-1)-1) (M.card-(r-1))
 · intro Q hQ;obtain ⟨hQm,hQnot⟩:=qSd.mp hQ;obtain ⟨hQM,hQr⟩:=qP.mp hQm;have v6:Q∉G:=fun h=>hQnot (mLy.mpr ⟨h,hQr⟩);let P:=Q.powersetCard (r-1)
   have hPcard:P.card=r.choose (r-1):=by rw[qCp,hQr]
   have hI:(P.filter (fun e=>e∈ly G (r-1))).card≤ 1:=by
    refine card_le_one.mpr ?_;intro A hA B hB;by_contra hne;obtain ⟨hAP,hAL⟩:=qF.mp hA;obtain ⟨hBP,hBL⟩:=qF.mp hB;obtain ⟨hAQ,hAc⟩:=qP.mp hAP;obtain ⟨hBQ,hBc⟩:=qP.mp hBP;have v3:A ⊂ A∪B:=Finset.ssubset_iff_subset_ne.mpr ⟨qU,fun heq=>by
     have v5:B⊆A:=qUr.trans_eq heq.symm;exact hne (qS v5 (by omega)).symm⟩
    have hlt:=card_lt_card v3;have v1:=qL (qUs hAQ hBQ);have v4:A∪B=Q:=qS (qUs hAQ hBQ) (by omega);exact v6 (v4 ▸ hc A (mLy.mp hAL).1 B (mLy.mp hBL).1)
   have hpart:=ZU P (fun e=>e∈ly G (r-1));have v0:P.filter (fun e=>e∉ly G (r-1))⊆
    (M.powersetCard (r-1)\ ly G (r-1)).filter (fun e=>e⊆Q):=by
    intro e he;obtain ⟨heP,henot⟩:=qF.mp he;obtain ⟨heQ,hec⟩:=qP.mp heP;exact qF.mpr ⟨qSd.mpr ⟨qP.mpr ⟨heQ.trans hQM,hec⟩,henot⟩,heQ⟩
   have v1:=qL v0;omega
 · intro e he;obtain ⟨hem,_⟩:=qSd.mp he;obtain ⟨heM,her⟩:=qP.mp hem;have v0:(M.powersetCard r \ ly G r).filter (fun Q=>e⊆Q)⊆
    (M.powersetCard r).filter (fun Q=>e⊆Q):=
    filter_subset_filter _ sdiff_subset
   have v1:=(qL v0).trans (YF heM her r)
   have v2:r-(r-1)=1:=by omega
   simpa[v2,Nat.choose_one_right] using v1
lemma ZW {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (hc:iUC G):
 3*(M.card.choose 4-(ly G 4).card)≤
  ((M.card-2).choose 2)*(M.card.choose 2-(ly G 2).card):=by
 apply Zh hGM 2 4 3 ((M.card-2).choose 2)
 · intro Q hQ;obtain ⟨hQm,hQnot⟩:=qSd.mp hQ;obtain ⟨hQM,hQr⟩:=qP.mp hQm;have v3:Q∉G:=fun h=>hQnot (mLy.mpr ⟨h,hQr⟩);let P:=Q.powersetCard 2
   have hPcard:P.card=6:=by rw[qCp,hQr];decide
   have hI:(P.filter (fun e=>e∈ly G 2)).card≤
    (P.filter (fun e=>e∉ly G 2)).card:=by
    apply card_le_card_of_injOn (fun A=>Q \ A)
    · intro A hA;obtain ⟨hAP,hAL⟩:=qF.mp hA;obtain ⟨hAQ,hAc⟩:=qP.mp hAP
      have v1:Q \ A∈P:=by
       rw[qP];refine ⟨sdiff_subset,?_⟩;rw[qe hAQ,hQr,hAc]
      refine mem_coe.mpr (qF.mpr ⟨v1,fun hcompL=>?_⟩);have v2:A∪(Q \ A)∈G:=hc A (mLy.mp hAL).1 (Q \ A) (mLy.mp hcompL).1;rw[union_sdiff_of_subset hAQ] at v2;exact v3 v2
    · intro A₁ hA₁ A₂ hA₂ heq;dsimp only at heq;have hAQ₁:A₁⊆Q:=(qP.mp (qF.mp hA₁).1).1;have hAQ₂:A₂⊆Q:=(qP.mp (qF.mp hA₂).1).1
      calc A₁=Q \ (Q \ A₁):=(Finset.sdiff_sdiff_eq_self hAQ₁).symm
       _=Q \ (Q \ A₂):=by rw[heq]
       _=A₂:=Finset.sdiff_sdiff_eq_self hAQ₂
   have hpart:=ZU P (fun e=>e∈ly G 2);have v0:P.filter (fun e=>e∉ly G 2)⊆
    (M.powersetCard 2 \ ly G 2).filter (fun e=>e⊆Q):=by
    intro e he;obtain ⟨heP,henot⟩:=qF.mp he;obtain ⟨heQ,hec⟩:=qP.mp heP;exact qF.mpr ⟨qSd.mpr ⟨qP.mpr ⟨heQ.trans hQM,hec⟩,henot⟩,heQ⟩
   have hle:=qL v0;omega
 · intro e he;obtain ⟨hem,_⟩:=qSd.mp he;obtain ⟨heM,her⟩:=qP.mp hem;have v0:(M.powersetCard 4 \ ly G 4).filter (fun Q=>e⊆Q)⊆
    (M.powersetCard 4).filter (fun Q=>e⊆Q):=
    filter_subset_filter _ sdiff_subset
   exact (qL v0).trans (YF heM her 4)
lemma ZA {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hc:iUC G) {B:Finset α}
 (hne:B.Nonempty) (hB:B⊆M.filter (fun x=>{x}∈G)):B∈G:=by
 induction B using Finset.induction_on with
 | empty=>exact (not_nonempty_empty hne).elim
 | @insert x s hx ih=>
  have v0:{x}∈G:=(qF.mp (hB (mem_insert_self x s))).2;by_cases hs:s.Nonempty
  · have v1:s∈G:=ih hs (fun y hy=>hB (mem_insert_of_mem hy));have hu:{x}∪s=insert x s:=singleton_union x s;exact hu ▸ hc {x} v0 s v1
  · rw[not_nonempty_iff_eq_empty.mp hs];exact v0
lemma Xo {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset):
 (M.filter (fun x=>{x}∈G)).card=(ly G 1).card:=by
 have v1:ly G 1=(M.filter (fun x=>{x}∈G)).image (fun x=>{x}):=by
  ext A;constructor
  · intro hA;obtain ⟨hAG,hAc⟩:=mLy.mp hA;obtain ⟨x,rfl⟩:=qC1.mp hAc;have v0:x∈M:=qf.mp (q7.mp (hGM hAG));exact qI.mpr ⟨x,qF.mpr ⟨v0,hAG⟩,rfl⟩
  · intro hA;obtain ⟨x,hx,rfl⟩:=qI.mp hA;exact mLy.mpr ⟨(qF.mp hx).2,qw x⟩
 rw[v1,qK _ singleton_injective]
lemma Xp {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (hc:iUC G)
 (r:ℕ) (hr:1≤ r):
 ((ly G 1).card).choose r≤ (ly G r).card:=by
 let U1:=M.filter (fun x=>{x}∈G);rw[← Xo hGM,← qCp r U1];apply qL;intro B hB;obtain ⟨hBU,hBr⟩:=qP.mp hB;have v0:B.Nonempty:=qr.mp (by omega);exact mLy.mpr ⟨ZA hc v0 hBU,hBr⟩
lemma Zi {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (hc:iUC G)
 (h1:1≤ (ly G 1).card):
 (ly G 2).card≤ (ly G 3).card+(M.card-1):=by
 obtain ⟨X,hX⟩:=qr.mp (by omega:0 < (ly G 1).card);obtain ⟨hXG,hXc⟩:=mLy.mp hX;obtain ⟨a,rfl⟩:=qC1.mp hXc;have v2:{a}⊆M:=q7.mp (hGM hXG);have hpart:=ZU (ly G 2) (fun B=>a∈B)
 have hwith:((ly G 2).filter (fun B=>a∈B)).card≤ M.card-1:=by
  have v0:(ly G 2).filter (fun B=>a∈B)⊆
   (M.powersetCard 2).filter (fun B=>{a}⊆B):=by
   intro B hB;obtain ⟨hBL,haB⟩:=qF.mp hB;exact qF.mpr ⟨Zg hGM 2 hBL,qf.mpr haB⟩
  have v1:=(qL v0).trans (YF v2 (qw a) 2);simpa[Nat.choose_one_right] using v1
 have hwithout:((ly G 2).filter (fun B=>a∉B)).card≤ (ly G 3).card:=by
  apply card_le_card_of_injOn (fun B=>{a}∪B)
  · intro B hB;obtain ⟨hBL,hnaB⟩:=qF.mp hB;obtain ⟨hBG,hBc⟩:=mLy.mp hBL;dsimp only;rw[mem_coe,mLy];refine ⟨hc {a} hXG B hBG,?_⟩;rw[singleton_union,card_insert_of_notMem hnaB,hBc]
  · intro B₁ hB₁ B₂ hB₂ heq;dsimp only at heq;have hn₁:a∉B₁:=(qF.mp hB₁).2;have hn₂:a∉B₂:=(qF.mp hB₂).2;rw[singleton_union,singleton_union] at heq
    calc B₁=(insert a B₁).erase a:=(erase_insert hn₁).symm
     _=(insert a B₂).erase a:=by rw[heq]
     _=B₂:=erase_insert hn₂
 omega
lemma ZX {α:Type*} [DecidableEq α] {G:Finset (Finset α)}
 (hc:iUC G) (h2:4≤ (ly G 2).card):
 1≤ (ly G 4).card:=by
 obtain ⟨A,hA⟩:=qr.mp (by omega:0 < (ly G 2).card);obtain ⟨hAG,hAc⟩:=mLy.mp hA;let R:=(ly G 2).erase A
 have hRcard:3≤ R.card:=by
  have:=card_erase_add_one hA;dsimp[R];omega
 by_cases h4:∃ B∈R,(A∪B).card=4
 · obtain ⟨B,hBR,hABc⟩:=h4;have v7:B∈G:=(mLy.mp (qMe hBR)).1;exact qr.mpr ⟨A∪B,mLy.mpr ⟨hc A hAG B v7,hABc⟩⟩
 · simp only[not_exists,not_and] at h4
   have h3:∀ B∈R,(A∪B).card=3:=by
    intro B hBR;obtain ⟨v7,hBc⟩:=mLy.mp (qMe hBR);have v3:B≠A:=ne_of_mem_erase hBR;have v1:A ⊂ A∪B:=Finset.ssubset_iff_subset_ne.mpr ⟨qU,fun heq=>by
     have v9:B⊆A:=qUr.trans_eq heq.symm;exact v3 (qS v9 (by omega))⟩
    have v8:=card_lt_card v1;have hle:=card_union_le A B;have hneq:=h4 B hBR;omega
   obtain ⟨B₁,hB₁⟩:=qr.mp (by omega:0 < R.card);let T₁:=A∪B₁;have hT₁c:T₁.card=3:=h3 B₁ hB₁
   have v0:¬ ∀ B∈R,A∪B=T₁:=by
    intro hall
    have v2:R⊆(T₁.powersetCard 2).erase A:=by
     intro B hB;have hBT₁:B⊆T₁:=qUr.trans_eq (hall B hB);exact mem_erase.mpr ⟨ne_of_mem_erase hB,
      qP.mpr ⟨hBT₁,(mLy.mp (qMe hB)).2⟩⟩
    have hAT₁:A∈T₁.powersetCard 2:=qP.mpr ⟨qU,hAc⟩
    have hPcard:((T₁.powersetCard 2).erase A).card=2:=by
     rw[card_erase_of_mem hAT₁,qCp,hT₁c];decide
    have:=qL v2;omega
   simp only[not_forall] at v0;obtain ⟨B₂,hB₂,hneT⟩:=v0;let T₂:=A∪B₂;have hT₂c:T₂.card=3:=h3 B₂ hB₂;have hT₁G:T₁∈G:=hc A hAG B₁ (mLy.mp (qMe hB₁)).1;have hT₂G:T₂∈G:=hc A hAG B₂ (mLy.mp (qMe hB₂)).1;have v1:T₁ ⊂ T₁∪T₂:=Finset.ssubset_iff_subset_ne.mpr ⟨qU,fun heq=>by
    have v6:T₂⊆T₁:=qUr.trans_eq heq.symm;exact hneT (qS v6 (by rw[hT₁c,hT₂c]))⟩
   have v8:=card_lt_card v1
   have hinter:2≤ (T₁∩T₂).card:=by
    have v5:A⊆T₁∩T₂:=subset_inter qU qU;exact hAc ▸ qL v5
   have hsum:=qCa T₁ T₂
   have v4:(T₁∪T₂).card=4:=by omega
   exact qr.mpr ⟨T₁∪T₂,mLy.mpr ⟨hc T₁ hT₁G T₂ hT₂G,v4⟩⟩
lemma Z0 {α:Type*} [DecidableEq α] {M:Finset α}
 {G:Finset (Finset α)} (hGM:G⊆M.powerset) (hc:iUC G)
 (h1:(ly G 1).card=4) (h2:7≤ (ly G 2).card):
 2≤ (ly G 4).card:=by
 let U1:=M.filter (fun x=>{x}∈G);have v3:U1.card=4:=(Xo hGM).trans h1;have v10:U1∈G:=ZA hc (qr.mp (by omega)) Subset.rfl;have v9:U1∈ly G 4:=mLy.mpr ⟨v10,v3⟩
 have v1:¬ ly G 2⊆U1.powersetCard 2:=by
  intro hsub;have hle:=qL hsub;rw[qCp,v3] at hle
  have:Nat.choose 4 2=6:=by decide
  omega
 obtain ⟨B,hBL,hBnP⟩:=not_subset.mp v1;obtain ⟨hBG,hBc⟩:=mLy.mp hBL;have v0:¬ B⊆U1:=fun hsub=>hBnP (qP.mpr ⟨hsub,hBc⟩)
 have v4:2≤ (U1 \ B).card:=by
  have hpart:=card_sdiff_add_card_inter U1 B;have hinter:(U1∩B).card≤ 2:=hBc ▸ qL inter_subset_right;omega
 obtain ⟨C,hCU1B,hCc⟩:=exists_subset_card_eq v4;have hCG:C∈G:=ZA hc (qr.mp (by omega)) (hCU1B.trans sdiff_subset);have v6:Disjoint B C:=disjoint_of_subset_right hCU1B disjoint_sdiff_self_right
 have v7:(B∪C).card=4:=by rw[qCu v6,hBc,hCc]
 have v8:B∪C∈ly G 4:=mLy.mpr ⟨hc B hBG C hCG,v7⟩;have hne:B∪C≠U1:=fun heq=>v0 (qU.trans_eq heq)
 have v5:({U1,B∪C}:Finset (Finset α))⊆ly G 4:=by
  intro X hX;rcases qo.mp hX with rfl|hX2
  · exact v9
  · rw[qb.mp hX2];exact v8
 have v2:({U1,B∪C}:Finset (Finset α)).card=2:=card_pair hne.symm;exact v2 ▸ qL v5
lemma VH {n1 n2:ℕ} (h1:n1≤ 5) (hs2:n1.choose 2≤ n2):
 n1≤ 1∨(n1=2∧1≤ n2)∨(n1=3∧3≤ n2)∨(n1=4∧6≤ n2)∨(n1=5∧10≤ n2):=by
 interval_cases n1<;>simp only[Nat.choose] at hs2<;>omega
lemma VI {n1 n2 n3 n4:ℕ} (h1:n1≤ 6)
 (hs2:n1.choose 2≤ n2) (hs3:n1.choose 3≤ n3) (hs4:n1.choose 4≤ n4):
 n1≤ 1∨(n1=2∧1≤ n2)∨(n1=3∧3≤ n2∧1≤ n3)∨
  (n1=4∧6≤ n2∧4≤ n3∧1≤ n4)∨
  (n1=5∧10≤ n2∧10≤ n3∧5≤ n4)∨
  (n1=6∧15≤ n2∧20≤ n3∧15≤ n4):=by
 interval_cases n1<;>simp only[Nat.choose] at hs2 hs3 hs4<;>omega
abbrev s2 (n0 n1 n2 n3 n4 n5 k:ℕ):ℤ:=
 (((((n0:ℤ)*(2*((k:ℤ)+2*0)-17)+(n1:ℤ)*(2*((k:ℤ)+2*1)-17))+(n2:ℤ)*(2*((k:ℤ)+2*2)-17))+
  (n3:ℤ)*(2*((k:ℤ)+2*3)-17))+(n4:ℤ)*(2*((k:ℤ)+2*4)-17))+(n5:ℤ)*(2*((k:ℤ)+2*5)-17)
lemma zIa (n0 n1 n2 n3 n4 n5 k:ℕ)
 (hk1:1≤ k) (hk6:k≤ 6) (hn5:1≤ n5) (ub0:n0≤ 1) (v1:n1≤ 5) (ub2:n2≤ 10)
 (ub3:n3≤ 10) (ub4:n4≤ 5) (ub5:n5≤ 1) (hl23:2*(10-n3)≤ 3*(10-n2))
 (hl34:3*(5-n4)≤ 2*(10-n3)) (hl24:3*(5-n4)≤ 3*(10-n2))
 (he1:4≤ n2->1≤ n4) (h123:1≤ n1->n2≤ n3+4) (v3:n1.choose 2≤ n2)
 (hz0:k < 5->n0=0) (hz1:k < 4->n1=0) (hz2:k < 3->n2=0) (hz3:k < 2->n3=0) (hk4:k=4->n1≤ 1):
 (0:ℤ)≤ s2 n0 n1 n2 n3 n4 n5 k:=by
 dsimp only[s2]
 interval_cases k <;> (try have:=hz0 (by omega)) <;> (try have:=hz1 (by omega)) <;> (try have:=hz2 (by omega)) <;> (try have:=hz3 (by omega)) <;> (try have:=hk4 rfl) <;>
  (try (have hcc:=VH v1 v3;rcases hcc with h|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)) <;> omega
abbrev s3 (n0 n1 n2 n3 n4 n5 n6 k:ℕ):ℤ:=
 ((((((n0:ℤ)*(2*((k:ℤ)+3*0)-24)+(n1:ℤ)*(2*((k:ℤ)+3*1)-24))+(n2:ℤ)*(2*((k:ℤ)+3*2)-24))+
  (n3:ℤ)*(2*((k:ℤ)+3*3)-24))+(n4:ℤ)*(2*((k:ℤ)+3*4)-24))+(n5:ℤ)*(2*((k:ℤ)+3*5)-24))+(n6:ℤ)*(2*((k:ℤ)+3*6)-24)
lemma j1 (n0 n1 n2 n3 n4 n5 n6 k:ℕ)
 (hk1:1≤ k) (hk6:k≤ 6) (hn6:1≤ n6) (hn5:2≤ n5)
 (ub0:n0≤ 1) (ub1:n1≤ 6) (ub2:n2≤ 15) (ub3:n3≤ 20) (ub4:n4≤ 15)
 (hl23:2*(20-n3)≤ 4*(15-n2)) (hl34:3*(15-n4)≤ 3*(20-n3)) (hl24:3*(15-n4)≤ 6*(15-n2))
 (he1:4≤ n2->1≤ n4) (he2:n1=4->7≤ n2->2≤ n4)
 (hs2:n1.choose 2≤ n2) (hs3:n1.choose 3≤ n3) (hs4:n1.choose 4≤ n4)
 (hz0:k < 5->n0=0) (hz1:k < 4->n1=0) (hz2:k < 3->n2=0) (hz3:k < 2->n3=0):
 (0:ℤ)≤ s3 n0 n1 n2 n3 n4 n5 n6 k:=by
 dsimp only[s3];have hcc:=VI ub1 hs2 hs3 hs4
 rcases hcc with h|⟨rfl,h⟩|⟨rfl,h1,h2⟩|⟨rfl,h1,h2,h3⟩|⟨rfl,h1,h2,h3⟩|⟨rfl,h1,h2,h3⟩ <;>
  (interval_cases k <;> (try have:=hz0 (by omega)) <;> (try have:=hz1 (by omega)) <;> (try have:=hz2 (by omega)) <;> (try have:=hz3 (by omega)) <;> omega)
lemma j2 (n0 n1 n2 n3 n4 n5 n6 k:ℕ)
 (hk1:1≤ k) (hk6:k≤ 6) (hn6:1≤ n6) (hn5:1≤ n5)
 (b0:n0=0) (b1:n1≤ 1) (b2:n2≤ 5) (b3:n3≤ 10)
 (hz1:k < 4->n1=0) (hz2:k < 3->n2=0) (hz3:k < 2->n3=0):
 (0:ℤ)≤ s3 n0 n1 n2 n3 n4 n5 n6 k:=by
 dsimp only[s3];interval_cases k <;> (try have:=hz1 (by omega)) <;> (try have:=hz2 (by omega)) <;> (try have:=hz3 (by omega)) <;> omega
lemma j3 (n0 n1 n2 n3 n4 n5 n6 k:ℕ)
 (hk1:1≤ k) (hk6:k≤ 6) (hn6:1≤ n6) (b0:n0=0) (b1:n1=0) (b2:n2≤ 1) (b3:n3≤ 4)
 (hz2:k < 3->n2=0) (hz3:k < 2->n3=0):
 (0:ℤ)≤ s3 n0 n1 n2 n3 n4 n5 n6 k:=by
 dsimp only[s3];interval_cases k <;> (try have:=hz2 (by omega)) <;> (try have:=hz3 (by omega)) <;> omega
lemma Z3i {M:SF} (hM:M.card=5)
 {G:SS} (hGM:G⊆M.powerset) (hc:iUC G)
 (hS:G.Nonempty->M∈G) (k:ℕ) (hk1:1≤ k) (hk6:k≤ 6)
 (hlow:∀ A∈G,5≤ k+A.card)
 (hk4:k=4->(ly G 1).card≤ 1):
 (0:ℤ)≤ ∑ A∈G,(2*((k:ℤ)+2*(A.card:ℤ))-17):=by
 by_cases hne:G.Nonempty
 · have v2:M∈G:=hS hne;have hn5:1≤ (ly G 5).card:=qr.mpr ⟨M,mLy.mpr ⟨v2,hM⟩⟩
   have ub0:(ly G 0).card≤ 1:=by have h:=Z3h hGM 0;simp only[hM,Nat.choose] at h;omega
   have v1:(ly G 1).card≤ 5:=by have h:=Z3h hGM 1;simp only[hM,Nat.choose] at h;omega
   have ub2:(ly G 2).card≤ 10:=by have h:=Z3h hGM 2;simp only[hM,Nat.choose] at h;omega
   have ub3:(ly G 3).card≤ 10:=by have h:=Z3h hGM 3;simp only[hM,Nat.choose] at h;omega
   have ub4:(ly G 4).card≤ 5:=by have h:=Z3h hGM 4;simp only[hM,Nat.choose] at h;omega
   have ub5:(ly G 5).card≤ 1:=by have h:=Z3h hGM 5;simp only[hM,Nat.choose] at h;omega
   have v0:∀ r < 5-k,(ly G r).card=0:=by
    intro r hr;rw[qa,qEm];intro A hA;obtain ⟨hAG,hAr⟩:=mLy.mp hA;have:=hlow A hAG;omega
   have hl23:2*(10-(ly G 3).card)≤ 3*(10-(ly G 2).card):=by
    have h:=ZV hGM hc 3 (by omega);simp only[hM,Nat.choose] at h;omega
   have hl34:3*(5-(ly G 4).card)≤ 2*(10-(ly G 3).card):=by
    have h:=ZV hGM hc 4 (by omega);simp only[hM,Nat.choose] at h;omega
   have hl24:3*(5-(ly G 4).card)≤ 3*(10-(ly G 2).card):=by
    have h:=ZW hGM hc;simp only[hM,Nat.choose] at h;omega
   have he1:4≤ (ly G 2).card->1≤ (ly G 4).card:=ZX hc
   have h123:1≤ (ly G 1).card->(ly G 2).card≤ (ly G 3).card+4:=by
    intro h1;simpa[hM] using Zi hGM hc h1
   have v3:=Xp hGM hc 2 (by omega);rw[Z3J hGM (fun r=>2*((k:ℤ)+2*(r:ℤ))-17),hM];simp only[qSg,sum_range_zero,zero_add];simpa only [s2,q0,q1,q2] using zIa (ly G 0).card (ly G 1).card (ly G 2).card (ly G 3).card (ly G 4).card (ly G 5).card k hk1 hk6 hn5 ub0 v1 ub2 ub3 ub4 ub5 hl23 hl34 hl24 he1 h123 v3 (fun hk=>v0 0 (by omega)) (fun hk=>v0 1 (by omega)) (fun hk=>v0 2 (by omega)) (fun hk=>v0 3 (by omega)) hk4
 · rw[not_nonempty_iff_eq_empty.mp hne];simp
def cL (G:SS) (i:ℕ):ℕ:=(ly G i).card
lemma Z3j {M S T:SF} (hM:M.card=6)
 (hSU:S∪T=M) (hSc:S.card=5) (hTc:T.card=5) (hST:S≠T)
 {G:SS} (hGM:G⊆M.powerset) (hc:iUC G)
 (hopS:∀ A∈G,A∪S∈G) (hopT:∀ A∈G,A∪T∈G)
 (k:ℕ) (hk6:k≤ 6)
 (hk0:k=0->∅∈G∧S∈G∧T∈G∧M∈G)
 (hlow:∀ A∈G,(k=0∧A=∅)∨5≤ k+A.card):
 (0:ℤ)≤ ∑ A∈G,(2*((k:ℤ)+3*(A.card:ℤ))-24):=by
 have hSM:S⊆M:=hSU ▸ qU;have hTM:T⊆M:=hSU ▸ qUr;by_cases hkzero:k=0
 · subst hkzero;obtain ⟨heG,hSG,hTG,hMG⟩:=hk0 rfl
   have hn5:2≤ (ly G 5).card:=by
    have v9:({S,T}:SS)⊆ly G 5:=by
     intro X hX;rcases qo.mp hX with rfl|hX2
     · exact mLy.mpr ⟨hSG,hSc⟩
     · rw[qb.mp hX2];exact mLy.mpr ⟨hTG,hTc⟩
    exact (card_pair hST)▸ qL v9
   have hn6:1≤ (ly G 6).card:=qr.mpr ⟨M,mLy.mpr ⟨hMG,hM⟩⟩
   have ub0:(ly G 0).card≤ 1:=by simpa[hM] using Z3h hGM 0
   have z1:(ly G 1).card=0:=by
    rw[qa,qEm];intro A hA;obtain ⟨hAG,hAc⟩:=mLy.mp hA;rcases hlow A hAG with ⟨_,rfl⟩|hge
    · simp at hAc
    · omega
   have z2:(ly G 2).card=0:=by
    rw[qa,qEm];intro A hA;obtain ⟨hAG,hAc⟩:=mLy.mp hA;rcases hlow A hAG with ⟨_,rfl⟩|hge
    · simp at hAc
    · omega
   have z3:(ly G 3).card=0:=by
    rw[qa,qEm];intro A hA;obtain ⟨hAG,hAc⟩:=mLy.mp hA;rcases hlow A hAG with ⟨_,rfl⟩|hge
    · simp at hAc
    · omega
   have z4:(ly G 4).card=0:=by
    rw[qa,qEm];intro A hA;obtain ⟨hAG,hAc⟩:=mLy.mp hA;rcases hlow A hAG with ⟨_,rfl⟩|hge
    · simp at hAc
    · omega
   rw[Z3J hGM (fun r=>2*(((0:ℕ):ℤ)+3*(r:ℤ))-24),hM];simp only[qSg,sum_range_zero,zero_add];omega
 have hk1:1≤ k:=by omega
 by_cases hne:G.Nonempty
 · obtain ⟨A₀,hA₀⟩:=hne
   have hMG:M∈G:=by
    have h1:=hopT (A₀∪S) (hopS A₀ hA₀)
    have heq:(A₀∪S)∪T=M:=by rw[union_assoc,hSU,union_eq_right.mpr (q7.mp (hGM hA₀))]
    exact heq ▸ h1
   have hn6:1≤ (ly G 6).card:=qr.mpr ⟨M,mLy.mpr ⟨hMG,hM⟩⟩
   have v0:∀ r < 5-k,(ly G r).card=0:=by
    intro r hr;rw[qa,qEm];intro A hA;obtain ⟨hAG,hAr⟩:=mLy.mp hA;rcases hlow A hAG with ⟨hkz,_⟩|hge
    · exact (hkzero hkz).elim
    · omega
   have v8:(M \ S).card=1:=by rw[qe hSM,hM,hSc]
   have v7:(M \ T).card=1:=by rw[qe hTM,hM,hTc]
   obtain ⟨b,hb⟩:=qC1.mp v8;obtain ⟨a,ha⟩:=qC1.mp v7;have hbM:{b}⊆M:=hb ▸ sdiff_subset;have haM:{a}⊆M:=ha ▸ sdiff_subset
   have v2:a≠b:=by
    intro heq;apply hST
    calc S=M \ (M \ S):=(Finset.sdiff_sdiff_eq_self hSM).symm
     _=M \ (M \ T):=by rw[hb,ha,heq]
     _=T:=Finset.sdiff_sdiff_eq_self hTM
   have v6:S∉G->∀ A∈G,{b}⊆A:=by
    intro hSnG A hAG;rw[qf];by_contra hbnA
    have hAS:A⊆S:=by
     intro x hxA;have v3:x∈M:=q7.mp (hGM hAG) hxA;by_contra hxnS;have v17:x∈M \ S:=qSd.mpr ⟨v3,hxnS⟩;rw[hb,qb] at v17;exact hbnA (v17 ▸ hxA)
    have:A∪S=S:=union_eq_right.mpr hAS;exact hSnG (this ▸ hopS A hAG)
   have v5:T∉G->∀ A∈G,{a}⊆A:=by
    intro hTnG A hAG;rw[qf];by_contra hanA
    have hAT:A⊆T:=by
     intro x hxA;have v3:x∈M:=q7.mp (hGM hAG) hxA;by_contra hxnT;have v13:x∈M \ T:=qSd.mpr ⟨v3,hxnT⟩;rw[ha,qb] at v13;exact hanA (v13 ▸ hxA)
    have:A∪T=T:=union_eq_right.mpr hAT;exact hTnG (this ▸ hopT A hAG)
   rw[Z3J hGM (fun r=>2*((k:ℤ)+3*(r:ℤ))-24),hM];simp only[qSg,sum_range_zero,zero_add];let c0:=cL G 0;let c1:=cL G 1;let c2:=cL G 2;let c3:=cL G 3;let c4:=cL G 4;let c5:=cL G 5;let c6:=cL G 6;by_cases hSG:S∈G
   · by_cases hTG:T∈G
     ·
      have hn5:2≤ (ly G 5).card:=by
       have v9:({S,T}:SS)⊆ly G 5:=by
        intro X hX;rcases qo.mp hX with rfl|hX2
        · exact mLy.mpr ⟨hSG,hSc⟩
        · rw[qb.mp hX2];exact mLy.mpr ⟨hTG,hTc⟩
       exact (card_pair hST)▸ qL v9
      have ub0:(ly G 0).card≤ 1:=by have h:=Z3h hGM 0;simp only[hM,Nat.choose] at h;omega
      have ub1:(ly G 1).card≤ 6:=by have h:=Z3h hGM 1;simp only[hM,Nat.choose] at h;omega
      have ub2:(ly G 2).card≤ 15:=by have h:=Z3h hGM 2;simp only[hM,Nat.choose] at h;omega
      have ub3:(ly G 3).card≤ 20:=by have h:=Z3h hGM 3;simp only[hM,Nat.choose] at h;omega
      have ub4:(ly G 4).card≤ 15:=by have h:=Z3h hGM 4;simp only[hM,Nat.choose] at h;omega
      have hl23:2*(20-(ly G 3).card)≤ 4*(15-(ly G 2).card):=by
       have h:=ZV hGM hc 3 (by omega);simp only[hM,Nat.choose] at h;omega
      have hl34:3*(15-(ly G 4).card)≤ 3*(20-(ly G 3).card):=by
       have h:=ZV hGM hc 4 (by omega);simp only[hM,Nat.choose] at h;omega
      have hl24:3*(15-(ly G 4).card)≤ 6*(15-(ly G 2).card):=by
       have h:=ZW hGM hc;simp only[hM,Nat.choose] at h;omega
      have he1:4≤ (ly G 2).card->1≤ (ly G 4).card:=ZX hc;have he2:(ly G 1).card=4->7≤ (ly G 2).card->2≤ (ly G 4).card:=
       Z0 hGM hc
      have hs2:=Xp hGM hc 2 (by omega);have hs3:=Xp hGM hc 3 (by omega);have hs4:=Xp hGM hc 4 (by omega);simpa only [c0,c1,c2,c3,c4,c5,c6,cL,s3,q0,q1,q2] using j1 c0 c1 c2 c3 c4 c5 c6 k hk1 hk6 hn6 hn5 ub0 ub1 ub2 ub3 ub4 hl23 hl34 hl24 he1 he2 hs2 hs3 hs4 (fun hk=>v0 0 (by omega)) (fun hk=>v0 1 (by omega)) (fun hk=>v0 2 (by omega)) (fun hk=>v0 3 (by omega))
     ·
      have v1:∀ A∈G,{a}⊆A:=v5 hTG;have hn5:1≤ (ly G 5).card:=qr.mpr ⟨S,mLy.mpr ⟨hSG,hSc⟩⟩
      have b0:(ly G 0).card=0:=by
       rw[qa,qEm];intro A hA;have:=v1 A (mLy.mp hA).1;have hcA:=(mLy.mp hA).2;have:=qL this;simp[hcA] at this
      have b1:(ly G 1).card≤ 1:=by simpa[hM] using ZE hGM haM (qw a) 1 v1
      have b2:(ly G 2).card≤ 5:=by simpa[hM] using ZE hGM haM (qw a) 2 v1
      have b3:(ly G 3).card≤ 10:=by
       have h:=ZE hGM haM (qw a) 3 v1;simp only[hM,Nat.choose] at h;omega
      simpa only [c0,c1,c2,c3,c4,c5,c6,cL,s3,q0,q1,q2] using j2 c0 c1 c2 c3 c4 c5 c6 k hk1 hk6 hn6 hn5 b0 b1 b2 b3 (fun hk=>v0 1 (by omega)) (fun hk=>v0 2 (by omega)) (fun hk=>v0 3 (by omega))
   · by_cases hTG:T∈G
     ·
      have v1:∀ A∈G,{b}⊆A:=v6 hSG;have hn5:1≤ (ly G 5).card:=qr.mpr ⟨T,mLy.mpr ⟨hTG,hTc⟩⟩
      have b0:(ly G 0).card=0:=by
       rw[qa,qEm];intro A hA;have:=v1 A (mLy.mp hA).1;have hcA:=(mLy.mp hA).2;have:=qL this;simp[hcA] at this
      have b1:(ly G 1).card≤ 1:=by simpa[hM] using ZE hGM hbM (qw b) 1 v1
      have b2:(ly G 2).card≤ 5:=by simpa[hM] using ZE hGM hbM (qw b) 2 v1
      have b3:(ly G 3).card≤ 10:=by
       have h:=ZE hGM hbM (qw b) 3 v1;simp only[hM,Nat.choose] at h;omega
      simpa only [c0,c1,c2,c3,c4,c5,c6,cL,s3,q0,q1,q2] using j2 c0 c1 c2 c3 c4 c5 c6 k hk1 hk6 hn6 hn5 b0 b1 b2 b3 (fun hk=>v0 1 (by omega)) (fun hk=>v0 2 (by omega)) (fun hk=>v0 3 (by omega))
     ·
      have v1:∀ A∈G,({a,b}:SF)⊆A:=by
       intro A hAG x hx;rcases qo.mp hx with rfl|hxb
       · exact qf.mp (v5 hTG A hAG)
       · rw[qb.mp hxb];exact qf.mp (v6 hSG A hAG)
      have v19:({a,b}:SF)⊆M:=by
       intro x hx;rcases qo.mp hx with rfl|hxb
       · exact qf.mp haM
       · rw[qb.mp hxb];exact qf.mp hbM
      have v4:({a,b}:SF).card=2:=card_pair v2
      have b0:(ly G 0).card=0:=by
       rw[qa,qEm];intro A hA;have hle:=qL (v1 A (mLy.mp hA).1);rw[v4,(mLy.mp hA).2] at hle;omega
      have b1:(ly G 1).card=0:=by
       rw[qa,qEm];intro A hA;have hle:=qL (v1 A (mLy.mp hA).1);rw[v4,(mLy.mp hA).2] at hle;omega
      have b2:(ly G 2).card≤ 1:=by simpa[hM] using ZE hGM v19 v4 2 v1
      have b3:(ly G 3).card≤ 4:=by simpa[hM] using ZE hGM v19 v4 3 v1
      simpa only [c0,c1,c2,c3,c4,c5,c6,cL,s3,q0,q1,q2] using j3 c0 c1 c2 c3 c4 c5 c6 k hk1 hk6 hn6 b0 b1 b2 b3 (fun hk=>v0 2 (by omega)) (fun hk=>v0 3 (by omega))
 · rw[not_nonempty_iff_eq_empty.mp hne];simp
def pF (F:SS) (M K:SF):
 SS:=
 (F.filter (fun X=>X \ M=K)).image (fun X=>X∩M)
lemma pFS (F:SS) (M K:SF):
 pF F M K⊆M.powerset:=by
 intro A hA;obtain ⟨X,_,rfl⟩:=qI.mp hA;exact q7.mpr inter_subset_right
lemma YG {F:SS} (hc:iUC F)
 (M K:SF):iUC (pF F M K):=by
 intro A hA B hB;obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨Y,hYf,rfl⟩:=qI.mp hB;obtain ⟨hXF,hXK⟩:=qF.mp hXf;obtain ⟨hYF,hYK⟩:=qF.mp hYf;refine qI.mpr ⟨X∪Y,qF.mpr ⟨hc X hXF Y hYF,?_⟩,?_⟩
 · rw[union_sdiff_distrib,hXK,hYK,union_idempotent]
 · exact qq X Y M
lemma projFiber_op {F:SS} (hc:iUC F)
 {M V:SF} (hVF:V∈F) (hVM:V⊆M) (K:SF):
 ∀ A∈pF F M K,A∪V∈pF F M K:=by
 intro A hA;obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf;refine qI.mpr ⟨X∪V,qF.mpr ⟨hc X hXF V hVF,?_⟩,?_⟩
 · rw[union_sdiff_distrib,hXK,qi.mpr hVM,union_empty]
 · rw[qq,inter_eq_left.mpr hVM]
lemma mPF {F:SS} {M X:SF}
 (hXF:X∈F):X∩M∈pF F M (X \ M):=
 qI.mpr ⟨X,qF.mpr ⟨hXF,rfl⟩,rfl⟩
lemma Z1H (M:SF) (a:ℕ):
 (∑ i:Fin 12,if i∈M then a else 1)=a*M.card+(12-M.card):=by
 have hpart:=ZU (univ:SF) (·∈M)
 have hm:(univ.filter (·∈M)).card=M.card:=by
  have:univ.filter (·∈M)=M:=by ext i;simp
  rw[this]
 have v0:(univ.filter (·∉M)).card=12-M.card:=by
  have hcard12:(univ:SF).card=12:=by simp
  omega
 calc (∑ i:Fin 12,if i∈M then a else 1)
  = (∑ i∈univ.filter (·∈M),a)+∑ i∈univ.filter (·∉M),1:=by rw[← sum_ite]
  _=(univ.filter (·∈M)).card*a+(univ.filter (·∉M)).card*1:=by simp[sum_const]
  _=a*M.card+(12-M.card):=by rw[hm,v0,qY,Nat.mul_one]
lemma Z3K (M X:SF) (a:ℕ):
 (∑ i∈X,if i∈M then a else 1)=(X \ M).card+a*(X∩M).card:=by
 have v0:X=(X \ M)∪(X∩M):=(qSu X M).symm;have v1:Disjoint (X \ M) (X∩M):=disjoint_sdiff_inter X M
 conv_lhs=>rw[v0]
 rw[sum_union v1]
 have v2:(∑ i∈X \ M,if i∈M then a else 1)=(X \ M).card:=by
  have:(∑ i∈X \ M,if i∈M then a else 1)=∑ _i∈X \ M,1:=
   qh rfl (fun i hi=>if_neg (qSd.mp hi).2)
  simp[this]
 have v3:(∑ i∈X∩M,if i∈M then a else 1)=a*(X∩M).card:=by
  have:(∑ i∈X∩M,if i∈M then a else 1)=∑ _i∈X∩M,a:=
   qh rfl (fun i hi=>if_pos (mem_inter.mp hi).2)
  simp[this,qY]
 rw[v2,v3]
lemma YH (F:SS) (M:SF) (a W:ℕ):
 (∑ X∈F,(2*(((X \ M).card+a*(X∩M).card:ℕ):ℤ)-(W:ℤ)))=
  ∑ K∈Mᶜ.powerset,∑ A∈pF F M K,
   (2*((K.card:ℤ)+(a:ℤ)*(A.card:ℤ))-(W:ℤ)):=by
 have v1:∀ X∈F,X \ M∈Mᶜ.powerset:=by
  intro X _;rw[q7];intro i hi;exact mem_compl.mpr (qSd.mp hi).2
 rw[← qj v1];apply qh rfl;intro K _;have v0:Set.InjOn (fun X:SF=>X∩M)
  (F.filter (fun X=>X \ M=K):Set (SF)):=by
  intro X₁ hX₁ X₂ hX₂ heq;dsimp only at heq;have hK₁:X₁ \ M=K:=(qF.mp hX₁).2;have hK₂:X₂ \ M=K:=(qF.mp hX₂).2
  calc X₁=(X₁ \ M)∪(X₁∩M):=(qSu X₁ M).symm
   _=K∪(X₂∩M):=by rw[hK₁,heq]
   _=(X₂ \ M)∪(X₂∩M):=by rw[hK₂]
   _=X₂:=qSu X₂ M
 dsimp[pF];rw[sum_image v0];apply qh rfl;intro X hX;have v2:X \ M=K:=(qF.mp hX).2;rw[v2]
abbrev fIS:=@UP.fIS
lemma ZY {α:Type*} [DecidableEq α] (K A₁ A₂:Finset α):
 (K∪A₁)∪(K∪A₂)=K∪(A₁∪A₂):=by
 ext x;simp only[mem_union];tauto
lemma cr29 {F:SS} (closed:iUC F) (empty:∅∈F)
 (low:∀ S∈F,S.Nonempty->5≤ S.card)
 {S T:SF} (hSF:S∈F) (hTF:T∈F) (hST:S≠T)
 (hSc:S.card=5) (hTc:T.card=5) (hUc:(S∪T).card=6):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 let U:=S∪T;have v0:U.card=6:=hUc;let w:WF:=fun i=>if i∈U then 3 else 1
 have hW:(∑ i:Fin 12,w i)=24:=by
  have v5:=Z1H U 3;rw[v0] at v5;dsimp[w];omega
 refine ⟨w,by omega,fIS F w ?_⟩;have v3:(∑ X∈F,(2*((∑ i∈X,w i:ℕ):ℤ)-((∑ i,w i:ℕ):ℤ)))=
  ∑ X∈F,(2*(((X \ U).card+3*(X∩U).card:ℕ):ℤ)-((24:ℕ):ℤ)):=by
  rw[hW];exact qh rfl (fun X _=>by rw[Z3K U X 3])
 rw[v3,YH F U 3 24];apply sum_nonneg;intro K hK
 have v2:K.card≤ 6:=by
  have v7:K⊆Uᶜ:=q7.mp hK
  have v6:Uᶜ.card=6:=by rw[qu,qCf,hUc]
  exact v6 ▸ qL v7
 apply Z3j hUc rfl hSc hTc hST (pFS F U K)
  (YG closed U K)
  (projFiber_op closed hSF qU K)
  (projFiber_op closed hTF qUr K)
  K.card v2
 · intro hk0;have hKe:K=∅:=qa.mp hk0;subst hKe;have hUF:U∈F:=closed S hSF T hTF;refine ⟨?_,?_,?_,?_⟩
   · simpa using mPF empty (M:=U)
   · have hS1:S \ U=∅:=qi.mpr qU;have hS2:S∩U=S:=inter_eq_left.mpr qU;simpa[hS1,hS2] using mPF hSF (M:=U)
   · have hT1:T \ U=∅:=qi.mpr qUr;have v9:T∩U=T:=inter_eq_left.mpr qUr;simpa[hT1,v9] using mPF hTF (M:=U)
   · have v8:U \ U=∅:=sdiff_self;have hU2:U∩U=U:=inter_self U;simpa[v8,hU2] using mPF hUF (M:=U)
 · intro A hA
   obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf;by_cases hXe:X=∅
   · subst hXe;left;simp[← hXK]
   · right
     have hcardX:X.card=K.card+(X∩U).card:=by
      have v1:=(qSu X U).symm;have v4:=disjoint_sdiff_inter X U
      calc X.card=((X \ U)∪(X∩U)).card:=congrArg card v1
       _=(X \ U).card+(X∩U).card:=qCu v4
       _=K.card+(X∩U).card:=by rw[hXK]
     have:=low X hXF (qNe.mpr hXe);omega
lemma cr33 {F:SS} (closed:iUC F) (empty:∅∈F)
 (full:univ∈F) (low:∀ S∈F,S.Nonempty->5≤ S.card)
 (hpair6:¬∃ S∈F,∃ T∈F,S≠T∧S.card=5∧T.card=5∧(S∪T).card=6)
 {S₀:SF} (hS₀F:S₀∈F) (hS₀c:S₀.card=5):
 ∃ w:WF,0 < ∑ i,w i∧
  F.card*(∑ i,w i)≤ 2*(∑ S∈F,∑ i∈S,w i):=by
 let S:=S₀;have hSF:S∈F:=hS₀F;have v0:S.card=5:=hS₀c;let w:WF:=fun i=>if i∈S then 2 else 1
 have hW:(∑ i:Fin 12,w i)=17:=by
  have v25:=Z1H S 2;rw[v0] at v25;dsimp[w];omega
 refine ⟨w,by omega,fIS F w ?_⟩;have v8:(∑ X∈F,(2*((∑ i∈X,w i:ℕ):ℤ)-((∑ i,w i:ℕ):ℤ)))=
  ∑ X∈F,(2*(((X \ S).card+2*(X∩S).card:ℕ):ℤ)-((17:ℕ):ℤ)):=by
  rw[hW];exact qh rfl (fun X _=>by rw[Z3K S X 2])
 rw[v8,YH F S 2 17]
 have v3:Sᶜ.card=7:=by rw[qu,qCf,v0]
 have heP:(∅:SF)∈Sᶜ.powerset:=empty_mem_powerset _;have v15:Sᶜ∈Sᶜ.powerset:=mem_powerset_self _
 have hne_etop:(∅:SF)≠Sᶜ:=by
  intro heq;have:=congrArg card heq;simp[v3] at this
 let v2:=(Sᶜ.powerset.erase ∅).erase Sᶜ
 have v6:Sᶜ.powerset=insert ∅ (insert Sᶜ v2):=by
  dsimp[v2];rw[insert_erase (mem_erase.mpr ⟨hne_etop.symm,v15⟩),insert_erase heP]
 have hn0:(∅:SF)∉insert Sᶜ v2:=by simp[v2,hne_etop]
 have v12:Sᶜ∉v2:=notMem_erase _ _;rw[v6,sum_insert hn0,sum_insert v12];have hbot:(-14:ℤ)≤ ∑ A∈pF F S ∅,
  (2*(((∅:SF).card:ℤ)+(2:ℤ)*(A.card:ℤ))-17):=by
  have heG:∅∈pF F S ∅:=by simpa using mPF empty (M:=S)
  have v9:S∈pF F S ∅:=by
   have h1:S \ S=∅:=sdiff_self;have h2:S∩S=S:=inter_self S;simpa[h1,h2] using mPF hSF (M:=S)
  have v29:pF F S ∅={∅,S}:=by
   ext A;constructor
   · intro hA
     obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf;by_cases v5:X=∅
     · subst v5;simp
     · have hXS:X⊆S:=qi.mp hXK;have hge:=low X hXF (qNe.mpr v5);have hle:=qL hXS;have v24:X=S:=qS hXS (by omega)
       have hIS:X∩S=S:=by rw[v24,inter_self]
       simp[hIS]
   · intro hA
     rcases qo.mp hA with rfl|hA2
     · exact heG
     · rw[qb.mp hA2];exact v9
  have v16:(∅:SF)≠S:=by
   intro heq;have:=congrArg card heq;simp[v0] at this
  rw[v29,sum_pair v16];simp only[card_empty,v0];omega
 have htop:(14:ℤ)≤ ∑ A∈pF F S Sᶜ,
  (2*((Sᶜ.card:ℤ)+(2:ℤ)*(A.card:ℤ))-17):=by
  have v9:S∈pF F S Sᶜ:=by
   have h1:(univ:SF)\ S=Sᶜ:=by ext i;simp
   have h2:(univ:SF)∩S=S:=univ_inter S;simpa[h1,h2] using mPF full (M:=S)
  have hGM:=pFS F S Sᶜ;rw[Z3J hGM (fun r=>2*((Sᶜ.card:ℤ)+(2:ℤ)*(r:ℤ))-17),v3,v0]
  have ub0:(ly (pF F S Sᶜ) 0).card≤ 1:=by
   have h:=Z3h hGM 0;simp only[v0,Nat.choose] at h;omega
  have hn5:1≤ (ly (pF F S Sᶜ) 5).card:=
   qr.mpr ⟨S,mLy.mpr ⟨v9,v0⟩⟩
  simp only[qSg,sum_range_zero,zero_add];omega
 have hmid:(0:ℤ)≤ ∑ K∈v2,∑ A∈pF F S K,
  (2*((K.card:ℤ)+(2:ℤ)*(A.card:ℤ))-17):=by
  apply sum_nonneg;intro K hK;have hK1:K≠Sᶜ:=(mem_erase.mp hK).1;have hK2:K≠∅:=(mem_erase.mp (qMe hK)).1;have v7:K⊆Sᶜ:=q7.mp (qMe (qMe hK));have v10:1≤ K.card:=qr.mpr (qNe.mpr hK2)
  have hk_lt:K.card < 7:=by
   have v18:K ⊂ Sᶜ:=Finset.ssubset_iff_subset_ne.mpr ⟨v7,hK1⟩;exact v3 ▸ card_lt_card v18
  apply Z3i v0 (pFS F S K) (YG closed S K)
   (fun ⟨A,hA⟩=>by
    have:=projFiber_op closed hSF Subset.rfl K A hA;have hAS:A⊆S:=q7.mp (pFS F S K hA)
    rwa[union_eq_right.mpr hAS] at this)
   K.card v10 (by omega)
  · intro A hA;obtain ⟨X,hXf,rfl⟩:=qI.mp hA;obtain ⟨hXF,hXK⟩:=qF.mp hXf
    have v5:X≠∅:=by
     intro heq;subst heq;simp at hXK;exact hK2 hXK.symm
    have hcardX:X.card=K.card+(X∩S).card:=by
     have v1:=(qSu X S).symm;have v14:=disjoint_sdiff_inter X S
     calc X.card=((X \ S)∪(X∩S)).card:=congrArg card v1
      _=(X \ S).card+(X∩S).card:=qCu v14
      _=K.card+(X∩S).card:=by rw[hXK]
    have:=low X hXF (qNe.mpr v5);omega
  · intro hk4;refine card_le_one.mpr ?_;intro A₁ hA₁ A₂ hA₂;by_contra hneA;obtain ⟨hA₁p,hA₁c⟩:=mLy.mp hA₁;obtain ⟨hA₂p,hA₂c⟩:=mLy.mp hA₂;obtain ⟨X₁,hX₁f,hX₁i⟩:=qI.mp hA₁p;obtain ⟨X₂,hX₂f,hX₂i⟩:=qI.mp hA₂p;obtain ⟨hX₁F,hX₁K⟩:=qF.mp hX₁f;obtain ⟨hX₂F,hX₂K⟩:=qF.mp hX₂f
    have hX₁eq:X₁=K∪A₁:=by
     calc X₁=(X₁ \ S)∪(X₁∩S):=(qSu X₁ S).symm
      _=K∪A₁:=by rw[hX₁K,hX₁i]
    have hX₂eq:X₂=K∪A₂:=by
     calc X₂=(X₂ \ S)∪(X₂∩S):=(qSu X₂ S).symm
      _=K∪A₂:=by rw[hX₂K,hX₂i]
    have hA₁S:A₁⊆S:=hX₁i ▸ inter_subset_right;have hA₂S:A₂⊆S:=hX₂i ▸ inter_subset_right;have v4:Disjoint K A₁:=
     disjoint_of_subset_left v7 (disjoint_of_subset_right hA₁S disjoint_compl_left)
    have hd2:Disjoint K A₂:=
     disjoint_of_subset_left v7 (disjoint_of_subset_right hA₂S disjoint_compl_left)
    have hX₁c:X₁.card=5:=by rw[hX₁eq,qCu v4,hk4,hA₁c]
    have hX₂c:X₂.card=5:=by rw[hX₂eq,qCu hd2,hk4,hA₂c]
    have v27:X₁≠X₂:=fun heq=>hneA (by rw[← hX₁i,← hX₂i,heq])
    have v13:(A₁∪A₂).card=2:=by
     obtain ⟨x₁,rfl⟩:=qC1.mp hA₁c;obtain ⟨x₂,rfl⟩:=qC1.mp hA₂c;have v26:x₁≠x₂:=fun h=>hneA (by rw[h]);rw[singleton_union];exact card_pair v26
    have v28:Disjoint K (A₁∪A₂):=disjoint_union_right.mpr ⟨v4,hd2⟩
    have v11:X₁∪X₂=K∪(A₁∪A₂):=by
     rw[hX₁eq,hX₂eq];exact ZY K A₁ A₂
    have v17:(X₁∪X₂).card=6:=by rw[v11,qCu v28,hk4,v13]
    exact hpair6 ⟨X₁,hX₁F,X₂,hX₂F,v27,hX₁c,hX₂c,v17⟩
 simp only[q2];linarith
end UH
theorem UH.h3_main:OMA.Twelve.H3:=by
 intro F closed empty full ⟨S₀,hS₀F,T₀,hT₀F,_,hS₀c,_⟩ low;by_cases hpair6:∃ S∈F,∃ T∈F,S≠T∧S.card=5∧T.card=5∧(S∪T).card=6
 · obtain ⟨S,hSF,T,hTF,hST,hSc,hTc,hUc⟩:=hpair6;exact UH.cr29 closed empty low hSF hTF hST hSc hTc hUc
 · exact UH.cr33 closed empty full low hpair6 hS₀F hS₀c

end

theorem OMA.solution : type_of% @UnionClosed.union_closed.variants.family_card :=
  OMA.FamilyBound.main
    (OMA.Twelve.main UP.h1_main UP.h2_main UH.h3_main)
    OMA.UnionClosed50Structure.structural
