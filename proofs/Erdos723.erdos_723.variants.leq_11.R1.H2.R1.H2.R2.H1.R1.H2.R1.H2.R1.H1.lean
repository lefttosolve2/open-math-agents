import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose

/-! A symmetric colour on disjoint edge pairs records a matching system without row labels.
Fixing an edge and a further vertex, the partner map on the remaining vertices is injective
by the intersection bound, and hence is a permutation. -/

namespace Erdos723EdgeColour

open Finset

private abbrev V := Fin 12
private abbrev E := Finset V
private abbrev Rows := Fin 11 → Fin 9 → Finset E
private abbrev ValidEdge (e : E) := e.card = 2 ∧ 0 ∉ e
private abbrev Apart (e f : E) := ValidEdge e ∧ ValidEdge f ∧ Disjoint e f

private structure Family (B : Rows) : Prop where
  edge : ∀ j r e, e ∈ B j r → e.card = 2 ∧ 0 ∉ e ∧ j.succ ∉ e
  matching : ∀ j r i, i ≠ 0 → i ≠ j.succ → ∃! e, e ∈ B j r ∧ i ∈ e
  cover : ∀ j e, e.card = 2 → 0 ∉ e → j.succ ∉ e → ∃! r, e ∈ B j r
  overlap : ∀ j k, j ≠ k → ∀ r s, (B j r ∩ B k s).card ≤ 1

private theorem different {e f : E} (apart : Apart e f) : e ≠ f := by
  intro heq
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [apart.1.1]; decide)
  exact disjoint_left.mp apart.2.2 hx (heq ▸ hx)

private theorem rows_disjoint {B : Rows} (h : Family B) {j r e f}
    (he : e ∈ B j r) (hf : f ∈ B j r) (ne : e ≠ f) : Disjoint e f := by
  apply disjoint_left.mpr
  intro i hi hii
  obtain ⟨_, hzero, hgroup⟩ := h.edge j r e he
  have unique := h.matching j r i (fun eq => hzero (eq ▸ hi)) (fun eq => hgroup (eq ▸ hi))
  exact ne (unique.unique ⟨he,hi⟩ ⟨hf,hii⟩)

private theorem same_group {B : Rows} (h : Family B) {j k r s e f}
    (ne : e ≠ f) (he : e ∈ B j r) (hf : f ∈ B j r)
    (he' : e ∈ B k s) (hf' : f ∈ B k s) : j = k := by
  by_contra hn
  exact ne (card_le_one.mp (h.overlap j k hn r s) e (mem_inter.mpr ⟨he,he'⟩)
    f (mem_inter.mpr ⟨hf,hf'⟩))

private theorem other_end {f : E} {i : V} (size : f.card = 2) (hi : i ∈ f) :
    ∃ k, k ≠ i ∧ f = {i,k} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp size
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨b, hab.symm, rfl⟩
  · exact ⟨a, hab, pair_comm _ _⟩

private theorem unique_group {B : Rows} (h : Family B) {e f : E} (apart : Apart e f) :
    ∃! j, ∃ r, e ∈ B j r ∧ f ∈ B j r := by
  classical
  obtain ⟨i,k,hik,hf⟩ := card_eq_two.mp apart.2.1.1
  have hif : i ∈ f := by simp [hf]
  have hkf : k ∈ f := by simp [hf]
  have hi0 : i ≠ 0 := fun eq => apart.2.1.2 (eq ▸ hif)
  have hk0 : k ≠ 0 := fun eq => apart.2.1.2 (eq ▸ hkf)
  have hie : i ∉ e := fun hi => disjoint_left.mp apart.2.2 hi hif
  have hke : k ∉ e := fun hk => disjoint_left.mp apart.2.2 hk hkf
  let J := {v : V // v ≠ 0 ∧ v ∉ e ∧ v ≠ i}
  let label (j : J) := j.val.pred j.property.1
  have label_eq (j : J) : (label j).succ = j.val := Fin.succ_pred ..
  have partner (j : J) : ∃ u : J, ∃ r, e ∈ B (label j) r ∧ {i,u.val} ∈ B (label j) r := by
    obtain ⟨r,her,_⟩ := h.cover (label j) e apart.1.1 apart.1.2
      (by rw [label_eq]; exact j.property.2.1)
    obtain ⟨g,⟨hgr,hig⟩,_⟩ := h.matching (label j) r i hi0
      (by rw [label_eq]; exact j.property.2.2.symm)
    obtain ⟨gsize,gzero,_⟩ := h.edge _ _ _ hgr
    obtain ⟨u,hui,eq⟩ := other_end gsize hig
    have hu : u ∈ g := by simp [eq]
    have sep := rows_disjoint h her hgr (fun eg => hie (eg ▸ hig))
    refine ⟨⟨u, fun eu => gzero (eu ▸ hu),fun mem => disjoint_left.mp sep mem hu,hui⟩,r,her,?_⟩
    simpa only [← eq] using hgr
  choose mate spec using partner
  have inj : Function.Injective mate := by
    intro j j' eq
    obtain ⟨r,he,hm⟩ := spec j
    obtain ⟨s,he',hm'⟩ := spec j'
    rw [← eq] at hm'
    have ne : e ≠ {i,(mate j).val} := fun ee => hie (by simp [ee])
    have equal := same_group h ne he hm he' hm'
    apply Subtype.ext
    simpa only [← label_eq] using congrArg Fin.succ equal
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj (⟨k,hk0,hke,hik.symm⟩ : J)
  obtain ⟨r,he,hm⟩ := spec j
  have eqk : (mate j).val = k := congrArg Subtype.val hj
  have hfr : f ∈ B (label j) r := by simpa only [hf,eqk] using hm
  refine ⟨label j,⟨r,he,hfr⟩,?_⟩
  rintro b ⟨s,he',hf'⟩
  exact same_group h (different apart) he' hf' he hfr

private abbrev Colouring (c : E → E → Fin 11) : Prop :=
  (∀ e f, ¬ Apart e f → c e f = 0) ∧
  (∀ e f, Apart e f → c e f = c f e ∧ (c e f).succ ∉ e ∧ (c e f).succ ∉ f) ∧
  (∀ e, ValidEdge e → ∀ j : Fin 11, j.succ ∉ e → ∀ i : V, i ≠ 0 → i ∉ e → i ≠ j.succ →
    ∃! f, Apart e f ∧ i ∈ f ∧ c e f = j) ∧
  (∀ e f g, Apart e f → Apart e g → f ≠ g → c e f = c e g →
    Apart f g ∧ c f g = c e f)

private theorem extract {B : Rows} (h : Family B) : ∃ c, Colouring c := by
  classical
  let c (e f : E) : Fin 11 := if a : Apart e f then (unique_group h a).choose else 0
  have value {e f : E} (a : Apart e f) {j : Fin 11} :
      c e f = j ↔ ∃ r, e ∈ B j r ∧ f ∈ B j r := by
    obtain ⟨mem,only⟩ := (unique_group h a).choose_spec
    simp only [c, dif_pos a]
    exact ⟨fun eq => eq ▸ mem, fun hm => (only j hm).symm⟩
  have selectRow {e f : E} (a : Apart e f) :
      ∃ r, e ∈ B (c e f) r ∧ f ∈ B (c e f) r := (value a).mp rfl
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro e f na
    simp only [c, dif_neg na]
  · intro e f a
    obtain ⟨r,he,hf⟩ := selectRow a
    have rev : Apart f e := ⟨a.2.1,a.1,a.2.2.symm⟩
    exact ⟨((value rev).mpr ⟨r,hf,he⟩).symm,(h.edge _ _ _ he).2.2,(h.edge _ _ _ hf).2.2⟩
  · intro e valid j hej i hi0 hie hij
    obtain ⟨r,her,onlyRow⟩ := h.cover j e valid.1 valid.2 hej
    obtain ⟨f,⟨hfr,hif⟩,onlyEdge⟩ := h.matching j r i hi0 hij
    have a : Apart e f := ⟨valid,⟨(h.edge _ _ _ hfr).1,(h.edge _ _ _ hfr).2.1⟩,
      rows_disjoint h her hfr (fun eq => hie (eq ▸ hif))⟩
    refine ⟨f,⟨a,hif,(value a).mpr ⟨r,her,hfr⟩⟩,?_⟩
    rintro g ⟨ag,hig,col⟩
    obtain ⟨s,hes,hgs⟩ := (value ag).mp col
    have eq := onlyRow s hes
    exact onlyEdge g ⟨eq ▸ hgs,hig⟩
  · intro e f g af ag ne same
    obtain ⟨r,her,hfr⟩ := selectRow af
    obtain ⟨s,hes,hgs⟩ := (value ag).mp same.symm
    have hef := h.edge _ _ _ her
    have rows := (h.cover _ e hef.1 hef.2.1 hef.2.2).unique hes her
    have hgr := rows ▸ hgs
    have fs := h.edge _ _ _ hfr
    have gs := h.edge _ _ _ hgr
    have fg : Apart f g := ⟨⟨fs.1,fs.2.1⟩,⟨gs.1,gs.2.1⟩,rows_disjoint h hfr hgr ne⟩
    exact ⟨fg,(value fg).mpr ⟨r,hfr,hgr⟩⟩

end Erdos723EdgeColour

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro B he hm hc ho
  exact Erdos723EdgeColour.extract (B := B) ⟨he,hm,hc,ho⟩
