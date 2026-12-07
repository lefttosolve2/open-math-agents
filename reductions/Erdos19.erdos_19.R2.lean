import FormalConjectures.ErdosProblems.«19»
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Relation

/-!
# Erdős 19: a density reduction

Write k for the number of blocks of size at least three in the completed dual
linear space on n points. The two remaining cases are a finite family with
3 ≤ k ≤ 5 and n ≤ 28, and the regime k ≥ 6, n < 7k−8. The finite family
retains only the cases left by both outside-size estimates.

The complement of a largest block has u points. Its induced two-point
blocks use u colors by endpoint sum modulo u; the other k−1 large blocks
each receive a separate color. The small-outside extension applies when
u+k ≤ n−u. At the other extreme Theorem C-Sharp-2 applies once
max(2k+2K−1,3(k−1)) ≤ u, for k ≤ K(2K+1). The arithmetic between the
two ranges yields the density bound.

The support transfer, interval coloring, and completion are reproduced from
accepted reductions Erdos19.erdos_19.R1 (zarnab222-dev) and
Erdos19.erdos_19.R1.H1.R1. The small-outside extension and Theorem C-Sharp-2
are reproduced from the accepted reductions
Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1 and
Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1. These proofs are included here
because root reductions import their problem and Mathlib directly.
-/



section

open Erdos19 Finset
namespace E19Transfer

private theorem support_transfer {V : Type*} {n : ℕ} (C : EFLConfig V n) (e : Fin n ≃ Fin n) :
    ∃ (S : V → Finset (Fin n)) (H : Finset (Finset (Fin n))),
      (∀ v i, e i ∈ S v ↔ v ∈ C.A i) ∧
      (∀ u v, u ≠ v → (S u ∩ S v).card ≤ 1) ∧
      (∀ A, A ∈ H ↔ ∃ v, S v = A ∧ 2 ≤ A.card) ∧
      (∀ A ∈ H, 2 ≤ A.card) ∧
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) ∧
      ((∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) →
        C.graph.chromaticNumber = n) := by
  classical
  let S (v : V) := ((univ : Finset (Fin n)).filter (fun i => v ∈ C.A i)).map e.toEmbedding
  let U := (univ : Finset (Fin n)).biUnion C.A
  let H := (U.image S).filter (fun A => 2 ≤ A.card)
  have mem (v : V) (i : Fin n) : e i ∈ S v ↔ v ∈ C.A i := by simp [S]
  have inv (v : V) (i : Fin n) : i ∈ S v ↔ v ∈ C.A (e.symm i) := by
    simpa only [e.apply_symm_apply] using mem v (e.symm i)
  have small (u v : V) (hne : u ≠ v) : (S u ∩ S v).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hn
    have h := C.inter_le (e.symm i) (e.symm j) (fun eq => hn (e.symm.injective eq))
    have hu : u ∈ C.A (e.symm i) ∩ C.A (e.symm j) :=
      mem_inter.mpr ⟨(inv u i).mp (mem_inter.mp hi).1,(inv u j).mp (mem_inter.mp hj).1⟩
    have hv : v ∈ C.A (e.symm i) ∩ C.A (e.symm j) :=
      mem_inter.mpr ⟨(inv v i).mp (mem_inter.mp hi).2,(inv v j).mp (mem_inter.mp hj).2⟩
    exact hne (card_le_one.mp h u hu v hv)
  have allU (v : V) : v ∈ U := by
    obtain ⟨i,hi⟩ := C.cover v
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have memH (A) : A ∈ H ↔ ∃ v, S v = A ∧ 2 ≤ A.card := by
    constructor
    · intro h
      obtain ⟨v,_,hv⟩ := mem_image.mp (mem_filter.mp h).1
      exact ⟨v,hv,(mem_filter.mp h).2⟩
    · rintro ⟨v,rfl,hv⟩
      exact mem_filter.mpr ⟨mem_image_of_mem S (allU v),hv⟩
  have sz (A) (h : A ∈ H) : 2 ≤ A.card := (mem_filter.mp h).2
  have linear (A) (hA : A ∈ H) (B) (hB : B ∈ H) (hne : A ≠ B) : (A ∩ B).card ≤ 1 := by
    obtain ⟨u,rfl,_⟩ := (memH A).mp hA
    obtain ⟨v,rfl,_⟩ := (memH B).mp hB
    exact small u v (fun eq => hne (congrArg S eq))
  have shared (v : V) (h : C.IsShared v) : S v ∈ H := by
    obtain ⟨i,j,hn,hi,hj⟩ := h
    apply (memH _).mpr
    exact ⟨v,rfl,one_lt_card.mpr ⟨e i,(mem v i).mpr hi,e j,(mem v j).mpr hj,
      fun eq => hn (e.injective eq)⟩⟩
  refine ⟨S,H,mem,small,memH,sz,linear,?_⟩
  rintro ⟨c,hc⟩
  let col (v : V) := if h : S v ∈ H then c ⟨S v,h⟩ else e (C.cover v).choose
  refine le_antisymm (C.colorable_of_sharedColoring col ?_).chromaticNumber_le C.le_chromaticNumber
  intro i u v hu hv su sv heq
  by_contra hne
  have huH := shared u su
  have hvH := shared v sv
  have unequal : S u ≠ S v := by
    intro eq
    have bound := small u v hne
    rw [← eq,inter_self] at bound
    have := sz _ huH
    omega
  have diff := hc ⟨S u,huH⟩ ⟨S v,hvH⟩ (fun eq => unequal (congrArg Subtype.val eq))
    ⟨e i,mem_inter.mpr ⟨(mem u i).mpr hu,(mem v i).mpr hv⟩⟩
  exact diff (by simpa only [col,dif_pos huH,dif_pos hvH] using heq)

private theorem pullback_support_coloring {n : ℕ} (H : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hc : let K := H.image (Finset.map e.toEmbedding)
      ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let K := H.image (Finset.map e.toEmbedding)
  obtain ⟨c,proper⟩ := hc
  let f (A : H) : K := ⟨A.val.map e.toEmbedding,mem_image_of_mem _ A.property⟩
  refine ⟨fun A => c (f A),?_⟩
  intro A B hne hi
  apply proper (f A) (f B)
  · intro eq
    exact hne (Subtype.ext (Finset.map_injective _ (congrArg Subtype.val eq)))
  · obtain ⟨x,hx⟩ := hi
    exact ⟨e x,mem_inter.mpr ⟨mem_map_of_mem _ (mem_inter.mp hx).1,
      mem_map_of_mem _ (mem_inter.mp hx).2⟩⟩

private theorem relabel_support_bounds {n : ℕ} (H : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (sz : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    let K := H.image (Finset.map e.toEmbedding)
    (∀ A ∈ K, 2 ≤ A.card) ∧ (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) := by
  constructor
  · intro A hA
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hA
    simpa only [card_map] using sz U hu
  · intro A hA B hB hne
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hA
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hB
    rw [← Finset.map_inter,card_map]
    exact linear U hu W hw (fun eq => hne (congrArg (Finset.map e.toEmbedding) eq))

end E19Transfer

end

section

open Finset

namespace EFLInterval

private theorem reflect_support {n : ℕ} {s : Finset (Fin n)} {l r i : Fin n}
    (hlr : l < r) (shape : s = {l,r} ∨ s = Finset.Icc l r) (hi : i ∈ s) :
    ∃ j ∈ s, j+i = l+r ∧ (j=i → ∃ z ∈ s, z.val = i.val+1) := by
  rcases shape with rfl | rfl
  · rcases Finset.mem_insert.mp hi with h | h
    · subst i
      exact ⟨r, by simp, add_comm _ _, fun h => (hlr.ne' h).elim⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact ⟨l, by simp, rfl, fun h => (hlr.ne h).elim⟩
  · obtain ⟨hil, hir⟩ := Finset.mem_Icc.mp hi
    change l.val ≤ i.val at hil
    change i.val ≤ r.val at hir
    change l.val < r.val at hlr
    have hr := r.isLt
    let j : Fin n := ⟨l.val+r.val-i.val, by omega⟩
    have hjl : l ≤ j := by change l.val ≤ l.val+r.val-i.val; omega
    have hjr : j ≤ r := by change l.val+r.val-i.val ≤ r.val; omega
    have hsum : j.val+i.val = l.val+r.val := by dsimp [j]; omega
    refine ⟨j, Finset.mem_Icc.mpr ⟨hjl,hjr⟩, Fin.ext ?_, ?_⟩
    · simp only [Fin.val_add, hsum]
    · intro h
      have hfix := congrArg Fin.val h
      have hright : i.val+1 ≤ r.val := by omega
      let z : Fin n := ⟨i.val+1, by omega⟩
      exact ⟨z, Finset.mem_Icc.mpr ⟨show l.val ≤ i.val+1 by omega, hright⟩, rfl⟩

/-- Two intersecting blocks with at least two members and at most one shared member
have distinct endpoint sums modulo n, if each block is a pair or a full interval. -/
private theorem endpoint_sums_ne {n : ℕ} (hn : 0 < n)
    {A B : Finset (Fin n)} {l r u v i : Fin n}
    (hlr : l < r) (huv : u < v)
    (hA : A = {l,r} ∨ A = Finset.Icc l r) (hB : B = {u,v} ∨ B = Finset.Icc u v)
    (hiA : i ∈ A) (hiB : i ∈ B) (hlin : (A ∩ B).card ≤ 1) :
    l+r ≠ u+v := by
  let _ : NeZero n := ⟨hn.ne'⟩
  intro hcol
  obtain ⟨a,ha,hsa,hfa⟩ := reflect_support hlr hA hiA
  obtain ⟨b,hb,hsb,hfb⟩ := reflect_support huv hB hiB
  have heq : a=b := add_right_cancel ((hsa.trans hcol).trans hsb.symm)
  subst b
  have unique (x : Fin n) (hx : x ∈ A) (hy : x ∈ B) : x=i :=
    Finset.card_le_one.mp hlin _ (Finset.mem_inter.mpr ⟨hx,hy⟩) _ (Finset.mem_inter.mpr ⟨hiA,hiB⟩)
  have he := unique a ha hb
  obtain ⟨x,hx,hx'⟩ := hfa he
  obtain ⟨y,hy,hy'⟩ := hfb he
  have he' : x=y := Fin.ext (hx'.trans hy'.symm)
  subst y
  have hxi := congrArg Fin.val (unique x hx hy)
  omega

/-- Color every shared support by the sum modulo n of its two endpoints. -/
theorem color_shared {V : Type*} {n : ℕ} (hn : 0 < n) (S : V → Finset (Fin n))
    (linear : ∀ a b : V, a ≠ b → (S a ∩ S b).card ≤ 1)
    (interval : ∀ v : V, 3 ≤ (S v).card → ∃ l r : Fin n, S v = Finset.Icc l r) :
    ∃ c : V → Fin n,
      (∀ v (h : (S v).Nonempty), c v = (S v).min' h + (S v).max' h) ∧
      ∀ a b : V, a ≠ b → 2 ≤ (S a).card → 2 ≤ (S b).card →
        (S a ∩ S b).Nonempty → c a ≠ c b := by
  classical
  let c (v : V) := if h : (S v).Nonempty then (S v).min' h + (S v).max' h else ⟨0,hn⟩
  have color (v : V) (h : (S v).Nonempty) : c v = (S v).min' h + (S v).max' h := by simp [c,h]
  refine ⟨c, color, ?_⟩
  have structure_of (v : V) (h₂ : 2 ≤ (S v).card) (hne : (S v).Nonempty) :
      let l := (S v).min' hne
      let r := (S v).max' hne
      l < r ∧ (S v = {l,r} ∨ S v = Finset.Icc l r) := by
    let l := (S v).min' hne
    let r := (S v).max' hne
    change l < r ∧ (S v = {l,r} ∨ S v = Finset.Icc l r)
    have hl : l ∈ S v := (S v).min'_mem hne
    have hr : r ∈ S v := (S v).max'_mem hne
    have range_of (x : Fin n) (hx : x ∈ S v) : l ≤ x ∧ x ≤ r :=
      ⟨(S v).min'_le x hx, (S v).le_max' x hx⟩
    have hlt : l < r := by
      by_contra! h
      have hsmall : (S v).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
        le_antisymm ((range_of x hx).2.trans (h.trans (range_of y hy).1))
          ((range_of y hy).2.trans (h.trans (range_of x hx).1))
      omega
    refine ⟨hlt, ?_⟩
    by_cases h : (S v).card = 2
    · left
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset hl (Finset.singleton_subset_iff.mpr hr)
      · rw [Finset.card_pair hlt.ne, h]
    · right
      obtain ⟨a,b,hs⟩ := interval v (by omega)
      have hleft := Finset.mem_Icc.mp (hs ▸ hl)
      have hright := Finset.mem_Icc.mp (hs ▸ hr)
      ext x
      constructor
      · intro hx
        exact Finset.mem_Icc.mpr (range_of x hx)
      · intro hx
        rw [hs]
        exact Finset.mem_Icc.mpr ⟨hleft.1.trans (Finset.mem_Icc.mp hx).1,
          (Finset.mem_Icc.mp hx).2.trans hright.2⟩
  intro a b hab ha hb hi
  obtain ⟨i,hi⟩ := hi
  obtain ⟨hiA,hiB⟩ := Finset.mem_inter.mp hi
  have ha' : (S a).Nonempty := ⟨i,hiA⟩
  have hb' : (S b).Nonempty := ⟨i,hiB⟩
  obtain ⟨al,ashape⟩ := structure_of a ha ha'
  obtain ⟨bl,bshape⟩ := structure_of b hb hb'
  rw [color a ha', color b hb']
  exact endpoint_sums_ne hn al bl ashape bshape hiA hiB (linear a b hab)

/-- The finite-family form of the coloring. -/
theorem color_family {n : ℕ} (hn : 0 < n) (H : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (lower : ∀ A ∈ H, 2 ≤ A.card)
    (interval : ∀ A ∈ H, 3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨c, _, hc⟩ := color_shared hn (fun A : H => A.val)
    (fun A B h => linear _ A.property _ B.property (fun he => h (Subtype.ext he)))
    (fun A => interval _ A.property)
  exact ⟨c, fun A B h => hc A B h (lower _ A.property) (lower _ B.property)⟩

end EFLInterval

end

section

open Finset

namespace EFLInterval

private theorem interval_of_convex {n : ℕ} (U : Finset (Fin n)) (hne : U.Nonempty)
    (convex : ∀ a ∈ U, ∀ b ∈ U, ∀ x, a ≤ x → x ≤ b → x ∈ U) :
    ∃ l r : Fin n, U = Finset.Icc l r := by
  refine ⟨U.min' hne, U.max' hne, ?_⟩
  ext x
  constructor
  · exact fun hx => Finset.mem_Icc.mpr ⟨U.min'_le x hx, U.le_max' x hx⟩
  · exact fun hx => convex _ (U.min'_mem hne) _ (U.max'_mem hne) x
      (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2

/-- Sort by membership class (A only, both, B only, neither), preserving index order
inside each class. Each designated nonempty set then occupies one interval. -/
theorem relabel_two_sets {n : ℕ} (A B : Finset (Fin n)) :
    ∃ e : Fin n ≃ Fin n, ∀ U : Finset (Fin n), U = A ∨ U = B → U.Nonempty →
      ∃ l r : Fin n, U.map e.toEmbedding = Finset.Icc l r := by
  classical
  let tag (x : Fin n) : ℕ := if x ∈ A then (if x ∈ B then 1 else 0) else (if x ∈ B then 2 else 3)
  let key (x : Fin n) := tag x * n + x.val
  have residue (x : Fin n) : key x % n = x.val := by
    simp [key, Nat.mod_eq_of_lt x.isLt]
  have inj : Function.Injective key := by
    intro x y h
    exact Fin.ext ((residue x).symm.trans ((congrArg (· % n) h).trans (residue y)))
  let emb : Fin n ↪ ℕ := ⟨key, inj⟩
  let T := (Finset.univ : Finset (Fin n)).map emb
  let t (x : Fin n) : T := ⟨key x, Finset.mem_map_of_mem emb (Finset.mem_univ x)⟩
  have bij : Function.Bijective t := by
    constructor
    · intro x y h
      exact inj (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp y.property
      exact ⟨x, Subtype.ext hx⟩
  have cardT : T.card = n := by simp [T]
  let iso := T.orderIsoOfFin cardT
  let e := (Equiv.ofBijective t bij).trans iso.symm.toEquiv
  have back (x : Fin n) : iso (e x) = t x := iso.apply_symm_apply _
  have ordered (x y : Fin n) (h : e x ≤ e y) : tag x ≤ tag y := by
    have hkey := iso.monotone h
    rw [back,back] at hkey
    change tag x * n + x.val ≤ tag y * n + y.val at hkey
    by_contra! hbad
    have hh := Nat.mul_le_mul_right n (show tag y+1 ≤ tag x by omega)
    rw [Nat.add_mul, one_mul] at hh
    have := y.isLt
    omega
  have memA (x : Fin n) : x ∈ A ↔ tag x ≤ 1 := by
    dsimp [tag]
    split_ifs <;> simp_all
  have memB (x : Fin n) : x ∈ B ↔ 1 ≤ tag x ∧ tag x ≤ 2 := by
    dsimp [tag]
    split_ifs <;> simp_all
  refine ⟨e, ?_⟩
  intro U hU hne
  apply interval_of_convex _ hne.map
  intro a ha b hb x hl hr
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
  have h₁ := ordered u (e.symm x) (by simpa using hl)
  have h₂ := ordered (e.symm x) v (by simpa using hr)
  refine Finset.mem_map.mpr ⟨e.symm x, ?_, by simp⟩
  rcases hU with rfl | rfl
  · exact (memA _).mpr (h₂.trans ((memA _).mp hv))
  · exact (memB _).mpr ⟨((memB _).mp hu).1.trans h₁, h₂.trans ((memB _).mp hv).2⟩

/-- At most two large supports imply that a single permutation intervalizes all large supports. -/
theorem relabel_at_most_two {n : ℕ} (H : Finset (Finset (Fin n)))
    (two : (H.filter fun A => 3 ≤ A.card).card ≤ 2) :
    ∃ e : Fin n ≃ Fin n, let K := H.image (Finset.map e.toEmbedding)
      ∀ A ∈ K, 3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r := by
  classical
  let F := H.filter fun A => 3 ≤ A.card
  have cover : ∃ A B : Finset (Fin n), ∀ U ∈ F, U = A ∨ U = B := by
    by_cases h : F.card = 2
    · obtain ⟨A,B,_,hF⟩ := Finset.card_eq_two.mp h
      exact ⟨A,B,fun U hU => by simpa [hF] using hU⟩
    · by_cases hne : F.Nonempty
      · obtain ⟨A,hA⟩ := hne
        have small : F.card ≤ 1 := by change F.card ≤ 2 at two; omega
        exact ⟨A,A,fun U hU => Or.inl (Finset.card_le_one.mp small U hU A hA)⟩
      · exact ⟨∅,∅,fun U hU => (hne ⟨U,hU⟩).elim⟩
  obtain ⟨A,B,hcov⟩ := cover
  obtain ⟨e,he⟩ := relabel_two_sets A B
  refine ⟨e, ?_⟩
  dsimp only
  intro S hS hs
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hS
  rw [Finset.card_map] at hs
  exact he U (hcov U (Finset.mem_filter.mpr ⟨hU,hs⟩))
    (Finset.card_pos.mp (by omega))

end EFLInterval

end

namespace E19Completion
open scoped Classical

private theorem intersection_le_one {n : ℕ} {a b : Finset (Fin n)}
    (ha : a.card = 2) (h : ¬ a ⊆ b) : (a ∩ b).card ≤ 1 := by
  by_contra! hv
  have hle : a.card ≤ (a ∩ b).card := by omega
  have heq : a ∩ b = a := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
  exact h (heq ▸ Finset.inter_subset_right)

/-- Preserve the original blocks and cover each unused pair with a two-point block. -/
private theorem complete_family {n : ℕ} (K : Finset (Finset (Fin n)))
    (size : ∀ a ∈ K, 2 ≤ a.card)
    (linear : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ L : Finset (Finset (Fin n)), K ⊆ L ∧ (∀ a ∈ L, 2 ≤ a.card) ∧
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) ∧
      (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) ∧
      (∀ a ∈ L, 3 ≤ a.card → a ∈ K) := by
  let extra := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun p => ∀ e ∈ K, ¬ p ⊆ e)
  let L := K ∪ extra
  have classify : ∀ a ∈ L, a ∈ K ∨ (a.card = 2 ∧ ∀ e ∈ K, ¬ a ⊆ e) := by
    intro a ha
    rcases Finset.mem_union.mp ha with old | fresh
    · exact Or.inl old
    · obtain ⟨pairSize, uncovered⟩ := Finset.mem_filter.mp fresh
      exact Or.inr ⟨(Finset.mem_powersetCard.mp pairSize).2, uncovered⟩
  refine ⟨L, fun _ he => Finset.mem_union_left _ he, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases classify a ha with old | ⟨pairSize, _⟩
    · exact size a old
    · simp [pairSize]
  · intro a ha b hb hab
    rcases classify a ha with oldA | ⟨sizeA, uncoveredA⟩
    · rcases classify b hb with oldB | ⟨sizeB, uncoveredB⟩
      · exact linear a oldA b oldB hab
      · rw [Finset.inter_comm]
        exact intersection_le_one sizeB (uncoveredB a oldA)
    · rcases classify b hb with oldB | ⟨sizeB, _⟩
      · exact intersection_le_one sizeA (uncoveredA b oldB)
      · apply intersection_le_one sizeA
        intro sub
        exact hab (Finset.eq_of_subset_of_card_le sub (by rw [sizeA, sizeB]))
  · intro i j hij
    by_cases covered : ∃ e ∈ K, i ∈ e ∧ j ∈ e
    · obtain ⟨e, he, hi, hj⟩ := covered
      exact ⟨e, Finset.mem_union_left _ he, hi, hj⟩
    · refine ⟨{i, j}, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ?_⟩),
        by simp, by simp⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩
      · intro e he sub
        exact covered ⟨e, he, sub (by simp), sub (by simp)⟩
  · intro a ha large
    rcases classify a ha with old | ⟨pairSize, _⟩
    · exact old
    · omega


end E19Completion

section

open Finset
open scoped Classical

namespace E19NearBlock

/- ## Section 1: König's bipartite edge-coloring theorem -/

lemma exists_walk_of_reflTransGen {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

lemma swapCol_inj {D : ℕ} (γ₁ γ₂ : Fin D) :
    Function.Injective (fun γ : Fin D => if γ = γ₁ then γ₂ else if γ = γ₂ then γ₁ else γ) := by
  intro x y hxy
  by_cases hx1 : x = γ₁ <;> by_cases hx2 : x = γ₂ <;>
    by_cases hy1 : y = γ₁ <;> by_cases hy2 : y = γ₂ <;> simp_all

lemma ite_swapCol_eq {D : ℕ} (γ₁ γ₂ x : Fin D) :
    (if x = γ₁ ∨ x = γ₂ then (if x = γ₁ then γ₂ else if x = γ₂ then γ₁ else x) else x) =
    (if x = γ₁ then γ₂ else if x = γ₂ then γ₁ else x) := by
  by_cases h1 : x = γ₁ <;> by_cases h2 : x = γ₂ <;> simp [h1, h2]

/-- König's edge-coloring theorem for finite bipartite graphs: if every vertex on each side has
degree at most `D`, then the edge set `E ⊆ α × β` admits a proper `D`-edge-coloring. -/
theorem bipartite_edge_coloring {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (E : Finset (α × β)) (D : ℕ)
    (hL : ∀ a : α, (E.filter (fun e => e.1 = a)).card ≤ D)
    (hR : ∀ b : β, (E.filter (fun e => e.2 = b)).card ≤ D) :
    ∃ c : E → Fin D,
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c e₁ ≠ c e₂) ∧
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c e₁ ≠ c e₂) := by
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨fun e => (Finset.notMem_empty _ e.2).elim,
      fun e => (Finset.notMem_empty _ e.2).elim,
      fun e => (Finset.notMem_empty _ e.2).elim⟩
  | @insert ab E' hab ih =>
    rcases ab with ⟨a, b⟩
    have hL' : ∀ x : α, (E'.filter (fun e => e.1 = x)).card ≤ D := fun x =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hL x)
    have hR' : ∀ y : β, (E'.filter (fun e => e.2 = y)).card ≤ D := fun y =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hR y)
    obtain ⟨c', hcL', hcR'⟩ := ih hL' hR'
    let cfn : α × β → Option (Fin D) := fun e => if h : e ∈ E' then some (c' ⟨e, h⟩) else none
    have hcfn_L : ∀ x y₁ y₂ γ, cfn (x, y₁) = some γ → cfn (x, y₂) = some γ → y₁ = y₂ := by
      intro x y₁ y₂ γ h₁ h₂
      dsimp only [cfn] at h₁ h₂
      split_ifs at h₁ h₂ with m₁ m₂
      have heq : c' ⟨(x, y₁), m₁⟩ = c' ⟨(x, y₂), m₂⟩ := Option.some.inj (h₁.trans h₂.symm)
      by_contra hne
      exact hcL' ⟨(x, y₁), m₁⟩ ⟨(x, y₂), m₂⟩ (fun h => hne (by simpa using congrArg (fun z : E' => z.1.2) h)) rfl heq
    have hcfn_R : ∀ x₁ x₂ y γ, cfn (x₁, y) = some γ → cfn (x₂, y) = some γ → x₁ = x₂ := by
      intro x₁ x₂ y γ h₁ h₂
      dsimp only [cfn] at h₁ h₂
      split_ifs at h₁ h₂ with m₁ m₂
      have heq : c' ⟨(x₁, y), m₁⟩ = c' ⟨(x₂, y), m₂⟩ := Option.some.inj (h₁.trans h₂.symm)
      by_contra hne
      exact hcR' ⟨(x₁, y), m₁⟩ ⟨(x₂, y), m₂⟩ (fun h => hne (by simpa using congrArg (fun z : E' => z.1.1) h)) rfl heq
    have hlt_a : (E'.filter (fun e => e.1 = a)).card < D := by
      have h1 := hL a
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hab])] at h1
      omega
    have hlt_b : (E'.filter (fun e => e.2 = b)).card < D := by
      have h1 := hR b
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [hab])] at h1
      omega
    -- Find a free color γ₁ at a
    have hex_γ₁ : ∃ γ₁ : Fin D, ∀ y : β, cfn (a, y) ≠ some γ₁ := by
      let usedA : Finset (Fin D) := (E'.filter (fun e => e.1 = a)).attach.image
        (fun e => c' ⟨e.1, (Finset.mem_filter.mp e.2).1⟩)
      have hcard : usedA.card < (Finset.univ : Finset (Fin D)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans_lt hlt_a
      obtain ⟨γ₁, _, hγ₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨γ₁, fun y hy => hγ₁ ?_⟩
      dsimp only [cfn] at hy
      split_ifs at hy with hm
      rw [Finset.mem_image]
      refine ⟨⟨(a, y), Finset.mem_filter.mpr ⟨hm, rfl⟩⟩, Finset.mem_attach _ _, Option.some.inj hy⟩
    -- Find a free color γ₂ at b
    have hex_γ₂ : ∃ γ₂ : Fin D, ∀ x : α, cfn (x, b) ≠ some γ₂ := by
      let usedB : Finset (Fin D) := (E'.filter (fun e => e.2 = b)).attach.image
        (fun e => c' ⟨e.1, (Finset.mem_filter.mp e.2).1⟩)
      have hcard : usedB.card < (Finset.univ : Finset (Fin D)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans_lt hlt_b
      obtain ⟨γ₂, _, hγ₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨γ₂, fun x hx => hγ₂ ?_⟩
      dsimp only [cfn] at hx
      split_ifs at hx with hm
      rw [Finset.mem_image]
      refine ⟨⟨(x, b), Finset.mem_filter.mpr ⟨hm, rfl⟩⟩, Finset.mem_attach _ _, Option.some.inj hx⟩
    obtain ⟨γ₁, hγ₁⟩ := hex_γ₁
    obtain ⟨γ₂, hγ₂⟩ := hex_γ₂
    -- Swap γ₁ and γ₂ on the (γ₁, γ₂)-component of Sum.inr b
    let Hstep : (α ⊕ β) → (α ⊕ β) → Prop := fun u v =>
      match u, v with
      | Sum.inl x, Sum.inr y => cfn (x, y) = some γ₁ ∨ cfn (x, y) = some γ₂
      | Sum.inr y, Sum.inl x => cfn (x, y) = some γ₁ ∨ cfn (x, y) = some γ₂
      | _, _ => False
    have hHsymm : ∀ u v, Hstep u v → Hstep v u := by
      rintro (x | y) (x' | y') h <;> exact h
    let Reach : α ⊕ β → Prop := Relation.ReflTransGen Hstep (Sum.inr b)
    have hnot_reach_a : γ₁ ≠ γ₂ → ¬ Reach (Sum.inl a) := by
      intro hne hreach
      have hex : ∃ k : ℕ, ∃ p : ℕ → α ⊕ β, p 0 = Sum.inr b ∧ p k = Sum.inl a ∧
          ∀ i < k, Hstep (p i) (p (i + 1)) := exists_walk_of_reflTransGen hreach
      let k := Nat.find hex
      obtain ⟨p, hp0, hpk, hp⟩ := Nat.find_spec hex
      have hnoback : ∀ i, i + 2 ≤ k → p (i + 2) ≠ p i := by
        intro i hi heq
        have hlt : k - 2 < k := by omega
        apply Nat.find_min hex hlt
        refine ⟨fun j => if j ≤ i then p j else p (j + 2), ?_, ?_, ?_⟩
        · simp [hp0]
        · dsimp only
          split_ifs with hji
          · have hki : k - 2 = i := by omega
            have hk2 : i + 2 = k := by omega
            rw [hki, ← heq, hk2, hpk]
          · have : k - 2 + 2 = k := by omega
            rw [this, hpk]
        · intro j hj
          by_cases h1 : j < i
          · simp [show j ≤ i by omega, show j + 1 ≤ i by omega, hp j (by omega)]
          · by_cases h2 : j = i
            · subst h2
              have hle1 : ¬ j + 1 ≤ j := by omega
              simp only [le_refl, ↓reduceIte, hle1]
              rw [← heq]
              exact hp (j + 2) (by omega)
            · have hle0 : ¬ j ≤ i := by omega
              have hle1 : ¬ j + 1 ≤ i := by omega
              simp only [hle0, hle1, ↓reduceIte]
              have : j + 1 + 2 = (j + 2) + 1 := by omega
              rw [this]
              exact hp (j + 2) (by omega)
      -- Alternating parity and color invariant along the minimal walk p
      have hinv : ∀ i ≤ k,
          (i % 2 = 0 → (∃ y, p i = Sum.inr y) ∧
            ∀ (hi : 0 < i), ∃ x y, p (i - 1) = Sum.inl x ∧ p i = Sum.inr y ∧ cfn (x, y) = some γ₂) ∧
          (i % 2 = 1 → (∃ x, p i = Sum.inl x) ∧
            ∃ x y, p (i - 1) = Sum.inr y ∧ p i = Sum.inl x ∧ cfn (x, y) = some γ₁) := by
        intro i
        induction i with
        | zero =>
          intro _
          refine ⟨fun _ => ⟨⟨b, hp0⟩, fun h0 => (Nat.lt_irrefl 0 h0).elim⟩, fun h1 => by omega⟩
        | succ i ihi =>
          intro hik
          obtain ⟨heven, hodd⟩ := ihi (by omega)
          have hstep := hp i (by omega)
          constructor
          · intro hmod
            have hodd_i : i % 2 = 1 := by omega
            obtain ⟨⟨x, hpx⟩, x₀, y₀, hpim, hpx₀, hcol_in⟩ := hodd hodd_i
            have hx_eq : x₀ = x := Sum.inl.inj (hpx₀.symm.trans hpx)
            subst x₀
            rw [hpx] at hstep
            cases hpi1 : p (i + 1) with
            | inl x' => rw [hpi1] at hstep; exact hstep.elim
            | inr y =>
              rw [hpi1] at hstep
              have hcol_out : cfn (x, y) = some γ₂ := by
                rcases hstep with h1 | h2
                · exfalso
                  have hy_eq : y = y₀ := hcfn_L x y y₀ γ₁ h1 hcol_in
                  have hback : p (i - 1 + 2) = p (i - 1) := by
                    have : i - 1 + 2 = i + 1 := by omega
                    rw [this, hpi1, hpim, hy_eq]
                  exact hnoback (i - 1) (by omega) hback
                · exact h2
              exact ⟨⟨y, rfl⟩, fun _ => ⟨x, y, by simpa using hpx, rfl, hcol_out⟩⟩
          · intro hmod
            have heven_i : i % 2 = 0 := by omega
            obtain ⟨⟨y, hpy⟩, hprev⟩ := heven heven_i
            rw [hpy] at hstep
            cases hpi1 : p (i + 1) with
            | inr y' => rw [hpi1] at hstep; exact hstep.elim
            | inl x =>
              rw [hpi1] at hstep
              have hcol_out : cfn (x, y) = some γ₁ := by
                rcases hstep with h1 | h2
                · exact h1
                · exfalso
                  rcases i with _ | i'
                  · have hyb : y = b := Sum.inr.inj (hpy.symm.trans hp0)
                    subst hyb
                    exact hγ₂ x h2
                  · obtain ⟨x₀, y₀, hpim, hpy₀, hcol_in⟩ := hprev (Nat.succ_pos i')
                    have hy_eq : y₀ = y := Sum.inr.inj (hpy₀.symm.trans hpy)
                    subst y₀
                    have hx_eq : x = x₀ := hcfn_R x x₀ y γ₂ h2 hcol_in
                    have hpim' : p i' = Sum.inl x₀ := by simpa using hpim
                    have hback : p (i' + 2) = p i' := by
                      have : i' + 2 = i' + 1 + 1 := by omega
                      rw [this, hpi1, hpim', hx_eq]
                    exact hnoback i' (by omega) hback
              exact ⟨⟨x, rfl⟩, x, y, by simpa using hpy, rfl, hcol_out⟩
      obtain ⟨heven_k, hodd_k⟩ := hinv k le_rfl
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · obtain ⟨⟨y, hpy⟩, _⟩ := heven_k hk0
        have := hpk.symm.trans hpy; cases this
      · obtain ⟨_, x, y, _, hpx, hcol⟩ := hodd_k hk1
        have hxa : x = a := Sum.inl.inj (hpx.symm.trans hpk)
        subst hxa
        exact hγ₁ y hcol
    -- Define the swapped coloring on E' (when γ₁ = γ₂, swap is identity!)
    let swapCol : Fin D → Fin D := fun γ => if γ = γ₁ then γ₂ else if γ = γ₂ then γ₁ else γ
    have hswap_inj : Function.Injective swapCol := swapCol_inj γ₁ γ₂
    let c'' : E' → Fin D := fun e =>
      if Reach (Sum.inl e.1.1) ∧ (c' e = γ₁ ∨ c' e = γ₂) then swapCol (c' e) else c' e
    have hreach_edge : ∀ e : E', (c' e = γ₁ ∨ c' e = γ₂) →
        (Reach (Sum.inl e.1.1) ↔ Reach (Sum.inr e.1.2)) := by
      intro e hcol
      have hcfn_e : cfn e.1 = some γ₁ ∨ cfn e.1 = some γ₂ := by
        dsimp only [cfn]; rw [dif_pos e.2]; rcases hcol with h | h <;> simp [h]
      have hst : Hstep (Sum.inl e.1.1) (Sum.inr e.1.2) := hcfn_e
      exact ⟨fun h => h.tail hst, fun h => h.tail (hHsymm (Sum.inl e.1.1) (Sum.inr e.1.2) hst)⟩
    have hc''_L : ∀ e₁ e₂ : E', e₁ ≠ e₂ → e₁.1.1 = e₂.1.1 → c'' e₁ ≠ c'' e₂ := by
      intro e₁ e₂ hne heq hcol
      have hne_c := hcL' e₁ e₂ hne heq
      dsimp only [c''] at hcol
      rw [← heq] at hcol
      by_cases hr : Reach (Sum.inl e₁.1.1)
      · simp only [hr, true_and] at hcol
        have h1 : (if c' e₁ = γ₁ ∨ c' e₁ = γ₂ then swapCol (c' e₁) else c' e₁) = swapCol (c' e₁) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₁)
        have h2 : (if c' e₂ = γ₁ ∨ c' e₂ = γ₂ then swapCol (c' e₂) else c' e₂) = swapCol (c' e₂) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₂)
        rw [h1, h2] at hcol
        exact hne_c (hswap_inj hcol)
      · simp only [hr, false_and, ↓reduceIte] at hcol
        exact hne_c hcol
    have hc''_R : ∀ e₁ e₂ : E', e₁ ≠ e₂ → e₁.1.2 = e₂.1.2 → c'' e₁ ≠ c'' e₂ := by
      intro e₁ e₂ hne heq hcol
      have hne_c := hcR' e₁ e₂ hne heq
      have hr1 : c'' e₁ = if Reach (Sum.inr e₁.1.2) ∧ (c' e₁ = γ₁ ∨ c' e₁ = γ₂) then swapCol (c' e₁) else c' e₁ := by
        dsimp only [c'']
        by_cases h1 : c' e₁ = γ₁ ∨ c' e₁ = γ₂
        · simp [h1, hreach_edge e₁ h1]
        · simp [h1]
      have hr2 : c'' e₂ = if Reach (Sum.inr e₂.1.2) ∧ (c' e₂ = γ₁ ∨ c' e₂ = γ₂) then swapCol (c' e₂) else c' e₂ := by
        dsimp only [c'']
        by_cases h2 : c' e₂ = γ₁ ∨ c' e₂ = γ₂
        · simp [h2, hreach_edge e₂ h2]
        · simp [h2]
      rw [hr1, hr2, ← heq] at hcol
      by_cases hr : Reach (Sum.inr e₁.1.2)
      · simp only [hr, true_and] at hcol
        have h1 : (if c' e₁ = γ₁ ∨ c' e₁ = γ₂ then swapCol (c' e₁) else c' e₁) = swapCol (c' e₁) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₁)
        have h2 : (if c' e₂ = γ₁ ∨ c' e₂ = γ₂ then swapCol (c' e₂) else c' e₂) = swapCol (c' e₂) :=
          ite_swapCol_eq γ₁ γ₂ (c' e₂)
        rw [h1, h2] at hcol
        exact hne_c (hswap_inj hcol)
      · simp only [hr, false_and, ↓reduceIte] at hcol
        exact hne_c hcol
    have hfree_a : ∀ e : E', e.1.1 = a → c'' e ≠ γ₁ := by
      intro e hea hcol
      dsimp only [c''] at hcol
      by_cases hne : γ₁ = γ₂
      · subst hne
        have hce : c' e = γ₁ := by
          split_ifs at hcol with h
          · exact h.2.elim id id
          · exact hcol
        have : cfn (a, e.1.2) = some γ₁ := by
          dsimp only [cfn]; rw [← hea, dif_pos e.2, hce]
        exact hγ₁ e.1.2 this
      · have hnr : ¬ Reach (Sum.inl e.1.1) := by rw [hea]; exact hnot_reach_a hne
        simp only [hnr, false_and, ↓reduceIte] at hcol
        have : cfn (a, e.1.2) = some γ₁ := by
          dsimp only [cfn]; rw [← hea, dif_pos e.2, hcol]
        exact hγ₁ e.1.2 this
    have hfree_b : ∀ e : E', e.1.2 = b → c'' e ≠ γ₁ := by
      intro e heb hcol
      have hrb : Reach (Sum.inr e.1.2) := by rw [heb]
      have hne2 : c' e ≠ γ₂ := by
        intro h2
        have : cfn (e.1.1, b) = some γ₂ := by
          dsimp only [cfn]; rw [← heb, dif_pos e.2, h2]
        exact hγ₂ e.1.1 this
      dsimp only [c''] at hcol
      by_cases h1 : c' e = γ₁
      · have hra : Reach (Sum.inl e.1.1) := (hreach_edge e (Or.inl h1)).mpr hrb
        simp only [hra, h1, true_or, and_self, ↓reduceIte, swapCol] at hcol
        exact hne2 (h1.trans hcol.symm)
      · have hnot : ¬ (c' e = γ₁ ∨ c' e = γ₂) := by tauto
        simp only [hnot, and_false, ↓reduceIte] at hcol
        exact h1 hcol
    -- Extend c'' to insert (a, b) E' by assigning γ₁ to (a, b)
    let c : ↑(insert (a, b) E') → Fin D := fun e =>
      if h : e.1 ∈ E' then c'' ⟨e.1, h⟩ else γ₁
    refine ⟨c, ?_, ?_⟩
    · intro e₁ e₂ hne heq
      dsimp only [c]
      by_cases m₁ : e₁.1 ∈ E' <;> by_cases m₂ : e₂.1 ∈ E'
      · rw [dif_pos m₁, dif_pos m₂]
        exact hc''_L ⟨e₁.1, m₁⟩ ⟨e₂.1, m₂⟩ (fun h => hne (Subtype.ext (congrArg (fun z : E' => z.1) h))) heq
      · rw [dif_pos m₁, dif_neg m₂]
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hfree_a ⟨e₁.1, m₁⟩ (by rw [heq, h2ab])
      · rw [dif_neg m₁, dif_pos m₂]
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        exact (hfree_a ⟨e₂.1, m₂⟩ (by rw [← heq, h1ab])).symm
      · exfalso
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hne (Subtype.ext (h1ab.trans h2ab.symm))
    · intro e₁ e₂ hne heq
      dsimp only [c]
      by_cases m₁ : e₁.1 ∈ E' <;> by_cases m₂ : e₂.1 ∈ E'
      · rw [dif_pos m₁, dif_pos m₂]
        exact hc''_R ⟨e₁.1, m₁⟩ ⟨e₂.1, m₂⟩ (fun h => hne (Subtype.ext (congrArg (fun z : E' => z.1) h))) heq
      · rw [dif_pos m₁, dif_neg m₂]
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hfree_b ⟨e₁.1, m₁⟩ (by rw [heq, h2ab])
      · rw [dif_neg m₁, dif_pos m₂]
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        exact (hfree_b ⟨e₂.1, m₂⟩ (by rw [← heq, h1ab])).symm
      · exfalso
        have h1ab : e₁.1 = (a, b) := (Finset.mem_insert.mp e₁.2).resolve_right m₁
        have h2ab : e₂.1 = (a, b) := (Finset.mem_insert.mp e₂.2).resolve_right m₂
        exact hne (Subtype.ext (h1ab.trans h2ab.symm))

/- ## Section 2: Greedy graph coloring -/

/- ## Section 4: General small-outside coloring theorem via matching extension + König -/

/-- General small-outside coloring theorem:
Given a complete linear space `(Fin n, L)` with a block `b ∈ L`, let `U = univ \ b` and
`L_U = {a ∈ L \ {b} : 2 ≤ |a ∩ U|}`. If `I₀ ⊆ L_U` is a pairwise-disjoint subfamily disjoint
from `b`, `L_U \ I₀` admits a proper `k`-coloring, and `k + 1 ≤ |b|`, then `L` is `n`-colorable. -/
theorem color_of_small_outside {n k : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (I₀ : Finset (Finset (Fin n)))
    (_hI₀_sub : I₀ ⊆ (L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card))
    (hI₀_disj_b : ∀ a ∈ I₀, Disjoint a b)
    (hI₀_pw : ∀ a₁ ∈ I₀, ∀ a₂ ∈ I₀, a₁ ≠ a₂ → Disjoint a₁ a₂)
    (hcU : ∃ cU : ↑(((L.erase b).filter (fun a => 2 ≤ (a ∩ (Finset.univ \ b)).card)) \ I₀) → Fin k,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → cU A ≠ cU B)
    (hbk : k + 1 ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U : Finset (Fin n) := Finset.univ \ b
  let u : ℕ := U.card
  let LU : Finset (Finset (Fin n)) := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  let LU' : Finset (Finset (Fin n)) := LU \ I₀
  obtain ⟨cU, hcU_prop⟩ := hcU
  have hbu : b.card + u = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [U, u]; omega
  have hkn : k + 1 ≤ n := by omega
  let F : ℕ := b.card + u - 1 - k
  have huF : u ≤ F := by omega
  have h1kF : 1 + k + F = n := by omega
  -- Bipartite 2-line graph G between b and U
  let G : Finset (Fin n × Fin n) := (b ×ˢ U).filter (fun p => ({p.1, p.2} : Finset (Fin n)) ∈ L)
  have hG_mem : ∀ p, p ∈ G ↔ p.1 ∈ b ∧ p.2 ∈ U ∧ ({p.1, p.2} : Finset (Fin n)) ∈ L := by
    intro p; simp [G, Finset.mem_product, and_assoc]
  have hbu_disj : Disjoint b U := Finset.disjoint_sdiff
  have hne_of_bU : ∀ x ∈ b, ∀ y ∈ U, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hbu_disj hx (h ▸ hy)
  -- Classification of lines in L \ ({b} ∪ LU) as unique pairs in G
  have hclass : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ x ∈ b, ∃ y ∈ U, a = {x, y} := by
    intro a ha hab haLU
    have hlt2 : (a ∩ U).card ≤ 1 := by
      have : ¬ 2 ≤ (a ∩ U).card := fun h2 =>
        haLU (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, h2⟩)
      omega
    have hle1b : (a ∩ b).card ≤ 1 := hlin a ha b hb hab
    have hpart : (a ∩ b).card + (a ∩ U).card = a.card := by
      have hunion : (a ∩ b) ∪ (a ∩ U) = a := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hzb : z ∈ b <;> tauto
      have hdisj : Disjoint (a ∩ b) (a ∩ U) := Finset.disjoint_left.mpr fun z h1 h2 =>
        Finset.disjoint_left.mp hbu_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have ha2 := hsize a ha
    have hcb1 : (a ∩ b).card = 1 := by omega
    have hcu1 : (a ∩ U).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcb1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcu1
    have hxb : x ∈ b := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
    have hyU : y ∈ U := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
    refine ⟨x, hxb, y, hyU, ?_⟩
    ext z
    have hunion : z ∈ a ↔ z ∈ a ∩ b ∨ z ∈ a ∩ U := by
      simp only [Finset.mem_inter, U, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hzb : z ∈ b <;> tauto
    rw [hunion, hx, hy]; simp
  -- Degree of x ∈ b in G is at most u ≤ F
  have hG_deg_x : ∀ x : Fin n, (G.filter (fun p => p.1 = x)).card ≤ u := by
    intro x
    calc (G.filter (fun p => p.1 = x)).card
        = ((G.filter (fun p => p.1 = x)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (h1.trans h2.symm) heq
      _ ≤ U.card := Finset.card_le_card (fun y hy => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          exact (hG_mem p).mp (Finset.mem_filter.mp hp).1 |>.2.1)
  -- For each y ∈ U, count lines in LU' hitting y and b (T_y) and lines inside U (S_y)
  let Ty : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty)
  let Sy : Fin n → Finset (Finset (Fin n)) := fun y => LU'.filter (fun a => y ∈ a ∧ Disjoint a b)
  have hTy_add_Sy : ∀ y ∈ U, (Ty y).card + (Sy y).card ≤ u - 1 := by
    intro y hyU
    have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
      Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [← Finset.card_union_of_disjoint hdisj_TS]
    -- Every a ∈ Ty y ∪ Sy y contains a point of U.erase y, pairwise disjointly
    have hex_pt : ∀ a ∈ Ty y ∪ Sy y, ∃ w ∈ U.erase y, w ∈ a := by
      intro a ha
      have haLU' : a ∈ LU' ∧ y ∈ a := by
        rcases Finset.mem_union.mp ha with h | h <;> exact ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
      have h2 : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU'.1).1).2
      have hy_in : y ∈ a ∩ U := Finset.mem_inter.mpr ⟨haLU'.2, hyU⟩
      have hpos : 0 < ((a ∩ U).erase y).card := by rw [Finset.card_erase_of_mem hy_in]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      obtain ⟨hwy, hw_in⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwa, hwU⟩ := Finset.mem_inter.mp hw_in
      exact ⟨w, Finset.mem_erase.mpr ⟨hwy, hwU⟩, hwa⟩
    let pick : Finset (Fin n) → Fin n := fun a =>
      if h : a ∈ Ty y ∪ Sy y then (hex_pt a h).choose else y
    have hinj : Set.InjOn pick ((Ty y ∪ Sy y : Finset _) : Set _) := by
      intro a₁ h₁ a₂ h₂ heq
      have h₁' : a₁ ∈ Ty y ∪ Sy y := Finset.mem_coe.mp h₁
      have h₂' : a₂ ∈ Ty y ∪ Sy y := Finset.mem_coe.mp h₂
      by_contra hne
      dsimp only [pick] at heq
      rw [dif_pos h₁', dif_pos h₂'] at heq
      set w := (hex_pt a₁ h₁').choose
      have hw1 := (hex_pt a₁ h₁').choose_spec
      have hw2 := (hex_pt a₂ h₂').choose_spec
      have hwa1 : w ∈ a₁ := hw1.2
      have hwa2 : w ∈ a₂ := heq ▸ hw2.2
      have hwy : w ≠ y := (Finset.mem_erase.mp hw1.1).1
      have hy1 : y ∈ a₁ := by rcases Finset.mem_union.mp h₁' with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have hy2 : y ∈ a₂ := by rcases Finset.mem_union.mp h₂' with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have ha1L : a₁ ∈ L := by
        rcases Finset.mem_union.mp h₁' with h | h <;>
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
      have ha2L : a₂ ∈ L := by
        rcases Finset.mem_union.mp h₂' with h | h <;>
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1).2
      have hsub : ({w, y} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
      have h2le : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have hle1 := hlin a₁ ha1L a₂ ha2L hne
      omega
    calc (Ty y ∪ Sy y).card = ((Ty y ∪ Sy y).image pick).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (U.erase y).card := Finset.card_le_card (fun w hw => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
          dsimp only [pick]; rw [dif_pos ha]; exact (hex_pt a ha).choose_spec.1)
      _ = u - 1 := Finset.card_erase_of_mem hyU
  -- Exact count of G-edges at y ∈ U: (G.filter (·.2 = y)).card + (Ty y).card = b.card
  have hG_deg_y : ∀ y ∈ U, (G.filter (fun p => p.2 = y)).card + (Ty y).card = b.card := by
    intro y hyU
    let badX := b.filter (fun x => (x, y) ∉ G)
    let goodX := b.filter (fun x => (x, y) ∈ G)
    have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
    have hgood_eq : goodX.card = (G.filter (fun p => p.2 = y)).card := by
      rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      congr 1; ext ⟨x, y'⟩
      simp only [goodX, Finset.mem_image, Finset.mem_filter, hG_mem]
      constructor
      · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨⟨hx', hyU, hL⟩, rfl⟩
      · rintro ⟨⟨hx', hy', hL⟩, rfl⟩
        exact ⟨x, ⟨hx', hx', hy', hL⟩, rfl⟩
    -- Bijection between badX and Ty y
    have hbad_eq : badX.card = (Ty y).card := by
      have hex_line : ∀ x ∈ badX, ∃ a ∈ Ty y, x ∈ a := by
        intro x hx
        have hxb : x ∈ b := (Finset.mem_filter.mp hx).1
        have hnotG : (x, y) ∉ G := (Finset.mem_filter.mp hx).2
        have hxy : x ≠ y := hne_of_bU x hxb y hyU
        obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
        have heb : e ≠ b := fun h => Finset.disjoint_left.mp hbu_disj (h ▸ hye) hyU
        have heLU : e ∈ LU := by
          by_contra hnotLU
          obtain ⟨x', hx'b, y', hy'U, heq⟩ := hclass e heL heb hnotLU
          have hxx' : x = x' := by
            have : x ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hxe
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_right (hne_of_bU x hxb y' hy'U)
          have hyy' : y = y' := by
            have : y ∈ ({x', y'} : Finset (Fin n)) := heq ▸ hye
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left (hne_of_bU x' hx'b y hyU).symm
          exact hnotG ((hG_mem (x, y)).mpr ⟨hxb, hyU, by rwa [hxx', hyy', ← heq]⟩)
        have he_nI0 : e ∉ I₀ := fun hI0 => Finset.disjoint_left.mp (hI₀_disj_b e hI0) hxe hxb
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heLU, he_nI0⟩, hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxb⟩⟩⟩, hxe⟩
      let toLine : Fin n → Finset (Fin n) := fun x => if h : x ∈ badX then (hex_line x h).choose else ∅
      apply Finset.card_bij (fun x _ => toLine x)
      · intro x hx
        dsimp only [toLine]; rw [dif_pos hx]; exact (hex_line x hx).choose_spec.1
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp only [toLine] at heq; rw [dif_pos hx₁, dif_pos hx₂] at heq
        set a := (hex_line x₁ hx₁).choose
        have ha1 := (hex_line x₁ hx₁).choose_spec
        have ha2 := (hex_line x₂ hx₂).choose_spec
        have hx1a : x₁ ∈ a := ha1.2
        have hx2a : x₂ ∈ a := heq ▸ ha2.2
        have hx1b : x₁ ∈ b := (Finset.mem_filter.mp hx₁).1
        have hx2b : x₂ ∈ b := (Finset.mem_filter.mp hx₂).1
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1.1).1).1).1).2
        have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1.1).1).1).1).1
        by_contra hne
        have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
        have h2le : 2 ≤ (a ∩ b).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
        have hle1 := hlin a haL b hb hab
        omega
      · intro a ha
        obtain ⟨haLU', hya, ⟨x, hxab⟩⟩ := Finset.mem_filter.mp ha
        obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hxab
        have hx_bad : x ∈ badX := by
          refine Finset.mem_filter.mpr ⟨hxb, fun hxG => ?_⟩
          have hpairL : ({x, y} : Finset (Fin n)) ∈ L := ((hG_mem (x, y)).mp hxG).2.2
          have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
          have ha_card : 3 ≤ a.card := by
            have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).2
            have hx_nU : x ∉ a ∩ U := fun hxU => Finset.disjoint_left.mp hbu_disj hxb (Finset.mem_inter.mp hxU).2
            have hsub : insert x (a ∩ U) ⊆ a := Finset.insert_subset hxa Finset.inter_subset_left
            have := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hx_nU] at this
            omega
          have hne : a ≠ {x, y} := fun h => by rw [h, Finset.card_pair (hne_of_bU x hxb y hyU)] at ha_card; omega
          have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ {x, y} := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by simp [hxa, hya])
          have h2le : 2 ≤ (a ∩ {x, y}).card := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
          have hle1 := hlin a haL {x, y} hpairL hne
          omega
        refine ⟨x, hx_bad, ?_⟩
        dsimp only [toLine]; rw [dif_pos hx_bad]
        set a' := (hex_line x hx_bad).choose
        have ha'1 := (hex_line x hx_bad).choose_spec
        have hya' : y ∈ a' := (Finset.mem_filter.mp ha'1.1).2.1
        have hxa' : x ∈ a' := ha'1.2
        have ha'L : a' ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha'1.1).1).1).1).2
        have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp haLU').1).1).2
        by_contra hne
        have hsub : ({x, y} : Finset (Fin n)) ⊆ a' ∩ a := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr (by tauto)
        have h2le : 2 ≤ (a' ∩ a).card := (Finset.card_pair (hne_of_bU x hxb y hyU)).symm ▸ Finset.card_le_card hsub
        have hle1 := hlin a' ha'L a haL hne
        omega
    change goodX.card + badX.card = b.card at hpart
    omega
  -- Color classes of cU on LU'
  let classC : Fin k → Finset (Finset (Fin n)) := fun c =>
    LU'.attach.filter (fun A => cU A = c) |>.image Subtype.val
  let Ucov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ U)
  let Bcov : Fin k → Finset (Fin n) := fun c => (classC c).biUnion (fun a => a ∩ b)
  have hBcov_le : ∀ c : Fin k, (Bcov c).card ≤ (classC c).card := by
    intro c
    calc (Bcov c).card ≤ ∑ a ∈ classC c, (a ∩ b).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ classC c, 1 := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          have hmem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).1
          exact hlin A.1 (Finset.mem_erase.mp hmem).2 b hb (Finset.mem_erase.mp hmem).1
      _ = (classC c).card := by simp
  have hUcov_ge : ∀ c : Fin k, 2 * (classC c).card ≤ (Ucov c).card := by
    intro c
    have hdisj : ((classC c) : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U) := by
      intro a₁ h₁ a₂ h₂ hne
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂
      have hc1 : cU A₁ = c := (Finset.mem_filter.mp hA₁).2
      have hc2 : cU A₂ = c := (Finset.mem_filter.mp hA₂).2
      have hdisjA : Disjoint A₁.1 A₂.1 := Finset.disjoint_iff_inter_eq_empty.mpr (by
        by_contra hne_int
        have hmeet : (A₁.1 ∩ A₂.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_int
        exact hcU_prop A₁ A₂ (fun h => hne (congrArg Subtype.val h)) hmeet (hc1.trans hc2.symm))
      exact Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
        Finset.disjoint_left.mp hdisjA (Finset.mem_inter.mp hz₁).1 (Finset.mem_inter.mp hz₂).1
    rw [Finset.card_biUnion hdisj]
    calc 2 * (classC c).card = ∑ _a ∈ classC c, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ classC c, (a ∩ U).card := Finset.sum_le_sum fun a ha => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp ha
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp A.2).1).2
  have hUcov_sub : ∀ c : Fin k, Ucov c ⊆ U := fun c z hz => by
    obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.mp hz; exact (Finset.mem_inter.mp h2).2
  -- Needed matchings for each y ∈ U
  let need : Fin n → ℕ := fun y => (b.card - (Ty y).card) - F
  -- Inductive extraction of pairwise edge-disjoint matchings M c ⊆ G for c : Fin k
  have hex_M : ∀ j ≤ k, ∃ M : Fin k → Finset (Fin n × Fin n),
      (∀ c, M c ⊆ G) ∧
      (∀ c, j ≤ c.val → M c = ∅) ∧
      (∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      (∀ c, ∀ e ∈ M c, e.1 ∉ Bcov c ∧ e.2 ∉ Ucov c) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
      (∀ y ∈ U, min (need y) ((Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)).card) ≤
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => rfl,
        fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ _ => Finset.disjoint_empty_left _, ?_⟩
      intro y _; simp
    | succ j ih =>
      intro hj1
      obtain ⟨M, hMG, hMempty, hMmatch, hMavoid, hMdisj, hMneed⟩ := ih (by omega)
      let c₀ : Fin k := ⟨j, by omega⟩
      let prevC : Finset (Fin k) := Finset.univ.filter (fun c : Fin k => c.val < j)
      let prevE : Finset (Fin n × Fin n) := prevC.biUnion M
      let matchedCnt : Fin n → ℕ := fun y =>
        (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).card
      let Need : Finset (Fin n) := (U \ Ucov c₀).filter (fun y => matchedCnt y < need y)
      -- Greedily build a matching M₀ ⊆ G \ prevE covering every y ∈ Need
      have hex_M₀ : ∀ W ⊆ Need, ∃ M₀ : Finset (Fin n × Fin n),
          M₀ ⊆ G ∧ Disjoint M₀ prevE ∧
          (∀ e₁ ∈ M₀, ∀ e₂ ∈ M₀, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
          (∀ e ∈ M₀, e.1 ∉ Bcov c₀ ∧ e.2 ∈ W) ∧
          (∀ y ∈ W, ∃ x, (x, y) ∈ M₀) ∧ M₀.card = W.card := by
        intro W
        induction W using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨∅, Finset.empty_subset _, Finset.disjoint_empty_left _,
            fun _ h => (Finset.notMem_empty _ h).elim,
            fun _ h => (Finset.notMem_empty _ h).elim,
            fun _ h => (Finset.notMem_empty _ h).elim, rfl⟩
        | @insert y W' hyW' ihW =>
          intro hWsub
          obtain ⟨M₀, hM₀G, hM₀prev, hM₀m, hM₀av, hM₀cov, hM₀card⟩ :=
            ihW ((Finset.subset_insert y W').trans hWsub)
          have hyNeed : y ∈ Need := hWsub (Finset.mem_insert_self y W')
          obtain ⟨hyDiff, hyLt⟩ := Finset.mem_filter.mp hyNeed
          obtain ⟨hyU, hy_nUcov⟩ := Finset.mem_sdiff.mp hyDiff
          let badX : Finset (Fin n) := b.filter (fun x => (x, y) ∉ G)
          let usedX : Finset (Fin n) := prevC.biUnion (fun c => ((M c).filter (fun e => e.2 = y)).image Prod.fst)
          let Forb : Finset (Fin n) := badX ∪ usedX ∪ Bcov c₀ ∪ M₀.image Prod.fst
          have hbad_card : badX.card = (Ty y).card := by
            have hpart := Finset.card_filter_add_card_filter_not (s := b) (fun x => (x, y) ∈ G)
            have hgood : (b.filter (fun x => (x, y) ∈ G)).card = (G.filter (fun p => p.2 = y)).card := by
              rw [← Finset.card_image_of_injOn (f := fun x => (x, y)) (fun _ _ _ _ h => (Prod.mk.inj h).1)]
              congr 1; ext ⟨x, y'⟩
              simp only [Finset.mem_image, Finset.mem_filter, hG_mem]
              constructor
              · rintro ⟨x', ⟨hx', _, _, hL⟩, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨⟨hx', hyU, hL⟩, rfl⟩
              · rintro ⟨⟨hx', hy', hL⟩, rfl⟩; exact ⟨x, ⟨hx', hx', hy', hL⟩, rfl⟩
            have hdeg := hG_deg_y y hyU
            change (b.filter (fun x => (x, y) ∈ G)).card + badX.card = b.card at hpart
            omega
          have hused_card : usedX.card ≤ matchedCnt y := by
            have hsub_u : usedX ⊆ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)).biUnion
                (fun c => ((M c).filter (fun e => e.2 = y)).image Prod.fst) := by
              intro x hx
              obtain ⟨c, hc, hxin⟩ := Finset.mem_biUnion.mp hx
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hxin
              obtain ⟨heM, hey⟩ := Finset.mem_filter.mp he
              refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2, ⟨e.1, by rwa [← hey]⟩⟩, hxin⟩
            calc usedX.card
                ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c),
                    (((M c).filter (fun e => e.2 = y)).image Prod.fst).card :=
                  (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
              _ ≤ ∑ _c ∈ Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c), 1 := by
                  refine Finset.sum_le_sum fun c _ => ?_
                  refine Finset.card_image_le.trans (Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_)
                  by_contra hne
                  exact (hMmatch c e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 hne).2
                    ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
              _ = matchedCnt y := by simp [matchedCnt]
          have hW'_le : W'.card + 1 ≤ (U \ Ucov c₀).card := by
            have hsub : insert y W' ⊆ U \ Ucov c₀ := fun z hz => (Finset.mem_filter.mp (hWsub hz)).1
            have := Finset.card_le_card hsub
            rwa [Finset.card_insert_of_notMem hyW'] at this
          have hUdiff : (U \ Ucov c₀).card + (Ucov c₀).card = u := by
            exact Finset.card_sdiff_add_card_eq_card (hUcov_sub c₀)
          have hForb_lt : Forb.card < b.card := by
            have h1 : Forb.card ≤ badX.card + usedX.card + (Bcov c₀).card + (M₀.image Prod.fst).card := by
              dsimp only [Forb]
              exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
            have h2 : (M₀.image Prod.fst).card ≤ W'.card := Finset.card_image_le.trans (le_of_eq hM₀card)
            have h3 := hBcov_le c₀
            have h4 := hUcov_ge c₀
            have hneed_pos : 0 < need y := by omega
            have hneed_eq : need y = k - (Ty y).card - (u - 1) := by dsimp only [need, F]; omega
            omega
          obtain ⟨x, hxb, hxForb⟩ := Finset.exists_mem_notMem_of_card_lt_card hForb_lt
          have hx_not_bad : x ∉ badX := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
          have hx_not_used : x ∉ usedX := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
          have hx_not_Bcov : x ∉ Bcov c₀ := fun h => hxForb (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hx_not_M0 : x ∉ M₀.image Prod.fst := fun h => hxForb (Finset.mem_union_right _ h)
          have hxyG : (x, y) ∈ G := by
            by_contra hnot; exact hx_not_bad (Finset.mem_filter.mpr ⟨hxb, hnot⟩)
          have hxy_nprev : (x, y) ∉ prevE := by
            intro hmem
            obtain ⟨c, hc, hxyM⟩ := Finset.mem_biUnion.mp hmem
            apply hx_not_used
            exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hxyM, rfl⟩, rfl⟩⟩
          have hxy_nM0 : (x, y) ∉ M₀ := fun h => hx_not_M0 (Finset.mem_image.mpr ⟨(x, y), h, rfl⟩)
          refine ⟨insert (x, y) M₀, Finset.insert_subset hxyG hM₀G,
            Finset.disjoint_insert_left.mpr ⟨hxy_nprev, hM₀prev⟩, ?_, ?_, ?_, ?_⟩
          · intro e₁ h₁ e₂ h₂ hne
            rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · exact (hne rfl).elim
            · exact ⟨fun h => hx_not_M0 (Finset.mem_image.mpr ⟨e₂, h₂', h.symm⟩),
                fun h => hyW' (by dsimp only at h; rw [h]; exact (hM₀av e₂ h₂').2)⟩
            · exact ⟨fun h => hx_not_M0 (Finset.mem_image.mpr ⟨e₁, h₁', h⟩),
                fun h => hyW' (by dsimp only at h; rw [← h]; exact (hM₀av e₁ h₁').2)⟩
            · exact hM₀m e₁ h₁' e₂ h₂' hne
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact ⟨hx_not_Bcov, Finset.mem_insert_self y W'⟩
            · exact ⟨(hM₀av e he').1, Finset.mem_insert_of_mem (hM₀av e he').2⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact ⟨x, Finset.mem_insert_self _ _⟩
            · obtain ⟨x', hx'⟩ := hM₀cov z hz'
              exact ⟨x', Finset.mem_insert_of_mem hx'⟩
          · rw [Finset.card_insert_of_notMem hxy_nM0, Finset.card_insert_of_notMem hyW', hM₀card]
      obtain ⟨M₀, hM₀G, hM₀prev, hM₀m, hM₀av, hM₀cov, _⟩ := hex_M₀ Need (Finset.Subset.refl _)
      let M' : Fin k → Finset (Fin n × Fin n) := fun c => if c = c₀ then M₀ else M c
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [M']; split_ifs <;> [exact hM₀G; exact hMG c]
      · intro c hc; dsimp only [M']; rw [if_neg (fun h => by rw [h] at hc; dsimp only [c₀] at hc; omega)]
        exact hMempty c (by omega)
      · intro c; dsimp only [M']; split_ifs <;> [exact hM₀m; exact hMmatch c]
      · intro c e he; dsimp only [M'] at he; split_ifs at he with hc
        · subst hc; exact ⟨(hM₀av e he).1, (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM₀av e he).2).1).2⟩
        · exact hMavoid c e he
      · intro c₁ c₂ hne
        dsimp only [M']
        by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
        · exact (hne (h1.trans h2.symm)).elim
        · rw [if_pos h1, if_neg h2]
          by_cases hc2 : c₂.val < j
          · exact Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)) hM₀prev
          · rw [hMempty c₂ (by omega)]; exact Finset.disjoint_empty_right _
        · rw [if_neg h1, if_pos h2]
          by_cases hc1 : c₁.val < j
          · exact (Finset.disjoint_of_subset_right
              (Finset.subset_biUnion_of_mem M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩)) hM₀prev).symm
          · rw [hMempty c₁ (by omega)]; exact Finset.disjoint_empty_left _
        · rw [if_neg h1, if_neg h2]
          exact hMdisj c₁ c₂ hne
      · intro y hyU
        have hprev := hMneed y hyU
        have havail_eq : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∉ Ucov c)).card =
            (Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)).card +
              (if y ∉ Ucov c₀ then 1 else 0) := by
          by_cases hy0 : y ∉ Ucov c₀
          · rw [if_pos hy0]
            have hset : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ y ∉ Ucov c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ y ∉ Ucov c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, hyc⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
                · exact Or.inr ⟨h, hyc⟩
                · exact Or.inl h
              · rintro (rfl | ⟨hlt, hyc⟩)
                · exact ⟨Nat.lt_succ_self _, hy0⟩
                · exact ⟨Nat.lt_succ_of_lt hlt, hyc⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [c₀])]
          · rw [if_neg hy0, add_zero]
            congr 1; ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hyc⟩
              refine ⟨?_, hyc⟩
              by_contra hge
              have hceq : c = c₀ := Fin.ext (by dsimp only [c₀]; omega)
              exact hy0 (hceq ▸ hyc)
            · rintro ⟨hlt, hyc⟩; exact ⟨Nat.lt_succ_of_lt hlt, hyc⟩
        have hmatch_eq : (Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c)).card =
            matchedCnt y + (if ∃ x, (x, y) ∈ M₀ then 1 else 0) := by
          by_cases hy0 : ∃ x, (x, y) ∈ M₀
          · rw [if_pos hy0]
            have hset : Finset.univ.filter (fun c : Fin k => c.val < j + 1 ∧ ∃ x, (x, y) ∈ M' c) =
                insert c₀ (Finset.univ.filter (fun c : Fin k => c.val < j ∧ ∃ x, (x, y) ∈ M c)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
              constructor
              · rintro ⟨hlt, hx⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
                · right; refine ⟨h, ?_⟩
                  have hne : c ≠ c₀ := fun hc => by rw [hc] at h; dsimp only [c₀] at h; omega
                  simpa [M', hne] using hx
                · exact Or.inl h
              · rintro (hc_eq | ⟨hlt, hx⟩)
                · have hceq : c = c₀ := Fin.ext hc_eq
                  refine ⟨by rw [hceq]; exact Nat.lt_succ_self _, ?_⟩
                  rw [hceq]; dsimp only [M']; rw [if_pos rfl]; exact hy0
                · have hne : c ≠ c₀ := fun hc => by rw [hc] at hlt; dsimp only [c₀] at hlt; omega
                  exact ⟨Nat.lt_succ_of_lt hlt, by simpa [M', hne] using hx⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [c₀])]
          · rw [if_neg hy0, add_zero]
            congr 1; ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hx⟩
              have hne : c ≠ c₀ := by
                rintro rfl; exact hy0 (by simpa [M'] using hx)
              have hlt' : c.val < j := by have : c.val ≠ j := fun h => hne (Fin.ext h); omega
              exact ⟨hlt', by simpa [M', hne] using hx⟩
            · rintro ⟨hlt, hx⟩
              have hne : c ≠ c₀ := fun hc => by rw [hc] at hlt; dsimp only [c₀] at hlt; omega
              exact ⟨Nat.lt_succ_of_lt hlt, by simpa [M', hne] using hx⟩
        rw [havail_eq, hmatch_eq]
        by_cases hlt : matchedCnt y < need y
        · by_cases hy0 : y ∉ Ucov c₀
          · have hyN : y ∈ Need := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU, hy0⟩, hlt⟩
            rw [if_pos hy0, if_pos (hM₀cov y hyN)]
            change min (need y) _ ≤ matchedCnt y at hprev
            omega
          · rw [if_neg hy0]; change min (need y) _ ≤ matchedCnt y at hprev; omega
        · omega
  obtain ⟨M, hMG, _, hMmatch, hMavoid, hMdisj, hMneed⟩ := hex_M k le_rfl
  let allM : Finset (Fin n × Fin n) := Finset.univ.biUnion M
  let G' : Finset (Fin n × Fin n) := G \ allM
  -- Bound degrees of G' by F
  have hG'_L : ∀ x : Fin n, (G'.filter (fun e => e.1 = x)).card ≤ F := fun x =>
    ((Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hG_deg_x x)).trans huF
  have hG'_R : ∀ y : Fin n, (G'.filter (fun e => e.2 = y)).card ≤ F := by
    intro y
    by_cases hyU : y ∈ U
    · -- Count available colors for y in Fin k
      have havail_ge : k - ((Ty y).card + (Sy y).card) ≤
          (Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c)).card := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (fun c => y ∈ Ucov c)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hcov_le : (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card ≤ (Ty y).card + (Sy y).card := by
          have hsub : Finset.univ.filter (fun c : Fin k => y ∈ Ucov c) ⊆
              ((Ty y ∪ Sy y).attach.image (fun A => cU ⟨A.1, by
                rcases Finset.mem_union.mp A.2 with h | h <;> exact (Finset.mem_filter.mp h).1⟩)) := by
            intro c hc
            obtain ⟨a, ha, hyaU⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hc).2
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
            have hyA : y ∈ A.1 := (Finset.mem_inter.mp hyaU).1
            have hATS : A.1 ∈ Ty y ∪ Sy y := by
              by_cases hhit : (A.1 ∩ b).Nonempty
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨A.2, hyA, hhit⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨A.2, hyA,
                  Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hhit)⟩)
            exact Finset.mem_image.mpr ⟨⟨A.1, hATS⟩, Finset.mem_attach _ _, (Finset.mem_filter.mp hA).2⟩
          have hdisj_TS : Disjoint (Ty y) (Sy y) := Finset.disjoint_left.mpr fun a h1 h2 =>
            Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
          calc (Finset.univ.filter (fun c : Fin k => y ∈ Ucov c)).card
              ≤ ((Ty y ∪ Sy y).attach.image _).card := Finset.card_le_card hsub
            _ ≤ (Ty y ∪ Sy y).card := Finset.card_image_le.trans (by rw [Finset.card_attach])
            _ = (Ty y).card + (Sy y).card := Finset.card_union_of_disjoint hdisj_TS
        have heq : Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c) =
            Finset.univ.filter (fun c : Fin k => ¬ y ∈ Ucov c) := by
          ext c; simp
        rw [heq]; omega
      have hTS := hTy_add_Sy y hyU
      have hdeg_y := hG_deg_y y hyU
      have hu1 : 1 ≤ u := Finset.card_pos.mpr ⟨y, hyU⟩
      have hneed_le_avail : need y ≤ (Finset.univ.filter (fun c : Fin k => c.val < k ∧ y ∉ Ucov c)).card := by
        dsimp only [need, F]; omega
      have hmatched_ge : need y ≤ (Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)).card := by
        have h := hMneed y hyU
        rw [min_eq_left hneed_le_avail] at h
        exact h
      -- Each color c with ∃ x, (x, y) ∈ M c contributes a distinct edge in allM.filter (·.2 = y) ⊆ G.filter (·.2 = y)
      have hallM_ge : need y ≤ (allM.filter (fun e => e.2 = y)).card := by
        let Cset := Finset.univ.filter (fun c : Fin k => c.val < k ∧ ∃ x, (x, y) ∈ M c)
        let pickE : Fin k → Fin n × Fin n := fun c =>
          if h : c ∈ Cset then ((Finset.mem_filter.mp h).2.2.choose, y) else (y, y)
        have hinj : Set.InjOn pickE Cset := by
          intro c₁ h₁ c₂ h₂ heq
          have h₁' : c₁ ∈ Cset := Finset.mem_coe.mp h₁
          have h₂' : c₂ ∈ Cset := Finset.mem_coe.mp h₂
          by_contra hne
          dsimp only [pickE] at heq
          rw [dif_pos h₁', dif_pos h₂'] at heq
          have hm1 : ((Finset.mem_filter.mp h₁').2.2.choose, y) ∈ M c₁ := (Finset.mem_filter.mp h₁').2.2.choose_spec
          have hm2 : ((Finset.mem_filter.mp h₂').2.2.choose, y) ∈ M c₂ := (Finset.mem_filter.mp h₂').2.2.choose_spec
          exact Finset.disjoint_left.mp (hMdisj c₁ c₂ hne) hm1 (heq ▸ hm2)
        have hsub : Cset.image pickE ⊆ allM.filter (fun e => e.2 = y) := by
          intro e he
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
          dsimp only [pickE]; rw [dif_pos hc]
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _,
            (Finset.mem_filter.mp hc).2.2.choose_spec⟩, rfl⟩
        calc need y ≤ Cset.card := hmatched_ge
          _ = (Cset.image pickE).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (allM.filter (fun e => e.2 = y)).card := Finset.card_le_card hsub
      have hsub_G : allM.filter (fun e => e.2 = y) ⊆ G.filter (fun e => e.2 = y) := by
        intro e he
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
        obtain ⟨c, _, heM⟩ := Finset.mem_biUnion.mp h1
        exact Finset.mem_filter.mpr ⟨hMG c heM, h2⟩
      have hsdiff : G'.filter (fun e => e.2 = y) = G.filter (fun e => e.2 = y) \ allM.filter (fun e => e.2 = y) := by
        ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hsdiff, Finset.card_sdiff_of_subset hsub_G]
      dsimp only [need] at hallM_ge
      omega
    · have hempty : G'.filter (fun e => e.2 = y) = ∅ := by
        ext e; simp only [G', Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨heG, _⟩, rfl⟩; exact hyU ((hG_mem e).mp heG).2.1
      rw [hempty]; simp
  -- Apply König's theorem to G' with F colors
  obtain ⟨cG', hcG'L, hcG'R⟩ := bipartite_edge_coloring G' F hG'_L hG'_R
  -- Assemble the full n-coloring c : L → Fin n
  have hex_pair : ∀ a ∈ L, a ≠ b → a ∉ LU → ∃ p ∈ G, a = {p.1, p.2} := by
    intro a ha hab haLU
    obtain ⟨x, hxb, y, hyU, heq⟩ := hclass a ha hab haLU
    exact ⟨(x, y), (hG_mem (x, y)).mpr ⟨hxb, hyU, heq ▸ ha⟩, heq⟩
  let c : L → Fin n := fun A =>
    if h1 : A.1 = b ∨ A.1 ∈ I₀ then ⟨0, by omega⟩
    else if h2 : A.1 ∈ LU' then ⟨1 + (cU ⟨A.1, h2⟩).val, by have := (cU ⟨A.1, h2⟩).isLt; omega⟩
    else
      have hAb : A.1 ≠ b := fun h => h1 (Or.inl h)
      have hALU : A.1 ∉ LU := fun h => h2 (Finset.mem_sdiff.mpr ⟨h, fun hI => h1 (Or.inr hI)⟩)
      let p := (hex_pair A.1 A.2 hAb hALU).choose
      let hpG := (hex_pair A.1 A.2 hAb hALU).choose_spec.1
      if h3 : ∃ c₀ : Fin k, p ∈ M c₀ then ⟨1 + h3.choose.val, by have := h3.choose.isLt; omega⟩
      else
        let hpG' : p ∈ G' := Finset.mem_sdiff.mpr ⟨hpG, fun hM => by
          obtain ⟨c₀, _, hpM⟩ := Finset.mem_biUnion.mp hM; exact h3 ⟨c₀, hpM⟩⟩
        ⟨1 + k + (cG' ⟨p, hpG'⟩).val, by have := (cG' ⟨p, hpG'⟩).isLt; omega⟩
  -- Clean characterization of c on each of the 4 disjoint parts of L
  have hc_case : ∀ A : L,
      ((A.1 = b ∨ A.1 ∈ I₀) ∧ (c A).val = 0) ∨
      (∃ h2 : A.1 ∈ LU', (c A).val = 1 + (cU ⟨A.1, h2⟩).val ∧ (c A).val ≤ k) ∨
      (∃ p ∈ G, A.1 = {p.1, p.2} ∧ ∃ c₀ : Fin k, p ∈ M c₀ ∧ (c A).val = 1 + c₀.val ∧ (c A).val ≤ k) ∨
      (∃ p, ∃ hpG' : p ∈ G', A.1 = {p.1, p.2} ∧ (c A).val = 1 + k + (cG' ⟨p, hpG'⟩).val) := by
    intro A
    by_cases h1 : A.1 = b ∨ A.1 ∈ I₀
    · exact Or.inl ⟨h1, by dsimp only [c]; rw [dif_pos h1]⟩
    · by_cases h2 : A.1 ∈ LU'
      · refine Or.inr (Or.inl ⟨h2, ?_, ?_⟩)
        · dsimp only [c]; rw [dif_neg h1, dif_pos h2]
        · dsimp only [c]; rw [dif_neg h1, dif_pos h2]; dsimp only; have := (cU ⟨A.1, h2⟩).isLt; omega
      · have hAb : A.1 ≠ b := fun h => h1 (Or.inl h)
        have hALU : A.1 ∉ LU := fun h => h2 (Finset.mem_sdiff.mpr ⟨h, fun hI => h1 (Or.inr hI)⟩)
        set p := (hex_pair A.1 A.2 hAb hALU).choose
        have hpG : p ∈ G := (hex_pair A.1 A.2 hAb hALU).choose_spec.1
        have hpEq : A.1 = {p.1, p.2} := (hex_pair A.1 A.2 hAb hALU).choose_spec.2
        by_cases h3 : ∃ c₀ : Fin k, p ∈ M c₀
        · refine Or.inr (Or.inr (Or.inl ⟨p, hpG, hpEq, h3.choose, h3.choose_spec, ?_, ?_⟩))
          · dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_pos h3]
          · dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_pos h3]; dsimp only; have := h3.choose.isLt; omega
        · have hpG' : p ∈ G' := Finset.mem_sdiff.mpr ⟨hpG, fun hM => by
            obtain ⟨c₀, _, hpM⟩ := Finset.mem_biUnion.mp hM; exact h3 ⟨c₀, hpM⟩⟩
          refine Or.inr (Or.inr (Or.inr ⟨p, hpG', hpEq, ?_⟩))
          dsimp only [c]; rw [dif_neg h1, dif_neg h2, dif_neg h3]
  -- Helper: LU' line and M c₀ edge cannot share both color and a point
  have hLU_M_clash : ∀ (X Y : L) (hX : X.1 ∈ LU') (p : Fin n × Fin n) (hpG : p ∈ G)
      (hYeq : Y.1 = {p.1, p.2}) (c₀ : Fin k) (hpM : p ∈ M c₀),
      cU ⟨X.1, hX⟩ = c₀ → (X.1 ∩ Y.1).Nonempty → False := by
    intro X Y hX p hpG hYeq c₀ hpM hc_eq hm
    have hpav := hMavoid c₀ p hpM
    have hXclass : X.1 ∈ classC c₀ := Finset.mem_image.mpr
      ⟨⟨X.1, hX⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc_eq⟩, rfl⟩
    obtain ⟨z, hz⟩ := hm
    obtain ⟨hzX, hzY⟩ := Finset.mem_inter.mp hz
    rw [hYeq, Finset.mem_insert, Finset.mem_singleton] at hzY
    have hpMem := (hG_mem p).mp hpG
    rcases hzY with hz1 | hz2
    · exact hpav.1 (Finset.mem_biUnion.mpr ⟨X.1, hXclass, Finset.mem_inter.mpr ⟨hz1 ▸ hzX, hpMem.1⟩⟩)
    · exact hpav.2 (Finset.mem_biUnion.mpr ⟨X.1, hXclass, Finset.mem_inter.mpr ⟨hz2 ▸ hzX, hpMem.2.1⟩⟩)
  -- Verify properness of c
  refine ⟨c, fun A B hne hmeet hcol => ?_⟩
  have hval := congrArg Fin.val hcol
  rcases hc_case A with ⟨hA1, hAv⟩ | ⟨hA2, hAv, hAle⟩ | ⟨pA, hpAG, hAeq, cA, hpAM, hAv, hAle⟩ | ⟨pA, hpAG', hAeq, hAv⟩ <;>
    rcases hc_case B with ⟨hB1, hBv⟩ | ⟨hB2, hBv, hBle⟩ | ⟨pB, hpBG, hBeq, cB, hpBM, hBv, hBle⟩ | ⟨pB, hpBG', hBeq, hBv⟩
  · -- both in {b} ∪ I₀
    rcases hA1 with hAb | hAI <;> rcases hB1 with hBb | hBI
    · exact hne (Subtype.ext (hAb.trans hBb.symm))
    · have hd := Finset.disjoint_iff_inter_eq_empty.mp (hI₀_disj_b B.1 hBI)
      rw [hAb, Finset.inter_comm, hd] at hmeet; exact Finset.not_nonempty_empty hmeet
    · have hd := Finset.disjoint_iff_inter_eq_empty.mp (hI₀_disj_b A.1 hAI)
      rw [hBb, hd] at hmeet; exact Finset.not_nonempty_empty hmeet
    · have hd := Finset.disjoint_iff_inter_eq_empty.mp (hI₀_pw A.1 hAI B.1 hBI (fun h => hne (Subtype.ext h)))
      rw [hd] at hmeet; exact Finset.not_nonempty_empty hmeet
  · omega
  · omega
  · omega
  · omega
  · exact hcU_prop ⟨A.1, hA2⟩ ⟨B.1, hB2⟩ (fun h => hne (Subtype.ext (congrArg (fun z : LU' => z.1) h))) hmeet (Fin.ext (by omega))
  · exact hLU_M_clash A B hA2 pB hpBG hBeq cB hpBM (Fin.ext (by omega)) hmeet
  · omega
  · omega
  · exact hLU_M_clash B A hB2 pA hpAG hAeq cA hpAM (Fin.ext (by omega)) (by rw [Finset.inter_comm]; exact hmeet)
  · have hc_eq : cA = cB := Fin.ext (by omega)
    have hpne : pA ≠ pB := fun h => hne (Subtype.ext (hAeq.trans (h ▸ hBeq.symm)))
    have hdisj_p := hMmatch cA pA hpAM pB (hc_eq ▸ hpBM) hpne
    obtain ⟨z, hz⟩ := hmeet
    obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hzA
    rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hzB
    have hAG := (hG_mem pA).mp hpAG
    have hBG := (hG_mem pB).mp hpBG
    rcases hzA with hzA | hzA <;> rcases hzB with hzB | hzB
    · exact hdisj_p.1 (hzA.symm.trans hzB)
    · exact hne_of_bU pA.1 hAG.1 pB.2 hBG.2.1 (hzA.symm.trans hzB)
    · exact hne_of_bU pB.1 hBG.1 pA.2 hAG.2.1 (hzB.symm.trans hzA)
    · exact hdisj_p.2 (hzA.symm.trans hzB)
  · omega
  · omega
  · omega
  · omega
  · have hpne : pA ≠ pB := fun h => hne (Subtype.ext (hAeq.trans (h ▸ hBeq.symm)))
    have hceq : cG' ⟨pA, hpAG'⟩ = cG' ⟨pB, hpBG'⟩ := Fin.ext (by omega)
    obtain ⟨z, hz⟩ := hmeet
    obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hzA
    rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hzB
    have hAG := (hG_mem pA).mp (Finset.mem_sdiff.mp hpAG').1
    have hBG := (hG_mem pB).mp (Finset.mem_sdiff.mp hpBG').1
    rcases hzA with hzA | hzA <;> rcases hzB with hzB | hzB
    · exact hcG'L ⟨pA, hpAG'⟩ ⟨pB, hpBG'⟩ (fun he => hpne (congrArg Subtype.val he)) (hzA.symm.trans hzB) hceq
    · exact hne_of_bU pA.1 hAG.1 pB.2 hBG.2.1 (hzA.symm.trans hzB)
    · exact hne_of_bU pB.1 hBG.1 pA.2 hAG.2.1 (hzB.symm.trans hzA)
    · exact hcG'R ⟨pA, hpAG'⟩ ⟨pB, hpBG'⟩ (fun he => hpne (congrArg Subtype.val he)) (hzA.symm.trans hzB) hceq

end E19NearBlock
end

section

open Finset
open scoped Classical

namespace E19Agent9

/- ## Section 1: Vizing's Edge-Coloring Theorem -/

private lemma exists_walk_of_rtg {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

private lemma swapOpt_inj {C : ℕ} (α β : Fin C) :
    Function.Injective (fun o : Option (Fin C) =>
      match o with
      | none => none
      | some γ => some (if γ = α then β else if γ = β then α else γ)) := by
  rintro (a | a) (b | b) h
  · rfl
  · cases h
  · cases h
  · congr 1
    have h1 := Option.some.inj h
    by_cases ha1 : a = α <;> by_cases ha2 : a = β <;>
      by_cases hb1 : b = α <;> by_cases hb2 : b = β <;> simp_all

/-- Shifting a Vizing fan `f : Fin (k + 1) → Fin n` centered at `u` when `β` is free at both `u`
and `f (Fin.last k)` extends a proper coloring of `E'` to `insert {u, v₀} E'`. -/
private lemma vizing_shift_fan {n C : ℕ} (E' : Finset (Finset (Fin n)))
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hsupp : ∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E')
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (h2 : ∀ e ∈ E', e.card = 2)
    (u v₀ : Fin n) (huv₀ : u ≠ v₀) (hnot : ({u, v₀} : Finset (Fin n)) ∉ E')
    (k : ℕ) (f : Fin (k + 1) → Fin n)
    (hf0 : f 0 = v₀)
    (hfinj : Function.Injective f)
    (hfne : ∀ i : Fin (k + 1), f i ≠ u)
    (hfan : ∀ i : Fin k, ∃ γ : Fin C, col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ)
    (β : Fin C)
    (hβu : ∀ z, col u z ≠ some β)
    (hβk : ∀ z, col (f (Fin.last k)) z ≠ some β) :
    ∃ col' : Fin n → Fin n → Option (Fin C),
      (∀ x y, col' x y = col' y x) ∧
      (∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E') ∧
      (∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂) := by
  have hcol_self : ∀ x, col x x = none := by
    intro x
    by_contra hne
    have hs : (col x x).isSome := Option.isSome_iff_ne_none.mpr hne
    have hmem : ({x, x} : Finset (Fin n)) ∈ E' := (hsupp x x).mp hs
    have hc := h2 _ hmem
    simp at hc
  let col' : Fin n → Fin n → Option (Fin C) := fun x y =>
    if h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i then
      let i := h1.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else if h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i then
      let i := h2.2.choose
      if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β
    else col x y
  have hcol'_uf : ∀ i : Fin (k + 1),
      col' u (f i) = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_pos h1]
    have hch : h1.2.choose = i := hfinj h1.2.choose_spec.symm
    simp only [hch]
  have hcol'_fu : ∀ i : Fin (k + 1),
      col' (f i) u = if hi : i.val < k then col u (f ⟨i.val + 1, by omega⟩) else some β := by
    intro i
    dsimp only [col']
    have h1 : ¬ (f i = u ∧ ∃ j : Fin (k + 1), u = f j) := fun h => hfne i h.1
    have h2 : u = u ∧ ∃ j : Fin (k + 1), f i = f j := ⟨rfl, i, rfl⟩
    rw [dif_neg h1, dif_pos h2]
    have hch : h2.2.choose = i := hfinj h2.2.choose_spec.symm
    simp only [hch]
  have hcol'_other : ∀ x y, ¬ (x = u ∧ ∃ i : Fin (k + 1), y = f i) →
      ¬ (y = u ∧ ∃ i : Fin (k + 1), x = f i) → col' x y = col x y := by
    intro x y h1 h2
    dsimp only [col']
    rw [dif_neg h1, dif_neg h2]
  have hsymm' : ∀ x y, col' x y = col' y x := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i, hcol'_fu i]
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i, hcol'_uf i]
      · rw [hcol'_other x y h1 h2, hcol'_other y x h2 h1, hsymm]
  have hfan_some : ∀ i : Fin k, (col u (f i.succ)).isSome := by
    intro i; obtain ⟨γ, hγ, _⟩ := hfan i; rw [hγ]; rfl
  have hfan_mem : ∀ i : Fin (k + 1), 0 < i.val → ({u, f i} : Finset (Fin n)) ∈ E' := by
    intro i hi
    let j : Fin k := ⟨i.val - 1, by omega⟩
    have hj : j.succ = i := Fin.ext (by dsimp [j]; omega)
    rw [← hsupp u (f i), ← hj]
    exact hfan_some j
  have hsupp' : ∀ x y, (col' x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ insert ({u, v₀} : Finset (Fin n)) E' := by
    intro x y
    by_cases h1 : x = u ∧ ∃ i : Fin (k + 1), y = f i
    · rcases h1 with ⟨rfl, i, rfl⟩
      rw [hcol'_uf i]
      constructor
      · intro _
        rw [Finset.mem_insert]
        by_cases hi0 : i.val = 0
        · left; have : i = 0 := Fin.ext hi0; rw [this, hf0]
        · right; exact hfan_mem i (by omega)
      · intro _
        split_ifs with hik
        · exact hfan_some ⟨i.val, hik⟩
        · rfl
    · by_cases h2 : y = u ∧ ∃ i : Fin (k + 1), x = f i
      · rcases h2 with ⟨rfl, i, rfl⟩
        rw [hcol'_fu i]
        constructor
        · intro _
          rw [Finset.mem_insert]
          by_cases hi0 : i.val = 0
          · left; rw [Finset.pair_comm]; have : i = 0 := Fin.ext hi0; rw [this, hf0]
          · right; rw [Finset.pair_comm]; exact hfan_mem i (by omega)
        · intro _
          split_ifs with hik
          · exact hfan_some ⟨i.val, hik⟩
          · rfl
      · rw [hcol'_other x y h1 h2, hsupp x y, Finset.mem_insert]
        constructor
        · intro h; exact Or.inr h
        · rintro (heq | hmem)
          · exfalso
            have hx : x ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            have hy : y ∈ ({u, v₀} : Finset (Fin n)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
            · exact h1 ⟨hx, 0, hy.trans hf0.symm⟩
            · exact h2 ⟨hy, 0, hx.trans hf0.symm⟩
            · subst hx; subst hy
              have hc := congrArg Finset.card heq
              rw [Finset.card_pair huv₀] at hc; simp at hc
          · exact hmem
  have hprop' : ∀ x y₁ y₂ γ, col' x y₁ = some γ → col' x y₂ = some γ → y₁ = y₂ := by
    intro x y₁ y₂ γ hγ1 hγ2
    by_cases hxu : x = u
    · subst hxu
      by_cases hy1 : ∃ i : Fin (k + 1), y₁ = f i <;> by_cases hy2 : ∃ j : Fin (k + 1), y₂ = f j
      · rcases hy1 with ⟨i, rfl⟩; rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf i] at hγ1; rw [hcol'_uf j] at hγ2
        by_cases hi : i.val < k <;> by_cases hj : j.val < k
        · rw [dif_pos hi] at hγ1; rw [dif_pos hj] at hγ2
          have hfeq := hprop x _ _ γ hγ1 hγ2
          have hidx := congrArg Fin.val (hfinj hfeq)
          exact congrArg f (Fin.ext (by dsimp only at hidx; omega))
        · rw [dif_pos hi] at hγ1; rw [dif_neg hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu _ (hβeq ▸ hγ1)).elim
        · rw [dif_neg hi] at hγ1; rw [dif_pos hj] at hγ2
          have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu _ (hβeq ▸ hγ2)).elim
        · exact congrArg f (Fin.ext (by omega))
      · rcases hy1 with ⟨i, rfl⟩
        rw [hcol'_uf i] at hγ1
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        split_ifs at hγ1 with hi
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy2 ⟨⟨i.val + 1, by omega⟩, hfeq.symm⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ1).symm
          exact (hβu y₂ (hβeq ▸ hγ2)).elim
      · rcases hy2 with ⟨j, rfl⟩
        rw [hcol'_uf j] at hγ2
        have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        split_ifs at hγ2 with hj
        · have hfeq := hprop x _ _ γ hγ1 hγ2
          exact (hy1 ⟨⟨j.val + 1, by omega⟩, hfeq⟩).elim
        · have hβeq : γ = β := (Option.some.inj hγ2).symm
          exact (hβu y₁ (hβeq ▸ hγ1)).elim
      · have hny1 : ¬ (y₁ = x ∧ ∃ i : Fin (k + 1), x = f i) := fun h => hfne h.2.choose h.2.choose_spec.symm
        have hny2 : ¬ (y₂ = x ∧ ∃ j : Fin (k + 1), x = f j) := fun h => hfne h.2.choose h.2.choose_spec.symm
        rw [hcol'_other x y₁ (fun h => hy1 h.2) hny1] at hγ1
        rw [hcol'_other x y₂ (fun h => hy2 h.2) hny2] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
    · by_cases hxf : ∃ i : Fin (k + 1), x = f i
      · rcases hxf with ⟨i, rfl⟩
        by_cases hy1 : y₁ = u <;> by_cases hy2 : y₂ = u
        · exact hy1.trans hy2.symm
        · subst hy1
          rw [hcol'_fu i] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          split_ifs at hγ1 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ1.symm.trans hγ₀)
            exact (hfree y₂ (hγeq ▸ hγ2)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ1).symm
            exact (hβk y₂ (hik ▸ hβeq ▸ hγ2)).elim
        · subst hy2
          rw [hcol'_fu i] at hγ2
          rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          split_ifs at hγ2 with hi
          · obtain ⟨γ₀, hγ₀, hfree⟩ := hfan ⟨i.val, hi⟩
            have hsucc : (⟨i.val, hi⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := rfl
            rw [hsucc] at hγ₀
            have hγeq : γ = γ₀ := Option.some.inj (hγ2.symm.trans hγ₀)
            exact (hfree y₁ (hγeq ▸ hγ1)).elim
          · have hik : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            have hβeq : γ = β := (Option.some.inj hγ2).symm
            exact (hβk y₁ (hik ▸ hβeq ▸ hγ1)).elim
        · rw [hcol'_other (f i) y₁ (fun h => hxu h.1) (fun h => hy1 h.1)] at hγ1
          rw [hcol'_other (f i) y₂ (fun h => hxu h.1) (fun h => hy2 h.1)] at hγ2
          exact hprop (f i) y₁ y₂ γ hγ1 hγ2
      · rw [hcol'_other x y₁ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ1
        rw [hcol'_other x y₂ (fun h => hxu h.1) (fun h => hxf h.2)] at hγ2
        exact hprop x y₁ y₂ γ hγ1 hγ2
  exact ⟨col', hsymm', hsupp', hprop'⟩

/-- In the `(α, β)`-Kempe component of `u` (where `α` is free at `u`), there is at most one
vertex `z ≠ u` where `β` is free. -/
private lemma kempe_unique_free_endpoint {n C : ℕ}
    (col : Fin n → Fin n → Option (Fin C))
    (hsymm : ∀ x y, col x y = col y x)
    (hprop : ∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂)
    (u : Fin n) (α β : Fin C) (_hαβ : α ≠ β)
    (hαu : ∀ w, col u w ≠ some α)
    (z₁ z₂ : Fin n) (hz₁ne : z₁ ≠ u) (hz₂ne : z₂ ≠ u)
    (hz₁r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₁)
    (hz₂r : Relation.ReflTransGen (fun x y => col x y = some α ∨ col x y = some β) u z₂)
    (hβ1 : ∀ w, col z₁ w ≠ some β)
    (hβ2 : ∀ w, col z₂ w ≠ some β) :
    z₁ = z₂ := by
  let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
  have hmin_walk : ∀ z, z ≠ u → Relation.ReflTransGen Hstep u z → (∀ w, col z w ≠ some β) →
      ∃ L : ℕ, ∃ p : ℕ → Fin n, p 0 = u ∧ p L = z ∧ L % 2 = 0 ∧ 0 < L ∧
        ∀ i < L, (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
                 (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
    intro z hzne hzr hβz
    have hex := exists_walk_of_rtg hzr
    set L := Nat.find hex
    obtain ⟨p, hp0, hpL, hp⟩ := Nat.find_spec hex
    have hnoback : ∀ i, i + 2 ≤ L → p (i + 2) ≠ p i := by
      intro i hi heq
      apply Nat.find_min hex (show L - 2 < L by omega)
      refine ⟨fun j => if j ≤ i then p j else p (j + 2), by simp [hp0], ?_, ?_⟩
      · dsimp only
        split_ifs with hji
        · have h1 : L - 2 = i := by omega
          have h2 : i + 2 = L := by omega
          rw [h1, ← heq, h2, hpL]
        · have : L - 2 + 2 = L := by omega
          rw [this, hpL]
      · intro j hj
        by_cases h1 : j < i
        · simp [show j ≤ i by omega, show j + 1 ≤ i by omega, hp j (by omega)]
        · by_cases h2 : j = i
          · subst h2
            have hle1 : ¬ j + 1 ≤ j := by omega
            simp only [le_refl, ↓reduceIte, hle1]
            rw [← heq]
            exact hp (j + 2) (by omega)
          · have hle0 : ¬ j ≤ i := by omega
            have hle1 : ¬ j + 1 ≤ i := by omega
            simp only [hle0, hle1, ↓reduceIte]
            have : j + 1 + 2 = (j + 2) + 1 := by omega
            rw [this]
            exact hp (j + 2) (by omega)
    have hstep_col : ∀ i < L,
        (i % 2 = 0 → col (p i) (p (i + 1)) = some β) ∧
        (i % 2 = 1 → col (p i) (p (i + 1)) = some α) := by
      intro i
      induction i with
      | zero =>
        intro h0
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rcases hp 0 h0 with hα | hβ
        · rw [hp0] at hα; exact (hαu _ hα).elim
        · exact hβ
      | succ i ih =>
        intro hi
        obtain ⟨heven, hodd⟩ := ih (by omega)
        constructor
        · intro hmod
          have hprev := hodd (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some α := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) α hα hsym
            exact hnoback i (by omega) heq
          · exact hβ
        · intro hmod
          have hprev := heven (by omega)
          rcases hp (i + 1) hi with hα | hβ
          · exact hα
          · exfalso
            have hsym : col (p (i + 1)) (p i) = some β := (hsymm _ _).trans hprev
            have heq := hprop (p (i + 1)) (p (i + 2)) (p i) β hβ hsym
            exact hnoback i (by omega) heq
    have hLpos : 0 < L := by
      by_contra h0
      have hL0 : Nat.find hex = 0 := by change L = 0; omega
      rw [hL0] at hpL; exact hzne (hpL.symm.trans hp0)
    have hLeven : L % 2 = 0 := by
      by_contra hodd
      have hlast := (hstep_col (L - 1) (by omega)).1 (by omega)
      have hL1 : L - 1 + 1 = L := by omega
      rw [hL1, hpL, hsymm] at hlast
      exact hβz _ hlast
    exact ⟨L, p, hp0, hpL, hLeven, hLpos, hstep_col⟩
  obtain ⟨L₁, p₁, hp₁0, hp₁L, hL₁ev, _, hp₁⟩ := hmin_walk z₁ hz₁ne hz₁r hβ1
  obtain ⟨L₂, p₂, hp₂0, hp₂L, hL₂ev, _, hp₂⟩ := hmin_walk z₂ hz₂ne hz₂r hβ2
  have hagree : ∀ t, t ≤ L₁ → t ≤ L₂ → p₁ t = p₂ t := by
    intro t
    induction t with
    | zero => intro _ _; exact hp₁0.trans hp₂0.symm
    | succ t ih =>
      intro ht1 ht2
      have heq := ih (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one t with hm | hm
      · have h1 := (hp₁ t (by omega)).1 hm
        have h2 := (hp₂ t (by omega)).1 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) β h1 h2
      · have h1 := (hp₁ t (by omega)).2 hm
        have h2 := (hp₂ t (by omega)).2 hm
        rw [heq] at h1
        exact hprop (p₂ t) (p₁ (t + 1)) (p₂ (t + 1)) α h1 h2
  by_cases hlt1 : L₁ < L₂
  · exfalso
    have h1 := hagree L₁ le_rfl (by omega)
    have hstep := (hp₂ L₁ hlt1).1 hL₁ev
    rw [← h1, hp₁L] at hstep
    exact hβ1 _ hstep
  · by_cases hlt2 : L₂ < L₁
    · exfalso
      have h2 := hagree L₂ (by omega) le_rfl
      have hstep := (hp₁ L₂ hlt2).1 hL₂ev
      rw [h2, hp₂L] at hstep
      exact hβ2 _ hstep
    · have hLeq : L₁ = L₂ := by omega
      have h3 := hagree L₁ le_rfl (by omega)
      rw [hp₁L, hLeq, hp₂L] at h3
      exact h3

/-- **Vizing's edge-coloring theorem**: any simple graph `E` on `Fin n` (represented as a finset
of 2-element finsets) with maximum degree `≤ D` admits a proper `(D + 1)`-edge-coloring. -/
private theorem vizing_edge_coloring {n : ℕ} (E : Finset (Finset (Fin n))) (D : ℕ)
    (h2 : ∀ e ∈ E, e.card = 2)
    (hdeg : ∀ v : Fin n, (E.filter (fun e => v ∈ e)).card ≤ D) :
    ∃ c : E → Fin (D + 1), ∀ e₁ e₂ : E, e₁ ≠ e₂ → (e₁.1 ∩ e₂.1).Nonempty → c e₁ ≠ c e₂ := by
  have hmain : ∀ E' : Finset (Finset (Fin n)), (∀ e ∈ E', e.card = 2) →
      (∀ v : Fin n, (E'.filter (fun e => v ∈ e)).card ≤ D) →
      ∃ col : Fin n → Fin n → Option (Fin (D + 1)),
        (∀ x y, col x y = col y x) ∧
        (∀ x y, (col x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E') ∧
        (∀ x y₁ y₂ γ, col x y₁ = some γ → col x y₂ = some γ → y₁ = y₂) := by
    intro E'
    induction E' using Finset.induction_on with
    | empty =>
      intro _ _
      exact ⟨fun _ _ => none, fun _ _ => rfl, fun _ _ => by simp, fun _ _ _ _ h => by cases h⟩
    | @insert e₀ E'' he₀ ih =>
      intro h2' hdeg'
      have h2'' : ∀ e ∈ E'', e.card = 2 := fun e he => h2' e (Finset.mem_insert_of_mem he)
      have hdeg'' : ∀ v : Fin n, (E''.filter (fun e => v ∈ e)).card ≤ D := fun v =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (hdeg' v)
      obtain ⟨col, hsymm, hsupp, hprop⟩ := ih h2'' hdeg''
      obtain ⟨u, v₀, huv₀, he₀eq⟩ := Finset.card_eq_two.mp (h2' e₀ (Finset.mem_insert_self _ _))
      subst he₀eq
      have hex_free : ∀ x : Fin n, ∃ γ : Fin (D + 1), ∀ z, col x z ≠ some γ := by
        intro x
        let used : Finset (Fin (D + 1)) :=
          (Finset.univ : Finset (Fin n)).biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})
        have hcard_le : used.card ≤ (E''.filter (fun e => x ∈ e)).card := by
          let nbrs : Finset (Fin n) := Finset.univ.filter (fun z => (col x z).isSome)
          have hsub : used ⊆ nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ}) := by
            intro γ hγ
            rw [Finset.mem_biUnion] at hγ ⊢
            obtain ⟨z, _, hz⟩ := hγ
            refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hz⟩
            cases hcz : col x z with
            | none => rw [hcz] at hz; exact (Finset.notMem_empty _ hz).elim
            | some _ => rfl
          have h1 : used.card ≤ nbrs.card := by
            refine (Finset.card_le_card hsub).trans ?_
            calc (nbrs.biUnion (fun z => match col x z with | none => ∅ | some γ => {γ})).card
                ≤ ∑ z ∈ nbrs, (match col x z with | none => (∅ : Finset (Fin (D + 1))) | some γ => {γ}).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _z ∈ nbrs, (1 : ℕ) := by
                refine Finset.sum_le_sum fun z _ => ?_
                cases col x z <;> simp
              _ = nbrs.card := by simp
          have h2n : nbrs.card ≤ (E''.filter (fun e => x ∈ e)).card := by
            refine Finset.card_le_card_of_injOn (fun z => ({x, z} : Finset (Fin n))) ?_ ?_
            · intro z hz
              have hs := (Finset.mem_filter.mp hz).2
              exact Finset.mem_filter.mpr ⟨(hsupp x z).mp hs, by simp⟩
            · intro z₁ hz₁ z₂ hz₂ heq
              dsimp only at heq
              have hne1 : x ≠ z₁ := by
                intro h; subst h
                have := h2'' _ ((hsupp x x).mp (Finset.mem_filter.mp hz₁).2); simp at this
              have hz1m : z₁ ∈ ({x, z₂} : Finset (Fin n)) := heq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1m
              exact hz1m.resolve_left hne1.symm
          exact h1.trans h2n
        have hlt : used.card < (Finset.univ : Finset (Fin (D + 1))).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have := hdeg'' x; omega
        obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨γ, fun z hz => hγ ?_⟩
        rw [Finset.mem_biUnion]
        exact ⟨z, Finset.mem_univ _, by rw [hz]; simp⟩
      -- Pick a maximal Vizing fan at u starting from v₀
      let FanP : ℕ → Prop := fun k =>
        ∃ f : Fin (k + 1) → Fin n, f 0 = v₀ ∧ Function.Injective f ∧
          (∀ i : Fin (k + 1), f i ≠ u) ∧
          ∀ i : Fin k, ∃ γ : Fin (D + 1), col u (f i.succ) = some γ ∧ ∀ z, col (f i.castSucc) z ≠ some γ
      have hFan0 : FanP 0 := ⟨fun _ => v₀, rfl, fun a b _ => Fin.ext (by omega),
        fun _ => huv₀.symm, fun i => Fin.elim0 i⟩
      have hFan_bd : ∀ k, FanP k → k < n := by
        rintro k ⟨f, _, hfinj, _, _⟩
        have hle := Fintype.card_le_of_injective f hfinj
        simp only [Fintype.card_fin] at hle; omega
      let validKs : Finset ℕ := (Finset.range n).filter FanP
      have hne_ks : validKs.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hFan_bd 0 hFan0), hFan0⟩⟩
      let k := validKs.max' hne_ks
      have hk_mem : k ∈ validKs := Finset.max'_mem validKs hne_ks
      have hk_fan : FanP k := (Finset.mem_filter.mp hk_mem).2
      have hk_max : ∀ k', FanP k' → k' ≤ k := fun k' hk' =>
        Finset.le_max' validKs k' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hFan_bd k' hk'), hk'⟩)
      obtain ⟨f, hf0, hfinj, hfne, hfan⟩ := hk_fan
      obtain ⟨β, hβk⟩ := hex_free (f (Fin.last k))
      by_cases hβu : ∀ z, col u z ≠ some β
      · exact vizing_shift_fan E'' col hsymm hsupp hprop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan β hβu hβk
      · push Not at hβu
        obtain ⟨w, hwβ⟩ := hβu
        -- By maximality of k, w must lie in the range of f
        have hw_in_f : ∃ j : Fin (k + 1), f j = w := by
          by_contra hno
          push Not at hno
          have hwu : w ≠ u := by
            intro h; subst h
            have := h2'' _ ((hsupp w w).mp (by rw [hwβ]; rfl)); simp at this
          let f' : Fin (k + 2) → Fin n := fun i =>
            if hi : i.val < k + 1 then f ⟨i.val, hi⟩ else w
          have hFan_succ : FanP (k + 1) := by
            refine ⟨f', by simp [f', hf0], ?_, ?_, ?_⟩
            · intro a b hab
              dsimp only [f'] at hab
              by_cases ha : a.val < k + 1 <;> by_cases hb : b.val < k + 1
              · rw [dif_pos ha, dif_pos hb] at hab
                have hveq : (⟨a.val, ha⟩ : Fin (k + 1)).val = (⟨b.val, hb⟩ : Fin (k + 1)).val := congrArg Fin.val (hfinj hab)
                exact Fin.ext hveq
              · rw [dif_pos ha, dif_neg hb] at hab; exact (hno ⟨a.val, ha⟩ hab).elim
              · rw [dif_neg ha, dif_pos hb] at hab; exact (hno ⟨b.val, hb⟩ hab.symm).elim
              · exact Fin.ext (by omega)
            · intro i; dsimp only [f']; split_ifs with hi
              · exact hfne ⟨i.val, hi⟩
              · exact hwu
            · intro i
              by_cases hik : i.val < k
              · have h1 : f' i.succ = f ⟨i.val + 1, by omega⟩ := by
                  dsimp only [f', Fin.succ]; rw [dif_pos (by omega)]
                have h2 : f' i.castSucc = f ⟨i.val, by omega⟩ := by
                  dsimp only [f']; rw [dif_pos (by simp [Fin.castSucc]; omega)]; rfl
                rw [h1, h2]; exact hfan ⟨i.val, hik⟩
              · have hik' : i.val = k := by omega
                have h1 : f' i.succ = w := by
                  dsimp only [f', Fin.succ]; rw [dif_neg (by omega)]
                have h2 : f' i.castSucc = f (Fin.last k) := by
                  dsimp only [f']; rw [dif_pos (by simp [Fin.castSucc]; omega)]
                  congr 1; exact Fin.ext (by simp [Fin.castSucc, Fin.last, hik'])
                rw [h1, h2]; exact ⟨β, hwβ, hβk⟩
          have := hk_max (k + 1) hFan_succ; omega
        obtain ⟨j, rfl⟩ := hw_in_f
        have hj_pos : 0 < j.val := by
          by_contra h0
          have hj0 : j = 0 := Fin.ext (show j.val = 0 by omega)
          rw [hj0, hf0] at hwβ
          exact he₀ ((hsupp u v₀).mp (by rw [hwβ]; rfl))
        have hj_lt : j.val < k := by
          by_contra hge
          have hjk : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
          rw [hjk, hsymm] at hwβ
          exact hβk u hwβ
        let j_prev : Fin k := ⟨j.val - 1, by omega⟩
        have hjp_succ : j_prev.succ = j := Fin.ext (by dsimp [j_prev]; omega)
        have hβ_jprev : ∀ z, col (f j_prev.castSucc) z ≠ some β := by
          obtain ⟨γ, hγ, hfree⟩ := hfan j_prev
          rw [hjp_succ] at hγ
          have hγβ : γ = β := Option.some.inj (hγ.symm.trans hwβ)
          exact hγβ ▸ hfree
        obtain ⟨α, hαu⟩ := hex_free u
        have hαβ : α ≠ β := fun h => hαu (f j) (h ▸ hwβ)
        let Hstep : Fin n → Fin n → Prop := fun x y => col x y = some α ∨ col x y = some β
        let Reach : Fin n → Prop := Relation.ReflTransGen Hstep u
        have hreach_edge : ∀ x y, (col x y = some α ∨ col x y = some β) → (Reach x ↔ Reach y) := by
          intro x y hxy
          refine ⟨fun h => h.tail hxy, fun h => h.tail ?_⟩
          show col y x = some α ∨ col y x = some β
          rwa [hsymm]
        let swapC : Fin (D + 1) → Fin (D + 1) := fun γ => if γ = α then β else if γ = β then α else γ
        let col2 : Fin n → Fin n → Option (Fin (D + 1)) := fun x y =>
          if Reach x ∧ (col x y = some α ∨ col x y = some β) then
            match col x y with | none => none | some γ => some (swapC γ)
          else col x y
        have hcol2_symm : ∀ x y, col2 x y = col2 y x := by
          intro x y
          dsimp only [col2]
          by_cases hxy : col x y = some α ∨ col x y = some β
          · have hyx : col y x = some α ∨ col y x = some β := by rwa [hsymm]
            rw [hsymm x y]
            by_cases hrx : Reach x
            · have hry : Reach y := (hreach_edge x y hxy).mp hrx
              simp only [hrx, hry, hyx, and_self, ↓reduceIte]
            · have hry : ¬ Reach y := fun h => hrx ((hreach_edge x y hxy).mpr h)
              simp only [hrx, hry, false_and, ↓reduceIte]
          · simp only [hxy, and_false, ↓reduceIte, hsymm]
        have hcol2_supp : ∀ x y, (col2 x y).isSome ↔ ({x, y} : Finset (Fin n)) ∈ E'' := by
          intro x y
          rw [← hsupp x y]
          dsimp only [col2]
          split_ifs with h
          · cases hcz : col x y <;> simp
          · rfl
        have hcol2_prop : ∀ x y₁ y₂ γ, col2 x y₁ = some γ → col2 x y₂ = some γ → y₁ = y₂ := by
          intro x y₁ y₂ γ h1 h2'
          dsimp only [col2] at h1 h2'
          by_cases hrx : Reach x
          · have hsimp : ∀ y, (if Reach x ∧ (col x y = some α ∨ col x y = some β) then
                match col x y with | none => none | some δ => some (swapC δ) else col x y) =
                (match col x y with | none => none | some δ => some (swapC δ)) := by
              intro y
              by_cases hc : col x y = some α ∨ col x y = some β
              · simp [hrx, hc]
              · simp only [hrx, hc, and_false, ↓reduceIte]
                cases hcy : col x y with
                | none => rfl
                | some δ =>
                  have hd1 : δ ≠ α := fun h => hc (Or.inl (by rw [hcy, h]))
                  have hd2 : δ ≠ β := fun h => hc (Or.inr (by rw [hcy, h]))
                  simp [swapC, hd1, hd2]
            rw [hsimp y₁] at h1; rw [hsimp y₂] at h2'
            have heq : col x y₁ = col x y₂ := by
              cases hcy1 : col x y₁ with
              | none => rw [hcy1] at h1; cases h1
              | some δ₁ =>
                cases hcy2 : col x y₂ with
                | none => rw [hcy2] at h2'; cases h2'
                | some δ₂ =>
                  rw [hcy1] at h1; rw [hcy2] at h2'
                  have hs := Option.some.inj (h1.trans h2'.symm)
                  congr 1
                  dsimp only [swapC] at hs
                  by_cases h1a : δ₁ = α
                  · rw [if_pos h1a] at hs
                    by_cases h2a : δ₂ = α
                    · exact h1a.trans h2a.symm
                    · rw [if_neg h2a] at hs
                      by_cases h2b : δ₂ = β
                      · rw [if_pos h2b] at hs; exact (hαβ hs.symm).elim
                      · rw [if_neg h2b] at hs; exact (h2b hs.symm).elim
                  · rw [if_neg h1a] at hs
                    by_cases h1b : δ₁ = β
                    · rw [if_pos h1b] at hs
                      by_cases h2a : δ₂ = α
                      · rw [if_pos h2a] at hs; exact (hαβ hs).elim
                      · rw [if_neg h2a] at hs
                        by_cases h2b : δ₂ = β
                        · exact h1b.trans h2b.symm
                        · rw [if_neg h2b] at hs; exact (h2a hs.symm).elim
                    · rw [if_neg h1b] at hs
                      by_cases h2a : δ₂ = α
                      · rw [if_pos h2a] at hs; exact (h1b hs).elim
                      · rw [if_neg h2a] at hs
                        by_cases h2b : δ₂ = β
                        · rw [if_pos h2b] at hs; exact (h1a hs).elim
                        · rw [if_neg h2b] at hs; exact hs
            cases hcy1 : col x y₁ with
            | none => rw [hcy1] at h1; cases h1
            | some δ => exact hprop x y₁ y₂ δ hcy1 (heq.symm.trans hcy1)
          · simp only [hrx, false_and, ↓reduceIte] at h1 h2'
            exact hprop x y₁ y₂ γ h1 h2'
        have hβu2 : ∀ z, col2 u z ≠ some β := by
          intro z hz
          have hru : Reach u := Relation.ReflTransGen.refl
          dsimp only [col2] at hz
          by_cases hc : col u z = some α ∨ col u z = some β
          · rw [if_pos ⟨hru, hc⟩] at hz
            rcases hc with h1 | h2'
            · exact hαu z h1
            · rw [h2'] at hz
              have hval := Option.some.inj hz
              dsimp only [swapC] at hval
              rw [if_neg hαβ.symm, if_pos rfl] at hval
              exact hαβ hval
          · rw [if_neg (by tauto)] at hz
            exact hc (Or.inr hz)
        have hnot_both : ¬ (Reach (f j_prev.castSucc) ∧ Reach (f (Fin.last k))) := by
          rintro ⟨hr1, hr2⟩
          have hne_idx : j_prev.castSucc ≠ Fin.last k := by
            intro heq; have hv := congrArg Fin.val heq; simp [j_prev, Fin.last] at hv; omega
          have heq := kempe_unique_free_endpoint col hsymm hprop u α β hαβ hαu
            (f j_prev.castSucc) (f (Fin.last k)) (hfne _) (hfne _) hr1 hr2 hβ_jprev hβk
          exact hne_idx (hfinj heq)
        have hcol2_not_ab : ∀ x y γ, γ ≠ α → γ ≠ β → col x y = some γ → col2 x y = some γ := by
          intro x y γ h1 h2' hxy
          dsimp only [col2]
          have hnot : ¬ (col x y = some α ∨ col x y = some β) := by
            rintro (h | h) <;> [exact h1 (Option.some.inj (hxy.symm.trans h)); exact h2' (Option.some.inj (hxy.symm.trans h))]
          rw [if_neg (fun h => hnot h.2), hxy]
        have hfree2_not_ab : ∀ x γ, γ ≠ α → γ ≠ β → (∀ z, col x z ≠ some γ) → ∀ z, col2 x z ≠ some γ := by
          intro x γ h1 h2' hfree z hz
          dsimp only [col2] at hz
          split_ifs at hz with h
          · rcases h.2 with ha | hb
            · rw [ha] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_pos rfl] at this; exact h2' this.symm
            · rw [hb] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_neg hαβ.symm, if_pos rfl] at this; exact h1 this.symm
          · exact hfree z hz
        by_cases hr_jp : Reach (f j_prev.castSucc)
        · -- Case 2: Reach (f j_prev), so ¬ Reach (f (Fin.last k)); keep full fan f!
          have hnr_k : ¬ Reach (f (Fin.last k)) := fun hrk => hnot_both ⟨hr_jp, hrk⟩
          have hβk2 : ∀ z, col2 (f (Fin.last k)) z ≠ some β := by
            intro z hz; dsimp only [col2] at hz; simp only [hnr_k, false_and, ↓reduceIte] at hz; exact hβk z hz
          have hfan2 : ∀ i : Fin k, ∃ γ : Fin (D + 1), col2 u (f i.succ) = some γ ∧ ∀ z, col2 (f i.castSucc) z ≠ some γ := by
            intro i
            by_cases hij : i = j_prev
            · subst hij
              refine ⟨α, ?_, ?_⟩
              · rw [hjp_succ]
                dsimp only [col2]
                rw [if_pos ⟨Relation.ReflTransGen.refl, Or.inr hwβ⟩, hwβ]
                simp [swapC, hαβ.symm]
              · intro z hz
                dsimp only [col2] at hz
                by_cases hcz : col (f j_prev.castSucc) z = some α ∨ col (f j_prev.castSucc) z = some β
                · rw [if_pos ⟨hr_jp, hcz⟩] at hz
                  rcases hcz with ha | hb
                  · rw [ha] at hz; have := Option.some.inj hz; dsimp only [swapC] at this; rw [if_pos rfl] at this; exact hαβ this.symm
                  · exact hβ_jprev z hb
                · rw [if_neg (by tauto)] at hz; exact hcz (Or.inl hz)
            · obtain ⟨γ, hγ, hfree⟩ := hfan i
              have hγα : γ ≠ α := fun h => hαu (f i.succ) (h ▸ hγ)
              have hγβ : γ ≠ β := by
                intro h
                have hfeq := hprop u (f i.succ) (f j) β (h ▸ hγ) hwβ
                have hseq : i.succ = j := hfinj hfeq
                have := congrArg Fin.val hseq
                have hjpv := congrArg Fin.val hjp_succ
                exact hij (Fin.ext (by simp [Fin.succ] at this hjpv; omega))
              exact ⟨γ, hcol2_not_ab u (f i.succ) γ hγα hγβ hγ, hfree2_not_ab (f i.castSucc) γ hγα hγβ hfree⟩
          exact vizing_shift_fan E'' col2 hcol2_symm hcol2_supp hcol2_prop h2'' u v₀ huv₀ he₀ k f hf0 hfinj hfne hfan2 β hβu2 hβk2
        · -- Case 1: ¬ Reach (f j_prev); shift the prefix sub-fan f' of length j_prev.val!
          let k' := j_prev.val
          let f' : Fin (k' + 1) → Fin n := fun i => f ⟨i.val, by omega⟩
          have hf'0 : f' 0 = v₀ := by dsimp [f']; exact hf0
          have hf'inj : Function.Injective f' := fun a b hab => by
            have hveq : (⟨a.val, by omega⟩ : Fin (k + 1)).val = (⟨b.val, by omega⟩ : Fin (k + 1)).val :=
              congrArg Fin.val (hfinj hab)
            exact Fin.ext hveq
          have hf'ne : ∀ i : Fin (k' + 1), f' i ≠ u := fun i => hfne ⟨i.val, by omega⟩
          have hf'last : f' (Fin.last k') = f j_prev.castSucc := rfl
          have hβk'2 : ∀ z, col2 (f' (Fin.last k')) z ≠ some β := by
            rw [hf'last]; intro z hz; dsimp only [col2] at hz
            simp only [hr_jp, false_and, ↓reduceIte] at hz; exact hβ_jprev z hz
          have hfan'2 : ∀ i : Fin k', ∃ γ : Fin (D + 1), col2 u (f' i.succ) = some γ ∧ ∀ z, col2 (f' i.castSucc) z ≠ some γ := by
            intro i
            let i' : Fin k := ⟨i.val, by omega⟩
            obtain ⟨γ, hγ, hfree⟩ := hfan i'
            have hsucc_eq : f' i.succ = f i'.succ := rfl
            have hcast_eq : f' i.castSucc = f i'.castSucc := rfl
            have hγα : γ ≠ α := fun h => hαu (f i'.succ) (h ▸ hγ)
            have hγβ : γ ≠ β := by
              intro h
              have hfeq := hprop u (f i'.succ) (f j) β (h ▸ hγ) hwβ
              have hseq := congrArg Fin.val (hfinj hfeq)
              have hi_lt : i.val < j_prev.val := i.isLt
              have hjp_val : j_prev.val = j.val - 1 := rfl
              simp [i', Fin.succ] at hseq
              omega
            rw [hsucc_eq, hcast_eq]
            exact ⟨γ, hcol2_not_ab u (f i'.succ) γ hγα hγβ hγ, hfree2_not_ab (f i'.castSucc) γ hγα hγβ hfree⟩
          exact vizing_shift_fan E'' col2 hcol2_symm hcol2_supp hcol2_prop h2'' u v₀ huv₀ he₀ k' f' hf'0 hf'inj hf'ne hfan'2 β hβu2 hβk'2
  obtain ⟨col, hsymm, hsupp, hprop⟩ := hmain E h2 hdeg
  let c : E → Fin (D + 1) := fun e =>
    let ex := Finset.card_eq_two.mp (h2 e.1 e.2)
    (col ex.choose ex.choose_spec.choose).get ((hsupp _ _).mpr (by rw [← ex.choose_spec.choose_spec.2]; exact e.2))
  have hc_pair : ∀ (e : E) (x y : Fin n), e.1 = {x, y} → col x y = some (c e) := by
    intro e x y heq
    dsimp only [c]
    set ex := Finset.card_eq_two.mp (h2 e.1 e.2)
    obtain ⟨hne, hex⟩ := ex.choose_spec.choose_spec
    have hpair : ({ex.choose, ex.choose_spec.choose} : Finset (Fin n)) = {x, y} := hex.symm.trans heq
    have hm1 : ex.choose ∈ ({x, y} : Finset (Fin n)) := hpair ▸ by simp
    have hm2 : ex.choose_spec.choose ∈ ({x, y} : Finset (Fin n)) := hpair ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hget := Option.some_get ((hsupp ex.choose ex.choose_spec.choose).mpr (by rw [← hex]; exact e.2))
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2' | h2'
    · exact (hne (h1.trans h2'.symm)).elim
    · rw [← h1, ← h2']; exact hget.symm
    · rw [hsymm, ← h2', ← h1]; exact hget.symm
    · exact (hne (h1.trans h2'.symm)).elim
  refine ⟨c, fun e₁ e₂ hne hmeet hceq => ?_⟩
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
  obtain ⟨u1, v1, huv1, he1⟩ := Finset.card_eq_two.mp (h2 e₁.1 e₁.2)
  obtain ⟨u2, v2, huv2, he2⟩ := Finset.card_eq_two.mp (h2 e₂.1 e₂.2)
  have h1 : ∃ y₁, e₁.1 = {x, y₁} := by
    have : x = u1 ∨ x = v1 := by simpa [he1] using hx1
    rcases this with rfl | rfl
    · exact ⟨v1, he1⟩
    · exact ⟨u1, by rw [he1, Finset.pair_comm]⟩
  have h2' : ∃ y₂, e₂.1 = {x, y₂} := by
    have : x = u2 ∨ x = v2 := by simpa [he2] using hx2
    rcases this with rfl | rfl
    · exact ⟨v2, he2⟩
    · exact ⟨u2, by rw [he2, Finset.pair_comm]⟩
  obtain ⟨y₁, hy₁⟩ := h1; obtain ⟨y₂, hy₂⟩ := h2'
  have hc1 := hc_pair e₁ x y₁ hy₁
  have hc2 := hc_pair e₂ x y₂ hy₂
  rw [hceq] at hc1
  have hy := hprop x y₁ y₂ (c e₂) hc1 hc2
  exact hne (Subtype.ext (by rw [hy₁, hy₂, hy]))

end E19Agent9

namespace E19Agent9Tutte

private lemma exists_walk_of_rtg {γ : Type*} {r : γ → γ → Prop} {u v : γ}
    (h : Relation.ReflTransGen r u v) :
    ∃ (k : ℕ) (p : ℕ → γ), p 0 = u ∧ p k = v ∧ ∀ i < k, r (p i) (p (i + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => v, rfl, rfl, fun _ hi => by omega⟩
  | @head a' c' hab _ ih =>
    obtain ⟨k, p, hp0, hpk, hp⟩ := ih
    refine ⟨k + 1, fun i => if i = 0 then a' else p (i - 1), by simp, by simp [hpk], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [hp0] using hab
    · simpa using hp i (by omega)

private lemma card_oddComp_parity {W : Type*} [Fintype W] (G : SimpleGraph W) (U : Set W)
    (heven : Even (Fintype.card W)) :
    ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard % 2 = U.ncard % 2 := by
  have hodd := SimpleGraph.odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts U).coe)
  have hcard_verts : Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Fintype.card W := by
    rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, Nat.card_coe_set_eq]
    have hdisj : Disjoint (Set.univ \ U) U := disjoint_sdiff_self_left
    have hunion : (Set.univ \ U) ∪ U = (Set.univ : Set W) := Set.sdiff_union_of_subset (Set.subset_univ U)
    have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card] at hadd
    exact hadd.symm
  rcases heven with ⟨m, hm⟩
  by_cases ho : Odd ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard
  · have ho2 := hodd.mp ho
    rcases ho with ⟨a, ha⟩; rcases ho2 with ⟨b, hb⟩
    omega
  · have he1 : Even ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard := Nat.not_odd_iff_even.mp ho
    have he2 : Even (Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts) :=
      Nat.not_odd_iff_even.mp (fun h => ho (hodd.mpr h))
    rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩
    omega

/-- **Tutte's `d`-deficiency `T`-covering theorem**:
If for every `S : Finset V`, the number of odd connected components of `G - S` whose vertices
all lie in `T` is at most `S.card + d`, then `G` has a matching leaving at most `d` vertices
of `T` uncovered. -/
private theorem tutte_cover_with_deficiency {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Finset V) (d : ℕ)
    (htutte : ∀ S : Finset V,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard ≤ S.card + d) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (T.filter (fun v => v ∉ M.verts)).card ≤ d := by
  let N := Fintype.card V
  let D := N + 2 + d % 2
  let W := V ⊕ (Fin d ⊕ Fin D)
  have hW_card : Fintype.card W = N + (d + D) := by
    simp [W, N, D, Fintype.card_sum, Fintype.card_fin]
  have hW_even : Even (Fintype.card W) := by
    rw [hW_card]
    refine ⟨N + d / 2 + d % 2 + 1, ?_⟩
    dsimp only [D]; omega
  let Gaux : SimpleGraph W := {
    Adj := fun x y => match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => a ≠ b
      | Sum.inr (Sum.inl _), _ => True
      | _, Sum.inr (Sum.inl _) => True
      | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => a ≠ b
      | Sum.inl u, Sum.inr (Sum.inr _) => u ∉ T
      | Sum.inr (Sum.inr _), Sum.inl u => u ∉ T
    symm := ⟨by
      rintro (u | (a | a)) (v | (b | b)) h
      · exact G.adj_symm h
      · trivial
      · exact h
      · trivial
      · exact h.symm
      · trivial
      · exact h
      · trivial
      · exact h.symm⟩
    loopless := ⟨by
      rintro (u | (a | a)) h
      · exact G.loopless.irrefl u h
      · exact h rfl
      · exact h rfl⟩
  }
  have hno_viol : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set H := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    have hpar : H.oddComponents.ncard % 2 = U.ncard % 2 := card_oddComp_parity Gaux U hW_even
    by_cases hmiss_d : ∃ i : Fin d, Sum.inr (Sum.inl i) ∉ U
    · obtain ⟨i, hi⟩ := hmiss_d
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr (Sum.inl i), by rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]; exact ⟨trivial, hi⟩⟩
      have hconn : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, H.connectedComponentMk x = H.connectedComponentMk w0 := by
        intro x
        by_cases hxw : x = w0
        · rw [hxw]
        · apply SimpleGraph.ConnectedComponent.eq.mpr
          apply SimpleGraph.Adj.reachable
          refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
          change Gaux.Adj x.1 (Sum.inr (Sum.inl i))
          rcases hx : x.1 with u | (a | a)
          · trivial
          · intro heq; apply hxw; apply Subtype.ext; rw [hx, heq]
          · trivial
      have hsub : H.oddComponents ⊆ {H.connectedComponentMk w0} := by
        intro c hc
        obtain ⟨x, hx⟩ := c.nonempty_supp
        have hcx : c = H.connectedComponentMk x := ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx).symm
        rw [hcx, hconn x]; rfl
      have hle1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard ≤ ({H.connectedComponentMk w0} : Set H.ConnectedComponent).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
      omega
    · push Not at hmiss_d
      let S : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ U)
      have hU_ge : S.card + d ≤ U.ncard := by
        let A : Set W := (Sum.inl '' (S : Set V)) ∪ ((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ)
        have hAU : A ⊆ U := by
          rintro x (⟨v, hv, rfl⟩ | ⟨i, _, rfl⟩)
          · exact (Finset.mem_filter.mp hv).2
          · exact hmiss_d i
        have hdisj : Disjoint ((Sum.inl '' (S : Set V)) : Set W) (((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ) : Set W) := by
          rw [Set.disjoint_left]
          rintro _ ⟨v, _, rfl⟩ ⟨i, _, h⟩; cases h
        have hcardA : A.ncard = S.card + d := by
          rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
          rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
          rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inl.inj (Sum.inr.inj h)), Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        rw [← hcardA]
        exact Set.ncard_le_ncard hAU (Set.toFinite _)
      by_cases hmiss_D : ∃ j : Fin D, Sum.inr (Sum.inr j) ∉ U
      · obtain ⟨j0, hj0⟩ := hmiss_D
        let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          ⟨Sum.inr (Sum.inr j0), by rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]; exact ⟨trivial, hj0⟩⟩
        let c0 : H.ConnectedComponent := H.connectedComponentMk w0
        have hnonT_in_c0 : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
            (∃ u : V, x.1 = Sum.inl u ∧ u ∈ T) ∨ H.connectedComponentMk x = c0 := by
          intro x
          rcases hx : x.1 with u | (a | a)
          · by_cases huT : u ∈ T
            · exact Or.inl ⟨u, rfl, huT⟩
            · right
              apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact huT
          · exfalso; exact x.2.2 (hx ▸ hmiss_d a)
          · right
            by_cases hja : a = j0
            · have : x = w0 := Subtype.ext (by rw [hx, hja])
              rw [this]
            · apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact hja
        let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
        have hc_in_T : ∀ c ∈ H.oddComponents, c ≠ c0 →
            ∀ x ∈ c.supp, ∃ u : V, x.1 = Sum.inl u ∧ u ∈ T ∧ u ∉ S := by
          intro c _ hne x hx
          have hcx : H.connectedComponentMk x = c := (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx
          rcases hnonT_in_c0 x with ⟨u, hxu, huT⟩ | hxc0
          · refine ⟨u, hxu, huT, ?_⟩
            intro huS
            exact x.2.2 (hxu ▸ (Finset.mem_filter.mp huS).2)
          · exact (hne (hcx.symm.trans hxc0)).elim
        let emb : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts → ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          fun u => ⟨Sum.inl u.1, ⟨trivial, fun hu => u.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩⟩
        have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
        have hlift_reach : ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
            GS.Reachable u v → H.Reachable (emb u) (emb v) := by
          intro u v ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hadj _ ih =>
            refine (SimpleGraph.Adj.reachable ?_).trans ih
            have hg : G.Adj a.1 b.1 := (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
            exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, (emb a).2.2, by simp, (emb b).2.2, hg⟩)
        have hproj_walk : ∀ (c : H.ConnectedComponent), c ∈ H.oddComponents → c ≠ c0 →
            ∀ (x y : ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
              H.Walk x y → x ∈ c.supp →
              ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
                x = emb u → y = emb v → GS.Reachable u v := by
          intro c hc hne x y w
          induction w with
          | nil =>
            intro _ u v hxu hyv
            have : u = v := hemb_inj (hxu.symm.trans hyv)
            subst this; exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ x₃ hadj w' ih =>
            intro hx₁ u v hxu hyv
            have hx₂ : x₂ ∈ c.supp := by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ ⊢
              exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj).symm).trans hx₁
            obtain ⟨z, hx₂z, _, hzS⟩ := hc_in_T c hc hne x₂ hx₂
            let zv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨z, ⟨trivial, hzS⟩⟩
            have hx₂eq : x₂ = emb zv := Subtype.ext hx₂z
            have hstep : GS.Adj u zv := by
              have hgaux : Gaux.Adj x₁.1 x₂.1 := (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
              rw [hxu, hx₂eq] at hgaux
              exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, u.2.2, by simp, zv.2.2, hgaux⟩)
            exact (SimpleGraph.Adj.reachable hstep).trans (ih hx₂ zv v hx₂eq hyv)
        let goodGS : Set GS.ConnectedComponent := {c' ∈ GS.oddComponents | ∀ y ∈ c'.supp, y.1 ∈ T}
        have hmap : ∀ c ∈ H.oddComponents \ {c0}, ∃ c' ∈ goodGS,
            ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, u ∈ c'.supp ↔ emb u ∈ c.supp := by
          intro c hc
          obtain ⟨hc_odd, hc_ne⟩ := hc
          have hne0 : c ≠ c0 := fun h => hc_ne (Set.mem_singleton_iff.mpr h)
          obtain ⟨x0, hx0⟩ := c.nonempty_supp
          obtain ⟨u0, hxu0, _, hu0S⟩ := hc_in_T c hc_odd hne0 x0 hx0
          let u0v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨u0, ⟨trivial, hu0S⟩⟩
          have hx0eq : x0 = emb u0v := Subtype.ext hxu0
          let c' : GS.ConnectedComponent := GS.connectedComponentMk u0v
          have hiff : ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, u ∈ c'.supp ↔ emb u ∈ c.supp := by
            intro u
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
            have hc_eq : H.connectedComponentMk x0 = c := (SimpleGraph.ConnectedComponent.mem_supp_iff c x0).mp hx0
            constructor
            · intro h
              have hr : GS.Reachable u0v u := (SimpleGraph.ConnectedComponent.eq.mp h).symm
              have hhr := hlift_reach u0v u hr
              rw [← hx0eq] at hhr
              exact (SimpleGraph.ConnectedComponent.eq.mpr hhr.symm).trans hc_eq
            · intro h
              have hhr : H.Reachable x0 (emb u) := SimpleGraph.ConnectedComponent.eq.mp (hc_eq.trans h.symm)
              obtain ⟨w⟩ := hhr
              have hr := hproj_walk c hc_odd hne0 x0 (emb u) w hx0 u0v u hx0eq rfl
              exact SimpleGraph.ConnectedComponent.eq.mpr hr.symm
          have hsupp_eq_card : c'.supp.ncard = c.supp.ncard := by
            have himg : emb '' c'.supp = c.supp := by
              ext y
              constructor
              · rintro ⟨u, hu, rfl⟩; exact (hiff u).mp hu
              · intro hy
                obtain ⟨v, hyv, _, hvS⟩ := hc_in_T c hc_odd hne0 y hy
                let vv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨v, ⟨trivial, hvS⟩⟩
                have hyeq : emb vv = y := Subtype.ext hyv.symm
                exact ⟨vv, (hiff vv).mpr (hyeq.symm ▸ hy), hyeq⟩
            rw [← himg, Set.ncard_image_of_injective _ hemb_inj]
          refine ⟨c', ⟨?_, ?_⟩, hiff⟩
          · change Odd c'.supp.ncard; rw [hsupp_eq_card]; exact hc_odd
          · intro u hu
            obtain ⟨v, hveq, hvT, _⟩ := hc_in_T c hc_odd hne0 (emb u) ((hiff u).mp hu)
            have : u.1 = v := Sum.inl.inj hveq
            exact this ▸ hvT
        let φ : ↑(H.oddComponents \ {c0}) → ↑goodGS := fun c => ⟨(hmap c.1 c.2).choose, (hmap c.1 c.2).choose_spec.1⟩
        have hφ_inj : Function.Injective φ := by
          intro c1 c2 h12
          apply Subtype.ext
          have hiff1 := (hmap c1.1 c1.2).choose_spec.2
          have hiff2 := (hmap c2.1 c2.2).choose_spec.2
          have hceq : (hmap c1.1 c1.2).choose = (hmap c2.1 c2.2).choose := congrArg Subtype.val h12
          obtain ⟨u, hu⟩ := (hmap c1.1 c1.2).choose.nonempty_supp
          have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c1.1 _).mp ((hiff1 u).mp hu)
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c2.1 _).mp ((hiff2 u).mp (hceq ▸ hu))
          exact h1.symm.trans h2
        have hdiff_le : (H.oddComponents \ {c0}).ncard ≤ goodGS.ncard := by
          simpa [Set.ncard_eq_toFinset_card', Nat.card_coe_set_eq] using
            (Nat.card_le_card_of_injective φ hφ_inj)
        have htot_le : H.oddComponents.ncard ≤ (H.oddComponents \ {c0}).ncard + 1 := by
          have hsub : H.oddComponents ⊆ (H.oddComponents \ {c0}) ∪ {c0} := fun x hx =>
            by by_cases h : x = c0 <;> [exact Or.inr h; exact Or.inl ⟨hx, h⟩]
          calc H.oddComponents.ncard
              ≤ ((H.oddComponents \ {c0}) ∪ {c0}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ (H.oddComponents \ {c0}).ncard + ({c0} : Set H.ConnectedComponent).ncard := Set.ncard_union_le _ _
            _ = (H.oddComponents \ {c0}).ncard + 1 := by rw [Set.ncard_singleton]
        have hgs_bd : goodGS.ncard ≤ S.card + d := htutte S
        omega
      · push Not at hmiss_D
        have hUD : D ≤ U.ncard := by
          let B : Set W := (fun j : Fin D => Sum.inr (Sum.inr j)) '' Set.univ
          have hBU : B ⊆ U := by rintro _ ⟨j, _, rfl⟩; exact hmiss_D j
          have hBcard : B.ncard = D := by
            rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inr.inj (Sum.inr.inj h)),
                Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
          rw [← hBcard]
          exact Set.ncard_le_ncard hBU (Set.toFinite _)
        have hHleN : Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts ≤ N := by
          have hexV : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, ∃ u : V, x.1 = Sum.inl u := by
            intro x
            rcases hx : x.1 with u | (a | j)
            · exact ⟨u, rfl⟩
            · exact (x.2.2 (hx ▸ hmiss_d a)).elim
            · exact (x.2.2 (hx ▸ hmiss_D j)).elim
          let proj : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → V := fun x => (hexV x).choose
          have hinj : Function.Injective proj := fun x y hxy =>
            Subtype.ext ((hexV x).choose_spec.trans ((congrArg Sum.inl hxy).trans (hexV y).choose_spec.symm))
          simpa [N, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective proj hinj
        have hcomp_le : H.oddComponents.ncard ≤ Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts := by
          let pick : H.oddComponents → ((⊤ : Gaux.Subgraph).deleteVerts U).verts := fun c => c.1.nonempty_supp.some
          have hinj : Function.Injective pick := by
            intro c1 c2 heq
            apply Subtype.ext
            have h1 : H.connectedComponentMk (pick c1) = c1.1 :=
              (SimpleGraph.ConnectedComponent.mem_supp_iff c1.1 _).mp c1.1.nonempty_supp.some_mem
            have h2 : H.connectedComponentMk (pick c2) = c2.1 :=
              (SimpleGraph.ConnectedComponent.mem_supp_iff c2.1 _).mp c2.1.nonempty_supp.some_mem
            rw [← h1, heq, h2]
          simpa [Set.ncard_eq_toFinset_card', Nat.card_coe_set_eq] using
            (Nat.card_le_card_of_injective pick hinj)
        have hND : N ≤ D := by dsimp [D]; omega
        omega
  obtain ⟨Maux, hMaux⟩ := SimpleGraph.tutte.mpr hno_viol
  let M : G.Subgraph := {
    verts := {u : V | ∃ v : V, Maux.Adj (Sum.inl u) (Sum.inl v)}
    Adj := fun u v => Maux.Adj (Sum.inl u) (Sum.inl v)
    adj_sub := fun {u v} hadj => hadj.adj_sub
    edge_vert := fun {u v} hadj => ⟨v, hadj⟩
    symm := ⟨fun _ _ hadj => Maux.adj_symm hadj⟩
  }
  have hMmatch : M.IsMatching := by
    intro u ⟨v, huv⟩
    refine ⟨v, huv, fun w huw => ?_⟩
    exact Sum.inl.inj (hMaux.1.eq_of_adj_left huw huv)
  have huncov : (T.filter (fun v => v ∉ M.verts)).card ≤ d := by
    have hmatch_d : ∀ v ∈ T.filter (fun v => v ∉ M.verts), ∃ i : Fin d, Maux.Adj (Sum.inl v) (Sum.inr (Sum.inl i)) := by
      intro v hv
      obtain ⟨hvT, hvM⟩ := Finset.mem_filter.mp hv
      obtain ⟨w, hvw, _⟩ := hMaux.1 (hMaux.2 (Sum.inl v))
      rcases hw : w with u | (i | j)
      · rw [hw] at hvw; exact (hvM ⟨u, hvw⟩).elim
      · rw [hw] at hvw; exact ⟨i, hvw⟩
      · rw [hw] at hvw
        have hadj : Gaux.Adj (Sum.inl v) (Sum.inr (Sum.inr j)) := hvw.adj_sub
        exact (hadj hvT).elim
    let f : {v : V // v ∈ T.filter (fun v => v ∉ M.verts)} → Fin d :=
      fun x => (hmatch_d x.1 x.2).choose
    have hfinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      have hx := (hmatch_d x.1 x.2).choose_spec
      have hy := (hmatch_d y.1 y.2).choose_spec
      change Maux.Adj (Sum.inl x.1) (Sum.inr (Sum.inl (f x))) at hx
      change Maux.Adj (Sum.inl y.1) (Sum.inr (Sum.inl (f y))) at hy
      rw [hxy] at hx
      exact Sum.inl.inj (hMaux.1.eq_of_adj_right hx hy)
    have hle := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    exact hle
  refine ⟨M, hMmatch, ?_⟩
  convert huncov

/-- Sharp concave-quadratic Tutte degree bound:
If every `v ∈ T` has `G.degree v ≥ |V| - D`, then:
- for `d = 1`: `2 * D ≤ |V| + 1` implies `q_T(G - S) ≤ |S| + 1` for ALL `S : Finset V`;
- for `d = 0`: `2 * D ≤ |V|` implies `q_T(G - S) ≤ |S|` for ALL nonempty `S : Finset V`. -/
private lemma tutte_quad_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Finset V) (D : ℕ) (S : Finset V)
    (hdeg : ∀ v ∈ T, Fintype.card V ≤ G.degree v + D) :
    let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
    let r := ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard
    (2 * D ≤ Fintype.card V + 1 → r ≤ S.card + 1) ∧
    (S.Nonempty → 2 * D ≤ Fintype.card V → r ≤ S.card) := by
  intro GS r
  let bad : Finset GS.ConnectedComponent :=
    (Finset.univ : Finset GS.ConnectedComponent).filter (fun c => Odd c.supp.ncard ∧ ∀ x ∈ c.supp, x.1 ∈ T)
  have hr_eq : r = bad.card := by
    change ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard = bad.card
    rw [← Set.ncard_coe_finset bad]
    congr 1; ext c; simp [bad, SimpleGraph.oddComponents]
  -- Lower bound on each component c ∈ bad: |c.supp| + |S| ≥ |V| - D + 1
  have hcomp_lb : ∀ c ∈ bad, Fintype.card V + 1 ≤ c.supp.ncard + S.card + D := by
    intro c hc
    obtain ⟨_, hodd, hcT⟩ := Finset.mem_filter.mp hc
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hxT : x.1 ∈ T := hcT x hx
    have hd := hdeg x.1 hxT
    -- Every neighbor y of x.1 in G either lies in S or lies in c.supp!
    let cVerts : Finset V := Finset.univ.filter (fun v => ∃ hv : v ∉ (S : Set V), (⟨v, ⟨trivial, hv⟩⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) ∈ c.supp)
    have hcVerts_le : cVerts.card ≤ c.supp.ncard := by
      let f : {v : V // v ∈ cVerts} → ↑c.supp := fun v =>
        let h := (Finset.mem_filter.mp v.2).2
        ⟨⟨v.1, ⟨trivial, h.choose⟩⟩, h.choose_spec⟩
      have hinj : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun z => z.1.1) hab)
      have h1 := Nat.card_le_card_of_injective f hinj
      rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
      exact h1
    have hsub : insert x.1 (G.neighborFinset x.1) ⊆ cVerts ∪ S := by
      intro v hv
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hv
      rw [Finset.mem_union]
      by_cases hvS : v ∈ S
      · exact Or.inr hvS
      · left
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hvS, ?_⟩
        rcases hv with rfl | hadj
        · exact hx
        · have hadjGS : GS.Adj x ⟨v, ⟨trivial, hvS⟩⟩ :=
            SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, x.2.2, by simp, hvS, hadj⟩)
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
          exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadjGS).symm).trans hx
    have hcard_ins : (insert x.1 (G.neighborFinset x.1)).card = G.degree x.1 + 1 := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x.1), SimpleGraph.card_neighborFinset_eq_degree]
    have hle := Finset.card_le_card hsub
    rw [hcard_ins] at hle
    have hun := Finset.card_union_le cVerts S
    omega
  -- Sum of |c.supp| over c ∈ bad plus |S| is at most |V|!
  have hsum_le : (∑ c ∈ bad, c.supp.ncard) + S.card ≤ Fintype.card V := by
    let allC : Finset ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts :=
      bad.biUnion (fun c => c.supp.toFinset)
    have hdisj : (bad : Set GS.ConnectedComponent).PairwiseDisjoint (fun c => c.supp.toFinset) := by
      intro c1 _ c2 _ hne
      exact Set.disjoint_toFinset.mpr (SimpleGraph.pairwise_disjoint_supp_connectedComponent GS hne)
    have hcard_allC : allC.card = ∑ c ∈ bad, c.supp.ncard := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Set.ncard_eq_toFinset_card']
    have hle_verts : allC.card ≤ Nat.card ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := by
      rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ allC
    have hverts_eq : Nat.card ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts + S.card = Fintype.card V := by
      rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, Nat.card_coe_set_eq]
      have h1 := Set.ncard_union_eq (disjoint_sdiff_self_left : Disjoint (Set.univ \ (S : Set V)) (S : Set V))
        (Set.toFinite _) (Set.toFinite _)
      rw [Set.sdiff_union_of_subset (Set.subset_univ _), Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_coe_finset] at h1
      exact h1.symm
    omega
  have hge1 : ∀ c ∈ bad, 1 ≤ c.supp.ncard := by
    intro c hc
    obtain ⟨x, hx⟩ := c.nonempty_supp
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
  have hr_sum1 : bad.card ≤ ∑ c ∈ bad, c.supp.ncard := by
    calc bad.card = ∑ _c ∈ bad, 1 := by simp
      _ ≤ ∑ c ∈ bad, c.supp.ncard := Finset.sum_le_sum hge1
  set h := Fintype.card V
  set s := S.card
  rw [hr_eq]
  constructor
  · intro h2D
    by_contra hgt
    have hr2 : s + 2 ≤ bad.card := by omega
    by_cases hs : h ≤ s + D
    · omega
    · have hsum_lb : bad.card * (h + 1 - s - D) ≤ ∑ c ∈ bad, c.supp.ncard := by
        calc bad.card * (h + 1 - s - D) = ∑ _c ∈ bad, (h + 1 - s - D) := by simp
          _ ≤ ∑ c ∈ bad, c.supp.ncard := Finset.sum_le_sum fun c hc => by have := hcomp_lb c hc; omega
      have hmul : (s + 2) * (h + 1 - s - D) ≤ bad.card * (h + 1 - s - D) := Nat.mul_le_mul_right _ hr2
      set a := h - s - D
      have ha_eq : h + 1 - s - D = a + 1 := by omega
      have hkey : h < s + (s + 2) * (a + 1) := by
        have hmul2 : (s + 2) * (a + 1) = s * a + s + 2 * a + 2 := by ring
        have hsa : 0 ≤ s * a := Nat.zero_le _
        omega
      rw [ha_eq] at hmul hsum_lb
      omega
  · intro hSne h2D
    have hs1 : 1 ≤ s := Finset.card_pos.mpr hSne
    by_contra hgt
    have hr1 : s + 1 ≤ bad.card := by omega
    by_cases hs : h ≤ s + D
    · omega
    · have hsum_lb : bad.card * (h + 1 - s - D) ≤ ∑ c ∈ bad, c.supp.ncard := by
        calc bad.card * (h + 1 - s - D) = ∑ _c ∈ bad, (h + 1 - s - D) := by simp
          _ ≤ ∑ c ∈ bad, c.supp.ncard := Finset.sum_le_sum fun c hc => by have := hcomp_lb c hc; omega
      have hmul : (s + 1) * (h + 1 - s - D) ≤ bad.card * (h + 1 - s - D) := Nat.mul_le_mul_right _ hr1
      set a := h - s - D
      have ha_eq : h + 1 - s - D = a + 1 := by omega
      have hkey : h < s + (s + 1) * (a + 1) := by
        have hmul2 : (s + 1) * (a + 1) = s * a + s + a + 1 := by ring
        have hsa : a ≤ s * a := Nat.le_mul_of_pos_left a (by omega)
        omega
      rw [ha_eq] at hmul hsum_lb
      omega

/-- **Mendelsohn-Dulmage combination (deficiency ≤ 1)**:
Given `T ⊆ A` and matchings `M1` covering all of `T` and `M2` leaving at most 1 vertex of `A`
uncovered, there exists a matching `M` covering all of `T` and leaving at most 1 vertex of `A` uncovered. -/
private theorem mendelsohn_dulmage_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T A : Finset V) (hTA : T ⊆ A)
    (M1 M2 : G.Subgraph) (hM1 : M1.IsMatching) (hM2 : M2.IsMatching)
    (hcov1 : ∀ v ∈ T, v ∈ M1.verts)
    (hcov2 : (A.filter (fun v => v ∉ M2.verts)).card ≤ 1) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ v ∈ T, v ∈ M.verts) ∧ (A.filter (fun v => v ∉ M.verts)).card ≤ 1 := by
  by_cases hall2 : ∀ v ∈ T, v ∈ M2.verts
  · exact ⟨M2, hM2, hall2, hcov2⟩
  push Not at hall2
  obtain ⟨x, hxT, hx2⟩ := hall2
  have hxA : x ∈ A := hTA hxT
  -- Every v ∈ A \ {x} is in M2.verts!
  have hA_other : ∀ v ∈ A, v ≠ x → v ∈ M2.verts := by
    intro v hvA hvx
    by_contra hv2
    have hsub : ({x, v} : Finset V) ⊆ A.filter (fun w => w ∉ M2.verts) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hxA, hx2⟩
      · exact Finset.mem_filter.mpr ⟨hvA, hv2⟩
    have h2 : 2 ≤ (A.filter (fun w => w ∉ M2.verts)).card :=
      (Finset.card_pair hvx.symm).symm ▸ Finset.card_le_card hsub
    omega
  let Hstep : V → V → Prop := fun u v => M1.Adj u v ∨ M2.Adj u v
  let Reach : V → Prop := Relation.ReflTransGen Hstep x
  have hreach_adj : ∀ u v, Hstep u v → (Reach u ↔ Reach v) := by
    intro u v huv
    refine ⟨fun h => h.tail huv, fun h => h.tail ?_⟩
    rcases huv with h1 | h2
    · exact Or.inl (M1.adj_symm h1)
    · exact Or.inr (M2.adj_symm h2)
  -- Define swapped matching M: M1 on Reach, M2 outside Reach
  let M : G.Subgraph := {
    verts := {u : V | (Reach u ∧ u ∈ M1.verts) ∨ (¬ Reach u ∧ u ∈ M2.verts)}
    Adj := fun u v => (Reach u ∧ M1.Adj u v) ∨ (¬ Reach u ∧ M2.Adj u v)
    adj_sub := by
      rintro u v (⟨_, h1⟩ | ⟨_, h2⟩)
      · exact h1.adj_sub
      · exact h2.adj_sub
    edge_vert := by
      rintro u v (⟨hr, h1⟩ | ⟨hnr, h2⟩)
      · exact Or.inl ⟨hr, M1.edge_vert h1⟩
      · exact Or.inr ⟨hnr, M2.edge_vert h2⟩
    symm := ⟨by
      rintro u v (⟨hr, h1⟩ | ⟨hnr, h2⟩)
      · exact Or.inl ⟨(hreach_adj u v (Or.inl h1)).mp hr, M1.adj_symm h1⟩
      · exact Or.inr ⟨fun h => hnr ((hreach_adj u v (Or.inr h2)).mpr h), M2.adj_symm h2⟩⟩
  }
  have hMmatch : M.IsMatching := by
    rintro u (⟨hr, hu1⟩ | ⟨hnr, hu2⟩)
    · obtain ⟨w, huw, huniq⟩ := hM1 hu1
      refine ⟨w, Or.inl ⟨hr, huw⟩, ?_⟩
      rintro w' (⟨_, h1⟩ | ⟨hnr', _⟩)
      · exact huniq w' h1
      · exact (hnr' hr).elim
    · obtain ⟨w, huw, huniq⟩ := hM2 hu2
      refine ⟨w, Or.inr ⟨hnr, huw⟩, ?_⟩
      rintro w' (⟨hr', _⟩ | ⟨_, h2⟩)
      · exact (hnr hr').elim
      · exact huniq w' h2
  have hcovT : ∀ v ∈ T, v ∈ M.verts := by
    intro v hvT
    by_cases hrv : Reach v
    · exact Or.inl ⟨hrv, hcov1 v hvT⟩
    · have hvx : v ≠ x := fun h => hrv (h ▸ Relation.ReflTransGen.refl)
      exact Or.inr ⟨hrv, hA_other v (hTA hvT) hvx⟩
  -- At most one vertex in Reach can be outside M1.verts (unique alternating path from x!)
  have huniq_miss : ∀ y₁ y₂ : V, Reach y₁ → y₁ ∉ M1.verts → Reach y₂ → y₂ ∉ M1.verts → y₁ = y₂ := by
    have hmin_walk : ∀ y, Reach y → y ∉ M1.verts →
        ∃ L : ℕ, ∃ p : ℕ → V, p 0 = x ∧ p L = y ∧ L % 2 = 0 ∧ 0 < L ∧
          ∀ i < L, (i % 2 = 0 → M1.Adj (p i) (p (i + 1))) ∧
                   (i % 2 = 1 → M2.Adj (p i) (p (i + 1))) := by
      intro y hry hy1
      have hyx : y ≠ x := fun h => hy1 (h ▸ hcov1 x hxT)
      have hex := exists_walk_of_rtg hry
      set L := Nat.find hex
      obtain ⟨p, hp0, hpL, hp⟩ := Nat.find_spec hex
      have hnoback : ∀ i, i + 2 ≤ L → p (i + 2) ≠ p i := by
        intro i hi heq
        apply Nat.find_min hex (show L - 2 < L by omega)
        refine ⟨fun j => if j ≤ i then p j else p (j + 2), by simp [hp0], ?_, ?_⟩
        · dsimp only
          split_ifs with hji
          · have h1 : L - 2 = i := by omega
            have h2 : i + 2 = L := by omega
            rw [h1, ← heq, h2, hpL]
          · have : L - 2 + 2 = L := by omega
            rw [this, hpL]
        · intro j hj
          by_cases h1 : j < i
          · simp [show j ≤ i by omega, show j + 1 ≤ i by omega, hp j (by omega)]
          · by_cases h2 : j = i
            · subst h2
              have hle1 : ¬ j + 1 ≤ j := by omega
              simp only [le_refl, ↓reduceIte, hle1]
              rw [← heq]
              exact hp (j + 2) (by omega)
            · have hle0 : ¬ j ≤ i := by omega
              have hle1 : ¬ j + 1 ≤ i := by omega
              simp only [hle0, hle1, ↓reduceIte]
              have : j + 1 + 2 = (j + 2) + 1 := by omega
              rw [this]
              exact hp (j + 2) (by omega)
      have hstep_m : ∀ i < L,
          (i % 2 = 0 → M1.Adj (p i) (p (i + 1))) ∧
          (i % 2 = 1 → M2.Adj (p i) (p (i + 1))) := by
        intro i
        induction i with
        | zero =>
          intro h0
          refine ⟨fun _ => ?_, fun h => by omega⟩
          rcases hp 0 h0 with h1 | h2
          · exact h1
          · exact (hx2 (hp0 ▸ M2.edge_vert h2)).elim
        | succ i ih =>
          intro hi
          obtain ⟨heven, hodd⟩ := ih (by omega)
          constructor
          · intro hmod
            have hprev := hodd (by omega)
            rcases hp (i + 1) hi with h1 | h2
            · exact h1
            · exfalso
              have heq := hM2.eq_of_adj_left h2 (M2.adj_symm hprev)
              exact hnoback i (by omega) heq
          · intro hmod
            have hprev := heven (by omega)
            rcases hp (i + 1) hi with h1 | h2
            · exfalso
              have heq := hM1.eq_of_adj_left h1 (M1.adj_symm hprev)
              exact hnoback i (by omega) heq
            · exact h2
      have hLpos : 0 < L := by
        by_contra h0
        have hL0 : Nat.find hex = 0 := by change L = 0; omega
        rw [hL0] at hpL; exact hyx (hpL.symm.trans hp0)
      have hLeven : L % 2 = 0 := by
        by_contra hodd
        have hlast := (hstep_m (L - 1) (by omega)).1 (by omega)
        have hL1 : L - 1 + 1 = L := by omega
        rw [hL1, hpL] at hlast
        exact hy1 (M1.edge_vert (M1.adj_symm hlast))
      exact ⟨L, p, hp0, hpL, hLeven, hLpos, hstep_m⟩
    intro y₁ y₂ hr1 hy1 hr2 hy2
    obtain ⟨L₁, p₁, hp₁0, hp₁L, hL₁ev, _, hp₁⟩ := hmin_walk y₁ hr1 hy1
    obtain ⟨L₂, p₂, hp₂0, hp₂L, hL₂ev, _, hp₂⟩ := hmin_walk y₂ hr2 hy2
    have hagree : ∀ t, t ≤ L₁ → t ≤ L₂ → p₁ t = p₂ t := by
      intro t
      induction t with
      | zero => intro _ _; exact hp₁0.trans hp₂0.symm
      | succ t ih =>
        intro ht1 ht2
        have heq := ih (by omega) (by omega)
        rcases Nat.mod_two_eq_zero_or_one t with hm | hm
        · have h1 := (hp₁ t (by omega)).1 hm
          have h2 := (hp₂ t (by omega)).1 hm
          rw [heq] at h1
          exact hM1.eq_of_adj_left h1 h2
        · have h1 := (hp₁ t (by omega)).2 hm
          have h2 := (hp₂ t (by omega)).2 hm
          rw [heq] at h1
          exact hM2.eq_of_adj_left h1 h2
    by_cases hlt1 : L₁ < L₂
    · exfalso
      have h1 := hagree L₁ le_rfl (by omega)
      have hstep := (hp₂ L₁ hlt1).1 hL₁ev
      rw [← h1, hp₁L] at hstep
      exact hy1 (M1.edge_vert hstep)
    · by_cases hlt2 : L₂ < L₁
      · exfalso
        have h2 := hagree L₂ (by omega) le_rfl
        have hstep := (hp₁ L₂ hlt2).1 hL₂ev
        rw [h2, hp₂L] at hstep
        exact hy2 (M1.edge_vert hstep)
      · have hLeq : L₁ = L₂ := by omega
        have h3 := hagree L₁ le_rfl (by omega)
        rw [hp₁L, hLeq, hp₂L] at h3
        exact h3
  have hcovA : (A.filter (fun v => v ∉ M.verts)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨hy₁A, hy₁M⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨hy₂A, hy₂M⟩ := Finset.mem_filter.mp hy₂
    have hr1 : Reach y₁ := by
      by_contra hnr
      have hne : y₁ ≠ x := fun h => hnr (h ▸ Relation.ReflTransGen.refl)
      exact hy₁M (Or.inr ⟨hnr, hA_other y₁ hy₁A hne⟩)
    have hr2 : Reach y₂ := by
      by_contra hnr
      have hne : y₂ ≠ x := fun h => hnr (h ▸ Relation.ReflTransGen.refl)
      exact hy₂M (Or.inr ⟨hnr, hA_other y₂ hy₂A hne⟩)
    exact huniq_miss y₁ y₂ hr1 (fun h => hy₁M (Or.inl ⟨hr1, h⟩)) hr2 (fun h => hy₂M (Or.inl ⟨hr2, h⟩))
  refine ⟨M, hMmatch, hcovT, ?_⟩
  convert hcovA

end E19Agent9Tutte

/-
## Section 3: Linear-Space Identities and Sharpened Theorem C (Potential-Guided Hybrid Peeling + Vizing)
-/

namespace E19Agent9

private lemma pair_unique_block {n : ℕ} {L : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : Finset (Fin n)} (ha : a ∈ L) (hb : b ∈ L)
    {u v : Fin n} (huv : u ≠ v) (hua : u ∈ a) (hva : v ∈ a) (hub : u ∈ b) (hvb : v ∈ b) :
    a = b := by
  by_contra hne
  have hsub : ({u, v} : Finset (Fin n)) ⊆ a ∩ b := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hua, hub⟩
    · exact Finset.mem_inter.mpr ⟨hva, hvb⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    have hc : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
    exact hc ▸ Finset.card_le_card hsub
  have h1 := hlin a ha b hb hne
  omega

private lemma deg_partition {n : ℕ} {L : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin n) :
    ∑ e ∈ L.filter (fun a => v ∈ a), (e.card - 1) = n - 1 := by
  have hdisj : ((L.filter (fun a => v ∈ a)) : Set (Finset (Fin n))).PairwiseDisjoint
      (fun e => e.erase v) := by
    intro e₁ he₁ e₂ he₂ hne
    show Disjoint (e₁.erase v) (e₂.erase v)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨hwne, hwe₁⟩ := Finset.mem_erase.mp hw₁
    obtain ⟨_, hwe₂⟩ := Finset.mem_erase.mp hw₂
    obtain ⟨he₁L, hve₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂L, hve₂⟩ := Finset.mem_filter.mp he₂
    exact hne (pair_unique_block hlin he₁L he₂L hwne hwe₁ hve₁ hwe₂ hve₂)
  have hunion : (L.filter (fun a => v ∈ a)).biUnion (fun e => e.erase v) = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hwne, _⟩; exact hwne
    · intro hwne
      obtain ⟨e, heL, hve, hwe⟩ := hcov v w hwne.symm
      exact ⟨e, ⟨heL, hve⟩, hwne, hwe⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
  rw [← hcard]
  refine Finset.sum_congr rfl fun e he => ?_
  exact (Finset.card_erase_of_mem (Finset.mem_filter.mp he).2).symm

private lemma deg2_add_large {n : ℕ} {L : Finset (Finset (Fin n))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin n) :
    ((L.filter (fun a => a.card = 2)).filter (fun e => v ∈ e)).card +
      ∑ a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a), (a.card - 1) = n - 1 := by
  let S := L.filter (fun a => v ∈ a)
  let S2 := (L.filter (fun a => a.card = 2)).filter (fun e => v ∈ e)
  let S3 := (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a)
  have hdisj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro a ha2 ha3
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).2
    have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha3).1).2
    omega
  have hunion : S2 ∪ S3 = S := by
    ext a
    simp only [S, S2, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨⟨haL, _⟩, hva⟩ | ⟨⟨haL, _⟩, hva⟩) <;> exact ⟨haL, hva⟩
    · rintro ⟨haL, hva⟩
      have hge := hsize a haL
      by_cases h2 : a.card = 2
      · exact Or.inl ⟨⟨haL, h2⟩, hva⟩
      · exact Or.inr ⟨⟨haL, by omega⟩, hva⟩
  have hpart := deg_partition hlin hcov v
  change ∑ e ∈ S, (e.card - 1) = n - 1 at hpart
  rw [← hunion, Finset.sum_union hdisj] at hpart
  have hS2 : ∑ e ∈ S2, (e.card - 1) = S2.card := by
    calc ∑ e ∈ S2, (e.card - 1) = ∑ _e ∈ S2, 1 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          omega
      _ = S2.card := by simp
  rw [hS2] at hpart
  exact hpart

private lemma deg2_add_two_t_le {n : ℕ} {L : Finset (Finset (Fin n))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin n) :
    ((L.filter (fun a => a.card = 2)).filter (fun e => v ∈ e)).card +
      2 * ((L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a)).card ≤ n - 1 := by
  have hpart := deg2_add_large hsize hlin hcov v
  have hge : 2 * ((L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a)).card ≤
      ∑ a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a), (a.card - 1) := by
    calc 2 * ((L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a)).card
        = ∑ _a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a), 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => v ∈ a), (a.card - 1) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          omega
  omega

/-- Sublinear slack lemma: if `m = |L3| ≥ 2`, `1 ≤ K`, and either `m ≤ K * (2 * K + 1)` or
`∀ v, t(v) ≤ K`, then outside any block `B ∈ L3`, `∑_{v ∉ B} min(t(v), K) ≥ m`. -/
private lemma sum_min_t_ge_m {n : ℕ} {L3 : Finset (Finset (Fin n))}
    (h3 : ∀ a ∈ L3, 3 ≤ a.card)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hm2 : 2 ≤ L3.card)
    (K : ℕ) (hK1 : 1 ≤ K)
    (hK : L3.card ≤ K * (2 * K + 1) ∨ ∀ v : Fin n, (L3.filter (fun a => v ∈ a)).card ≤ K)
    {B : Finset (Fin n)} (hB : B ∈ L3) :
    L3.card ≤ ∑ v ∈ (Finset.univ \ B), min ((L3.filter (fun a => v ∈ a)).card) K := by
  let U : Finset (Fin n) := Finset.univ \ B
  let R : Finset (Finset (Fin n)) := L3.erase B
  have hRcard : R.card = L3.card - 1 := Finset.card_erase_of_mem hB
  let t : Fin n → ℕ := fun v => (L3.filter (fun a => v ∈ a)).card
  have ht_eq_R : ∀ v ∈ U, t v = (R.filter (fun a => v ∈ a)).card := by
    intro v hv
    have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
    dsimp only [t, R]
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨haL, hva⟩; exact ⟨⟨fun h => hvB (h ▸ hva), haL⟩, hva⟩
    · rintro ⟨⟨_, haL⟩, hva⟩; exact ⟨haL, hva⟩
  have hAU_ge2 : ∀ A ∈ R, 2 ≤ (A ∩ U).card := by
    intro A hA
    obtain ⟨hne, hAL⟩ := Finset.mem_erase.mp hA
    have hA3 := h3 A hAL
    have hAB := hlin A hAL B hB hne
    have hsplit : (A ∩ U).card + (A ∩ B).card = A.card := by
      have hd : Disjoint (A ∩ U) (A ∩ B) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2 (Finset.mem_inter.mp hx2).2
      have hu : (A ∩ U) ∪ (A ∩ B) = A := by
        ext x; simp only [U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      rw [← Finset.card_union_of_disjoint hd, hu]
    omega
  have hsum_t_S : ∀ S ⊆ U, ∑ v ∈ S, t v = ∑ A ∈ R, (A ∩ S).card := by
    intro S hSU
    calc ∑ v ∈ S, t v = ∑ v ∈ S, (R.filter (fun A => v ∈ A)).card :=
          Finset.sum_congr rfl fun v hv => ht_eq_R v (hSU hv)
      _ = ∑ v ∈ S, ∑ A ∈ R, (if v ∈ A then 1 else 0) :=
          Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
      _ = ∑ A ∈ R, ∑ v ∈ S, (if v ∈ A then 1 else 0) := Finset.sum_comm
      _ = ∑ A ∈ R, (A ∩ S).card := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.card_filter]
          congr 1; ext v; simp [Finset.mem_inter, and_comm]
  rcases hK with hKm | hKdeg
  · let H : Finset (Fin n) := U.filter (fun v => K ≤ t v)
    let L_set : Finset (Fin n) := U.filter (fun v => ¬ (K ≤ t v))
    have hHL_disj : Disjoint H L_set := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hHL_union : H ∪ L_set = U := by
      ext v; simp only [H, L_set, Finset.mem_union, Finset.mem_filter]; tauto
    have hsplit_sum : ∑ v ∈ U, min (t v) K = H.card * K + ∑ v ∈ L_set, t v := by
      rw [← hHL_union, Finset.sum_union hHL_disj]
      have h1 : ∑ v ∈ H, min (t v) K = H.card * K := by
        calc ∑ v ∈ H, min (t v) K = ∑ _v ∈ H, K :=
              Finset.sum_congr rfl fun v hv => Nat.min_eq_right (Finset.mem_filter.mp hv).2
          _ = H.card * K := by simp
      have h2 : ∑ v ∈ L_set, min (t v) K = ∑ v ∈ L_set, t v :=
        Finset.sum_congr rfl fun v hv => Nat.min_eq_left (by have := (Finset.mem_filter.mp hv).2; omega)
      rw [h1, h2]
    rw [hsplit_sum]
    by_cases hHbig : 2 * K + 1 ≤ H.card
    · have : K * (2 * K + 1) ≤ H.card * K := by
        rw [mul_comm K (2 * K + 1)]; exact Nat.mul_le_mul_right K hHbig
      omega
    · by_cases hH0 : H.card = 0
      · have hHL_eq : L_set = U := by
          have hHe : H = ∅ := Finset.card_eq_zero.mp hH0
          rw [hHe, Finset.empty_union] at hHL_union; exact hHL_union
        rw [hH0, zero_mul, zero_add, hHL_eq, hsum_t_S U (Finset.Subset.refl U)]
        have hge : 2 * R.card ≤ ∑ A ∈ R, (A ∩ U).card := by
          calc 2 * R.card = ∑ _A ∈ R, 2 := by simp [mul_comm]
            _ ≤ ∑ A ∈ R, (A ∩ U).card := Finset.sum_le_sum hAU_ge2
        omega
      · let R2 := R.filter (fun A => 2 ≤ (A ∩ H).card)
        let R1 := R.filter (fun A => ¬ (2 ≤ (A ∩ H).card))
        have hR12_card : R2.card + R1.card = R.card := by
          have hd : Disjoint R2 R1 := by
            rw [Finset.disjoint_left]; intro A h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hu : R2 ∪ R1 = R := by
            ext A; simp only [R2, R1, Finset.mem_union, Finset.mem_filter]; tauto
          rw [← Finset.card_union_of_disjoint hd, hu]
        -- Bound R2.card ≤ H.card.choose 2 via injective map into H.powersetCard 2
        have hR2_le : R2.card ≤ H.card.choose 2 := by
          have hex : ∀ A ∈ R2, ∃ p ∈ H.powersetCard 2, p ⊆ A := by
            intro A hA
            have h2 := (Finset.mem_filter.mp hA).2
            obtain ⟨p, hpsub, hpcard⟩ := Finset.exists_subset_card_eq h2
            refine ⟨p, Finset.mem_powersetCard.mpr ⟨hpsub.trans Finset.inter_subset_right, hpcard⟩,
              hpsub.trans Finset.inter_subset_left⟩
          let pick : Finset (Fin n) → Finset (Fin n) := fun A =>
            if h : A ∈ R2 then (hex A h).choose else ∅
          have hmaps : Set.MapsTo pick (R2 : Set (Finset (Fin n))) (H.powersetCard 2 : Set (Finset (Fin n))) := by
            intro A hA
            have hA' : A ∈ R2 := hA
            show pick A ∈ H.powersetCard 2
            dsimp only [pick]; rw [dif_pos hA']
            exact (hex A hA').choose_spec.1
          have hinj : Set.InjOn pick (R2 : Set (Finset (Fin n))) := by
            intro A₁ hA₁ A₂ hA₂ heq
            have hA₁' : A₁ ∈ R2 := hA₁
            have hA₂' : A₂ ∈ R2 := hA₂
            dsimp only [pick] at heq
            rw [dif_pos hA₁', dif_pos hA₂'] at heq
            set p₁ := (hex A₁ hA₁').choose
            have hp1_card : p₁.card = 2 := (Finset.mem_powersetCard.mp (hex A₁ hA₁').choose_spec.1).2
            have hp1_A1 : p₁ ⊆ A₁ := (hex A₁ hA₁').choose_spec.2
            have hp1_A2 : p₁ ⊆ A₂ := heq ▸ (hex A₂ hA₂').choose_spec.2
            have hp_inter : p₁ ⊆ A₁ ∩ A₂ := Finset.subset_inter hp1_A1 hp1_A2
            have h2le : 2 ≤ (A₁ ∩ A₂).card := hp1_card ▸ Finset.card_le_card hp_inter
            by_contra hne
            have h1 := hlin A₁ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA₁').1)
              A₂ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA₂').1) hne
            omega
          calc R2.card ≤ (H.powersetCard 2).card := Finset.card_le_card_of_injOn pick hmaps hinj
            _ = H.card.choose 2 := Finset.card_powersetCard 2 H
        have h2R2 : 2 * R2.card ≤ H.card * (H.card - 1) := by
          have hch := Nat.choose_two_right H.card
          have hdvd : 2 ∣ H.card * (H.card - 1) := Nat.even_mul_pred_self H.card |>.two_dvd
          have h2c : 2 * H.card.choose 2 = H.card * (H.card - 1) := by
            rw [hch]; exact Nat.mul_div_cancel' hdvd
          omega
        -- Lower bound ∑_{v ∈ L_set} t v ≥ R1.card
        have hL_ge_R1 : R1.card ≤ ∑ v ∈ L_set, t v := by
          rw [hsum_t_S L_set (Finset.filter_subset _ _)]
          calc R1.card = ∑ _A ∈ R1, 1 := by simp
            _ ≤ ∑ A ∈ R1, (A ∩ L_set).card := by
                refine Finset.sum_le_sum fun A hA => ?_
                have hAR : A ∈ R := (Finset.mem_filter.mp hA).1
                have hAH1 : (A ∩ H).card ≤ 1 := by have := (Finset.mem_filter.mp hA).2; omega
                have hAU2 := hAU_ge2 A hAR
                have hsplitA : (A ∩ H).card + (A ∩ L_set).card = (A ∩ U).card := by
                  have hd : Disjoint (A ∩ H) (A ∩ L_set) :=
                    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hHL_disj
                  have hu : (A ∩ H) ∪ (A ∩ L_set) = A ∩ U := by
                    rw [← Finset.inter_union_distrib_left, hHL_union]
                  rw [← Finset.card_union_of_disjoint hd, hu]
                omega
            _ ≤ ∑ A ∈ R, (A ∩ L_set).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        -- Concave quadratic: for 1 ≤ h ≤ 2K, 2*K ≤ h*(2*K + 1 - h)
        have hquad : 2 * K + H.card * (H.card - 1) ≤ 2 * (H.card * K) := by
          set h := H.card
          have hpos : 0 ≤ (h - 1) * (2 * K - h) := Nat.zero_le _
          have hexp : (h - 1) * (2 * K - h) + 2 * K + h * (h - 1) = 2 * (h * K) := by
            have hh1 : 1 ≤ h := by omega
            have hh2 : h ≤ 2 * K := by omega
            zify [hh1, hh2]
            ring
          omega
        omega
  · have hall : ∑ v ∈ U, min (t v) K = ∑ v ∈ U, t v :=
      Finset.sum_congr rfl fun v _ => Nat.min_eq_left (hKdeg v)
    rw [hall, hsum_t_S U (Finset.Subset.refl U)]
    have hge : 2 * R.card ≤ ∑ A ∈ R, (A ∩ U).card := by
      calc 2 * R.card = ∑ _A ∈ R, 2 := by simp [mul_comm]
        _ ≤ ∑ A ∈ R, (A ∩ U).card := Finset.sum_le_sum hAU_ge2
    omega

set_option maxHeartbeats 600000 in
/-- **Theorem C-Sharp-2 (Potential-Guided Hybrid Peeling + Vizing, Zero `Δ_3` Dependence up to `2n/5` for Triples)**:
For any complete linear space `(Fin n, L)` with `2 ≤ |L3|`, upper block-size bound `bmax ≥ 3`,
and slack threshold `K ≥ 1` (`|L3| ≤ K * (2 * K + 1)` or `Δ(L3) ≤ K`), if for every `b ∈ L3`:
1. `2 * |L3| + 2 * K ≤ n - |b| + 1`, and
2. EITHER `(3 * bmax - 4) * (|L3| - 1) < (bmax - 1) * (n - |b|)` (completely unrestricted `Δ_3` and
   block intersections — reaching `5 * |L3| ≤ 2 * n - 2` for triples and strictly beating `n/3` for
   every `bmax ≥ 3`!),
   OR `∀ v ∉ b, 2 * |L3| + ∑_{a ∈ L3, v ∈ a} (|a| - 1) ≤ n - |b| + 1`,
then `L` admits a proper `n`-coloring (extending 1-block-per-color on `L3`). -/
private theorem color_of_theorem_c (n : ℕ) (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hm2 : 2 ≤ (L.filter (fun a => 3 ≤ a.card)).card)
    (K bmax : ℕ) (hK1 : 1 ≤ K) (hbmax3 : 3 ≤ bmax)
    (hbmax : ∀ a ∈ L, 3 ≤ a.card → a.card ≤ bmax)
    (hK : (L.filter (fun a => 3 ≤ a.card)).card ≤ K * (2 * K + 1) ∨
      ∀ v : Fin n, (L.filter (fun a => 3 ≤ a.card ∧ v ∈ a)).card ≤ K)
    (hC1 : ∀ b ∈ L, 3 ≤ b.card → 2 * (L.filter (fun a => 3 ≤ a.card)).card + 2 * K ≤ n - b.card + 1)
    (hC2 : ∀ b ∈ L, 3 ≤ b.card →
      (3 * bmax - 4) * ((L.filter (fun a => 3 ≤ a.card)).card - 1) < (bmax - 1) * (n - b.card) ∨
      ∀ v : Fin n, v ∉ b →
        2 * (L.filter (fun a => 3 ≤ a.card)).card +
          ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ v ∈ a), (a.card - 1) ≤ n - b.card + 1) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter (fun a => 3 ≤ a.card)
  let L2 := L.filter (fun a => a.card = 2)
  set m := L3.card
  have hL3_sub : L3 ⊆ L := Finset.filter_subset _ _
  have hL3_3 : ∀ a ∈ L3, 3 ≤ a.card := fun a ha => (Finset.mem_filter.mp ha).2
  have hL3_lin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hlin a (hL3_sub ha) b (hL3_sub hb)
  have hL2_2 : ∀ e ∈ L2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have h2m_lt : 2 * m + 4 ≤ n := by
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < L3.card)
    obtain ⟨hb₀L, hb₀3⟩ := Finset.mem_filter.mp hb₀
    have h1 := hC1 b₀ hb₀L hb₀3
    have hb₀_le : b₀.card ≤ n := by
      calc b₀.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    omega
  have hm_lt_n : m < n := by omega
  let eL3 : L3 ≃ Fin m := L3.equivFin
  let B : Fin m → Finset (Fin n) := fun i => (eL3.symm i).1
  have hB_mem : ∀ i : Fin m, B i ∈ L3 := fun i => (eL3.symm i).2
  have hB_inj : Function.Injective B := fun i j hij => eL3.symm.injective (Subtype.ext hij)
  let t : Fin n → ℕ := fun v => (L3.filter (fun a => v ∈ a)).card
  have hK' : m ≤ K * (2 * K + 1) ∨ ∀ v : Fin n, t v ≤ K := by
    rcases hK with h | h
    · exact Or.inl h
    · right; intro v
      convert h v using 2; ext a; simp [L3, and_assoc]
  let r_rem : ℕ → Fin n → ℕ := fun k v =>
    (Finset.univ.filter (fun i : Fin m => k ≤ i.val ∧ v ∈ B i)).card
  have hr0 : ∀ v : Fin n, r_rem 0 v = t v := by
    intro v
    dsimp only [r_rem, t]
    refine Finset.card_bij (fun i _ => B i) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨hB_mem i, (Finset.mem_filter.mp hi).2.2⟩
    · intro i₁ _ i₂ _ h; exact hB_inj h
    · intro a ha
      obtain ⟨ha3, hva⟩ := Finset.mem_filter.mp ha
      refine ⟨eL3 ⟨a, ha3⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, ?_⟩, ?_⟩
      · show v ∈ (eL3.symm (eL3 ⟨a, ha3⟩)).1; simpa using hva
      · show (eL3.symm (eL3 ⟨a, ha3⟩)).1 = a; simp
  have hrm : ∀ v : Fin n, r_rem m v = 0 := by
    intro v
    dsimp only [r_rem]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h; omega
  have hr_step : ∀ (k : ℕ) (hk : k < m) (v : Fin n),
      r_rem k v = r_rem (k + 1) v + (if v ∈ B ⟨k, hk⟩ then 1 else 0) := by
    intro k hk v
    dsimp only [r_rem]
    let S1 := Finset.univ.filter (fun i : Fin m => k + 1 ≤ i.val ∧ v ∈ B i)
    let S0 := Finset.univ.filter (fun i : Fin m => k ≤ i.val ∧ v ∈ B i)
    by_cases hv : v ∈ B ⟨k, hk⟩
    · rw [if_pos hv]
      have hnot : (⟨k, hk⟩ : Fin m) ∉ S1 := by simp [S1]
      have heq : S0 = insert ⟨k, hk⟩ S1 := by
        ext i; simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hik, hvi⟩
          by_cases hkeq : i.val = k
          · exact Or.inl hkeq
          · exact Or.inr ⟨by omega, hvi⟩
        · rintro (hkeq | ⟨hik, hvi⟩)
          · refine ⟨by omega, ?_⟩
            convert hv using 1; congr 1; exact Fin.ext hkeq
          · exact ⟨by omega, hvi⟩
      change S0.card = S1.card + 1
      rw [heq, Finset.card_insert_of_notMem hnot, add_comm]
    · rw [if_neg hv, add_zero]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hik, hvi⟩
        refine ⟨?_, hvi⟩
        by_contra hlt
        have hkeq : i = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        exact hv (hkeq ▸ hvi)
      · rintro ⟨hik, hvi⟩; exact ⟨by omega, hvi⟩
  have hr_le_rem : ∀ (k : ℕ) (hk : k < m) (v : Fin n), v ∉ B ⟨k, hk⟩ → r_rem k v ≤ m - 1 - k := by
    intro k hk v hv
    have hsub : Finset.univ.filter (fun i : Fin m => k ≤ i.val ∧ v ∈ B i) ⊆
        Finset.univ.filter (fun i : Fin m => k + 1 ≤ i.val) := by
      intro i hi
      obtain ⟨_, hik, hvi⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt
      exact hv ((Fin.ext (by dsimp only; omega) : i = ⟨k, hk⟩) ▸ hvi)
    have hcard_tail : (Finset.univ.filter (fun i : Fin m => k + 1 ≤ i.val)).card = m - 1 - k := by
      have hbij : (Finset.univ.filter (fun i : Fin m => k + 1 ≤ i.val)).card =
          (Finset.Ico (k + 1) m).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hx
          exact ⟨⟨x, hx2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard_tail)
  -- Main m-step potential peeling induction
  have hind : ∀ (k : ℕ) (hkm : k ≤ m),
      ∃ (E : Finset (Finset (Fin n))) (N : Fin k → Finset (Finset (Fin n))),
        E ⊆ L2 ∧
        (∀ i : Fin k, N i ⊆ L2) ∧
        (∀ i : Fin k, ∀ e ∈ N i, Disjoint e (B ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩)) ∧
        (∀ i : Fin k, ∀ e₁ ∈ N i, ∀ e₂ ∈ N i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ e ∈ L2, e ∈ E ∨ ∃ i : Fin k, e ∈ N i) ∧
        (∀ v : Fin n, (E.filter (fun e => v ∈ e)).card + r_rem k v ≤ n - 1 - k) ∧
        (∀ v : Fin n, (L2.filter (fun e => v ∈ e)).card ≤ (E.filter (fun e => v ∈ e)).card + k) ∧
        (∑ v : Fin n, (min (t v) K - min ((n - 1 - k) - ((E.filter (fun e => v ∈ e)).card + r_rem k v)) K)) ≤ k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨L2, Fin.elim0, Finset.Subset.refl _, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun e he => Or.inl he, ?_, ?_, ?_⟩
      · intro v
        rw [hr0 v, Nat.sub_zero]
        have h2t := deg2_add_two_t_le hsize hlin hcov v
        change (L2.filter (fun e => v ∈ e)).card + 2 * t v ≤ n - 1 at h2t
        omega
      · intro v; omega
      · refine le_of_eq (Finset.sum_eq_zero fun v _ => ?_)
        rw [hr0 v, Nat.sub_zero]
        have h2t := deg2_add_two_t_le hsize hlin hcov v
        change (L2.filter (fun e => v ∈ e)).card + 2 * t v ≤ n - 1 at h2t
        have hge : t v ≤ (n - 1) - ((L2.filter (fun e => v ∈ e)).card + t v) := by omega
        have hmle : min (t v) K ≤ min ((n - 1) - ((L2.filter (fun e => v ∈ e)).card + t v)) K :=
          min_le_min_right K hge
        omega
    | succ k ih =>
      intro hk_le
      have hk : k < m := by omega
      obtain ⟨E, N, hEL2, hNL2, hNdisjB, hNmatch, hcovE, hPhi, hd0_le, hbudget⟩ := ih (by omega)
      let Bk := B ⟨k, hk⟩
      have hBk_mem : Bk ∈ L3 := hB_mem ⟨k, hk⟩
      have hBkL : Bk ∈ L := hL3_sub hBk_mem
      have hBk3 : 3 ≤ Bk.card := hL3_3 Bk hBk_mem
      let V := {v : Fin n // v ∉ Bk}
      have hV_card : Fintype.card V = n - Bk.card := by
        have h1 : Fintype.card V = (Finset.univ \ Bk).card := by
          rw [Fintype.card_subtype]
          congr 1; ext v; simp
        rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      let G : SimpleGraph V := {
        Adj := fun u w => ({u.1, w.1} : Finset (Fin n)) ∈ E
        symm := ⟨fun u w h => by rwa [Finset.pair_comm]⟩
        loopless := ⟨fun u h => by
          have h2 := hL2_2 _ (hEL2 h)
          simp at h2⟩
      }
      have hG_deg_rel : ∀ u : V,
          Fintype.card V + (E.filter (fun e => u.1 ∈ e)).card ≤ G.degree u + n := by
        intro u
        have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
        have hnpos : 1 ≤ n := by have := u.1.isLt; omega
        let nonU : Finset V := (Finset.univ.erase u).filter (fun w => ¬ G.Adj u w)
        let nbrU : Finset V := G.neighborFinset u
        have hdisjU : Disjoint nbrU nonU := by
          rw [Finset.disjoint_left]; intro w h1 h2
          rw [SimpleGraph.mem_neighborFinset] at h1
          exact (Finset.mem_filter.mp h2).2 h1
        have hunionU : nbrU ∪ nonU = Finset.univ.erase u := by
          ext w; simp only [nbrU, nonU, Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro (h | ⟨hne, _⟩)
            · exact (G.ne_of_adj h).symm
            · exact hne
          · intro hne; by_cases ha : G.Adj u w <;> tauto
        have hcardU : G.degree u + nonU.card = Fintype.card V - 1 := by
          have h1 := congrArg Finset.card hunionU
          rw [Finset.card_union_of_disjoint hdisjU, SimpleGraph.card_neighborFinset_eq_degree,
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
          exact h1
        let nonV : Finset (Fin n) := (Finset.univ.erase u.1).filter (fun w => ({u.1, w} : Finset (Fin n)) ∉ E)
        let nbrV : Finset (Fin n) := (Finset.univ.erase u.1).filter (fun w => ({u.1, w} : Finset (Fin n)) ∈ E)
        have hnonU_le : nonU.card ≤ nonV.card := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro w hw
            obtain ⟨hwne, hna⟩ := Finset.mem_filter.mp hw
            have hne1 : w.1 ≠ u.1 := fun heq => (Finset.mem_erase.mp hwne).1 (Subtype.ext heq)
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩, hna⟩
          · intro w₁ _ w₂ _ h; exact Subtype.ext h
        have hcardV : nbrV.card + nonV.card = n - 1 := by
          have hd : Disjoint nbrV nonV := by
            rw [Finset.disjoint_left]; intro w h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hu : nbrV ∪ nonV = Finset.univ.erase u.1 := by
            ext w; simp only [nbrV, nonV, Finset.mem_union, Finset.mem_filter]; tauto
          have h1 := congrArg Finset.card hu
          rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem (Finset.mem_univ u.1),
            Finset.card_univ, Fintype.card_fin] at h1
          exact h1
        have hnbrV_eq : nbrV.card = (E.filter (fun e => u.1 ∈ e)).card := by
          refine Finset.card_bij (fun w _ => ({u.1, w} : Finset (Fin n))) ?_ ?_ ?_
          · intro w hw
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, by simp⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            have hne1 : w₁ ≠ u.1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hw₁).1).1
            have hmem : w₁ ∈ ({u.1, w₂} : Finset (Fin n)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact (hne1 h).elim
            · exact h
          · intro e he
            obtain ⟨heE, hue⟩ := Finset.mem_filter.mp he
            obtain ⟨x, y, hxy, hexy⟩ := Finset.card_eq_two.mp (hL2_2 e (hEL2 heE))
            have hx : u.1 = x ∨ u.1 = y := by simpa [hexy] using hue
            rcases hx with rfl | rfl
            · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩, hexy ▸ heE⟩, hexy.symm⟩
            · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩, by rw [Finset.pair_comm]; exact hexy ▸ heE⟩, by rw [Finset.pair_comm]; exact hexy.symm⟩
        omega
      let σ : Fin n → ℕ := fun v => (n - 1 - k) - ((E.filter (fun e => v ∈ e)).card + r_rem k v)
      let T : Finset V := Finset.univ.filter (fun u => σ u.1 = 0)
      let A : Finset V := Finset.univ.filter (fun u => σ u.1 ≤ K)
      have hTA : T ⊆ A := by
        intro u hu; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have := (Finset.mem_filter.mp hu).2; omega
      have hdeg_T : ∀ u ∈ T, Fintype.card V ≤ G.degree u + m := by
        intro u hu
        have hσ0 : σ u.1 = 0 := (Finset.mem_filter.mp hu).2
        dsimp only [σ] at hσ0
        have hPhi_u := hPhi u.1
        have hrem_u := hr_le_rem k hk u.1 u.2
        have hrel := hG_deg_rel u
        omega
      have hdeg_A : ∀ u ∈ A, Fintype.card V ≤ G.degree u + (m + K) := by
        intro u hu
        have hσK : σ u.1 ≤ K := (Finset.mem_filter.mp hu).2
        dsimp only [σ] at hσK
        have hPhi_u := hPhi u.1
        have hrem_u := hr_le_rem k hk u.1 u.2
        have hrel := hG_deg_rel u
        omega
      have hdeg_any : ∀ u : V,
          Fintype.card V ≤ G.degree u + m + ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ u.1 ∈ a), (a.card - 1) := by
        intro u
        have hrel := hG_deg_rel u
        have hd0 := hd0_le u.1
        dsimp only [L2] at hd0
        have hpart := deg2_add_large hsize hlin hcov u.1
        have hsum_eq : ∑ a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => u.1 ∈ a), (a.card - 1) =
            ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ u.1 ∈ a), (a.card - 1) := by
          congr 1; ext a; simp [and_assoc]
        rw [hsum_eq] at hpart
        omega
      have hC1_Bk : 2 * (m + K) ≤ Fintype.card V + 1 := by
        rw [hV_card]; have := hC1 Bk hBkL hBk3; omega
      -- Step 1: Matching M2 leaving ≤ 1 vertex of A uncovered
      have hM2_ex : ∃ M2 : G.Subgraph, M2.IsMatching ∧ (A.filter (fun u => u ∉ M2.verts)).card ≤ 1 := by
        refine E19Agent9Tutte.tutte_cover_with_deficiency G A 1 fun S => ?_
        exact (E19Agent9Tutte.tutte_quad_bound G A (m + K) S (fun u hu => by convert hdeg_A u hu)).1 hC1_Bk
      obtain ⟨M2, hM2, hcovA2⟩ := hM2_ex
      -- Step 2: Matching M1 covering ALL of T (d = 0)
      have hM1_ex : ∃ M1 : G.Subgraph, M1.IsMatching ∧ (T.filter (fun u => u ∉ M1.verts)).card ≤ 0 := by
        refine E19Agent9Tutte.tutte_cover_with_deficiency G T 0 fun S => ?_
        by_cases hSne : S.Nonempty
        · have h2m : 2 * m ≤ Fintype.card V := by omega
          exact (E19Agent9Tutte.tutte_quad_bound G T m S (fun u hu => by convert hdeg_T u hu)).2 hSne h2m
        · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
          rw [hS0, Finset.card_empty, add_zero]
          let GS0 := ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).coe
          have hlift_walk : ∀ (a b : V), G.Reachable a b →
              ∀ (a' b' : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).verts),
                a'.1 = a → b'.1 = b → GS0.Reachable a' b' := by
            intro a b ⟨walk⟩
            induction walk with
            | nil =>
              intro a' b' ha' hb'
              have : a' = b' := Subtype.ext (ha'.trans hb'.symm)
              subst this; exact SimpleGraph.Reachable.refl _
            | @cons a b c' hab _ ihw =>
              intro a' b' ha' hb'
              let m' : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).verts :=
                ⟨b, ⟨trivial, by simp⟩⟩
              have hstep : GS0.Adj a' m' :=
                SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                  ⟨by simp, by simp, by simp, by simp, ha'.symm ▸ hab⟩)
              exact (SimpleGraph.Adj.reachable hstep).trans (ihw m' b' rfl hb')
          have hempty : ({c ∈ GS0.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T} : Set _).ncard = 0 := by
            rw [Set.ncard_eq_zero (Set.toFinite _)]
            ext c
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hodd hcT
            obtain ⟨x0, hx0⟩ := c.nonempty_supp
            have hx0T : x0.1 ∈ T := hcT x0 hx0
            let cVerts : Finset V := Finset.univ.filter (fun u =>
              (⟨u, ⟨trivial, by simp⟩⟩ : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).verts) ∈ c.supp)
            have hcVerts_in_T : ∀ u ∈ cVerts, u ∈ T := fun u hu => hcT _ (Finset.mem_filter.mp hu).2
            -- If every u : V is in cVerts, then all V ⊆ T, contradicting sum_min_t_ge_m + hbudget!
            have hnot_all : ¬ ∀ u : V, u ∈ cVerts := by
              intro hall
              have hslack_ge : m ≤ ∑ v ∈ (Finset.univ \ Bk), min (t v) K :=
                sum_min_t_ge_m hL3_3 hL3_lin hm2 K hK1 hK' hBk_mem
              have hsum_le : ∑ v ∈ (Finset.univ \ Bk), min (t v) K ≤ k := by
                calc ∑ v ∈ (Finset.univ \ Bk), min (t v) K
                    = ∑ v ∈ (Finset.univ \ Bk), (min (t v) K - min (σ v) K) := by
                        refine Finset.sum_congr rfl fun v hv => ?_
                        have hvBk : v ∉ Bk := (Finset.mem_sdiff.mp hv).2
                        have hvT : (⟨v, hvBk⟩ : V) ∈ T := hcVerts_in_T ⟨v, hvBk⟩ (hall ⟨v, hvBk⟩)
                        have hσ0 : σ v = 0 := (Finset.mem_filter.mp hvT).2
                        simp [hσ0]
                  _ ≤ ∑ v : Fin n, (min (t v) K - min (σ v) K) :=
                        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                  _ ≤ k := hbudget
              omega
            push Not at hnot_all
            obtain ⟨v0, hv0_not⟩ := hnot_all
            have hv0_nadj : ∀ u ∈ cVerts, ¬ G.Adj v0 u := by
              intro u hu hadj
              have hu_supp := (Finset.mem_filter.mp hu).2
              have hreach : GS0.Reachable ⟨v0, ⟨trivial, by simp⟩⟩ ⟨u, ⟨trivial, by simp⟩⟩ :=
                hlift_walk v0 u (SimpleGraph.Adj.reachable hadj) _ _ rfl rfl
              have hv0_supp : (⟨v0, ⟨trivial, by simp⟩⟩ : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).verts) ∈ c.supp := by
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu_supp ⊢
                exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).trans hu_supp
              exact hv0_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_supp⟩)
            have hx0_in : x0.1 ∈ cVerts := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have heq : (⟨x0.1, ⟨trivial, by simp⟩⟩ : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).verts) = x0 :=
                Subtype.ext rfl
              rw [heq]; exact hx0
            have hnbr_sub : insert x0.1 (G.neighborFinset x0.1) ⊆ cVerts := by
              intro w hw
              rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hw
              rcases hw with rfl | hadj
              · exact hx0_in
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have hreach := hlift_walk x0.1 w (SimpleGraph.Adj.reachable hadj) x0 ⟨w, ⟨trivial, by simp⟩⟩ rfl rfl
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx0 ⊢
                exact (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans hx0
            have hcVerts_lb : Fintype.card V - m + 1 ≤ cVerts.card := by
              have h1 := Finset.card_le_card hnbr_sub
              rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x0.1),
                SimpleGraph.card_neighborFinset_eq_degree] at h1
              have hdu0 := hdeg_T x0.1 hx0T
              omega
            rcases hC2 Bk hBkL hBk3 with h3m | hdeg_sum
            · -- Branch 1 (Zero Δ_3 dependence, Theorem C-Sharp-2!): (3*bmax - 4)*(m - 1) < (bmax - 1)*(n - |Bk|)
              -- Key Wave 2 identity: ((L2 \ E).filter (v0.1 ∈ ·)).card + t v0.1 ≤ m - 1!
              have hdeg_rem_add_t : ((L2 \ E).filter (fun e => v0.1 ∈ e)).card + t v0.1 ≤ m - 1 := by
                -- Map each e ∈ (L2 \ E).filter (v0.1 ∈ ·) injectively to i : Fin k with e ∈ N i (where v0.1 ∉ B i)!
                have hex_i : ∀ e ∈ (L2 \ E).filter (fun e => v0.1 ∈ e),
                    ∃ i : Fin k, e ∈ N i ∧ v0.1 ∉ B ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩ := by
                  intro e he
                  obtain ⟨heSD, hv0e⟩ := Finset.mem_filter.mp he
                  obtain ⟨heL2, heNotE⟩ := Finset.mem_sdiff.mp heSD
                  obtain ⟨i, hiN⟩ := (hcovE e heL2).resolve_left heNotE
                  exact ⟨i, hiN, fun hB => Finset.disjoint_left.mp (hNdisjB i e hiN) hv0e hB⟩
                let pickI : Finset (Fin n) → Fin m := fun e =>
                  if h : e ∈ (L2 \ E).filter (fun e => v0.1 ∈ e) then
                    ⟨(hex_i e h).choose.val, lt_of_lt_of_le (hex_i e h).choose.isLt (by omega)⟩
                  else ⟨k, hk⟩
                let notB_lt : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.val < k ∧ v0.1 ∉ B i)
                have hrem_le_notB : ((L2 \ E).filter (fun e => v0.1 ∈ e)).card ≤ notB_lt.card := by
                  refine Finset.card_le_card_of_injOn pickI ?_ ?_
                  · intro e he
                    have he' : e ∈ (L2 \ E).filter (fun e => v0.1 ∈ e) := he
                    show pickI e ∈ notB_lt
                    dsimp only [pickI]; rw [dif_pos he']
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex_i e he').choose.isLt, (hex_i e he').choose_spec.2⟩
                  · intro e₁ he₁ e₂ he₂ heq
                    have he₁' : e₁ ∈ (L2 \ E).filter (fun e => v0.1 ∈ e) := he₁
                    have he₂' : e₂ ∈ (L2 \ E).filter (fun e => v0.1 ∈ e) := he₂
                    dsimp only [pickI] at heq; rw [dif_pos he₁', dif_pos he₂'] at heq
                    have hi_eq : (hex_i e₁ he₁').choose = (hex_i e₂ he₂').choose := Fin.ext (Fin.mk.inj heq)
                    have h1N := (hex_i e₁ he₁').choose_spec.1
                    have h2N := hi_eq ▸ (hex_i e₂ he₂').choose_spec.1
                    by_contra hne
                    exact Finset.disjoint_left.mp (hNmatch _ e₁ h1N e₂ h2N hne)
                      (Finset.mem_filter.mp he₁').2 (Finset.mem_filter.mp he₂').2
                let inB : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => v0.1 ∈ B i)
                have ht_eq_inB : t v0.1 = inB.card := by
                  rw [← hr0 v0.1]
                  dsimp only [r_rem]
                  congr 1; ext i; simp [inB]
                have hdisj_I : Disjoint notB_lt inB := by
                  rw [Finset.disjoint_left]; intro i h1 h2
                  exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
                have hsub_er : notB_lt ∪ inB ⊆ Finset.univ.erase ⟨k, hk⟩ := by
                  intro i hi
                  rw [Finset.mem_union] at hi
                  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
                  intro heq
                  rcases hi with h1 | h2
                  · have hlt := (Finset.mem_filter.mp h1).2.1
                    rw [heq] at hlt; simp at hlt
                  · have hvB := (Finset.mem_filter.mp h2).2
                    rw [heq] at hvB; exact v0.2 hvB
                have hcard_un := Finset.card_le_card hsub_er
                rw [Finset.card_union_of_disjoint hdisj_I, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin] at hcard_un
                omega
              -- Split cVerts into Z (t = 0) and Cnz (t ≠ 0), AND into Crem ({v0, u} ∈ L2) and Cbig ({v0, u} ∉ L2)!
              let Z := cVerts.filter (fun u => t u.1 = 0)
              let Cnz := cVerts.filter (fun u => t u.1 ≠ 0)
              have hsplitZ : Z.card + Cnz.card = cVerts.card := by
                have hd : Disjoint Z Cnz := by
                  rw [Finset.disjoint_left]; intro u h1 h2
                  exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
                have hu : Z ∪ Cnz = cVerts := by
                  ext u; simp only [Z, Cnz, Finset.mem_union, Finset.mem_filter]
                  constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro h; by_cases ht0 : t u.1 = 0; exact Or.inl ⟨h, ht0⟩; exact Or.inr ⟨h, ht0⟩
                rw [← Finset.card_union_of_disjoint hd, hu]
              have hCnz_le : Cnz.card ≤ k := by
                let img : Finset (Fin n) := Cnz.image Subtype.val
                have himg_card : img.card = Cnz.card :=
                  Finset.card_image_of_injective Cnz Subtype.val_injective
                have hge1 : ∀ v ∈ img, 1 ≤ min (t v) K - min (σ v) K := by
                  intro v hv
                  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
                  obtain ⟨huc, htne⟩ := Finset.mem_filter.mp hu
                  have ht1 : 1 ≤ t u.1 := by omega
                  have hσ0 : σ u.1 = 0 := (Finset.mem_filter.mp (hcVerts_in_T u huc)).2
                  simp only [hσ0, Nat.zero_min, Nat.sub_zero]
                  exact le_min ht1 hK1
                calc Cnz.card = img.card := himg_card.symm
                  _ = ∑ _v ∈ img, 1 := by simp
                  _ ≤ ∑ v ∈ img, (min (t v) K - min (σ v) K) := Finset.sum_le_sum hge1
                  _ ≤ ∑ v : Fin n, (min (t v) K - min (σ v) K) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                  _ ≤ k := hbudget
              let Crem := cVerts.filter (fun u => ({v0.1, u.1} : Finset (Fin n)) ∈ L2)
              let Cbig := cVerts.filter (fun u => ({v0.1, u.1} : Finset (Fin n)) ∉ L2)
              have hsplitC : Crem.card + Cbig.card = cVerts.card := by
                have hd : Disjoint Crem Cbig := by
                  rw [Finset.disjoint_left]; intro u h1 h2
                  exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
                have hu : Crem ∪ Cbig = cVerts := by
                  ext u; simp only [Crem, Cbig, Finset.mem_union, Finset.mem_filter]
                  constructor
                  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                  · intro h
                    by_cases hm : ({v0.1, u.1} : Finset (Fin n)) ∈ L2
                    · exact Or.inl ⟨h, hm⟩
                    · exact Or.inr ⟨h, hm⟩
                rw [← Finset.card_union_of_disjoint hd, hu]
              have hZ_sub_Crem : Z ⊆ Crem := by
                intro u hu
                obtain ⟨huc, ht0⟩ := Finset.mem_filter.mp hu
                refine Finset.mem_filter.mpr ⟨huc, ?_⟩
                have hne_uv : v0.1 ≠ u.1 := fun h => hv0_not (Subtype.ext h.symm ▸ huc)
                obtain ⟨a, haL, hv0a, hua⟩ := hcov v0.1 u.1 hne_uv
                have ha2 : a.card = 2 := by
                  have hge2 := hsize a haL
                  by_contra hne2
                  have ha3 : 3 ≤ a.card := by omega
                  have htpos : 0 < t u.1 := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haL, ha3⟩, hua⟩⟩
                  omega
                have hpair : ({v0.1, u.1} : Finset (Fin n)) ⊆ a := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                have heq_a : ({v0.1, u.1} : Finset (Fin n)) = a :=
                  Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair hne_uv, ha2])
                exact heq_a ▸ Finset.mem_filter.mpr ⟨haL, ha2⟩
              have hCrem_le_rem : Crem.card ≤ ((L2 \ E).filter (fun e => v0.1 ∈ e)).card := by
                refine Finset.card_le_card_of_injOn (fun u : V => ({v0.1, u.1} : Finset (Fin n))) ?_ ?_
                · intro u hu
                  obtain ⟨huc, huL2⟩ := Finset.mem_filter.mp hu
                  have hna : ({v0.1, u.1} : Finset (Fin n)) ∉ E := hv0_nadj u huc
                  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huL2, hna⟩, by simp⟩
                · intro u₁ hu₁ u₂ hu₂ heq
                  have hne1 : u₁.1 ≠ v0.1 := by
                    intro h
                    have hu1eq : u₁ = v0 := Subtype.ext h
                    subst hu1eq
                    exact hv0_not (Finset.mem_filter.mp hu₁).1
                  have hmem : u₁.1 ∈ ({v0.1, u₂.1} : Finset (Fin n)) := by dsimp only at heq; rw [← heq]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with h | h
                  · exact (hne1 h).elim
                  · exact Subtype.ext h
              have hZ_le_rem : Z.card ≤ ((L2 \ E).filter (fun e => v0.1 ∈ e)).card :=
                (Finset.card_le_card hZ_sub_Crem).trans hCrem_le_rem
              have hCbig_le_tb : Cbig.card ≤ t v0.1 * (bmax - 1) := by
                let img : Finset (Fin n) := Cbig.image Subtype.val
                have himg_card : img.card = Cbig.card :=
                  Finset.card_image_of_injective Cbig Subtype.val_injective
                have hsub_bi : img ⊆ (L3.filter (fun a => v0.1 ∈ a)).biUnion (fun a => a.erase v0.1) := by
                  intro v hv
                  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
                  obtain ⟨huc, huNotL2⟩ := Finset.mem_filter.mp hu
                  have hne_uv : v0.1 ≠ u.1 := fun h => hv0_not (Subtype.ext h.symm ▸ huc)
                  obtain ⟨a, haL, hv0a, hua⟩ := hcov v0.1 u.1 hne_uv
                  have ha3 : 3 ≤ a.card := by
                    have hge2 := hsize a haL
                    by_contra hlt
                    have ha2 : a.card = 2 := by omega
                    have hpair : ({v0.1, u.1} : Finset (Fin n)) ⊆ a := by
                      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl <;> assumption
                    have heq_a : ({v0.1, u.1} : Finset (Fin n)) = a :=
                      Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair hne_uv, ha2])
                    exact huNotL2 (heq_a ▸ Finset.mem_filter.mpr ⟨haL, ha2⟩)
                  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haL, ha3⟩, hv0a⟩,
                    Finset.mem_erase.mpr ⟨hne_uv.symm, hua⟩⟩
                calc Cbig.card = img.card := himg_card.symm
                  _ ≤ ((L3.filter (fun a => v0.1 ∈ a)).biUnion (fun a => a.erase v0.1)).card :=
                      Finset.card_le_card hsub_bi
                  _ ≤ ∑ a ∈ L3.filter (fun a => v0.1 ∈ a), (a.erase v0.1).card := Finset.card_biUnion_le
                  _ ≤ ∑ _a ∈ L3.filter (fun a => v0.1 ∈ a), (bmax - 1) := by
                      refine Finset.sum_le_sum fun a ha => ?_
                      obtain ⟨haL3, hv0a⟩ := Finset.mem_filter.mp ha
                      obtain ⟨haL, ha3⟩ := Finset.mem_filter.mp haL3
                      rw [Finset.card_erase_of_mem hv0a]
                      have := hbmax a haL ha3; omega
                  _ = t v0.1 * (bmax - 1) := by simp [t]
              -- Pure ℕ combination: (bmax - 1) * Fintype.card V ≤ (3 * bmax - 4) * (m - 1), contradicting h3m!
              rw [← hV_card] at h3m
              have hb1 : 1 ≤ bmax := by omega
              have hb2 : 2 ≤ bmax := by omega
              have hb23 : 3 ≤ 2 * bmax := by omega
              have hb34 : 4 ≤ 3 * bmax := by omega
              have hm1 : 1 ≤ m := by omega
              have h1_c : cVerts.card ≤ Z.card + (m - 1) := by omega
              have h2_c : cVerts.card ≤ (m - 1 - t v0.1) + t v0.1 * (bmax - 1) := by omega
              have ht_le_m1 : t v0.1 ≤ m - 1 := by omega
              have h2_c' : cVerts.card ≤ (m - 1) + (bmax - 2) * t v0.1 := by
                have hmul_eq : (m - 1 - t v0.1) + t v0.1 * (bmax - 1) = (m - 1) + (bmax - 2) * t v0.1 := by
                  zify [ht_le_m1, hb1, hb2]; ring
                omega
              have hmul1 : (bmax - 2) * cVerts.card ≤ (bmax - 2) * (Z.card + (m - 1)) :=
                Nat.mul_le_mul_left (bmax - 2) h1_c
              have hsum_c : (bmax - 1) * cVerts.card ≤ (2 * bmax - 3) * (m - 1) := by
                have hzt : Z.card + t v0.1 ≤ m - 1 := by omega
                have hmul_zt : (bmax - 2) * (Z.card + t v0.1) ≤ (bmax - 2) * (m - 1) :=
                  Nat.mul_le_mul_left (bmax - 2) hzt
                have hlhs : (bmax - 2) * cVerts.card + cVerts.card = (bmax - 1) * cVerts.card := by
                  zify [hb1, hb2]; ring
                have hrhs1 : (bmax - 2) * (Z.card + (m - 1)) + ((m - 1) + (bmax - 2) * t v0.1) =
                    (bmax - 2) * (Z.card + t v0.1) + (bmax - 1) * (m - 1) := by
                  zify [hb1, hb2]; ring
                have hrhs2 : (bmax - 2) * (m - 1) + (bmax - 1) * (m - 1) = (2 * bmax - 3) * (m - 1) := by
                  zify [hb1, hb2, hb23]; ring
                omega
              have hm_le_V : m ≤ Fintype.card V := by omega
              have hlb_mul : (bmax - 1) * (Fintype.card V - m + 1) ≤ (bmax - 1) * cVerts.card :=
                Nat.mul_le_mul_left (bmax - 1) hcVerts_lb
              have hfinal : (bmax - 1) * Fintype.card V ≤ (3 * bmax - 4) * (m - 1) := by
                have h1 : (bmax - 1) * (Fintype.card V - m + 1) + (bmax - 1) * m = (bmax - 1) * Fintype.card V + (bmax - 1) := by
                  zify [hm_le_V, hb1]; ring
                have h2 : (2 * bmax - 3) * (m - 1) + (bmax - 1) * m = (3 * bmax - 4) * (m - 1) + (bmax - 1) := by
                  zify [hm1, hb1, hb23, hb34]; ring
                omega
              omega
            · -- Branch 2 (Connectedness via degree sum): 2*m + s(v0) ≤ n - |Bk| + 1
              have hne_xv : x0.1 ≠ v0 := fun h => hv0_not (h ▸ hx0_in)
              have hadj_xv : ¬ G.Adj x0.1 v0 := fun h => hv0_nadj x0.1 hx0_in (G.adj_symm h)
              have hsub1 : G.neighborFinset x0.1 ⊆ (Finset.univ.erase x0.1).erase v0 := by
                intro w hw
                rw [SimpleGraph.mem_neighborFinset] at hw
                exact Finset.mem_erase.mpr ⟨fun h => hadj_xv (h ▸ hw),
                  Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, Finset.mem_univ _⟩⟩
              have hsub2 : G.neighborFinset v0 ⊆ (Finset.univ.erase x0.1).erase v0 := by
                intro w hw
                rw [SimpleGraph.mem_neighborFinset] at hw
                exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm,
                  Finset.mem_erase.mpr ⟨fun h => hadj_xv (G.adj_symm (h ▸ hw)), Finset.mem_univ _⟩⟩
              have hcard_pool : ((Finset.univ.erase x0.1).erase v0).card = Fintype.card V - 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne_xv, Finset.mem_univ _⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
                omega
              have hdu0 := hdeg_T x0.1 hx0T
              have hdv0 := hdeg_any v0
              have hC2v := hdeg_sum v0.1 v0.2
              rw [← hV_card] at hC2v
              have hdisj_ne : Disjoint (G.neighborFinset x0.1) (G.neighborFinset v0) := by
                rw [Finset.disjoint_left]; intro w hw1 hw2
                rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
                have hw_c : w ∈ cVerts := hnbr_sub (Finset.mem_insert_of_mem (by rwa [SimpleGraph.mem_neighborFinset]))
                exact hv0_nadj w hw_c hw2
              have hu := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
              rw [Finset.card_union_of_disjoint hdisj_ne, SimpleGraph.card_neighborFinset_eq_degree,
                SimpleGraph.card_neighborFinset_eq_degree, hcard_pool] at hu
              omega
          exact le_of_eq hempty
      obtain ⟨M1, hM1, hcovT1⟩ := hM1_ex
      have hcovT1' : ∀ u ∈ T, u ∈ M1.verts := by
        intro u hu
        by_contra hnot
        have hpos : 0 < (T.filter (fun v => v ∉ M1.verts)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hnot⟩⟩
        omega
      -- Step 3: Combine M1 and M2 via Mendelsohn-Dulmage!
      obtain ⟨M, hM, hM_T, hM_A⟩ := E19Agent9Tutte.mendelsohn_dulmage_one G T A hTA M1 M2 hM1 hM2 hcovT1' hcovA2
      -- Step 4: Extract matching edge set Nk ⊆ E and update E' = E \ Nk
      let Nk : Finset (Finset (Fin n)) := E.filter (fun e => ∃ (u w : V), M.Adj u w ∧ e = {u.1, w.1})
      have hNk_sub_E : Nk ⊆ E := Finset.filter_subset _ _
      have hNk_sub_L2 : Nk ⊆ L2 := hNk_sub_E.trans hEL2
      have hNk_disj_Bk : ∀ e ∈ Nk, Disjoint e Bk := by
        intro e he
        obtain ⟨_, u, w, _, rfl⟩ := Finset.mem_filter.mp he
        rw [Finset.disjoint_left]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact u.2
        · exact w.2
      have hNk_match : ∀ e₁ ∈ Nk, ∀ e₂ ∈ Nk, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
        intro e₁ he₁ e₂ he₂ hne
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨_, u₁, w₁, hadj₁, rfl⟩ := Finset.mem_filter.mp he₁
        obtain ⟨_, u₂, w₂, hadj₂, rfl⟩ := Finset.mem_filter.mp he₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
        · have hu : u₁ = u₂ := Subtype.ext h
          subst hu
          have hw := hM.eq_of_adj_left hadj₁ hadj₂
          exact hne (by rw [hw])
        · have hu : u₁ = w₂ := Subtype.ext h
          subst hu
          have hw := hM.eq_of_adj_left hadj₁ (M.adj_symm hadj₂)
          exact hne (by rw [hw, Finset.pair_comm])
        · have hu : w₁ = u₂ := Subtype.ext h
          subst hu
          have hw := hM.eq_of_adj_left (M.adj_symm hadj₁) hadj₂
          exact hne (by rw [hw, Finset.pair_comm])
        · have hu : w₁ = w₂ := Subtype.ext h
          subst hu
          have hw := hM.eq_of_adj_left (M.adj_symm hadj₁) (M.adj_symm hadj₂)
          exact hne (by rw [hw])
      let E' := E \ Nk
      have hdeg_drop : ∀ v : Fin n,
          (E'.filter (fun e => v ∈ e)).card + (Nk.filter (fun e => v ∈ e)).card =
            (E.filter (fun e => v ∈ e)).card := by
        intro v
        have hd : Disjoint (E'.filter (fun e => v ∈ e)) (Nk.filter (fun e => v ∈ e)) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
        have hu : (E'.filter (fun e => v ∈ e)) ∪ (Nk.filter (fun e => v ∈ e)) = E.filter (fun e => v ∈ e) := by
          ext e; simp only [E', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨heE, _⟩, hve⟩ | ⟨heN, hve⟩)
            · exact ⟨heE, hve⟩
            · exact ⟨hNk_sub_E heN, hve⟩
          · rintro ⟨heE, hve⟩
            by_cases hN : e ∈ Nk <;> tauto
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hNk_deg_le1 : ∀ v : Fin n, (Nk.filter (fun e => v ∈ e)).card ≤ 1 := by
        intro v
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        by_contra hne
        exact Finset.disjoint_left.mp (hNk_match e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne)
          (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
      have hNk_deg_eq1 : ∀ (u : V), u ∈ M.verts → (Nk.filter (fun e => u.1 ∈ e)).card = 1 := by
        intro u hu
        obtain ⟨w, hadj, _⟩ := hM hu
        have heE : ({u.1, w.1} : Finset (Fin n)) ∈ E := M.adj_sub hadj
        have heN : ({u.1, w.1} : Finset (Fin n)) ∈ Nk :=
          Finset.mem_filter.mpr ⟨heE, u, w, hadj, rfl⟩
        have hpos : 1 ≤ (Nk.filter (fun e => u.1 ∈ e)).card :=
          Finset.card_pos.mpr ⟨{u.1, w.1}, Finset.mem_filter.mpr ⟨heN, by simp⟩⟩
        have hle := hNk_deg_le1 u.1
        omega
      let N' : Fin (k + 1) → Finset (Finset (Fin n)) := fun i =>
        if hi : i.val < k then N ⟨i.val, hi⟩ else Nk
      refine ⟨E', N', (Finset.sdiff_subset).trans hEL2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [N']; split_ifs with hi
        · exact hNL2 ⟨i.val, hi⟩
        · exact hNk_sub_L2
      · intro i; dsimp only [N']; split_ifs with hi
        · exact hNdisjB ⟨i.val, hi⟩
        · have hik : (⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          rw [hik]; exact hNk_disj_Bk
      · intro i; dsimp only [N']; split_ifs with hi
        · exact hNmatch ⟨i.val, hi⟩
        · exact hNk_match
      · intro e heL2
        rcases hcovE e heL2 with heE | ⟨i, hi⟩
        · by_cases heN : e ∈ Nk
          · refine Or.inr ⟨Fin.last k, ?_⟩
            dsimp only [N', Fin.last]; rw [dif_neg (by omega)]; exact heN
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨heE, heN⟩)
        · refine Or.inr ⟨i.castSucc, ?_⟩
          dsimp only [N']; rw [dif_pos (show i.castSucc.val < k from i.isLt)]; exact hi
      · intro v
        have hdrop := hdeg_drop v
        have hr := hr_step k hk v
        have hPhiv := hPhi v
        by_cases hvB : v ∈ Bk
        · rw [if_pos hvB] at hr; omega
        · rw [if_neg hvB, add_zero] at hr
          by_cases hvM : (⟨v, hvB⟩ : V) ∈ M.verts
          · have h1 : (Nk.filter (fun e => v ∈ e)).card = 1 := hNk_deg_eq1 ⟨v, hvB⟩ hvM
            omega
          · have hnotT : (⟨v, hvB⟩ : V) ∉ T := fun hT => hvM (hM_T ⟨v, hvB⟩ hT)
            have hσpos : 1 ≤ σ v := by
              have : ¬ (σ v = 0) := fun h0 => hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
              omega
            dsimp only [σ] at hσpos
            omega
      · intro v
        have hdrop := hdeg_drop v
        have hle1 := hNk_deg_le1 v
        have hd0 := hd0_le v
        omega
      · let σ' : Fin n → ℕ := fun v => (n - 1 - (k + 1)) - ((E'.filter (fun e => v ∈ e)).card + r_rem (k + 1) v)
        let badV : Finset (Fin n) := Finset.univ.filter (fun v => ∃ hv : v ∉ Bk, (⟨v, hv⟩ : V) ∈ A ∧ (⟨v, hv⟩ : V) ∉ M.verts)
        have : Nonempty V := Fintype.card_pos_iff.mp (by have := hC1 Bk hBkL hBk3; omega)
        have hbadV_le1 : badV.card ≤ 1 := by
          have hle : badV.card ≤ (A.filter (fun u => u ∉ M.verts)).card := by
            refine Finset.card_le_card_of_injOn (fun v => if hv : v ∉ Bk then (⟨v, hv⟩ : V) else Classical.arbitrary V) ?_ ?_
            · intro v hv
              obtain ⟨_, hvB, hvA, hvM⟩ := Finset.mem_filter.mp hv
              dsimp only; rw [dif_pos hvB]
              exact Finset.mem_filter.mpr ⟨hvA, hvM⟩
            · intro v₁ hv₁ v₂ hv₂ heq
              obtain ⟨_, hv₁B, _, _⟩ := Finset.mem_filter.mp hv₁
              obtain ⟨_, hv₂B, _, _⟩ := Finset.mem_filter.mp hv₂
              dsimp only at heq; rw [dif_pos hv₁B, dif_pos hv₂B] at heq
              exact congrArg Subtype.val heq
          exact hle.trans hM_A
        have hterm : ∀ v : Fin n,
            min (t v) K - min (σ' v) K ≤ (min (t v) K - min (σ v) K) + (if v ∈ badV then 1 else 0) := by
          intro v
          have hdrop := hdeg_drop v
          have hr := hr_step k hk v
          have hPhiv := hPhi v
          have hle1 := hNk_deg_le1 v
          by_cases hvB : v ∈ Bk
          · rw [if_pos hvB] at hr
            have hσeq : σ v ≤ σ' v := by dsimp only [σ, σ']; omega
            have hmin : min (σ v) K ≤ min (σ' v) K := min_le_min_right K hσeq
            omega
          · rw [if_neg hvB, add_zero] at hr
            by_cases hvM : (⟨v, hvB⟩ : V) ∈ M.verts
            · have h1 : (Nk.filter (fun e => v ∈ e)).card = 1 := hNk_deg_eq1 ⟨v, hvB⟩ hvM
              have hσeq : σ' v = σ v := by dsimp only [σ, σ']; omega
              rw [hσeq]; omega
            · have hnotT : (⟨v, hvB⟩ : V) ∉ T := fun hT => hvM (hM_T ⟨v, hvB⟩ hT)
              have hσpos : 1 ≤ σ v := by
                have : ¬ (σ v = 0) := fun h0 => hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
                omega
              have hσ'ge : σ v - 1 ≤ σ' v := by dsimp only [σ, σ']; omega
              by_cases hvA : (⟨v, hvB⟩ : V) ∈ A
              · have hvbad : v ∈ badV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB, hvA, hvM⟩
                rw [if_pos hvbad]
                have hmin : min (σ v) K - 1 ≤ min (σ' v) K := by omega
                omega
              · have hσgt : K + 1 ≤ σ v := by
                  have : ¬ (σ v ≤ K) := fun hK => hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)
                  omega
                have hmin1 : min (σ v) K = K := Nat.min_eq_right (by omega)
                have hmin2 : min (σ' v) K = K := Nat.min_eq_right (by omega)
                rw [hmin1, hmin2]; omega
        have hbud : ∑ v : Fin n, (min (t v) K - min (σ v) K) ≤ k := hbudget
        calc ∑ v : Fin n, (min (t v) K - min (σ' v) K)
            ≤ ∑ v : Fin n, ((min (t v) K - min (σ v) K) + (if v ∈ badV then 1 else 0)) :=
              Finset.sum_le_sum fun v _ => hterm v
          _ = (∑ v : Fin n, (min (t v) K - min (σ v) K)) + badV.card := by
              rw [Finset.sum_add_distrib]
              congr 1; simp
          _ ≤ k + 1 := by omega
  -- Apply induction at k = m and finish with Vizing on E!
  obtain ⟨E, N, hEL2, hNL2, hNdisjB, hNmatch, hcovE, hPhi, _, _⟩ := hind m le_rfl
  let D := n - 1 - m
  have h2E : ∀ e ∈ E, e.card = 2 := fun e he => hL2_2 e (hEL2 he)
  have hdegE : ∀ v : Fin n, (E.filter (fun e => v ∈ e)).card ≤ D := by
    intro v; have := hPhi v; rw [hrm v, add_zero] at this; exact this
  obtain ⟨cE, hcE⟩ := vizing_edge_coloring E D h2E hdegE
  have hL_split : ∀ a ∈ L, a ∈ L3 ∨ a ∈ L2 := by
    intro a ha
    have hge := hsize a ha
    by_cases h2 : a.card = 2
    · exact Or.inr (Finset.mem_filter.mpr ⟨ha, h2⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨ha, by omega⟩)
  let c : L → Fin n := fun a =>
    if ha3 : a.1 ∈ L3 then
      ⟨(eL3 ⟨a.1, ha3⟩).val, by have := (eL3 ⟨a.1, ha3⟩).isLt; omega⟩
    else if haE : a.1 ∈ E then
      ⟨m + (cE ⟨a.1, haE⟩).val, by have := (cE ⟨a.1, haE⟩).isLt; dsimp only [D] at this; omega⟩
    else
      have haL2 : a.1 ∈ L2 := (hL_split a.1 a.2).resolve_left ha3
      have hex : ∃ i : Fin m, a.1 ∈ N i := (hcovE a.1 haL2).resolve_left haE
      ⟨hex.choose.val, by have := hex.choose.isLt; omega⟩
  refine ⟨c, fun A B' hne hmeet hceq => ?_⟩
  have hval := congrArg Fin.val hceq
  dsimp only [c] at hval
  by_cases hA3 : A.1 ∈ L3
  · rw [dif_pos hA3] at hval
    by_cases hB3 : B'.1 ∈ L3
    · rw [dif_pos hB3] at hval
      dsimp only at hval
      have heq : (⟨A.1, hA3⟩ : L3) = ⟨B'.1, hB3⟩ := eL3.injective (Fin.ext hval)
      exact hne (Subtype.ext (Subtype.mk.inj heq))
    · rw [dif_neg hB3] at hval
      by_cases hBE : B'.1 ∈ E
      · rw [dif_pos hBE] at hval
        dsimp only at hval
        have := (eL3 ⟨A.1, hA3⟩).isLt; omega
      · rw [dif_neg hBE] at hval
        dsimp only at hval
        set iB := ((hcovE B'.1 ((hL_split B'.1 B'.2).resolve_left hB3)).resolve_left hBE).choose
        have hB_in_N : B'.1 ∈ N iB :=
          ((hcovE B'.1 ((hL_split B'.1 B'.2).resolve_left hB3)).resolve_left hBE).choose_spec
        have hi_eq : eL3 ⟨A.1, hA3⟩ = iB := Fin.ext hval
        have hA_eq_Bi : A.1 = B iB := by
          have : (⟨A.1, hA3⟩ : L3) = eL3.symm iB := by rw [← hi_eq]; simp
          exact congrArg Subtype.val this
        have hdisj := hNdisjB iB B'.1 hB_in_N
        have hBi_eq : B ⟨iB.val, iB.isLt⟩ = B iB := rfl
        rw [hBi_eq, ← hA_eq_Bi] at hdisj
        obtain ⟨x, hx⟩ := hmeet
        obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
        exact Finset.disjoint_left.mp hdisj hxB hxA
  · rw [dif_neg hA3] at hval
    by_cases hAE : A.1 ∈ E
    · rw [dif_pos hAE] at hval
      by_cases hB3 : B'.1 ∈ L3
      · rw [dif_pos hB3] at hval
        dsimp only at hval
        have := (eL3 ⟨B'.1, hB3⟩).isLt; omega
      · rw [dif_neg hB3] at hval
        by_cases hBE : B'.1 ∈ E
        · rw [dif_pos hBE] at hval
          dsimp only at hval
          have hcEq : cE ⟨A.1, hAE⟩ = cE ⟨B'.1, hBE⟩ := Fin.ext (by omega)
          exact hcE ⟨A.1, hAE⟩ ⟨B'.1, hBE⟩ (fun h : (⟨A.1, hAE⟩ : E) = ⟨B'.1, hBE⟩ => hne (Subtype.ext (Subtype.mk.inj h))) hmeet hcEq
        · rw [dif_neg hBE] at hval
          dsimp only at hval
          set iB := ((hcovE B'.1 ((hL_split B'.1 B'.2).resolve_left hB3)).resolve_left hBE).choose
          have := iB.isLt; omega
    · rw [dif_neg hAE] at hval
      set iA := ((hcovE A.1 ((hL_split A.1 A.2).resolve_left hA3)).resolve_left hAE).choose
      have hA_in_N : A.1 ∈ N iA :=
        ((hcovE A.1 ((hL_split A.1 A.2).resolve_left hA3)).resolve_left hAE).choose_spec
      by_cases hB3 : B'.1 ∈ L3
      · rw [dif_pos hB3] at hval
        dsimp only at hval
        have hi_eq : iA = eL3 ⟨B'.1, hB3⟩ := Fin.ext hval
        have hB_eq_Bi : B'.1 = B iA := by
          have : (⟨B'.1, hB3⟩ : L3) = eL3.symm iA := by rw [hi_eq]; simp
          exact congrArg Subtype.val this
        have hdisj := hNdisjB iA A.1 hA_in_N
        have hBi_eq : B ⟨iA.val, iA.isLt⟩ = B iA := rfl
        rw [hBi_eq, ← hB_eq_Bi] at hdisj
        obtain ⟨x, hx⟩ := hmeet
        obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
        exact Finset.disjoint_left.mp hdisj hxA hxB
      · rw [dif_neg hB3] at hval
        by_cases hBE : B'.1 ∈ E
        · rw [dif_pos hBE] at hval
          dsimp only at hval
          have := iA.isLt; omega
        · rw [dif_neg hBE] at hval
          dsimp only at hval
          set iB := ((hcovE B'.1 ((hL_split B'.1 B'.2).resolve_left hB3)).resolve_left hBE).choose
          have hB_in_N : B'.1 ∈ N iB :=
            ((hcovE B'.1 ((hL_split B'.1 B'.2).resolve_left hB3)).resolve_left hBE).choose_spec
          have hi_eq : iA = iB := Fin.ext hval
          rw [← hi_eq] at hB_in_N
          have hdisj := hNmatch iA A.1 hA_in_N B'.1 hB_in_N (fun h => hne (Subtype.ext h))
          obtain ⟨x, hx⟩ := hmeet
          obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
          exact Finset.disjoint_left.mp hdisj hxA hxB

end E19Agent9
end

open Finset
open scoped Classical

namespace E19FixedBlocks

private lemma pair_at {n : ℕ} {a : Finset (Fin n)} {v : Fin n}
    (h : a.card = 2) (hv : v ∈ a) : ∃ w, v ≠ w ∧ a = {v,w} := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h
  rcases Finset.mem_insert.mp hv with rfl | hy
  · exact ⟨y,hxy,rfl⟩
  · obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨x,hxy.symm,Finset.pair_comm ..⟩

/-- The blocks other than b with at least two outside points use at most one
color per remaining large block plus one color per outside point. -/
theorem color_of_few_large_outside {n : ℕ} (L : Finset (Finset (Fin n)))
    (b : Finset (Fin n)) (hb : b ∈ L) (hbsize : 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hroom : (univ \ b).card + (L.filter (fun a => 3 ≤ a.card)).card ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  let U := univ \ b
  let W := (L.filter (fun a => 3 ≤ a.card)).erase b
  let S := (L.erase b).filter (fun a => 2 ≤ (a ∩ U).card)
  have hbW : b ∈ L.filter (fun a => 3 ≤ a.card) := mem_filter.mpr ⟨hb,hbsize⟩
  have hcount : W.card + 1 = (L.filter (fun a => 3 ≤ a.card)).card := by
    exact Finset.card_erase_add_one hbW
  have hroom' : W.card + U.card + 1 ≤ b.card := by
    change U.card + _ ≤ b.card at hroom
    omega
  refine E19NearBlock.color_of_small_outside (k := W.card + U.card) L b hb hsize hlin hcov
    ∅ (Finset.empty_subset _) (by simp) (by simp) ?_ hroom'
  rw [Finset.sdiff_empty]
  change ∃ c : S → Fin (W.card + U.card), ∀ A B : S, A ≠ B →
    (A.val ∩ B.val).Nonempty → c A ≠ c B
  have hS (A : S) : (A.1 ≠ b ∧ A.1 ∈ L) ∧ 2 ≤ (A.1 ∩ U).card := by
    obtain ⟨he,hi⟩ := Finset.mem_filter.mp A.2
    exact ⟨Finset.mem_erase.mp he, hi⟩
  by_cases hu : U.card = 0
  · have hempty (A : S) : False := by
      have h := (hS A).2
      have := card_le_card (inter_subset_right : A.1 ∩ U ⊆ U)
      omega
    exact ⟨fun A => (hempty A).elim, fun A => (hempty A).elim⟩
  let _ : NeZero U.card := ⟨hu⟩
  let f (x : Fin n) : Fin U.card := if h : x ∈ U then U.equivFin ⟨x,h⟩ else 0
  have hfinj {x y : Fin n} (hx : x ∈ U) (hy : y ∈ U) (h : f x = f y) : x = y := by
    simp only [f, dif_pos hx, dif_pos hy] at h
    exact congrArg Subtype.val (U.equivFin.injective h)
  have inW (A : S) (h : 3 ≤ A.1.card) : A.1 ∈ W :=
    mem_erase.mpr ⟨(hS A).1.1, mem_filter.mpr ⟨(hS A).1.2,h⟩⟩
  have asPair (A : S) (h : ¬ 3 ≤ A.1.card) : A.1.card = 2 ∧ A.1 ⊆ U := by
    have hlo := hsize _ (hS A).1.2
    have heq : A.1.card = 2 := by omega
    have hi : A.1 ∩ U = A.1 :=
      eq_of_subset_of_card_le inter_subset_left (heq ▸ (hS A).2)
    exact ⟨heq, hi ▸ inter_subset_right⟩
  let big (A : S) (h : 3 ≤ A.1.card) := W.equivFin ⟨A.1,inW A h⟩
  let small (A : S) : Fin U.card := ∑ v ∈ A.1, f v
  let color (A : S) : Fin (W.card + U.card) :=
    if h : 3 ≤ A.1.card then Fin.castAdd U.card (big A h)
    else Fin.natAdd W.card (small A)
  refine ⟨color, ?_⟩
  intro A B hne hmeet hc
  by_cases hA : 3 ≤ A.1.card <;> by_cases hB : 3 ≤ B.1.card
  · simp only [color, dif_pos hA, dif_pos hB] at hc
    have eqv := congrArg Fin.val hc
    have heq : big A hA = big B hB := Fin.ext eqv
    exact hne (Subtype.ext (congrArg (fun X : W => X.1) (W.equivFin.injective heq)))
  · have eqv := congrArg Fin.val hc
    simp only [color,dif_pos hA,dif_neg hB,Fin.val_castAdd,Fin.val_natAdd] at eqv
    have := (big A hA).isLt
    omega
  · have eqv := congrArg Fin.val hc
    simp only [color,dif_neg hA,dif_pos hB,Fin.val_castAdd,Fin.val_natAdd] at eqv
    have := (big B hB).isLt
    omega
  · simp only [color, dif_neg hA, dif_neg hB] at hc
    have hs : small A = small B := by
      apply Fin.ext
      have h := congrArg Fin.val hc
      simp only [Fin.val_natAdd] at h
      omega
    obtain ⟨v,hv⟩ := hmeet
    obtain ⟨hva,hvb⟩ := mem_inter.mp hv
    obtain ⟨w, hvw, hw⟩ := pair_at (asPair A hA).1 hva
    obtain ⟨z, hvz, hz⟩ := pair_at (asPair B hB).1 hvb
    have hwU : w ∈ U := (asPair A hA).2 (by simp [hw])
    have hzU : z ∈ U := (asPair B hB).2 (by simp [hz])
    simp only [small,hw,hz,Finset.sum_pair hvw, Finset.sum_pair hvz] at hs
    exact hne (Subtype.ext (hw.trans ((hfinj hwU hzU (add_left_cancel hs)) ▸ hz.symm)))

/-- Only complements smaller than the large-outside bound and too large for
the small-outside construction need a separate coloring argument. -/
private theorem color_or_remaining {n k K : ℕ} (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcount : (L.filter (fun a => 3 ≤ a.card)).card = k)
    (hk : 2 ≤ k) (hK : 1 ≤ K) (hspace : k ≤ K*(2*K+1))
    (remaining : ∀ b ∈ L, 3 ≤ b.card →
      (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
      n-b.card < max (2*k+2*K-1) (3*(k-1)) → b.card < n-b.card+k →
      ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  let L3 := L.filter (fun a => 3 ≤ a.card)
  have hL3 : L3.Nonempty := Finset.card_pos.mp (by change 0 < (L.filter _).card; omega)
  obtain ⟨b,hb,hmax⟩ := L3.exists_max_image Finset.card hL3
  obtain ⟨hbL,hb3⟩ := mem_filter.mp hb
  have hbn : b.card ≤ n := by simpa using card_le_univ b
  by_cases hout : max (2*k+2*K-1) (3*(k-1)) ≤ n-b.card
  · have hleft : 2*k+2*K-1 ≤ n-b.card := (le_max_left ..).trans hout
    have hright : 3*(k-1) ≤ n-b.card := (le_max_right ..).trans hout
    refine E19Agent9.color_of_theorem_c n L hsize hlin hcov (hcount ▸ hk) K b.card hK hb3
      (fun a ha h3 => hmax a (mem_filter.mpr ⟨ha,h3⟩)) (Or.inl (hcount ▸ hspace)) ?_ ?_
    · intro a ha h3
      have := hmax a (mem_filter.mpr ⟨ha,h3⟩)
      omega
    · intro a ha h3
      left
      rw [hcount]
      have hab := hmax a (mem_filter.mpr ⟨ha,h3⟩)
      have hu : 3*(k-1) ≤ n-a.card := by omega
      calc
        (3*b.card-4)*(k-1) < (3*(b.card-1))*(k-1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        _ = (b.card-1)*(3*(k-1)) := by ring
        _ ≤ (b.card-1)*(n-a.card) := Nat.mul_le_mul_left _ hu
  · by_cases hsmall : n-b.card+k ≤ b.card
    · apply color_of_few_large_outside L b hbL hb3 hsize hlin hcov
      rwa [Finset.card_sdiff_of_subset (subset_univ b),card_univ,Fintype.card_fin,hcount]
    · exact remaining b hbL hb3 (fun a ha h3 => hmax a (mem_filter.mpr ⟨ha,h3⟩))
        (by omega) (by omega)

end E19FixedBlocks

namespace OMA.R_Erdos19_erdos_19_R2

open Finset Erdos19
open scoped Classical

/-- Finite residual families with three through five large blocks. The
displayed alternatives record the exact order and outside-size cutoffs. -/
def H1 : Prop := ∀ (n k : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (L.filter (fun a => 3 ≤ a.card)).card = k →
    b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
    b.card < n-b.card+k →
    ((k=3 ∧ n≤14 ∧ n-b.card<7) ∨
     (k=4 ∧ n≤23 ∧ n-b.card<11) ∨
     (k=5 ∧ n≤28 ∧ n-b.card<13)) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- Every remaining unbounded case has at least six large blocks. Their
number must grow at least linearly with the order. -/
def H2 : Prop := ∀ (n k : ℕ) (L : Finset (Finset (Fin n))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (L.filter (fun a => 3 ≤ a.card)).card = k →
    6 ≤ k → n < 7*k-8 →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → type_of% @Erdos19.erdos_19 := by
  intro finiteFamilies denseFamilies V n C
  classical
  by_cases small : n ≤ 3
  · exact Erdos19.erdos_19.variants.le_three C small
  have hn : 0 < n := by omega
  obtain ⟨_,H,_,_,_,hs,hl,lift⟩ := E19Transfer.support_transfer C (Equiv.refl _)
  apply lift
  obtain ⟨L,hsub,hsize,hlin,hcov,_⟩ := E19Completion.complete_family H hs hl
  suffices good : ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B by
    obtain ⟨c,hc⟩ := good
    refine ⟨fun A => c ⟨A.1,hsub A.2⟩,fun A B hne hi => hc _ _ ?_ hi⟩
    exact fun h => hne (Subtype.ext (congrArg (fun X : L => X.1) h))
  let k := (L.filter (fun a => 3 ≤ a.card)).card
  by_cases few : k ≤ 2
  · obtain ⟨e,he⟩ := EFLInterval.relabel_at_most_two L few
    apply E19Transfer.pullback_support_coloring L e
    obtain ⟨ls,ll⟩ := E19Transfer.relabel_support_bounds L e hsize hlin
    exact EFLInterval.color_family hn _ ll ls he
  by_cases hk5 : k ≤ 5
  · let K := if k=3 then 1 else 2
    have bounds : (k=3 ∧ K=1) ∨ (k=4 ∧ K=2) ∨ (k=5 ∧ K=2) := by
      dsimp [K]; split <;> omega
    have room : k ≤ K*(2*K+1) := by
      rcases bounds with ⟨hk,hK⟩ | ⟨hk,hK⟩ | ⟨hk,hK⟩ <;> rw [hk,hK] <;> decide
    have hK : 1 ≤ K := by omega
    apply E19FixedBlocks.color_or_remaining L hsize hlin hcov (k := k) rfl (by omega) hK room
    intro b hb h3 hmax hu hshort
    have hbn : b.card ≤ n := by simpa using card_le_univ b
    apply finiteFamilies n k L b hsize hlin hcov rfl hb h3 hmax hshort
    rcases bounds with ⟨hk,hK'⟩ | ⟨hk,hK'⟩ | ⟨hk,hK'⟩ <;>
      rw [hk,hK'] at hu <;> norm_num at hu <;> omega
  · let K := (k-2)/2
    have hK : 2 ≤ K := by dsimp [K]; omega
    have hKk : k ≤ 2*K+3 := by dsimp [K]; omega
    have h2K : 2*K ≤ k-2 := by dsimp [K]; omega
    have room : k ≤ K*(2*K+1) := by nlinarith
    apply E19FixedBlocks.color_or_remaining L hsize hlin hcov (k := k) rfl (by omega) (by omega) room
    intro b _ _ _ hu hshort
    have hbn : b.card ≤ n := by simpa using card_le_univ b
    rw [max_eq_right (by omega)] at hu
    exact denseFamilies n k L hsize hlin hcov rfl (by omega) (by omega)

end OMA.R_Erdos19_erdos_19_R2
