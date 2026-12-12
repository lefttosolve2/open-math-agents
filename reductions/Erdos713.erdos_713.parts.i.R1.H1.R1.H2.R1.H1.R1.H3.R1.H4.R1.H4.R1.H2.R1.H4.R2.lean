import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Ordered palettes in the triple common-neighbour problem
Reduction of Erdos713.erdos_713.parts.i.R1.H1.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4
Credit: @rautej1

We solve the entire frequent class by a finite counting argument, for
arbitrary depth, without regularity. At density above the unit threshold,
the first two factorial moments force a positive weighted mass of triples
with three witnesses on every subset of a linear block. A transversal
count in the absence of the full expansion controls the third moment.
Interpolation gives a ninth-power lower bound, which suffices for all
subgraphs of iterated ternary hypergraphs.

For a general ordered pair colouring the ninth-power bound loses density
at small scales. The remaining cut estimate H2 concerns only the part of
the second moment above a fixed cutoff. H1 is the uniform supersaturation
input from the pair-colour criterion in Reiher, Rödl and Schacht,
Hypergraphs with vanishing Turán density in uniformly dense hypergraphs,
https://arxiv.org/abs/1706.08873. Their Theorem 1.7 motivates the direct
ternary case and Theorem 1.2 motivates H1.
-/

open SimpleGraph Finset Filter
open scoped Classical Topology

namespace E713Links

/-- Hall's condition when all the lists are at least as large as the index set. -/
lemma fresh {ι V : Type} [Fintype ι] (A : ι → Finset V) (B : Finset V)
    (size : ∀ i, B.card + Fintype.card ι ≤ (A i).card) :
    ∃ g : ι → V, Function.Injective g ∧ ∀ i, g i ∈ A i ∧ g i ∉ B := by
  let L (i : ι) := A i \ B
  have hall (u : Finset ι) : u.card ≤ (u.biUnion L).card := by
    rcases u.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [h]
    have h := Finset.card_le_card_sdiff_add_card (s := A i) (t := B)
    refine (card_le_univ u).trans (le_trans ?_ (card_le_card (subset_biUnion_of_mem L hi)))
    dsimp only [L]
    have := size i
    omega
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  exact ⟨g,inj,fun i => mem_sdiff.mp (hg i)⟩

/-- If all indexed triples have many common neighbours, give every triple
three private witnesses outside the chosen branch vertices. -/
lemma find_sparse {s n : ℕ} (G : SimpleGraph (Fin n))
    (free : (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G)
    (f : Fin s → Fin n) (inj : Function.Injective f) :
    ∃ t : Fin 3 → Fin s, Function.Injective t ∧
      (univ.filter (fun v => ∀ i, G.Adj (f (t i)) v)).card <
        s + Fintype.card ({e : Finset (Fin s) // e.card = 3} × Fin 3) := by
  by_contra! h
  let I := {e : Finset (Fin s) // e.card = 3} × Fin 3
  let A (p : I) := univ.filter (fun v => ∀ i ∈ p.1.val, G.Adj (f i) v)
  have size (p : I) : (univ.image f).card + Fintype.card I ≤ (A p).card := by
    let e : (↥p.1.val) ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using p.1.property)
    let t : Fin 3 → Fin s := fun i => (e.symm i).val
    have ti : Function.Injective t := Subtype.val_injective.comp e.symm.injective
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    refine (h t ti).trans (card_le_card ?_)
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    simpa [t] using (mem_filter.mp hv).2 (e ⟨i,hi⟩)
  obtain ⟨g,gi,hg⟩ := fresh A (univ.image f) size
  have disj (i) (p) : f i ≠ g p := fun he => (hg p).2 (mem_image.mpr ⟨i,mem_univ _,he⟩)
  have hi : Function.Injective (Sum.elim f g) := by
    rintro (i|u) (j|v) h
    · exact congrArg Sum.inl (inj h)
    · exact (disj i v h).elim
    · exact (disj j u h.symm).elim
    · exact congrArg Sum.inr (gi h)
  apply free
  refine ⟨⟨⟨Sum.elim f g,?_⟩,hi⟩⟩
  rintro a b adj
  rcases (fromRel_adj _ _ _).mp adj with ⟨_,(⟨i,e,k,rfl,rfl,ie⟩|⟨i,e,k,rfl,rfl,ie⟩)⟩
  · exact (mem_filter.mp (hg (e,k)).1).2 i ie
  · exact ((mem_filter.mp (hg (e,k)).1).2 i ie).symm

/-- Split a finite set into disjoint blocks. Counting transversals gives
many bad triples whenever each transversal contains one bad triple.
The blocks also recover the three constrained coordinates from their values. -/
lemma many_sparse {V : Type} {s : ℕ} (R : Finset V) (B : Finset (Fin 3 → V))
    (cover : ∀ g : Fin s → V, Function.Injective g → (∀ i, g i ∈ R) →
      ∃ t : Fin 3 → Fin s, Function.Injective t ∧ g ∘ t ∈ B) :
    R.card ^ 3 ≤ (2 * (s+1))^3 * (1 + B.card) := by
  let l := R.card / (s+1)
  have hlo : (s+1)*l ≤ R.card := Nat.mul_div_le _ _
  have hhi : R.card < (s+1)*(l+1) := by
    have := Nat.mod_add_div R.card (s+1)
    have h := Nat.mod_lt R.card (by omega : 0 < s+1)
    dsimp only [l]
    rw [mul_add,mul_one]
    omega
  by_cases hl : l = 0
  · rw [hl] at hhi
    simpa using (Nat.pow_le_pow_left (show R.card ≤ 2*(s+1) by omega) 3).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 1+B.card by omega))
  obtain ⟨sel⟩ : Nonempty (Fin s × Fin l ↪ ↥R) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
      exact (Nat.mul_le_mul_right l (Nat.le_succ s)).trans hlo)
  let pick (f : Fin s → Fin l) (i : Fin s) : V := (sel (i,f i)).val
  have hp (f) : Function.Injective (pick f) := by
    intro i j h
    exact congrArg Prod.fst (sel.injective (Subtype.ext h))
  let C (z : Fin 3 → V) := univ.filter (fun f : Fin s → Fin l =>
    ∃ t : Fin 3 → Fin s, Function.Injective t ∧ pick f ∘ t = z)
  have bound (z : Fin 3 → V) (_ : z ∈ B) : (C z).card ≤ l^(s-3) := by
    rcases (C z).eq_empty_or_nonempty with h|⟨f,hf⟩
    · simp [h]
    obtain ⟨t,ht,et⟩ := (mem_filter.mp hf).2
    let T := univ.image t
    have hT : T.card = 3 := by simp [T,card_image_of_injective _ ht]
    let L (i : Fin s) := if i ∈ T then ({f i} : Finset (Fin l)) else univ
    have sub : C z ⊆ Fintype.piFinset L := by
      intro g hg
      obtain ⟨u,_,eu⟩ := (mem_filter.mp hg).2
      refine Fintype.mem_piFinset.mpr fun i => ?_
      dsimp only [L]
      split
      · next h =>
          obtain ⟨j,_,rfl⟩ := mem_image.mp h
          have pair : (u j,g (u j)) = (t j,f (t j)) :=
            sel.injective (Subtype.ext (congrFun (eu.trans et.symm) j))
          obtain ⟨h1,h2⟩ := Prod.mk.inj pair
          rw [h1] at h2
          exact mem_singleton.mpr h2
      · exact mem_univ _
    apply (card_le_card sub).trans
    have per (i) : (L i).card = if i ∈ T then 1 else l := by
      by_cases h : i ∈ T <;> simp [L,h]
    rw [Fintype.card_piFinset]
    simp_rw [per]
    rw [prod_ite,← sdiff_eq_filter,prod_const_one,one_mul,prod_const,
        card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hT]
  have sub : (univ : Finset (Fin s → Fin l)) ⊆ B.biUnion C := by
    intro f _
    obtain ⟨t,ht,hb⟩ := cover (pick f) (hp f) (fun i => (sel (i,f i)).property)
    exact mem_biUnion.mpr ⟨_,hb,mem_filter.mpr ⟨mem_univ _,t,ht,rfl⟩⟩
  have h := (card_le_card sub).trans (card_biUnion_le_card_mul B C _ bound)
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin] at h
  have hs : 3 ≤ s := by
    let f : Fin s → Fin l := fun _ => ⟨0,Nat.pos_of_ne_zero hl⟩
    obtain ⟨t,ht,_⟩ := cover (pick f) (hp f) (fun i => (sel (i,f i)).property)
    simpa using Fintype.card_le_of_injective t ht
  have h3 : l^3 ≤ B.card := by
    apply le_of_mul_le_mul_right _ (pow_pos (Nat.pos_of_ne_zero hl) (s-3))
    rwa [← pow_add,Nat.add_sub_of_le hs]
  have hr : R.card ≤ 2*(s+1)*l := calc
    _ ≤ (s+1)*(l+1) := hhi.le
    _ ≤ (s+1)*(2*l) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  refine (Nat.pow_le_pow_left hr 3).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Count ordered triples in the rows of an incidence table. -/
lemma trip_count {V W : Type} (A : Finset V) (B : Finset W) (I : V → W → Prop) :
    (∑ x ∈ A, (B.filter (I x)).card ^ 3) =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 => B), (A.filter fun x => ∀ j, I x (y j)).card := by
  conv_rhs =>
    simp only [card_filter]
    rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter]
  have eq : (Fintype.piFinset (fun _ : Fin 3 => B)).filter (fun y => ∀ j, I x (y j)) =
      Fintype.piFinset (fun _ : Fin 3 => B.filter (I x)) := by
    ext y
    simp [Fintype.mem_piFinset, forall_and]
  rw [eq, Fintype.card_piFinset_const]

/-- A forbidden complete expansion controls the third moment of triple
codegrees. In each common neighbourhood we count sparse triples using
disjoint blocks. Counting back from the sparse side costs at most M³. -/
lemma third_moment (s : ℕ) :
    ∃ C : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n))
    (_ : (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G),
      (∑ t : Fin 3 → Fin n, (univ.filter fun v => ∀ i, G.Adj (t i) v).card ^ 3) ≤ C*n^3 := by
  let M := s + Fintype.card ({e : Finset (Fin s) // e.card = 3} × Fin 3)
  let A := (2*(s+1))^3
  refine ⟨A*(1+M^3),?_⟩
  intro n G free
  let T := (univ : Finset (Fin 3 → Fin n))
  let I (u : Fin 3 → Fin n) (v : Fin n) := ∀ j, G.Adj (u j) v
  let R (u) := univ.filter (I u)
  let B := T.filter (fun u => (R u).card < M)
  let L (t : Fin 3 → Fin n) := B.filter (fun u => ∀ i, I u (t i))
  have one (t) : (R t).card ^ 3 ≤ A * (1+(L t).card) := by
    refine many_sparse (s := s) _ _ ?_
    intro g inj hr
    obtain ⟨k,hk,h⟩ := find_sparse G free g inj
    refine ⟨k,hk,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,?_⟩⟩
    exact fun i j => ((mem_filter.mp (hr (k j))).2 i).symm
  have ht : T.card = n ^ 3 := by simp [T]
  have low : (∑ t ∈ T, (L t).card) ≤ n^3 * M^3 := by
    have eq : Fintype.piFinset (fun _ : Fin 3 => (univ : Finset (Fin n))) = T := by
      ext t
      simp [T]
    have h := trip_count B univ I
    rw [eq] at h
    have e : (∑ u ∈ B, (R u).card ^ 3) = ∑ t ∈ T, (L t).card := by
      refine Eq.trans ?_ (h.trans ?_)
      · refine sum_congr rfl fun u _ => ?_
        congr 2
        ext v
        simp [R,I]
      · refine sum_congr rfl fun t _ => ?_
        apply congrArg Finset.card
        ext u
        simp [L,I]
    rw [← e]
    calc
      _ ≤ ∑ _u ∈ B, M^3 := sum_le_sum fun u hu =>
          Nat.pow_le_pow_left (le_of_lt (mem_filter.mp hu).2) 3
      _ = B.card * M^3 := by simp
      _ ≤ n^3 * M^3 := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq ht)
  calc
    _ ≤ ∑ t ∈ T, A * (1+(L t).card) := sum_le_sum fun t _ => one t
    _ = A * (n^3 + ∑ t ∈ T, (L t).card) := by rw [← mul_sum,sum_add_distrib]; simp [ht]
    _ ≤ A * (n^3 + n^3 * M^3) := Nat.mul_le_mul_left _ (Nat.add_le_add_left low _)
    _ = _ := by ring

/-- Power mean in a form that also handles zero cardinality. -/
lemma sum_cube {V : Type} (S : Finset V) (f : V → ℕ) :
    (∑ i ∈ S, f i)^3 ≤ S.card^2 * ∑ i ∈ S, (f i)^3 := by
  have a : (∑ i ∈ S, f i)^2 ≤ S.card * ∑ i ∈ S, (f i)^2 := by
    simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := f) (f := fun _ => 1)
      (g := fun i => f i ^ 2) (by simp) (by simp) (by simp)
  have b : (∑ i ∈ S, (f i)^2)^2 ≤ (∑ i ∈ S, f i) * ∑ i ∈ S, (f i)^3 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := fun i => (f i)^2)
      (by simp) (by simp) (fun _ _ => le_of_eq (by ring))
  rcases Nat.eq_zero_or_pos (∑ i ∈ S, f i) with h|h
  · simp [h]
  apply le_of_mul_le_mul_left _ h
  calc
    _ = ((∑ i ∈ S, f i)^2)^2 := by ring
    _ ≤ (S.card * ∑ i ∈ S, (f i)^2)^2 := Nat.pow_le_pow_left a _
    _ = S.card^2 * (∑ i ∈ S, (f i)^2)^2 := mul_pow _ _ _
    _ ≤ S.card^2 * ((∑ i ∈ S, f i) * ∑ i ∈ S, (f i)^3) := Nat.mul_le_mul_left _ b
    _ = _ := by ring

/-- Count triples of incident vertices by the two sides of the relation. -/
lemma first_lower {V W : Type} (U : Finset V) (B : Finset W)
    (I : V → W → Prop) (d : ℕ) (large : ∀ x ∈ U, d ≤ (B.filter (I x)).card) :
    (U.card*d)^3 ≤ B.card^2 *
      ∑ t ∈ Fintype.piFinset (fun _ : Fin 3 => U), (B.filter fun w => ∀ i, I (t i) w).card := by
  let f (w) := (U.filter fun x => I x w).card
  have a : U.card*d ≤ ∑ w ∈ B, f w := calc
    _ = ∑ _x ∈ U, d := by simp
    _ ≤ ∑ x ∈ U, (B.filter (I x)).card := sum_le_sum large
    _ = _ := by simp only [f, card_filter]; rw [sum_comm]
  refine (Nat.pow_le_pow_left a 3).trans ((sum_cube B f).trans ?_)
  apply le_of_eq
  congr 1
  have eq := trip_count B U (fun w x => I x w)
  exact eq

/-- First and second factorial moments. On any set above degree d+1, the
other witnesses to a triple contribute at least d³/n² times the first
moment. This survives arbitrary variations in the witness degrees. -/
lemma factorial_moments {n d : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (large : ∀ x ∈ U, d + 1 ≤ G.degree x) :
    let T := Fintype.piFinset (fun _ : Fin 3 => U)
    let c (t : Fin 3 → Fin n) := (univ.filter fun v => ∀ i, G.Adj (t i) v).card
    (U.card*d)^3 ≤ n^2 * ∑ t ∈ T, c t ∧
    d^3 * ∑ t ∈ T, c t ≤ n^2 * ∑ t ∈ T, c t * (c t - 1) := by
  intro T c
  let R (v : Fin n) := U.filter fun x => G.Adj x v
  let C (t : Fin 3 → Fin n) := univ.filter fun v => ∀ i, G.Adj (t i) v
  have deg (x) : (univ.filter (G.Adj x)).card = G.degree x := by
    rw [← card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext v
    simp
  have b (x) (hx : x ∈ U) : d ≤ (univ.filter (G.Adj x)).card :=
    (Nat.le_succ d).trans ((large x hx).trans_eq (deg x).symm)
  constructor
  · have h := first_lower U univ G.Adj d b
    rw [card_univ,Fintype.card_fin] at h
    refine h.trans (le_of_eq ?_)
    apply congrArg (n^2 * ·)
    refine sum_congr rfl fun t _ => ?_
    dsimp only [c]
  have row (v : Fin n) :
      d^3 * (R v).card^3 ≤ n^2 * ∑ t ∈ T, if v ∈ C t then c t - 1 else 0 := by
    let B := (univ : Finset (Fin n)).erase v
    let S := Fintype.piFinset (fun _ : Fin 3 => R v)
    have bb (x) (hx : x ∈ R v) : d ≤ (B.filter (G.Adj x)).card := by
      have h := large x (mem_filter.mp hx).1
      have eq : B.filter (G.Adj x) = (univ.filter (G.Adj x)).erase v := by
        ext u
        simp [B]
      rw [eq,card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩),deg]
      omega
    have eq : S = T.filter (fun t => v ∈ C t) := by
      ext t
      simp [S,T,R,C,Fintype.mem_piFinset,forall_and]
    rw [← sum_filter,← eq, mul_comm,← mul_pow]
    refine (first_lower (R v) B G.Adj d bb).trans ?_
    apply Nat.mul_le_mul (Nat.pow_le_pow_left (by simpa using card_le_univ B) 2)
    refine sum_le_sum fun t ht => le_of_eq ?_
    have hv := (mem_filter.mp (eq ▸ ht : t ∈ T.filter fun t => v ∈ C t)).2
    have h : B.filter (fun w => ∀ i, G.Adj (t i) w) = (C t).erase v := by
      ext u
      simp [B,C]
    rw [h,card_erase_of_mem hv]
  have first : (∑ v, (R v).card^3) = ∑ t ∈ T, c t := by
    have h := trip_count univ U (fun v x => G.Adj x v)
    refine Eq.trans ?_ (h.trans ?_)
    · refine sum_congr rfl fun v _ => ?_
      congr 2
    · refine sum_congr rfl fun t _ => ?_
      dsimp only [c]
  calc
    _ = ∑ v, d^3 * (R v).card^3 := by rw [← mul_sum,first]
    _ ≤ ∑ v, n^2 * ∑ t ∈ T, if v ∈ C t then c t - 1 else 0 :=
      sum_le_sum fun v _ => row v
    _ = _ := by
      rw [← mul_sum, sum_comm]
      apply congrArg (n^2 * ·)
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]

/-- Finite Hölder for the last two moments on the support. -/
lemma sum_sq_cube {V : Type} (S : Finset V) (f : V → ℕ) :
    (∑ i ∈ S, (f i)^2)^3 ≤ S.card * (∑ i ∈ S, (f i)^3)^2 := by
  have a : (∑ i ∈ S, f i)^2 ≤ S.card * ∑ i ∈ S, (f i)^2 := by
    simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := f) (f := fun _ => 1)
      (g := fun i => f i ^ 2) (by simp) (by simp) (by simp)
  have b : (∑ i ∈ S, (f i)^2)^2 ≤ (∑ i ∈ S, f i) * ∑ i ∈ S, (f i)^3 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := fun i => (f i)^2)
      (by simp) (by simp) (fun _ _ => le_of_eq (by ring))
  rcases Nat.eq_zero_or_pos (∑ i ∈ S, (f i)^2) with h|h
  · simp [h]
  apply le_of_mul_le_mul_left _ h
  calc
    _ = ((∑ i ∈ S, (f i)^2)^2)^2 := by ring
    _ ≤ ((∑ i ∈ S, f i) * ∑ i ∈ S, (f i)^3)^2 := Nat.pow_le_pow_left b _
    _ = (∑ i ∈ S, f i)^2 * (∑ i ∈ S, (f i)^3)^2 := mul_pow _ _ _
    _ ≤ (S.card * ∑ i ∈ S, (f i)^2) * (∑ i ∈ S, (f i)^3)^2 := Nat.mul_le_mul_right _ a
    _ = _ := by ring

/-- Only triples with at least three witnesses make a positive contribution
to the excess of the second factorial moment over the first. -/
lemma rich_count {V : Type} (T : Finset V) (c : V → ℕ) {K : ℕ}
    (h : (K+1) * (∑ t ∈ T, c t) ≤ K * ∑ t ∈ T, c t * (c t - 1)) :
    (∑ t ∈ T, c t) ≤ K * ∑ t ∈ T with 3 ≤ c t, (c t)^2 := by
  let R := T.filter fun t => 3 ≤ c t
  have low : (∑ t ∈ T, c t * (c t - 1)) ≤ (∑ t ∈ T, c t) + ∑ t ∈ R, (c t)^2 := by
    dsimp only [R]
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro t _
    split
    · exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (by rw [sq]; omega)
    · next hn =>
      have : c t - 1 ≤ 1 := by omega
      simpa using Nat.mul_le_mul_left (c t) this
  have le : (∑ t ∈ T, c t) ≤ K * ∑ t ∈ R, (c t)^2 := by
    have hh := h.trans (Nat.mul_le_mul_left K low)
    rw [add_mul,one_mul,mul_add] at hh
    omega
  exact le

/-- A sharp unit threshold on the vertex degrees suffices to force
a quantitative number of rich triples on every subset. -/
lemma weighted_forcing {n d K : ℕ} (hn : 0 < n) (gap : (K+1)*n^2 ≤ K*d^3)
    (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (large : ∀ x ∈ U, d + 1 ≤ G.degree x) :
    let T := Fintype.piFinset (fun _ : Fin 3 => U)
    let c (t : Fin 3 → Fin n) := (univ.filter fun v => ∀ i, G.Adj (t i) v).card
    U.card ^ 3 ≤ K * ∑ t ∈ T with 3 ≤ c t, (c t)^2 := by
  intro T c
  obtain ⟨first,second⟩ := factorial_moments G U large
  let A := ∑ t ∈ T, c t
  let B := ∑ t ∈ T, c t * (c t - 1)
  change (U.card*d)^3 ≤ n^2 * A at first
  change d^3*A ≤ n^2 * B at second
  have h : (K+1)*A ≤ K*B := by
    apply le_of_mul_le_mul_left _ (pow_pos hn 2)
    calc
      _ = ((K+1)*n^2)*A := by ring
      _ ≤ K*d^3*A := Nat.mul_le_mul_right _ gap
      _ = K*(d^3*A) := by ring
      _ ≤ K*(n^2*B) := Nat.mul_le_mul_left _ second
      _ = _ := by ring
  have dn : n^2 ≤ d^3 := by
    have hk : 0 < K := by
      by_contra! h
      rw [show K = 0 by omega] at gap
      simp [hn.ne'] at gap
    apply le_of_mul_le_mul_left _ hk
    exact (Nat.mul_le_mul_right _ (Nat.le_succ K)).trans gap
  have ac : U.card ^ 3 ≤ A := by
    apply le_of_mul_le_mul_right _ (pow_pos hn 2)
    calc
      _ ≤ U.card^3 * d^3 := Nat.mul_le_mul_left _ dn
      _ = (U.card*d)^3 := (mul_pow _ _ _).symm
      _ ≤ n^2 * A := first
      _ = _ := by ring
  exact ac.trans (rich_count T c h)

/-- Interpolate the weighted bound with the third moment. -/
lemma forcing {n d K : ℕ} (hn : 0 < n) (gap : (K+1)*n^2 ≤ K*d^3)
    (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (large : ∀ x ∈ U, d + 1 ≤ G.degree x) :
    let T := Fintype.piFinset (fun _ : Fin 3 => U)
    let c (t : Fin 3 → Fin n) := (univ.filter fun v => ∀ i, G.Adj (t i) v).card
    U.card ^ 9 ≤ K^3 * (T.filter fun t => 3 ≤ c t).card * (∑ t ∈ T, (c t)^3)^2 := by
  intro T c
  let R := T.filter fun t => 3 ≤ c t
  have le : U.card ^ 3 ≤ K * ∑ t ∈ R, (c t)^2 := weighted_forcing hn gap G U large
  rw [show (9:ℕ) = 3*3 from rfl, pow_mul]
  have incl : ∑ t ∈ R, (c t)^3 ≤ ∑ t ∈ T, (c t)^3 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)
  apply (Nat.pow_le_pow_left le 3).trans
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ ((sum_sq_cube R c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left incl 2)))

/-- The only possible loss to unbounded codegrees is quantified by the
second moment on the upper tail. -/
lemma capped {V : Type} (T : Finset V) (c : V → ℕ) {K L x : ℕ}
    (weight : x ≤ K * ∑ t ∈ T with 3 ≤ c t, (c t)^2)
    (tail : 2*K * (∑ t ∈ T with L < c t, (c t)^2) ≤ x) :
    x ≤ 2*K*L^2 * (T.filter fun t => 3 ≤ c t).card := by
  let R := T.filter fun t => 3 ≤ c t
  let H := T.filter fun t => L < c t
  have split : (∑ t ∈ R, (c t)^2) ≤ L^2*R.card + ∑ t ∈ H, (c t)^2 := by
    calc
      _ ≤ ∑ t ∈ R, (L^2 + if L < c t then (c t)^2 else 0) := by
        apply sum_le_sum
        intro t _
        split
        · omega
        · next h => simpa using Nat.pow_le_pow_left (le_of_not_gt h) 2
      _ = L^2*R.card + ∑ t ∈ R with L < c t, (c t)^2 := by
        rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm R.card]
      _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (filter_subset _ _)) (by simp)) _
  change x ≤ K * ∑ t ∈ R, (c t)^2 at weight
  change 2*K * (∑ t ∈ H, (c t)^2) ≤ x at tail
  have le : 2*x ≤ 2*K*(L^2*R.card + ∑ t ∈ H, (c t)^2) :=
    (Nat.mul_le_mul_left 2 (weight.trans (Nat.mul_le_mul_left _ split))).trans_eq
      (by rw [mul_assoc])
  rw [mul_add,← mul_assoc (2*K) (L^2) R.card] at le
  change x ≤ 2*K*L^2 * R.card
  omega

/-- A positive fraction of the vertices beat a rounding-safe threshold
whose cube exceeds n² by a fixed factor. -/
lemma high_block {η Λ : ℝ} (hη : 0 < η) (hΛ : 0 < Λ) :
    ∃ (K : ℕ) (β : ℝ), 0 < K ∧ 0 < β ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), (∀ v, (G.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) →
      (1+η)*(n : ℝ)^(5/3 : ℝ) < 2*(G.edgeFinset.card : ℝ) →
      ∃ (d : ℕ) (X : Finset (Fin n)), β*n ≤ X.card ∧
        (K+1)*n^2 ≤ K*d^3 ∧ ∀ x ∈ X, d + 1 ≤ G.degree x := by
  obtain ⟨K,hK⟩ := exists_nat_gt (4/η)
  have kpos : 0 < (K:ℝ) := lt_trans (by positivity) hK
  refine ⟨K,η/(2*Λ),by exact_mod_cast kpos,by positivity,?_⟩
  let z (n : ℕ) := (n : ℝ)^(2/3:ℝ)
  have top : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_gt_atTop (4/η),eventually_ge_atTop 1] with n hz hn
  intro G cap dense
  let d := ⌊(1+η/2)*z n⌋₊
  let X := univ.filter (fun v => d < G.degree v)
  have zpos : 0 < z n := lt_trans (by positivity) hz
  have z3 : (z n)^3 = (n:ℝ)^2 := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  have z5 : (n : ℝ)^(5/3:ℝ) = n * z n := by
    dsimp only [z]
    rw [show (5/3:ℝ)=1+2/3 by norm_num,Real.rpow_add (by positivity),Real.rpow_one]
  have dlo : (1+η/4)*z n ≤ (d:ℝ) := by
    have d1 : (1+η/2)*z n < (d:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ hη).mp hz]
  have dhi : (d:ℝ) ≤ (1+η/2)*z n := Nat.floor_le (by positivity)
  have gap : ((K:ℝ)+1)*(n:ℝ)^2 ≤ K*(d:ℝ)^3 := calc
    _ ≤ (K:ℝ)*(1+η/4)*(n:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [(div_lt_iff₀ hη).mp hK]
    _ ≤ (K:ℝ)*(1+η/4)^3*(n:ℝ)^2 := by
      gcongr
      exact le_self_pow₀ (by linarith) (by decide)
    _ = (K:ℝ)*((1+η/4)*z n)^3 := by rw [mul_pow,z3]; ring
    _ ≤ _ := by gcongr
  refine ⟨d,X,?_,by exact_mod_cast gap,fun x hx => (mem_filter.mp hx).2⟩
  have hsum : (∑ v, (G.degree v : ℝ)) = 2*G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have ub : (∑ v, (G.degree v : ℝ)) ≤ n*((1+η/2)*z n) + X.card*(Λ*z n) := by
    calc
      _ ≤ ∑ v, ((1+η/2)*z n + if v ∈ X then Λ*z n else 0) := by
        apply sum_le_sum
        intro v _
        split
        · exact (cap v).trans (le_add_of_nonneg_left (by positivity))
        · next h =>
          have hv : G.degree v ≤ d := by simpa [X] using h
          rw [add_zero]
          exact (Nat.cast_le.mpr hv).trans dhi
      _ = _ := by
        rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
        simp
  rw [z5,← hsum] at dense
  apply le_of_mul_le_mul_right _ zpos
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2*Λ)).mpr
  linarith

/-- Every subset of the high block has an explicit supply of triples with
at least three common neighbours. The ninth power is relative to the
ambient n. In particular no positive-density cut can be empty. -/
lemma polynomial_block (s : ℕ) {η Λ : ℝ} (hη : 0 < η) (hΛ : 0 < Λ) :
    ∃ B : ℕ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
      (∀ v, (G.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) →
      (1+η)*(n : ℝ)^(5/3 : ℝ) < 2*(G.edgeFinset.card : ℝ) →
      ∃ X : Finset (Fin n), n ≤ B*X.card ∧
        ∀ U ⊆ X, U.card^9 ≤ B*n^6 *
          ((Fintype.piFinset (fun _ : Fin 3 => U)).filter (fun t =>
            3 ≤ (univ.filter fun v => ∀ i, G.Adj (t i) v).card)).card := by
  obtain ⟨C,mom⟩ := third_moment s
  obtain ⟨K,β,hK,hβ,high⟩ := high_block hη hΛ
  obtain ⟨L,hL⟩ := exists_nat_gt (1/β)
  let B := L + K^3*C^2 + 1
  refine ⟨B, Nat.succ_pos _,?_⟩
  filter_upwards [high,eventually_gt_atTop 0] with n hn np
  intro G free cap dense
  obtain ⟨d,X,size,gap,large⟩ := hn G cap dense
  have sm : n ≤ B*X.card := by
    have le : 1 ≤ (B:ℝ)*β :=
      ((div_lt_iff₀ hβ).mp hL).le.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show L ≤ B by dsimp [B]; omega)) hβ.le)
    have rr : (n:ℝ) ≤ (B:ℝ)*X.card := calc
      _ = 1*(n:ℝ) := (one_mul _).symm
      _ ≤ ((B:ℝ)*β)*n := mul_le_mul_of_nonneg_right le (by positivity)
      _ = (B:ℝ)*(β*n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left size (by positivity)
    exact_mod_cast rr
  refine ⟨X,sm,?_⟩
  intro U sub
  let T := Fintype.piFinset (fun _ : Fin 3 => U)
  let c (t : Fin 3 → Fin n) := (univ.filter fun v => ∀ i, G.Adj (t i) v).card
  let A := (T.filter fun t => 3 ≤ c t).card
  have ub : (∑ t ∈ T, (c t)^3) ≤ C*n^3 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ T) (by simp)).trans (mom G free)
  have cut : K^3*C^2 ≤ B := by dsimp only [B]; omega
  calc
    _ ≤ K^3 * A * (∑ t ∈ T, (c t)^3)^2 :=
      forcing np gap G U (fun x hx => large x (sub hx))
    _ ≤ K^3 * A * (C*n^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ub 2)
    _ = K^3*C^2*n^6*A := by ring
    _ ≤ B*n^6*A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cut)

/-- Replace one coordinate of a dense relation by an entire pattern
inside its fibre. The constants are integral and work on non-uniform
fibres, including empty ones. -/
lemma lift_leg {V W Z : Type} [DecidableEq V] {s n k l y z : ℕ} (hn : 0 < n)
    (X : Finset V) (Y : Finset W) (Zs : Finset Z) (Q : Finset (Fin s → V))
    (sx : X.card ≤ n) (sy : Y.card ≤ y) (sz : Zs.card ≤ z)
    (rich : ∀ U ⊆ X, n ≤ 2*k*U.card →
      n^s ≤ l * (Q.filter (fun f => ∀ i, f i ∈ U)).card)
    (E : V → W → Z → Prop)
    (dense : n*y*z ≤ k * ∑ b ∈ Y, ∑ c ∈ Zs, (X.filter (fun a => E a b c)).card) :
    n^s*y*z ≤ (2*k*l) * ∑ f ∈ Q, ∑ b ∈ Y, (Zs.filter fun c => ∀ i, E (f i) b c).card := by
  let L (b c) := X.filter fun a => E a b c
  let T (b c) := Q.filter (fun f => ∀ i, E (f i) b c)
  have row (b c) : n^s * (2*k*(L b c).card) ≤
      n*n^s + (n*(2*k*l)) * (T b c).card := by
    by_cases h : n ≤ 2*k*(L b c).card
    · have sub : Q.filter (fun f => ∀ i, f i ∈ L b c) ⊆ T b c := by
        intro f hf
        exact mem_filter.mpr ⟨(mem_filter.mp hf).1,fun i => (mem_filter.mp ((mem_filter.mp hf).2 i)).2⟩
      have ha := (rich (L b c) (filter_subset _ _) h).trans (Nat.mul_le_mul_left _ (card_le_card sub))
      have hb : (L b c).card ≤ n := (card_filter_le _ _).trans sx
      refine le_trans (Nat.mul_le_mul ha (Nat.mul_le_mul_left (2*k) hb)) ?_
      apply le_add_left
      exact le_of_eq (by ring)
    · apply le_trans (Nat.mul_le_mul_left _ (le_of_not_ge h))
      rw [mul_comm (n^s)]
      omega
  let p := ∑ b ∈ Y, ∑ c ∈ Zs, (L b c).card
  let q := ∑ b ∈ Y, ∑ c ∈ Zs, (T b c).card
  have sm : n^s * (2*k*p) ≤ Y.card * (Zs.card * (n*n^s)) + (n*(2*k*l))*q := by
    have hh := sum_le_sum (s := Y) fun b _ => sum_le_sum (s := Zs) fun c _ => row b c
    rw [show Y.card * (Zs.card * (n*n^s)) = n*(Zs.card*(Y.card*n^s)) by ring]
    simpa only [p,q,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] using hh
  have hq : q = ∑ f ∈ Q, ∑ b ∈ Y, (Zs.filter fun c => ∀ i, E (f i) b c).card := by
    simp only [q,T,card_filter]
    rw [sum_comm (s := Q)]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
  rw [← hq]
  have low : 2*(n*(n^s*y*z)) ≤ n^s * (2*k*p) := by
    calc
      _ = n^s * (2*(n*y*z)) := by ring
      _ ≤ n^s * (2*(k*p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ dense)
      _ = _ := by ring
  have hi : Y.card * (Zs.card * (n*n^s)) ≤ n*(n^s*y*z) := by
    exact (Nat.mul_le_mul sy (Nat.mul_le_mul_right _ sz)).trans_eq (by ring)
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc n (2*k*l) q]
  omega

/-- Splice three compatible copies according to their branch colours.
The two unused entries in each coordinate account for the exact fibre loss. -/
lemma splice_bound {n s : ℕ} (Q U : Finset (Fin s → Fin n)) (b : Fin s → Fin 3)
    (R : (Fin s → Fin n) → (Fin s → Fin n) → (Fin s → Fin n) → Prop)
    (use : ∀ f ∈ Q, ∀ g ∈ Q, ∀ h ∈ Q, R f g h →
      (fun i => if b i = 0 then f i else if b i = 1 then g i else h i) ∈ U) :
    (∑ h ∈ Q, ∑ g ∈ Q, (Q.filter fun f => R f g h).card) ≤ U.card*(n^s*n^s) := by
  let V := Fin s → Fin n
  let T := (Q ×ˢ Q ×ˢ Q).filter fun t => R t.2.2 t.2.1 t.1
  let mix (p : V × V × V) : V × V × V :=
    (fun i => if b i = 0 then p.1 i else if b i = 1 then p.2.1 i else p.2.2 i,
     fun i => if b i = 1 then p.1 i else p.2.1 i,
     fun i => if b i = 2 then p.1 i else p.2.2 i)
  have inv : Function.Involutive mix := by
    rintro ⟨f,g,h⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i <;>
      simp only [mix] <;> generalize b i = k <;> fin_cases k <;> rfl
  let swap (p : V × V × V) : V × V × V := (p.2.2,p.2.1,p.1)
  have rev : Function.Involutive swap := fun _ => rfl
  have sm : Set.MapsTo (mix ∘ swap) (T : Set (V × V × V)) (↑(U ×ˢ (univ : Finset V) ×ˢ (univ : Finset V))) := by
    rintro ⟨h,g,f⟩ hp
    obtain ⟨hQ,r⟩ := mem_filter.mp hp
    simp only [mem_product] at hQ
    exact mem_product.mpr ⟨use f hQ.2.2 g hQ.2.1 h hQ.1 r,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
  have le := card_le_card_of_injOn _ sm (inv.injective.comp rev.injective).injOn
  simpa only [T,card_filter,sum_product,card_product,card_univ,V,Fintype.card_fun,
    Fintype.card_fin] using le

/-- Lift a dense triple to a complete product of three families of copies.
One coordinate of a pattern in the conclusion may use any of the families. -/
lemma glue {n s k : ℕ} (hn : 0 < n) (X : Finset (Fin n)) (Q U : Finset (Fin s → Fin n))
    (E : Fin n → Fin n → Fin n → Prop) (b : Fin s → Fin 3) (L : ℕ → ℕ)
    (rich : ∀ a : ℕ, ∀ Y ⊆ X, n ≤ a*Y.card →
      n^s ≤ L a * (Q.filter (fun f => ∀ i, f i ∈ Y)).card)
    (dense : n*n*n ≤ k * ∑ y ∈ X, ∑ z ∈ X, (X.filter (fun x => E x y z)).card)
    (use : ∀ f ∈ Q, ∀ g ∈ Q, ∀ h ∈ Q, (∀ a b c, E (f a) (g b) (h c)) →
      (fun i => if b i = 0 then f i else if b i = 1 then g i else h i) ∈ U) :
    let M := fun u => 2*u*L (2*u)
    n^s ≤ M (M (M k)) * U.card := by
  intro M
  have sx : X.card ≤ n := by simpa using card_le_univ X
  have sq : Q.card ≤ n^s := by simpa using card_le_univ Q
  have h1 := lift_leg hn X X X Q sx sx sx (rich (2*k)) E dense
  have h2 := lift_leg (k := M k) hn X Q X Q sx sq sx (rich (2*M k))
    (fun y f z => ∀ i, E (f i) y z) (by
      rw [mul_comm n (n^s)]
      refine h1.trans (le_of_eq ?_)
      apply congrArg (M k * ·)
      refine sum_congr rfl fun f _ => ?_
      simp only [card_filter]
      rw [sum_comm]
      congr! 5)
  have h3 := lift_leg (k := M (M k)) hn X Q Q Q sx sq sq (rich (2*M (M k)))
    (fun z g f => ∀ j i, E (f i) (g j) z) (by
      rw [show n*n^s*n^s = n^s*n^s*n by ring]
      refine h2.trans (le_of_eq ?_)
      apply congrArg (M (M k) * ·)
      refine sum_congr rfl fun g _ => sum_congr rfl fun f _ => ?_
      apply congrArg Finset.card
      ext z
      simp)
  let R (f g h : Fin s → Fin n) := ∀ l j i, E (f i) (g j) (h l)
  have bound := splice_bound Q U b R fun f hf g hg h hh e =>
    use f hf g hg h hh fun i j l => e l j i
  apply le_of_mul_le_mul_right _ (show 0 < n^s*n^s by positivity)
  rw [← mul_assoc, mul_assoc (M _) U.card]
  refine h3.trans (Nat.mul_le_mul_left _ (le_trans (le_of_eq ?_) bound))
  refine sum_congr rfl fun h _ => sum_congr rfl fun g _ => ?_
  apply congrArg Finset.card
  ext f
  simp [R]

/- Count maps from the iterated ternary system of depth d. Vertices can
carry arbitrary addresses. Only triples whose addresses separate in all
three directions at the first difference impose constraints. -/
set_option maxHeartbeats 1000000 in
lemma ternary_maps (s B d : ℕ) :
    ∃ L : ℕ → ℕ, ∀ {n : ℕ}, 0 < n → ∀ X : Finset (Fin n),
    ∀ E : Fin n → Fin n → Fin n → Prop,
    (∀ U ⊆ X, U.card^9 ≤ B*n^6 * ∑ y ∈ U, ∑ z ∈ U, (U.filter fun x => E x y z).card) →
    ∀ a : ℕ, n ≤ a*X.card → ∀ b : ℕ → Fin s → Fin 3,
    n^s ≤ L a * ((Fintype.piFinset (fun _ : Fin s => X)).filter fun f =>
      ∀ i j k, ∀ h < d, (∀ t < h, b t i = b t j ∧ b t i = b t k) →
        b h i = 0 → b h j = 1 → b h k = 2 → E (f i) (f j) (f k)).card := by
  induction d with
  | zero =>
    refine ⟨fun a => a^s,?_⟩
    intro n hn X E dense a ha b
    simpa [Fintype.card_piFinset_const,mul_pow] using Nat.pow_le_pow_left ha s
  | succ d ih =>
    obtain ⟨L,ih⟩ := ih
    let M (k) := 2*k*L (2*k)
    refine ⟨fun a => M (M (M (a^9*B))),?_⟩
    intro n hn X E dense a ha b
    let R (f : Fin s → Fin n) : Prop := ∀ i j k, ∀ h < d,
      (∀ t < h, b (t+1) i = b (t+1) j ∧ b (t+1) i = b (t+1) k) →
      b (h+1) i = 0 → b (h+1) j = 1 → b (h+1) k = 2 → E (f i) (f j) (f k)
    let Q := (Fintype.piFinset (fun _ : Fin s => X)).filter R
    have rich (k : ℕ) (Y : Finset (Fin n)) (sub : Y ⊆ X) (size : n ≤ k*Y.card) :
        n^s ≤ L k * (Q.filter (fun f => ∀ i, f i ∈ Y)).card := by
      have h := ih hn Y E (fun U h => dense U (h.trans sub)) k size (fun t => b (t+1))
      refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro f hf
      obtain ⟨hf,hr⟩ := mem_filter.mp hf
      have hh := Fintype.mem_piFinset.mp hf
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => sub (hh i),hr⟩,hh⟩
    have count : n*n*n ≤ a^9*B * ∑ y ∈ X, ∑ z ∈ X, (X.filter fun x => E x y z).card := by
      apply le_of_mul_le_mul_right _ (pow_pos hn 6)
      calc
        _ = n^9 := by ring
        _ ≤ (a*X.card)^9 := Nat.pow_le_pow_left ha 9
        _ = a^9*X.card^9 := mul_pow _ _ _
        _ ≤ _ := (Nat.mul_le_mul_left (a^9) (dense X (Subset.refl _))).trans_eq (by ring)
    apply glue hn X Q _ E (b 0) L rich count
    intro f hf g hg h hh cross
    obtain ⟨fX,fr⟩ := mem_filter.mp hf
    obtain ⟨gX,gr⟩ := mem_filter.mp hg
    obtain ⟨hX,hr⟩ := mem_filter.mp hh
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩
    · intro i
      split_ifs
      · exact Fintype.mem_piFinset.mp fX _
      · exact Fintype.mem_piFinset.mp gX _
      · exact Fintype.mem_piFinset.mp hX _
    · intro i j k a ha pref pi pj pk
      cases a with
      | zero => simpa [pi,pj,pk] using cross i j k
      | succ a =>
        have pe := pref 0 (Nat.succ_pos a)
        have tail (u) (hu : u < a) := pref (u+1) (by omega)
        have ord : a < d := by omega
        simp only [← pe.1, ← pe.2]
        split
        · exact fr i j k a ord tail pi pj pk
        · split
          · exact gr i j k a ord tail pi pj pk
          · exact hr i j k a ord tail pi pj pk

/-- Delete maps with coinciding entries. Charging n extensions to each
collision keeps the count valid even at arity zero or one. -/
lemma injectify {s n k : ℕ} (hn : 0 < n) (size : 2*k*(s*s) ≤ n)
    (U : Finset (Fin s → Fin n)) (many : n^s ≤ k*U.card) :
    n^s ≤ (2*k) * (U.filter Function.Injective).card := by
  let I := (univ : Finset (Fin s × Fin s))
  let C (p : Fin s × Fin s) := U.filter (fun f => p.1 ≠ p.2 ∧ f p.1 = f p.2)
  have each (p : Fin s × Fin s) : n*(C p).card ≤ n^s := by
    let F (z : Fin n × (Fin s → Fin n)) := Function.update z.2 p.1 z.1
    have hi : Set.InjOn F (↑((univ : Finset (Fin n)) ×ˢ C p)) := by
      rintro ⟨x,f⟩ hf ⟨y,g⟩ hg h
      obtain ⟨hne,hf⟩ := (mem_filter.mp (mem_product.mp hf).2).2
      have hg := (mem_filter.mp (mem_product.mp hg).2).2.2
      have eq (i : Fin s) (h1 : i ≠ p.1) : f i = g i := by
        simpa [F,h1] using congrFun h i
      refine Prod.ext ?_ (funext fun i => ?_)
      · simpa [F] using congrFun h p.1
      · by_cases he : i = p.1
        · subst i
          exact hf.trans ((eq p.2 hne.symm).trans hg.symm)
        · exact eq i he
    have hc := card_le_card_of_injOn F (t := univ) (fun _ _ => mem_univ _) hi
    simpa using hc
  have bad : n*(I.biUnion C).card ≤ s*s*n^s := calc
    _ ≤ n*∑ p ∈ I, (C p).card := Nat.mul_le_mul_left n card_biUnion_le
    _ = ∑ p ∈ I, n*(C p).card := mul_sum _ _ _
    _ ≤ ∑ _p ∈ I, n^s := sum_le_sum fun p _ => each p
    _ = _ := by simp [I,mul_assoc]
  let J := U.filter Function.Injective
  have incl : U ⊆ J ∪ I.biUnion C := by
    intro f hf
    by_cases h : Function.Injective f
    · exact mem_union_left _ (mem_filter.mpr ⟨hf,h⟩)
    · simp only [Function.Injective,not_forall] at h
      obtain ⟨i,j,hij,ne⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨(i,j),mem_univ _,mem_filter.mpr ⟨hf,ne,hij⟩⟩)
  have total := (card_le_card incl).trans (card_union_le _ _)
  have loss : (2*k)*(n*(I.biUnion C).card) ≤ n*n^s := calc
    _ ≤ 2*k*(s*s*n^s) := Nat.mul_le_mul_left _ bad
    _ ≤ n*n^s := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ size
  have tot : 2*(n*n^s) ≤ n*((2*k)*J.card) + (2*k)*(n*(I.biUnion C).card) := calc
    _ ≤ 2*(n*(k*(J.card+(I.biUnion C).card))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (many.trans (Nat.mul_le_mul_left _ total)))
    _ = _ := by ring
  change n^s ≤ 2*k*J.card
  apply le_of_mul_le_mul_left _ hn
  omega

/-- Pass from ordered triples expressed as functions to the three layers
of a count by coordinates. Only the forward inequality is needed. -/
lemma order_trip {V : Type} (X : Finset V) (E : V → V → V → Prop)
    (P : (Fin 3 → V) → Prop) (h : ∀ t, P t → E (t 0) (t 1) (t 2)) :
    ((Fintype.piFinset (fun _ : Fin 3 => X)).filter P).card ≤
      ∑ y ∈ X, ∑ z ∈ X, (X.filter (fun x => E x y z)).card := by
  let T := (Fintype.piFinset (fun _ : Fin 3 => X)).filter P
  let A := (X ×ˢ X ×ˢ X).filter fun z => E z.2.2 z.1 z.2.1
  let F (t : Fin 3 → V) := (t 1,t 2,t 0)
  have incl : Set.MapsTo F ↑T ↑A := by
    intro t ht
    obtain ⟨hx,hp⟩ := mem_filter.mp ht
    have mem := Fintype.mem_piFinset.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem _,mem_product.mpr ⟨mem _,mem _⟩⟩,h t hp⟩
  have inj : Function.Injective F := by
    intro t u he
    obtain ⟨h1,h2,h0⟩ := (show t 1 = u 1 ∧ t 2 = u 2 ∧ t 0 = u 0 by simpa [F] using he)
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact (card_le_card_of_injOn F incl inj.injOn).trans_eq (by simp only [A,card_filter,sum_product])

/-- Supersaturation for every subgraph of an iterated ternary hypergraph
under a hereditary ninth-power lower bound. All constants are uniform
over the ambient order and over the choice of the high block. -/
lemma ternary_density (s B : ℕ) (P : Finset (Fin s) → Prop)
    (addresses : (∃ (d : ℕ) (b : ℕ → Fin s → Fin 3), ∀ e, P e →
      ∃ (i j k : Fin s) (h : ℕ), e = {i,j,k} ∧ h < d ∧
        (∀ t < h, b t i = b t j ∧ b t i = b t k) ∧
        b h i = 0 ∧ b h j = 1 ∧ b h k = 2)) :
    ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (X : Finset (Fin n)) (E : Finset (Fin n) → Prop),
    n ≤ B*X.card →
    (∀ Y ⊆ X, Y.card^9 ≤ B*n^6 *
      ((Fintype.piFinset (fun _ : Fin 3 => Y)).filter fun t => E (univ.image t)).card) →
    ∃ U : Finset (Fin s → Fin n), n^s ≤ j*U.card ∧
      ∀ f ∈ U, Function.Injective f ∧ ∀ e, P e → E (e.image f) := by
  obtain ⟨d,b,addr⟩ := addresses
  obtain ⟨L,step⟩ := ternary_maps s B d
  refine ⟨2 * L B,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*L B*(s*s))] with n hn size
  intro X E hx dense
  let R (x y z : Fin n) := E {x,y,z}
  have d1 (Y) (h : Y ⊆ X) :
      Y.card^9 ≤ B*n^6 * ∑ y ∈ Y, ∑ z ∈ Y, (Y.filter fun x => R x y z).card := by
    refine (dense Y h).trans (Nat.mul_le_mul_left _ (order_trip Y R _ ?_))
    intro t ht
    have eq : univ.image t = {t 0,t 1,t 2} := by
      rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
      simp
    rw [eq] at ht
    exact ht
  have hh := step hn X R d1 B hx b
  refine ⟨_,injectify hn size _ hh,?_⟩
  intro f hf
  obtain ⟨hf,inj⟩ := mem_filter.mp hf
  refine ⟨inj,?_⟩
  intro e he
  obtain ⟨i,j,k,h,rfl,hd,pref,hi,hj,hk⟩ := addr e he
  simpa [R] using (mem_filter.mp hf).2 i j k h hd pref hi hj hk

/-- Rephrase a count of ordered common-neighbour triples on a set. -/
lemma support_eq {n : ℕ} (G : SimpleGraph (Fin n)) (Y : Finset (Fin n))
    (E : Finset (Fin n) → Prop)
    (he : ∀ e, E e ↔ 3 ≤ (univ.filter fun v => ∀ x ∈ e, G.Adj x v).card) :
    ((Fintype.piFinset (fun _ : Fin 3 => Y)).filter fun t => E (univ.image t)).card =
    ((Fintype.piFinset (fun _ : Fin 3 => Y)).filter fun t =>
      3 ≤ (univ.filter fun v => ∀ i, G.Adj (t i) v).card).card := by
  apply congrArg Finset.card
  ext t
  simp only [mem_filter,he]
  have h : (univ.filter fun v => ∀ x ∈ univ.image t, G.Adj x v) =
      (univ.filter fun v => ∀ i, G.Adj (t i) v) := by
    ext v
    simp
  rw [h]

lemma support_pull {s n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin s → Fin n)
    (e : Finset (Fin s)) :
    (univ.filter fun v => ∀ x ∈ e.image f, G.Adj x v).card =
      (univ.filter fun v => ∀ i ∈ e, G.Adj (f i) v).card := by
  apply congrArg Finset.card
  ext v
  simp

/-- Direct graph-theoretic conclusion for the full ternary class. The
number of witnesses required for each base triple is three. -/
theorem frequent_expansion (s : ℕ) (P : Finset (Fin s) → Prop)
    (addresses : (∃ (d : ℕ) (b : ℕ → Fin s → Fin 3), ∀ e, P e →
      ∃ (i j k : Fin s) (h : ℕ), e = {i,j,k} ∧ h < d ∧
        (∀ t < h, b t i = b t j ∧ b t i = b t k) ∧
        b h i = 0 ∧ b h j = 1 ∧ b h k = 2))
    {η Λ : ℝ} (hη : 0 < η) (hΛ : 0 < Λ) :
    ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
    (∀ v, (G.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) →
    (1+η)*(n : ℝ)^(5/3 : ℝ) < 2*(G.edgeFinset.card : ℝ) →
    ∃ U : Finset (Fin s → Fin n), n^s ≤ j*U.card ∧
      ∀ f ∈ U, Function.Injective f ∧ ∀ e, P e →
        3 ≤ (univ.filter (fun v => ∀ i ∈ e, G.Adj (f i) v)).card := by
  obtain ⟨B,_,block⟩ := polynomial_block s hη hΛ
  obtain ⟨j,maps⟩ := ternary_density s B P addresses
  refine ⟨j,?_⟩
  filter_upwards [block,maps] with n hn hm
  intro G free cap dense
  obtain ⟨X,sx,rich⟩ := hn G free cap dense
  let E := (fun e : Finset (Fin n) => 3 ≤ (univ.filter fun v => ∀ x ∈ e, G.Adj x v).card)
  obtain ⟨U,hu,h⟩ := hm X E sx (fun Y sub =>
    (rich Y sub).trans_eq (congrArg (B*n^6 * ·) (support_eq G Y E (fun _ => Iff.rfl)).symm))
  refine ⟨U,hu,fun f hf => ⟨(h f hf).1,fun e he => ?_⟩⟩
  exact ((h f hf).2 e he).trans_eq (support_pull G f e)

end E713Links

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R2

open E713Links

/-- Uniform supersaturation in the non-ternary case of the ordered
pair-colour criterion of Reiher, Rödl and Schacht, Theorem 1.2 in
https://arxiv.org/abs/1706.08873. The use of ordered triples with
repetition in the test changes at most quadratically many terms. -/
def H1 : Prop :=
  ∀ (s : ℕ) (q : Fin s → Fin s → Fin 3),
    let P := fun e : Finset (Fin s) => e.card = 3 ∧ ∃ i j k, i < j ∧ j < k ∧ e = {i,j,k} ∧
      q i j = 0 ∧ q i k = 1 ∧ q j k = 2
    ¬ (∃ (d : ℕ) (b : ℕ → Fin s → Fin 3), ∀ e, P e →
      ∃ (i j k : Fin s) (h : ℕ), e = {i,j,k} ∧ h < d ∧
        (∀ t < h, b t i = b t j ∧ b t i = b t k) ∧
        b h i = 0 ∧ b h j = 1 ∧ b h k = 2) →
    ∀ D : ℕ, 0 < D → ∃ M j N : ℕ, ∀ (n : ℕ) (Y : Finset (Fin n)) (E : Finset (Fin n) → Prop),
      N ≤ Y.card →
      (∀ U ⊆ Y, Y.card ≤ M*U.card → U.card^3 ≤ D *
        ((Fintype.piFinset (fun _ : Fin 3 => U)).filter fun t => E (univ.image t)).card) →
      ∃ V : Finset (Fin s → Fin n), Y.card^s ≤ j*V.card ∧
        ∀ f ∈ V, Function.Injective f ∧ ∀ e, P e → E (e.image f)

/-- A local upper-tail question for common-neighbour counts. Inside
a high-degree block, find a linear-sized subblock where at most half
the necessary second moment can be lost to codegrees above L. Only
one relative scale M is tested at a time, but the cutoff L must be
chosen first. This is the open graph estimate. -/
def H2 : Prop :=
  ∀ (s K : ℕ) (β Λ : ℝ), 0 < K → 0 < β → 0 < Λ →
    ∃ L : ℕ, 0 < L ∧ ∀ M : ℕ, ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (SimpleGraph.fromRel (fun (a b : Fin s ⊕ ({e : Finset (Fin s) // e.card = 3} × Fin 3)) =>
      ∃ i e k, a = Sum.inl i ∧ b = Sum.inr (e,k) ∧ i ∈ e.val)).Free G →
      (∀ v, (G.degree v : ℝ) ≤ Λ*(n : ℝ)^(2/3 : ℝ)) →
      ∀ (d : ℕ) (X : Finset (Fin n)), β*n ≤ X.card →
      (K+1)*n^2 ≤ K*d^3 → (∀ x ∈ X, d + 1 ≤ G.degree x) →
      ∃ Y ⊆ X, n ≤ A*Y.card ∧
        ∀ U ⊆ Y, Y.card ≤ M*U.card →
          let c (t : Fin 3 → Fin n) := (univ.filter fun v => ∀ i, G.Adj (t i) v).card
          2*K * (∑ t ∈ Fintype.piFinset (fun _ : Fin 3 => U) with L < c t, (c t)^2) ≤ U.card^3

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro rrs cut s q η Λ hη hΛ
  let P := fun e : Finset (Fin s) => e.card = 3 ∧ ∃ i j k, i < j ∧ j < k ∧ e = {i,j,k} ∧
      q i j = 0 ∧ q i k = 1 ∧ q j k = 2
  by_cases addr : (∃ (d : ℕ) (b : ℕ → Fin s → Fin 3), ∀ e, P e →
      ∃ (i j k : Fin s) (h : ℕ), e = {i,j,k} ∧ h < d ∧
        (∀ t < h, b t i = b t j ∧ b t i = b t k) ∧
        b h i = 0 ∧ b h j = 1 ∧ b h k = 2)
  · exact frequent_expansion s P addr hη hΛ
  obtain ⟨K,β,hK,hβ,high⟩ := high_block hη hΛ
  obtain ⟨L,hL,tail⟩ := cut s K β Λ hK hβ hΛ
  obtain ⟨M,j,N,sup⟩ := rrs s q addr (2*K*L^2) (by positivity)
  obtain ⟨A,pick⟩ := tail M
  refine ⟨A^s*j,?_⟩
  filter_upwards [high,pick,eventually_gt_atTop (A*N)] with n hn ht hN
  intro G free cap dense
  obtain ⟨d,X,sx,gap,large⟩ := hn G cap dense
  obtain ⟨Y,sub,sy,light⟩ := ht G free cap d X sx gap large
  have ny : N ≤ Y.card := by
    by_contra! h
    exact hN.not_ge (sy.trans (Nat.mul_le_mul_left _ h.le))
  let E := (fun e : Finset (Fin n) => 3 ≤ (univ.filter fun v => ∀ x ∈ e, G.Adj x v).card)
  obtain ⟨V,hv,h⟩ := sup n Y E ny (by
    intro U hy big
    rw [support_eq G U E (fun _ => Iff.rfl)]
    have w := weighted_forcing (show 0 < n by omega) gap G U
      (fun x hx => large x (sub (hy hx)))
    exact capped _ _ w (light U hy big))
  refine ⟨V,?_,fun f hf => ⟨(h f hf).1,fun e he => ?_⟩⟩
  · calc
      _ ≤ (A*Y.card)^s := Nat.pow_le_pow_left sy s
      _ = A^s * Y.card^s := mul_pow _ _ _
      _ ≤ A^s * (j*V.card) := Nat.mul_le_mul_left _ hv
      _ = _ := by ring
  · exact ((h f hf).2 e he).trans_eq (support_pull G f e)

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R2

