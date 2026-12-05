import OMAStatements.S_arxiv_1911_11038
import Mathlib

/-!
# Nicklasson's strict-subpartition conjecture

Credit: @changeMa37.
Source: L. Nicklasson, Subalgebras generated in degree two with minimal Hilbert function,
Mathematica Scandinavica 127 (2021), Appendix B, https://doi.org/10.7146/math.scand.a-122603.

Let d be the sum of the omitted parts and write d=Tₖ+q for triangular Tₖ and 0≤q≤k.
The proof counts test partitions failing a suffix condition. An omission of length below
k is compared with the singleton omission and the balanced omission of length k.
At maximum length, common failures are removed first, and equality at rank q forces the
balanced pattern itself. For k≥64 the comparison follows from bounds on binomial tails.
For k<64 a finite table supplies thresholds; binomial-ratio monotonicity propagates each
check to all larger dimensions. Every numerical check is evaluated by the Lean kernel.

PR #169132 used ordered omission thresholds in a large-deficit subrange. The two competing
counts, the maximum-length treatment and the unrestricted comparison establish the full result.
-/

/-! Complementary suffix counts. Complementation exchanges the two suffix-count inequalities. The finite-set bijection expresses the number of strict subpartitions as 2^N minus the number of failed tests. -/

namespace Nicklasson

open Finset

def ground (N : ℕ) : Finset ℕ := Icc 1 N

def tri (k : ℕ) := (k+1).choose 2

def sumParts (S : Finset ℕ) := ∑ a ∈ S, a

def above (S : Finset ℕ) (x : ℕ) := (S.filter (x ≤ ·)).card

def subpart (S A : Finset ℕ) := ∀ x ∈ S, above S x ≤ above A x

def badSet (N : ℕ) (O : Finset ℕ) : Finset (Finset ℕ) :=
  (ground N).powerset.filter fun Z => ∃ x ∈ O, above Z x < above O x

noncomputable def goodSet (N : ℕ) (A : Finset ℕ) : Finset (Finset ℕ) := by
  classical exact (ground N).powerset.filter (fun S => subpart S A)

def lexO (k q : ℕ) := (ground (k+1)).erase (k+1-q)

def smallCount (N k : ℕ) := ∑ j ∈ range k, N.choose j

def lexCount (N k q : ℕ) := smallCount N k + if q = 0 then 0 else (N-(k+1-q)).choose (q-1)

theorem tri_step (k : ℕ) : tri (k+1) = tri k + (k+1) := by
  unfold tri
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

theorem decomp (d : ℕ) : ∃ k q, q ≤ k ∧ d = tri k + q := by
  induction d with
  | zero => exact ⟨0,0,by decide,by decide⟩
  | succ d ih =>
    obtain ⟨k,q,hq,he⟩ := ih
    by_cases h : q=k
    · exact ⟨k+1,0,by omega,by rw [tri_step]; omega⟩
    · exact ⟨k,q+1,by omega,by omega⟩

theorem tri_ge (k : ℕ) : k ≤ tri k := by
  induction k with
  | zero => decide
  | succ k ih => rw [tri_step]; omega

theorem tri_gt {k : ℕ} (h : 2 ≤ k) : k+1 ≤ tri k := by
  obtain ⟨a,rfl⟩ : ∃ a, k=a+1 := ⟨k-1,by omega⟩
  have := tri_ge a
  rw [tri_step]
  omega

theorem sum_ground (N : ℕ) : sumParts (ground N) = tri N := by
  induction N with
  | zero => decide
  | succ N ih =>
    have hset : ground (N+1) = insert (N+1) (ground N) := by ext x; simp [ground]; omega
    have hnot : N+1 ∉ ground N := by simp [ground]
    rw [hset,tri_step,← ih]
    simp [sumParts,hnot,add_comm]

theorem complement_sum {N : ℕ} {A : Finset ℕ} (h : A ⊆ ground N) :
    sumParts (ground N \ A) + sumParts A = tri N := by
  rw [←sum_ground]
  exact sum_sdiff h

theorem decomp_lexO {k q : ℕ} (hq : q ≤ k) : sumParts (lexO k q) = tri k + q := by
  have hm : k+1-q ∈ ground (k+1) := by simp [ground]; omega
  have hs := Finset.sum_erase_add (ground (k+1)) (fun x : ℕ => x) hm
  change sumParts (lexO k q) + (k+1-q) = sumParts (ground (k+1)) at hs
  rw [sum_ground,tri_step] at hs
  omega

theorem suffix_nonmember {S A : Finset ℕ} (h : subpart S A) (x : ℕ) :
    above S x ≤ above A x := by
  classical
  let U := S.filter (x ≤ ·)
  by_cases hU : U.Nonempty
  · let y := U.min' hU
    have hy : y ∈ U := min'_mem _ _
    have hyx : x ≤ y := (mem_filter.mp hy).2
    have hsame : U = S.filter (y ≤ ·) := by
      ext z
      exact ⟨fun hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, min'_le _ _ hz⟩,
        fun hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, hyx.trans (mem_filter.mp hz).2⟩⟩
    have hh := h y (mem_filter.mp hy).1
    calc
      above S x = above S y := congrArg Finset.card hsame
      _ ≤ above A y := hh
      _ ≤ above A x := card_le_card (fun z hz =>
        mem_filter.mpr ⟨(mem_filter.mp hz).1, hyx.trans (mem_filter.mp hz).2⟩)
  · exact (show above S x = 0 from card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hU)) ▸ Nat.zero_le _

theorem above_complement {N x : ℕ} {S : Finset ℕ} (h : S ⊆ ground N) :
    above (ground N \ S) x + above S x = above (ground N) x := by
  unfold above
  have he : (ground N \ S).filter (x ≤ ·) = (ground N).filter (x ≤ ·) \ S.filter (x ≤ ·) := by
    ext z
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [he]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ h)

theorem subpart_complement {N : ℕ} {A S : Finset ℕ} (hA : A ⊆ ground N) (hS : S ⊆ ground N) :
    subpart S A ↔ subpart (ground N \ A) (ground N \ S) := by
  have equiv (x : ℕ) := And.intro (above_complement (x:=x) hA) (above_complement (x:=x) hS)
  constructor
  · intro h x _
    have := suffix_nonmember h x
    have := equiv x
    omega
  · intro h x _
    have := suffix_nonmember h x
    have := equiv x
    omega

theorem comp_invol {N : ℕ} {S : Finset ℕ} (h : S ⊆ ground N) : ground N \ (ground N \ S) = S := by
  ext x
  simp only [mem_sdiff]
  exact ⟨by tauto,fun hx => ⟨h hx,by tauto⟩⟩

theorem bad_plus_good {N : ℕ} {A : Finset ℕ} (hA : A ⊆ ground N) :
    (badSet N (ground N \ A)).card + (goodSet N A).card = 2^N := by
  classical
  let P := (ground N).powerset
  let B := P.filter (fun S => ¬ subpart S A)
  have hi {S : Finset ℕ} (hS : S ⊆ ground N) :
      ¬ subpart S A ↔ ∃ x ∈ ground N \ A, above (ground N \ S) x < above (ground N \ A) x := by
    rw [subpart_complement hA hS]
    simp only [subpart, not_forall, not_le, exists_prop]
  have hr : B.card = (badSet N (ground N \ A)).card := by
    apply Finset.card_bij' (fun S _ => ground N \ S) (fun S _ => ground N \ S)
    · intro S hS
      obtain ⟨hp,hh⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,(hi (mem_powerset.mp hp)).mp hh⟩
    · intro Z hZ
      obtain ⟨hp,hh⟩ := mem_filter.mp hZ
      have hin : Z ⊆ ground N := mem_powerset.mp hp
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr sdiff_subset,(hi sdiff_subset).mpr ?_⟩
      rwa [comp_invol hin]
    · intro S hS
      exact comp_invol (mem_powerset.mp (mem_filter.mp hS).1)
    · intro S hS
      exact comp_invol (mem_powerset.mp (mem_filter.mp hS).1)
  rw [←hr,add_comm]
  change (P.filter (fun S => subpart S A)).card + (P.filter (fun S => ¬ subpart S A)).card = _
  rw [card_filter_add_card_filter_not]
  simp [P,ground]

theorem good_ncard (N : ℕ) (A : Finset ℕ) :
    {S : Finset ℕ | S ⊆ ground N ∧ subpart S A}.ncard = (goodSet N A).card := by
  classical
  rw [←Set.ncard_coe_finset]
  congr 1
  ext S
  change (S ⊆ ground N ∧ subpart S A) ↔ S ∈ (ground N).powerset.filter (fun T => subpart T A)
  simp only [mem_filter,mem_powerset]

end Nicklasson

/-! The singleton and balanced omissions. A singleton excludes every omission entirely below its part. At maximum length k, every test with fewer than k omissions fails. The balanced candidate also excludes the size-k tests containing the complete low interval. -/

namespace Nicklasson

open Finset

theorem card_ground (N : ℕ) : (ground N).card = N := by simp [ground]

theorem lex_card {k q : ℕ} (hq : q ≤ k) : (lexO k q).card = k := by
  have hh : k+1-q ∈ ground (k+1) := by simp [ground]; omega
  simp [lexO,card_erase_of_mem hh,card_ground]

theorem small_family_count (D : Finset ℕ) (k : ℕ) :
    (D.powerset.filter (fun Z => Z.card < k)).card = smallCount D.card k := by
  classical
  have he : D.powerset.filter (fun Z => Z.card<k) = (range k).biUnion (fun j => D.powersetCard j) := by
    ext Z
    simp only [mem_filter,mem_powerset,mem_biUnion,mem_range,mem_powersetCard]
    exact ⟨fun h=>⟨Z.card,h.2,h.1,rfl⟩,fun ⟨j,hj,hs,hh⟩=>⟨hs,hh.trans_lt hj⟩⟩
  rw [he,card_biUnion]
  · simp [smallCount,card_powersetCard]
  · intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro Z hi hj
    exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

theorem small_is_bad {N : ℕ} {O Z : Finset ℕ} (hZ : Z ⊆ ground N) (hs : Z.card < O.card) :
    Z ∈ badSet N O := by
  refine mem_filter.mpr ⟨mem_powerset.mpr hZ,?_⟩
  by_contra! h
  have hu := suffix_nonmember (show subpart O Z from h) 0
  simp [above] at hu
  omega

theorem singleton_bound {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    2^(d-1) ≤ (badSet N {d}).card := by
  have hs : (ground (d-1)).powerset ⊆ badSet N {d} := by
    intro Z hZ
    have hZ := mem_powerset.mp hZ
    have hc : Z.filter (d ≤ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hz' := mem_Icc.mp (hZ (mem_filter.mp hz).1)
      have := (mem_filter.mp hz).2
      omega
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (fun z hz => ?_),d,mem_singleton_self _,?_⟩
    · have := mem_Icc.mp (hZ hz)
      exact mem_Icc.mpr ⟨this.1,by omega⟩
    · simp [above,hc]
      exact ⟨d, mem_filter.mpr ⟨mem_singleton_self _,le_rfl⟩⟩
  simpa [card_ground] using card_le_card hs

theorem lex_bound {N k q : ℕ} (hq : q ≤ k) (hN : k+1 ≤ N) :
    lexCount N k q ≤ (badSet N (lexO k q)).card := by
  let small := (ground N).powerset.filter fun Z => Z.card < k
  have hsmall : small ⊆ badSet N (lexO k q) := by
    intro Z hZ
    obtain ⟨hsub,hsize⟩ := mem_filter.mp hZ
    apply small_is_bad (mem_powerset.mp hsub)
    simpa [lex_card hq] using hsize
  have csmall : small.card = smallCount N k := by
    simpa [small,card_ground] using small_family_count (ground N) k
  by_cases hq0 : q=0
  · rw [lexCount,if_pos hq0,add_zero,← csmall]
    exact card_le_card hsmall
  let z := k+1-q
  have zpos : 0 < z := by dsimp [z]; omega
  have zkle : z ≤ k := by dsimp [z]; omega
  let H := Icc (z+1) N
  let Z0 := ground z
  let pick := fun D : Finset ℕ => Z0 ∪ D
  let extra := (H.powersetCard (q-1)).image pick
  have hcH : H.card = N-z := by simp [H]
  have de (D : Finset ℕ) (hd : D ⊆ H) : (pick D).filter (z+1 ≤ ·) = D := by
    ext u
    simp only [pick,mem_filter,mem_union,Z0,ground,mem_Icc]
    constructor
    · rintro ⟨hu|hu, hhigh⟩ <;> first | exact hu | omega
    · intro hu
      exact ⟨Or.inr hu,(mem_Icc.mp (hd hu)).1⟩
  have cextra : extra.card = (N-z).choose (q-1) := by
    rw [show extra = (H.powersetCard (q-1)).image pick from rfl,card_image_of_injOn]
    · simp [card_powersetCard,hcH]
    · intro D hD E hE he
      rw [← de D (mem_powersetCard.mp hD).1, ←de E (mem_powersetCard.mp hE).1,he]
  have cadrk (D : Finset ℕ) (hD : D ∈ H.powersetCard (q-1)) : (pick D).card = k := by
    obtain ⟨hd,hc⟩ := mem_powersetCard.mp hD
    have dis : Disjoint Z0 D := by
      rw [disjoint_left]
      intro u hu hU
      have := (mem_Icc.mp hu).2
      have := (mem_Icc.mp (hd hU)).1
      omega
    rw [show pick D = Z0 ∪ D from rfl,card_union_of_disjoint dis,hc,show Z0.card=z from card_ground z]
    dsimp [z]
    omega
  have hE : extra ⊆ badSet N (lexO k q) := by
    intro Z hz
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hz
    obtain ⟨hd,hc⟩ := mem_powersetCard.mp hD
    have hO : (lexO k q).filter (z+1 ≤ ·) = Icc (z+1) (k+1) := by
      ext u
      simp only [lexO,mem_erase,ground,mem_Icc,mem_filter]
      change ((u ≠ z ∧ 1 ≤ u ∧ u ≤ k+1) ∧ z+1 ≤ u) ↔ _
      omega
    have ht : z+1 ∈ lexO k q := by
      apply mem_erase.mpr
      exact ⟨show z+1≠z by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr ?_,z+1,ht,?_⟩
    · intro u hu
      rcases mem_union.mp hu with h|h
      · have := mem_Icc.mp h
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      · have := mem_Icc.mp (hd h)
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rw [above,above,de D hd,hO,hc,Nat.card_Icc]
      dsimp [z]
      omega
  have dis : Disjoint small extra := by
    rw [disjoint_left]
    intro Z hz he
    obtain ⟨D,hD,rfl⟩ := mem_image.mp he
    have := (mem_filter.mp hz).2
    have := cadrk D hD
    omega
  have bound := card_le_card (union_subset hsmall hE)
  rw [card_union_of_disjoint dis,csmall,cextra] at bound
  simpa [lexCount,hq0,z] using bound

end Nicklasson

/-! Conversion to the problem statement. The two candidate complements have exactly the allowed shapes. Select whichever actually excludes more tests. It suffices to bound every remaining parent shape by the larger of the two explicit lower bounds. -/

namespace Nicklasson

open Finset

def allowedShape (N : ℕ) (A : Finset ℕ) : Prop :=
  (∃ i ≤ N, A=(Icc 1 N).erase i) ∨
  (∃ j t : ℕ, 0<j ∧ j≤N ∧ t<j ∧ A=Icc j N ∪ (if t=0 then ∅ else {t}))

theorem small_sum_class {N : ℕ} {O : Finset ℕ} (hs : O ⊆ ground N)
    (h : sumParts O ≤ 2) : O = ∅ ∨ O = {sumParts O} := by
  classical
  rcases O.eq_empty_or_nonempty with hO | ⟨a,ha⟩
  · exact Or.inl hO
  right
  have hsing : O={a} := by
    ext b
    rw [mem_singleton]
    constructor
    · intro hb
      by_contra hba
      have hpair : {b,a} ⊆ O := by
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact hb
        · rwa [mem_singleton.mp hz]
      have htotal : (∑ x ∈ {b,a},x) ≤ sumParts O := sum_le_sum_of_subset hpair
      simp [hba] at htotal
      have := (mem_Icc.mp (hs ha)).1
      have := (mem_Icc.mp (hs hb)).1
      omega
    · rintro rfl
      exact ha
  rw [hsing]
  simp [sumParts]

theorem lex_shape {N k q : ℕ} (hk : 2 ≤ k) (hq : q ≤ k) (hN : tri k+q ≤ N) :
    lexO k q ⊆ ground N ∧ allowedShape N (ground N \ lexO k q) := by
  have hkn := tri_gt hk
  constructor
  · intro z hz
    have h := mem_Icc.mp (mem_of_mem_erase hz)
    exact mem_Icc.mpr ⟨h.1,by omega⟩
  · right
    by_cases hz : q=0
    · refine ⟨k+1,0,by omega,by omega,by omega,?_⟩
      ext x
      simp [lexO,ground,hz]
      omega
    · refine ⟨k+2,k+1-q,by omega,by omega,by omega,?_⟩
      have hnm : k+1-q ≠ 0 := by omega
      ext x
      simp [lexO,ground,hnm]
      omega

def BoundOther (N k q : ℕ) (O : Finset ℕ) : Prop :=
  (badSet N O).card ≤ max (2 ^ (tri k+q-1)) (lexCount N k q)

theorem root_of_bound
    (hb : ∀ (N k q : ℕ) (O : Finset ℕ), 2 ≤ k → q ≤ k → tri k + q ≤ N →
      O ⊆ ground N → sumParts O = tri k+q → O ≠ {tri k+q} → O ≠ lexO k q →
      BoundOther N k q O) : type_of% @OMA.S_arxiv_1911_11038.main := by
  classical
  change ∀ N v : ℕ, 0<N → 0<v → N.choose 2≤v → v≤tri N →
    ∃ A : Finset ℕ, (A ⊆ ground N ∧ sumParts A = v) ∧ allowedShape N A ∧
      ∀ S : Finset ℕ, (S ⊆ ground N ∧ sumParts S = v) →
        {μ : Finset ℕ | μ ⊆ ground N ∧ subpart μ A}.ncard ≤
        {μ : Finset ℕ | μ ⊆ ground N ∧ subpart μ S}.ncard
  intro N v hN hv hlo hhi
  let d := tri N-v
  have hdN : d ≤ N := by
    have h : tri N = N.choose 2 + N := by
      unfold tri; rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.add_comm]
    dsimp [d]; omega
  have hsum {S : Finset ℕ} (hs : S ⊆ ground N) (hvS : sumParts S=v) : sumParts (ground N \ S)=d := by
    have := complement_sum hs; dsimp [d]; omega
  have hright {O : Finset ℕ} (hs : O ⊆ ground N) (hvO : sumParts O=d) : sumParts (ground N \ O)=v := by
    have := complement_sum hs; dsimp [d] at hvO; omega
  by_cases hsmall : d≤2
  · let A := (ground N).erase d
    have hval {S : Finset ℕ} (hs : S⊆ground N) (hh : sumParts S=v) : S=A := by
      have hvS := hsum hs hh
      rcases small_sum_class (O:=ground N \ S) sdiff_subset (by omega) with he|he
      · have hd : d=0 := by simpa [he,sumParts] using hvS.symm
        have heq := comp_invol hs
        simp [he] at heq
        simpa [A,hd,ground] using heq.symm
      · rw [hvS] at he
        rw [← comp_invol hs,he,sdiff_singleton_eq_erase]
    have hsumA : sumParts A=v := by
      by_cases hd : d=0
      · have he : A=ground N := by simp [A,hd,ground]
        rw [he,sum_ground]
        dsimp [d] at hd; omega
      · have hin : d ∈ ground N := mem_Icc.mpr ⟨by omega,hdN⟩
        have h := sum_erase_add (ground N) (fun x : ℕ => x) hin
        change sumParts A + d = sumParts (ground N) at h
        rw [sum_ground] at h
        dsimp [d] at h; omega
    refine ⟨A,⟨erase_subset _ _,hsumA⟩,Or.inl ⟨d,hdN,rfl⟩,?_⟩
    intro S hS
    rw [hval hS.1 hS.2]
  obtain ⟨k,q,hq,hd⟩ := decomp d
  have hk : 2≤k := by
    by_contra! h
    interval_cases k <;> norm_num [tri,Nat.choose] at hd <;> omega
  have hkN : k+1 ≤ N := by have := tri_gt hk; omega
  let R : Finset ℕ := {d}
  let X := lexO k q
  have hR : R ⊆ ground N := by simp [R,ground,hdN]; omega
  have hX := lex_shape hk hq (show tri k+q≤N by omega)
  have hXR : allowedShape N (ground N \ R) :=
    Or.inl ⟨d,hdN,sdiff_singleton_eq_erase _ _⟩
  let W := if (badSet N R).card ≤ (badSet N X).card then X else R
  have hBig : (badSet N W).card = max (badSet N R).card (badSet N X).card := by
    by_cases h : (badSet N R).card ≤ (badSet N X).card <;> simp [W,h,max_def]
  have hspec : W ⊆ ground N ∧ sumParts W=d ∧ allowedShape N (ground N \ W) := by
    by_cases h : (badSet N R).card ≤ (badSet N X).card
    · rw [show W=X from if_pos h]
      exact ⟨hX.1,(decomp_lexO hq).trans hd.symm,hX.2⟩
    · rw [show W=R from if_neg h]
      exact ⟨hR,by simp [R,sumParts],hXR⟩
  refine ⟨ground N \ W,⟨sdiff_subset,hright hspec.1 hspec.2.1⟩,hspec.2.2,?_⟩
  intro S hS
  let O := ground N \ S
  have bound : (badSet N O).card ≤ (badSet N W).card := by
    rw [hBig]
    by_cases hOr : O=R
    · rw [hOr]; exact le_max_left _ _
    by_cases hOx : O=X
    · rw [hOx]; exact le_max_right _ _
    have hnum := hb N k q O hk hq (by omega) sdiff_subset ((hsum hS.1 hS.2).trans hd) (by simpa [R,hd] using hOr) hOx
    apply hnum.trans
    apply max_le_max
    · rw [← hd]; exact singleton_bound (by omega) hdN
    · exact lex_bound hq hkN
  rw [good_ncard,good_ncard]
  have h1 := bad_plus_good hS.1
  have h2 := bad_plus_good (show ground N \ W ⊆ ground N from sdiff_subset)
  rw [comp_invol hspec.1] at h2
  change (badSet N O).card + (goodSet N S).card = _ at h1
  omega

end Nicklasson

/-! Binomial bounds for one ordered threshold. The finite sums distinguish unrestricted failures from failures of tests with at least k omissions. -/

namespace Nicklasson

open Finset

def rankCut (d l j : ℕ) := (d - tri (j-1) - tri (l-j))/j

def shortEvent (N A j : ℕ) := 2^(A-1) * smallCount (N-A+1) j

def longEvent (N k A j : ℕ) := ∑ h ∈ range j,
  (N-A+1).choose h * ∑ z ∈ Icc (k-h) (A-1), (A-1).choose z

def shortSum (N d l : ℕ) := ∑ j ∈ Icc 1 l, shortEvent N (rankCut d l j) j

def longSum (N k q : ℕ) := smallCount N k +
  ∑ j ∈ Icc 1 (q-1), longEvent N k (rankCut (tri k+q) k j) j

def numericBound (N k q l : ℕ) : Prop :=
  (if l=k then longSum N k q else shortSum N (tri k+q) l) ≤
    max (2^(tri k+q-1)) (lexCount N k q)

end Nicklasson

/-! Extremal positions of omitted parts. The least sum of distinct integers above a fixed lower cutoff is attained by a consecutive interval. Equality at the last positive shift of a maximum-length omission forces the balanced candidate. -/

namespace Nicklasson
open Finset

theorem consecutive_minimum (S : Finset ℕ) (b : ℕ) (hb : ∀ x ∈ S, b ≤ x) :
    S.card*b + S.card.choose 2 ≤ sumParts S ∧
    (sumParts S=S.card*b+S.card.choose 2 → S=Ico b (b+S.card)) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp [sumParts]
  | insert a S ha ih =>
    have hnot : a ∉ S := fun h => (lt_irrefl _ (ha a h))
    have hab := hb a (mem_insert_self _ _)
    have hS : ∀ x ∈ S,b≤x := fun x hx => hb x (mem_insert_of_mem hx)
    have hc : S.card ≤ a-b := by
      simpa using card_le_card (show S ⊆ Ico b a from fun x hx => mem_Ico.mpr ⟨hS x hx,ha x hx⟩)
    have hc' : b+S.card≤a := by omega
    have hsum : sumParts (insert a S) = a+sumParts S := by simp [sumParts,hnot]
    rw [card_insert_of_notMem hnot,hsum,Nat.choose_succ_succ,Nat.choose_one_right,Nat.add_mul,one_mul]
    change (S.card*b+b+(S.card+S.card.choose 2) ≤ a+sumParts S) ∧
      (a+sumParts S = S.card*b+b+(S.card+S.card.choose 2) → insert a S=Ico b (b+(S.card+1)))
    obtain ⟨hbound,heq⟩ := ih hS
    constructor
    · omega
    · intro h
      have he : sumParts S=S.card*b+S.card.choose 2 := by omega
      have he' := heq he
      ext x
      rw [mem_insert,mem_Ico]
      have hx : x∈S ↔ b≤x ∧ x<b+S.card := by
        conv_lhs => rw [he']
        exact mem_Ico
      rw [hx]
      omega

theorem positive_minimum (S : Finset ℕ) (hb : ∀ x∈S,1≤x) : tri S.card ≤ sumParts S := by
  have h := (consecutive_minimum S 1 hb).1
  unfold tri
  rw [Nat.choose_succ_succ,Nat.choose_one_right]
  simpa [Nat.add_comm] using h

theorem length_le {O : Finset ℕ} {N k q : ℕ} (hg : O ⊆ ground N) (hq : q ≤ k)
    (ht : sumParts O = tri k+q) : O.card ≤ k := by
  have hL := positive_minimum O (fun x hx => (mem_Icc.mp (hg hx)).1)
  by_contra! h
  have hT : tri (k+1) ≤ tri O.card := Nat.choose_le_choose 2 (by omega)
  rw [tri_step] at hT
  omega

theorem rank_caps {N : ℕ} {O : Finset ℕ} (hg : O ⊆ ground N) {a : ℕ} (ha : a∈O) :
    let j := above O a
    1 ≤ j ∧ j≤O.card ∧ a ≤ rankCut (sumParts O) O.card j ∧
      rankCut (sumParts O) O.card j ≤ sumParts O := by
  let H := O.filter (a ≤ ·)
  let L := O \ H
  let j := above O a
  have haH : a∈H := mem_filter.mpr ⟨ha,le_rfl⟩
  have hJ : 1 ≤ j := card_pos.mpr ⟨a,haH⟩
  have hjcard : j ≤ O.card := card_le_card (filter_subset ..)
  have hLcard : L.card=O.card-j := card_sdiff_of_subset (filter_subset ..)
  have hH := (consecutive_minimum H a (fun _ hx => (mem_filter.mp hx).2)).1
  have hL := positive_minimum L (fun _ hx => (mem_Icc.mp (hg (mem_sdiff.mp hx).1)).1)
  have hsum : sumParts L+sumParts H=sumParts O := sum_sdiff (filter_subset ..)
  have hbase : tri (j-1) = H.card.choose 2 := by
    unfold tri
    rw [Nat.sub_add_cancel hJ]
    rfl
  rw [hLcard] at hL
  have cap : j*a ≤ sumParts O - tri (j-1) - tri (O.card-j) := by
    change j*a + H.card.choose 2 ≤ sumParts H at hH
    omega
  exact ⟨hJ,hjcard,(Nat.le_div_iff_mul_le hJ).mpr (by simpa [Nat.mul_comm] using cap),
    (Nat.div_le_self ..).trans (by omega)⟩

theorem rank_inj {O : Finset ℕ} : Set.InjOn (above O) (O:Set ℕ) := by
  intro x hx y hy he
  have ltRank {u v : ℕ} (hu : u∈O) (h : u<v) : above O v < above O u := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1,h.le.trans (mem_filter.mp hz).2⟩,?_⟩
    intro heq
    have hm : u ∈ O.filter (u ≤ ·) := mem_filter.mpr ⟨hu,le_rfl⟩
    rw [←heq] at hm
    exact h.not_ge (mem_filter.mp hm).2
  rcases lt_trichotomy x y with h|h|h
  · exact (he.not_gt (ltRank hx h)).elim
  · exact h
  · exact (he.not_lt (ltRank hy h)).elim

theorem tri_twice (k : ℕ) : 2*tri k = k*(k+1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [tri_step]; nlinarith

theorem extra_rank {N k q a : ℕ} {O : Finset ℕ} (hg : O ⊆ ground N) (hk : O.card=k)
    (hd : sumParts O = tri k+q) (hq : q≤k) (ha : a∈O) (hn : O≠lexO k q)
    (he : k - above O a +1 < a) : above O a < q := by
  let H := O.filter (a ≤ ·)
  let L := O \ H
  let j := above O a
  obtain ⟨hj,hjk,_,_⟩ := rank_caps hg ha
  change 1≤j at hj
  change j≤O.card at hjk
  change k-j+1<a at he
  have hc : L.card=k-j := by rw [←hk]; exact card_sdiff_of_subset (filter_subset ..)
  have h1 := consecutive_minimum H a (fun _ hx => (mem_filter.mp hx).2)
  have h2 := consecutive_minimum L 1 (fun _ hx => (mem_Icc.mp (hg (mem_sdiff.mp hx).1)).1)
  have hsum : sumParts L+sumParts H=sumParts O := sum_sdiff (filter_subset ..)
  have hHcard : H.card=j := rfl
  have heqtri (u : ℕ) : u + u.choose 2 = tri u := by
    unfold tri; rw [Nat.choose_succ_succ,Nat.choose_one_right]
  rw [hHcard] at h1
  rw [hc,Nat.mul_one,heqtri] at h2
  have hj1 : j.choose 2 = tri (j-1) := by unfold tri; rw [Nat.sub_add_cancel hj]
  rw [hj1] at h1
  have hj' : j≤k := hk ▸ hjk
  have hid : j*(k-j+1)+tri (j-1)+tri (k-j) = tri k := by
    have eqk : k - j + j=k := Nat.sub_add_cancel hj'
    have eqj : j-1+1=j := Nat.sub_add_cancel hj
    have t1 := tri_twice (j-1)
    rw [eqj] at t1
    have t2 := tri_twice (k-j)
    have t3 := tri_twice k
    have prod1 := congrArg (fun t:ℕ=>t*j) eqj
    have prod2 := congrArg (fun t:ℕ=>t*(t+1)) eqk
    change (j-1+1)*j=j*j at prod1
    change (k-j+j)*(k-j+j+1)=k*(k+1) at prod2
    nlinarith
  let a0 := k-j+1
  have gap : j*a0+j ≤ j*a := by have := Nat.mul_le_mul_left j (show a0+1 ≤ a by exact he); simpa [Nat.mul_add] using this
  change j*a0 + tri (j-1) + tri (k-j) = tri k at hid
  have hleH := h1.1
  have hleL := h2.1
  by_contra! hqj
  change q≤j at hqj
  have heJ : q=j := by omega
  have heA : a=a0+1 := by
    by_contra hne
    have greater := Nat.mul_le_mul_left j (show a0+2 ≤ a by dsimp [a0]; omega)
    rw [Nat.mul_add] at greater
    omega
  have eH := h1.2 (by omega)
  have eL := h2.2 (by omega)
  apply hn
  ext x
  have hor : x∈O ↔ x∈H ∨ x∈L := by
    dsimp [L,H]; simp only [mem_filter,mem_sdiff]; tauto
  rw [hor,eH,eL]
  simp only [lexO,ground,mem_erase,mem_Icc,mem_Ico]
  dsimp [a0] at heA
  omega

end Nicklasson

/-! Counting threshold failures. Split a test omission into lower and upper pieces. At maximum length, classify the upper piece by its cardinality before counting the lower piece. A union bound over ranks completes the reduction to numerical inequalities. -/

namespace Nicklasson
open Finset

def high (Z : Finset ℕ) (A : ℕ) := Z.filter (A ≤ ·)
def low (Z : Finset ℕ) (A : ℕ) := Z.filter (· < A)

def event (N A j : ℕ) := (ground N).powerset.filter (fun Z => above Z A<j)
def extraEvent (N k A j : ℕ) := (event N A j).filter (fun Z => k≤Z.card)

theorem split_union (Z : Finset ℕ) (A : ℕ) : high Z A ∪ low Z A = Z := by
  ext x
  simp only [high,low,mem_union,mem_filter]
  by_cases hx : A≤x <;> simp [hx,show x<A ↔ ¬A≤x from lt_iff_not_ge]

theorem split_inj (A : ℕ) : Function.Injective (fun Z : Finset ℕ => (high Z A,low Z A)) := by
  intro S T h
  rw [←split_union S A,←split_union T A,show high S A=high T A from congrArg Prod.fst h,
    show low S A=low T A from congrArg Prod.snd h]

theorem split_spec {N A : ℕ} {Z : Finset ℕ} (hZ : Z ⊆ ground N) :
    high Z A ⊆ Icc A N ∧ low Z A ⊆ Ico 1 A ∧ above Z A + (low Z A).card=Z.card := by
  constructor
  · intro z hz
    have h := mem_filter.mp hz
    exact mem_Icc.mpr ⟨h.2,(mem_Icc.mp (hZ h.1)).2⟩
  constructor
  · intro z hz
    have h := mem_filter.mp hz
    exact mem_Ico.mpr ⟨(mem_Icc.mp (hZ h.1)).1,h.2⟩
  · have hd : Disjoint (high Z A) (low Z A) := by
      rw [disjoint_left]
      intro x hx hy
      exact (mem_filter.mp hy).2.not_ge (mem_filter.mp hx).2
    exact (card_union_of_disjoint hd).symm.trans (congrArg Finset.card (split_union Z A))

theorem short_event_bound {N A j : ℕ} (hA : A≤N) : (event N A j).card ≤ shortEvent N A j := by
  let H := Icc A N
  let L := Ico 1 A
  let choices := (H.powerset.filter (fun Z => Z.card<j)) ×ˢ L.powerset
  have hs : (event N A j).card ≤ choices.card := by
    apply card_le_card_of_injOn (fun Z => (high Z A,low Z A)) _ (split_inj A).injOn
    intro Z hz
    obtain ⟨hs,hj⟩ := mem_filter.mp hz
    have h := split_spec (A:=A) (mem_powerset.mp hs)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr h.1,hj⟩,mem_powerset.mpr h.2.1⟩
  have cardH : H.card=N-A+1 := by simp [H]; omega
  have cardL : L.card=A-1 := by simp [L]
  simpa only [choices,card_product,small_family_count,card_powerset,cardH,cardL,shortEvent,
    Nat.mul_comm] using hs

theorem card_at_least (D : Finset ℕ) (b : ℕ) :
    (D.powerset.filter (fun Z => b≤Z.card)).card = ∑ z ∈ Icc b D.card, D.card.choose z := by
  classical
  have HE : D.powerset.filter (fun Z => b≤Z.card) = (Icc b D.card).biUnion (fun h => D.powersetCard h) := by
    ext Z
    simp only [mem_filter,mem_powerset,mem_biUnion,mem_Icc,mem_powersetCard]
    exact ⟨fun h=>⟨Z.card,⟨h.2,card_le_card h.1⟩,h.1,rfl⟩,
      fun ⟨_,⟨h,_⟩,hs,hh⟩=>⟨hs,hh ▸ h⟩⟩
  rw [HE,card_biUnion]
  · simp [card_powersetCard]
  · intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    exact fun _ hi hj => hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

theorem long_event_bound {N k A j : ℕ} (hA : A≤N) : (extraEvent N k A j).card ≤ longEvent N k A j := by
  let H := Icc A N
  let L := Ico 1 A
  let E := extraEvent N k A j
  have hmap : (E:Set (Finset ℕ)).MapsTo (fun Z=>above Z A) (range j) := by
    intro Z hZ
    exact mem_range.mpr (mem_filter.mp (mem_filter.mp hZ).1).2
  rw [show extraEvent N k A j = E from rfl,card_eq_sum_card_fiberwise hmap]
  apply sum_le_sum
  intro h hh
  let choices := H.powersetCard h ×ˢ (L.powerset.filter (fun Z => k-h≤Z.card))
  have hs : (E.filter (fun Z=>above Z A=h)).card ≤ choices.card := by
    apply card_le_card_of_injOn (fun Z => (high Z A,low Z A)) _ (split_inj A).injOn
    intro Z hz
    obtain ⟨hE,he⟩ := mem_filter.mp hz
    obtain ⟨hev,hsize⟩ := mem_filter.mp hE
    have hx := split_spec (A:=A) (mem_powerset.mp (mem_filter.mp hev).1)
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨hx.1,he⟩,
      mem_filter.mpr ⟨mem_powerset.mpr hx.2.1,by change k-h≤(low Z A).card; omega⟩⟩
  have cardH : H.card=N-A+1 := by simp [H]; omega
  have cardL : L.card=A-1 := by simp [L]
  simpa only [choices,card_product,card_at_least,card_powersetCard,cardH,cardL] using hs

theorem above_anti {x y : ℕ} (hs : x≤y) (Z : Finset ℕ) : above Z y≤above Z x :=
  card_le_card (fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,hs.trans (mem_filter.mp hz).2⟩)

theorem cap_le_N {d N l j : ℕ} (hd : d≤N) : rankCut d l j ≤ N := by
  exact (Nat.div_le_self ..).trans (by omega)

theorem short_count {O : Finset ℕ} {N d : ℕ} (hg : O⊆ground N) (hd : sumParts O=d) (hn : d≤N) :
    (badSet N O).card ≤ shortSum N d O.card := by
  classical
  let events := fun j => event N (rankCut d O.card j) j
  have hs : badSet N O ⊆ (Icc 1 O.card).biUnion events := by
    intro Z hz
    obtain ⟨hZ,a,ha,hj⟩ := mem_filter.mp hz
    obtain ⟨hj1,hjl,hja,_⟩ := rank_caps hg ha
    rw [hd] at hja
    exact mem_biUnion.mpr ⟨above O a,mem_Icc.mpr ⟨hj1,hjl⟩,
      mem_filter.mpr ⟨hZ,(above_anti hja Z).trans_lt hj⟩⟩
  exact (card_le_card hs).trans <| card_biUnion_le.trans <| sum_le_sum fun j _ => short_event_bound (cap_le_N hn)

theorem long_count {O : Finset ℕ} {N k q : ℕ} (hg : O⊆ground N) (hk : O.card=k)
    (hd : sumParts O=tri k+q) (hq : q≤k) (hN : tri k+q≤N) (hne : O≠lexO k q) :
    (badSet N O).card ≤ longSum N k q := by
  classical
  let small := (ground N).powerset.filter fun Z => Z.card<k
  let events := fun j => extraEvent N k (rankCut (tri k+q) k j) j
  have hs : badSet N O ⊆ small ∪ (Icc 1 (q-1)).biUnion events := by
    intro Z hz
    obtain ⟨hZ,a,ha,hj⟩ := mem_filter.mp hz
    by_cases hsmall : Z.card<k
    · exact mem_union_left _ (mem_filter.mpr ⟨hZ,hsmall⟩)
    obtain ⟨hj1,hjl,hja,_⟩ := rank_caps hg ha
    rw [hk] at hjl hja
    rw [hd] at hja
    have hpos := (mem_Icc.mp (hg ha)).1
    have hx := split_spec (A:=a) (mem_powerset.mp hZ)
    have lowSize := card_le_card hx.2.1
    rw [Nat.card_Ico] at lowSize
    have hp := extra_rank hg hk hd hq ha hne (by omega)
    refine mem_union_right _ <| mem_biUnion.mpr ⟨above O a,mem_Icc.mpr ⟨hj1,by omega⟩,?_⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hZ,(above_anti hja Z).trans_lt hj⟩,by omega⟩
  have hc : small.card=smallCount N k := by simpa [small,card_ground] using small_family_count (ground N) k
  apply (card_le_card hs).trans <| card_union_le _ _ |>.trans ?_
  rw [hc]
  apply Nat.add_le_add_left
  exact card_biUnion_le.trans <| sum_le_sum fun j _ => long_event_bound (cap_le_N hN)

end Nicklasson

/-! The two-part exception and the global reduction. Deficit seven with exactly two omissions is estimated at the two actual parts. Every other parent is covered by the two binomial comparisons. -/

namespace Nicklasson
open Finset

theorem exact_pair_bound {N a b : ℕ} (hab : b<a) (hN : a≤N) :
    (badSet N {a,b}).card ≤ shortEvent N a 1 + shortEvent N b 2 := by
  have hb : b≠a := ne_of_lt hab
  have haTop : above {a,b} a=1 := by
    have hh : ({a,b} : Finset ℕ).filter (a≤·)={a} := by ext x; simp only [mem_filter,mem_insert,mem_singleton]; omega
    simp [above,hh]
  have hbTop : above {a,b} b=2 := by
    have hh : ({a,b} : Finset ℕ).filter (b≤·)={a,b} := by ext x; simp only [mem_filter,mem_insert,mem_singleton]; omega
    simp [above,hh,hb.symm]
  have hs : badSet N {a,b} ⊆ event N a 1 ∪ event N b 2 := by
    intro Z hz
    obtain ⟨hs,x,hx,hr⟩ := mem_filter.mp hz
    rcases mem_insert.mp hx with rfl|h
    · rw [haTop] at hr
      exact mem_union_left _ (mem_filter.mpr ⟨hs,hr⟩)
    · rw [mem_singleton.mp h,hbTop] at hr
      exact mem_union_right _ (mem_filter.mpr ⟨hs,hr⟩)
  exact (card_le_card hs).trans <| (card_union_le ..).trans <|
    Nat.add_le_add (short_event_bound hN) (short_event_bound (hab.le.trans hN))

theorem seven_bound {N k q : ℕ} {O : Finset ℕ} (hg : O⊆ground N) (hs : sumParts O=7)
    (hsize : O.card=2) (hk : 2≤k) (hq : q≤k) (hd : tri k+q=7) (hn : 7≤N) : BoundOther N k q O := by
  have hk' : k<4 := by
    by_contra! h
    have ht : tri 4 ≤ tri k := Nat.choose_le_choose 2 (by omega)
    have : tri 4=10 := by decide
    omega
  have h3 : k=3 := by
    have t2 : tri 2=3 := by decide
    by_contra hh
    have he : k=2 := by omega
    rw [he,t2] at hd
    omega
  subst k
  have h1 : q=1 := by
    have six : tri 3=6 := by decide
    omega
  subst q
  have goal (a b : ℕ) (hab : b<a) (hb : 1≤b) (h : a+b=7) :
      shortEvent N a 1 + shortEvent N b 2 ≤ max 64 (lexCount N 3 1) := by
    have ha6 : a≤6 := by omega
    have hb3 : b≤3 := by omega
    by_cases hl : N≤16
    · interval_cases N <;> interval_cases b <;> interval_cases a <;> first | omega | decide
    apply le_trans _ (le_max_right ..)
    have ht : 5*N ≤ N.choose 2 := by
      rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0<2)]
      have hb : 10≤N-1 := by omega
      nlinarith [Nat.mul_le_mul_left N hb]
    have c1 : 2^(a-1) ≤ 2^5 := Nat.pow_le_pow_right (by decide) (by omega)
    have c2 : 2^(b-1) ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    have cx := Nat.mul_le_mul c2 (show 1+(N-b+1) ≤ N+1 by omega)
    simp only [shortEvent,lexCount,smallCount,Finset.sum_range_succ,Finset.sum_range_zero,
      Nat.choose_zero_right,Nat.choose_one_right,zero_add,Nat.mul_one] at *
    norm_num at *
    omega
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hsize
  have ha := mem_Icc.mp (hg (mem_insert_self ..))
  have hb := mem_Icc.mp (hg (mem_insert_of_mem (mem_singleton_self b)))
  have ht : a+b=7 := by simpa [sumParts,hab] using hs
  change _ ≤ max 64 (lexCount N 3 1)
  rcases lt_or_gt_of_ne hab with h | h
  · rw [Finset.pair_comm a b]
    exact (exact_pair_bound h hb.2).trans (goal b a h ha.1 (by omega))
  · exact (exact_pair_bound h ha.2).trans (goal a b h hb.1 ht)

theorem root_from_numeric
    (largeNumeric : ∀ N k q l, 2≤k → q≤k → tri k+q≤N → 2≤l → l≤k →
      64≤k → numericBound N k q l)
    (smallNumeric : ∀ N k q l, 2≤k → q≤k → tri k+q≤N → 2≤l → l≤k →
      tri k+q<2080 → ¬ (tri k+q=7 ∧ l=2) → numericBound N k q l) :
    type_of% @OMA.S_arxiv_1911_11038.main := by
  apply root_of_bound
  intro N k q O hk hq hN hg hsum hneq hother
  have hj : O.card≤k := length_le hg hq hsum
  have hlo : 2≤O.card := by
    by_contra! h
    by_cases e : O.card=0
    · have he := card_eq_zero.mp e
      have := tri_gt hk
      simp [he,sumParts] at hsum
      omega
    · obtain ⟨v,rfl⟩ := card_eq_one.mp (show O.card=1 by omega)
      have hh : v=tri k+q := by simpa [sumParts] using hsum
      exact hneq (by rw [hh])
  by_cases hx : tri k+q=7 ∧ O.card=2
  · exact seven_bound hg (hsum.trans hx.1) hx.2 hk hq hx.1 (by omega)
  have B : numericBound N k q O.card := by
    by_cases hl : 64≤k
    · exact largeNumeric N k q O.card hk hq hN hlo hj hl
    · have hh : tri (k+1) ≤ tri 64 := Nat.choose_le_choose 2 (by omega)
      rw [tri_step,show tri 64=2080 by decide] at hh
      exact smallNumeric N k q O.card hk hq hN hlo hj (by omega) hx
  by_cases e : O.card=k
  · rw [numericBound,if_pos e] at B
    exact (long_count hg e hsum hq hN hother).trans B
  · rw [numericBound,if_neg e] at B
    exact (short_count hg hsum hN).trans B

end Nicklasson

/-! Bounds for large deficits. A weighted binomial expansion bounds the lower tail by 4^k times the largest permitted power of the scale factor. -/

namespace Nicklasson
open Finset

theorem tri_split {j k : ℕ} (h1 : 1≤j) (hj : j≤k) :
    j*(k-j+1)+tri (j-1)+tri (k-j) = tri k := by
  have e1 := Nat.sub_add_cancel hj
  have e2 := Nat.sub_add_cancel h1
  have t1 := tri_twice (j-1)
  rw [show j-1+1=j from e2] at t1
  have t2 := tri_twice (k-j)
  have t3 := tri_twice k
  have p1 := congrArg (fun t : ℕ => t*j) e2
  have p2 := congrArg (fun t : ℕ => t*(t+1)) e1
  change (j-1+1)*j=j*j at p1
  change (k-j+j)*(k-j+j+1)=k*(k+1) at p2
  nlinarith

theorem rankCut_max {k q j : ℕ} (hj : 1≤j) (hjk : j≤k) :
    rankCut (tri k+q) k j = k-j+1+q/j := by
  have h := tri_split hj hjk
  unfold rankCut
  rw [show tri k+q-tri (j-1)-tri (k-j) = (k-j+1)*j+q by rw [Nat.mul_comm (k-j+1) j]; omega]
  rw [Nat.mul_comm (k-j+1) j,Nat.mul_add_div hj]

theorem cut_lower {k q l j : ℕ} (hj : 1≤j) (hjl : j≤l) (hl : l≤k) :
    1≤rankCut (tri k+q) l j := by
  unfold rankCut
  rw [Nat.le_div_iff_mul_le hj,one_mul]
  have := tri_split hj hjl
  have : tri l≤tri k := Nat.choose_le_choose 2 (by omega)
  have := Nat.mul_le_mul_left j (show 1≤l-j+1 by omega)
  omega

theorem cut_weight {d l j : ℕ} : j * rankCut d l j ≤ d := by
  unfold rankCut
  exact (Nat.mul_div_le ..).trans (by omega)

theorem tiny_slice_exp {d k j a : ℕ} (hk : 64≤k) (hd : tri k≤d) (hj : 2≤j) (hjk : j≤k)
    (ha : j*a≤d) : a + (j-1)*(k/3) + 4*k ≤ d := by
  have ht := tri_twice k
  have hk2 : k*k≤2*d := by nlinarith
  have hlarge : 24*k ≤ d := by nlinarith [Nat.mul_le_mul_left k (show 48≤k+1 by omega)]
  have hc := Nat.mul_div_le k 3
  have hPos : 0<j := by omega
  have sj : 3*(j*(k/3))≤2*d := by
    nlinarith [Nat.mul_le_mul_left j hc,Nat.mul_le_mul_right k hjk]
  have s2 := Nat.mul_le_mul_left (j-1) sj
  have s3 := Nat.mul_le_mul_left (j-1) hlarge
  have s4 := Nat.mul_le_mul_right (12*k) (show j≤2*(j-1) by omega)
  have sj' := Nat.sub_add_cancel (show 1≤j by omega)
  have p1 := congrArg (fun x:ℕ => x*d) sj'
  change (j-1+1)*d=j*d at p1
  apply (Nat.mul_le_mul_left_iff (show 0<3*j by omega)).mp
  nlinarith

theorem two_pow_third {k : ℕ} (hk : 64≤k) : 16*k ≤ 2^(k/3) := by
  have he (t : ℕ) : 21≤t → 16*(3*t+2)≤2^t := by
    induction t with
    | zero => omega
    | succ t ih =>
      intro ht
      by_cases h : 21≤t
      · have := ih h
        rw [pow_succ]
        omega
      · have : t=20 := by omega
        subst t
        decide
  exact (Nat.mul_le_mul_left 16 (show k≤3*(k/3)+2 by omega)).trans (he _ (by omega))

theorem exponential_tail {n j k b : ℕ} (hn : n≤k*b) (hb : 1≤b) (hj : 1≤j) (hjn : j≤n+1) :
    smallCount n j ≤ 2^(2*k)*b^(j-1) := by
  have hbr : 1≤(b:ℝ) := by exact_mod_cast hb
  have hp : (0:ℝ)<b := by linarith
  have bern : (1/(b:ℝ)+1)^n ≤ (4:ℝ)^k := by
    calc
      (1/(b:ℝ)+1)^n ≤ (Real.exp (1/(b:ℝ)))^n :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp (n*(1/(b:ℝ))) := (Real.exp_nat_mul ..).symm
      _ ≤ Real.exp ((k:ℝ)*1) := by
        apply Real.exp_le_exp.mpr
        have nr : (n:ℝ) ≤ (k:ℝ)*b := by exact_mod_cast hn
        calc
          (n:ℝ)*(1/(b:ℝ)) ≤ ((k:ℝ)*b)*(1/(b:ℝ)) := by gcongr
          _ = _ := by field_simp
      _ = (Real.exp 1)^k := Real.exp_nat_mul ..
      _ ≤ (4:ℝ)^k := pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_three]) _
  have term (h : ℕ) (hh : h∈range j) :
      (n.choose h:ℝ) ≤ (b:ℝ)^(j-1) * ((1/(b:ℝ))^h * (n.choose h:ℝ)) := by
    have hpow : (b:ℝ)^h ≤ (b:ℝ)^(j-1) := pow_le_pow_right₀ hbr (by have := mem_range.mp hh; omega)
    have hbh : (0:ℝ)<b^h := by positivity
    rw [div_pow,one_pow]
    apply (le_of_mul_le_mul_right (a:=(b:ℝ)^h) _ hbh)
    calc
      _ = (b:ℝ)^h * (n.choose h:ℝ) := by ring
      _ ≤ (b:ℝ)^(j-1) * (n.choose h:ℝ) := by gcongr
      _ = _ := by field_simp
  have aux : (smallCount n j:ℝ) ≤ (4:ℝ)^k*(b:ℝ)^(j-1) := by
    unfold smallCount
    push_cast
    calc
      _ ≤ ∑ h ∈ range j,(b:ℝ)^(j-1) * ((1/(b:ℝ))^h * (n.choose h:ℝ)) := sum_le_sum term
      _ = (b:ℝ)^(j-1) * (∑ h ∈ range j,(1/(b:ℝ))^h * (n.choose h:ℝ)) := (mul_sum ..).symm
      _ ≤ (b:ℝ)^(j-1) * (∑ h ∈ range (n+1),(1/(b:ℝ))^h * (n.choose h:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg (range_mono hjn)
        intro h _ _
        positivity
      _ = (b:ℝ)^(j-1) * (1/(b:ℝ)+1)^n := by simp [add_pow]
      _ ≤ _ := by rw [mul_comm ((4:ℝ)^k)]; gcongr
  rw [pow_mul]
  norm_num
  exact_mod_cast aux

end Nicklasson

/-! Small dimensions at large deficit. Below k times the scale 2^(k/3), the singleton count absorbs every threshold event. -/

namespace Nicklasson
open Finset

theorem tail_mono {a b : ℕ} (j : ℕ) (hab : a ≤ b) : smallCount a j ≤ smallCount b j :=
  sum_le_sum fun _ _ => Nat.choose_le_choose _ hab

theorem long_le_short (N k A j : ℕ) : longEvent N k A j ≤ shortEvent N A j := by
  have hc (h : ℕ) : (∑ z ∈ Icc (k-h) (A-1),(A-1).choose z) ≤ 2^(A-1) := by
    rw [←Nat.sum_range_choose]
    apply sum_le_sum_of_subset
    exact fun z hz=>mem_range.mpr (by have := (mem_Icc.mp hz).2; omega)
  unfold longEvent shortEvent smallCount
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  rw [mul_comm (2^(_-1))]
  exact Nat.mul_le_mul_left _ (hc h)

theorem li_one {d l : ℕ} (hl : 2 ≤ l) (hd : 2 ≤ d) (N : ℕ) :
    shortEvent N (rankCut d l 1) 1 ≤ 2^(d-2) := by
  have := tri_ge (l-1)
  simp only [shortEvent,smallCount,sum_range_one,Nat.choose_zero_right,mul_one,rankCut,
    Nat.div_one]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem low_sum_events (F : ℕ → ℕ) (m C B : ℕ) (one : F 1 ≤ C)
    (rest : ∀ j, 2 ≤ j → j ≤ m → F j ≤ B) : (∑ j ∈ Icc 1 m,F j) ≤ C + (m-1)*B := by
  by_cases hm : 1 ≤ m
  · have he : Icc 1 m = insert 1 (Icc 2 m) := by ext x; simp; omega
    rw [he,sum_insert (by simp)]
    have bound : (∑ j ∈ Icc 2 m,F j) ≤ (∑ _ ∈ Icc 2 m,B) :=
      sum_le_sum fun j h => rest j (mem_Icc.mp h).1 (mem_Icc.mp h).2
    have card : (Icc 2 m).card = m-1 := by simp
    simpa [card] using Nat.add_le_add one bound
  · have hz : m=0 := by omega
    simp [hz]

theorem low_numeric {N k q l : ℕ} (hk : 64 ≤ k) (hq : q ≤ k) (hg : tri k+q ≤ N)
    (hl : 2 ≤ l) (hlk : l ≤ k) (hN : N ≤ k*2^(k/3)) : numericBound N k q l := by
  let d := tri k+q
  let B := 2^(d-2*k)
  have ht := tri_twice k
  have big : 24*k ≤ d := by
    dsimp [d]
    nlinarith [Nat.mul_le_mul_left k (show 48 ≤ k+1 by omega)]
  have hNk : k ≤ N := by have := tri_ge k; omega
  have hcut (s j : ℕ) (hj : 2 ≤ j) (hjs : j ≤ s) (hsk : s ≤ k) :
      shortEvent N (rankCut d s j) j ≤ B := by
    let a := rankCut d s j
    have hap : 1 ≤ a := cut_lower (by omega) hjs hsk
    have hnum := tiny_slice_exp hk (show tri k ≤ d by dsimp [d]; omega) hj (hjs.trans hsk)
      (show j*a ≤ d from cut_weight)
    have hb : 1 ≤ 2^(k/3) := Nat.one_le_two_pow
    have hExp := exponential_tail (n:=N) (j:=j) hN hb (by omega) (by omega)
    have he : a-1+2*k+(k/3)*(j-1) ≤ d-2*k := by rw [Nat.mul_comm (k/3)]; omega
    calc
      shortEvent N a j ≤ 2^(a-1) * smallCount N j := Nat.mul_le_mul_left _ (tail_mono j (by omega))
      _ ≤ 2^(a-1)*(2^(2*k)*(2^(k/3))^(j-1)) := Nat.mul_le_mul_left _ hExp
      _ = 2^(a-1+2*k+(k/3)*(j-1)) := by rw [←pow_mul,pow_add,pow_add]; ac_rfl
      _ ≤ B := Nat.pow_le_pow_right (by decide) he
  have hm : smallCount N k ≤ B := by
    have hx := tiny_slice_exp (d:=d) (j:=k) (a:=0) hk (by dsimp [d]; omega) (by omega) le_rfl (by simp)
    have H := exponential_tail (n:=N) (j:=k) hN (show 1 ≤ 2^(k/3) from Nat.one_le_two_pow) (by omega) (by omega)
    apply H.trans
    rw [←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_comm (k/3)]
    omega
  have budget : k*B ≤ 2^(d-2) := by
    have exp (a : ℕ) : a ≤ 2^a := by
      induction a with
      | zero => decide
      | succ a ih => rw [pow_succ]; have := Nat.one_le_two_pow (n:=a); omega
    calc
      k*B ≤ 2^k*B := Nat.mul_le_mul_right _ (exp k)
      _ = 2^(k+(d-2*k)) := (pow_add ..).symm
      _ ≤ 2^(d-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have twice : 2^(d-2) + 2^(d-2) = 2^(d-1) := by
    rw [show d-1=(d-2)+1 by omega,pow_succ]; omega
  apply le_trans _ (le_max_left ..)
  change (if l=k then longSum N k q else shortSum N d l) ≤ 2^(d-1)
  rw [←twice]
  by_cases el : l=k
  · rw [if_pos el,longSum]
    let F := fun j => longEvent N k (rankCut d k j) j
    have h1 : F 1 ≤ 2^(d-2) := (long_le_short ..).trans (li_one (by omega) (by omega) _)
    have hr (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ q-1) : F j ≤ B :=
      (long_le_short ..).trans (hcut k j hj (by omega) le_rfl)
    have hsum := low_sum_events F (q-1) _ B h1 hr
    have hc : 1+(q-1-1) ≤ k := by omega
    have cap := Nat.mul_le_mul_right B hc
    rw [Nat.add_mul,one_mul] at cap
    change smallCount N k + (∑ j∈Icc 1 (q-1),F j) ≤ _
    omega
  · rw [if_neg el,shortSum]
    let F := fun j => shortEvent N (rankCut d l j) j
    have hsum := low_sum_events F l (2^(d-2)) B (li_one hl (by omega) _) (fun j hj hjl => hcut l j hj hjl hlk)
    have cap := Nat.mul_le_mul_right B (show l-1 ≤ k by omega)
    exact hsum.trans (Nat.add_le_add_left (cap.trans budget) _)

end Nicklasson

/-! Larger dimensions. The ratio of consecutive binomial coefficients gives multiplicative growth over an interval of ranks. The rank margin quantifies how much of that growth remains after the lower-position choices are counted. -/

namespace Nicklasson
open Finset

theorem sixth_power {k : ℕ} (hk : 64 ≤ k) : 2*k ≤ 2^(k/6) := by
  have H (s:ℕ) : 10 ≤ s → 2*(6*s+5) ≤ 2^s := by
    induction s with
    | zero => omega
    | succ s ih =>
      intro h
      by_cases hh : 10 ≤ s
      · have := ih hh
        rw [pow_succ]
        omega
      · have : s=9 := by omega
        subst s; decide
  exact (Nat.mul_le_mul_left 2 (show k ≤ 6*(k/6)+5 by omega)).trans (H _ (by omega))

theorem third_power_quadratic {k : ℕ} (hk : 64 ≤ k) : 8*k^2 ≤ 2^(k/3) := by
  have H (s:ℕ) : 21 ≤ s → 8*(3*s+2)^2 ≤ 2^s := by
    induction s with
    | zero => omega
    | succ s ih =>
      intro h
      by_cases hh : 21 ≤ s
      · have := ih hh
        rw [pow_succ]
        rw [pow_succ 2 s]
        nlinarith [Nat.mul_le_mul_left (s+1) hh]
      · have : s=20 := by omega
        subst s; decide
  apply le_trans _ (H (k/3) (by omega))
  gcongr
  omega

theorem coefficient_step {n k i b : ℕ} (hi : i < k) (hn : k*(b+1) ≤ n) :
    b*n.choose i ≤ n.choose (i+1) := by
  apply (Nat.mul_le_mul_right_iff (show 0 < i+1 by omega)).mp
  rw [Nat.choose_succ_right_eq]
  have hi' := Nat.mul_le_mul_left (b+1) (show i+1 ≤ k from hi)
  have hnum : b*(i+1) ≤ n-i := by
    rw [Nat.mul_comm k (b+1)] at hn
    have hp : b*(i+1)+i ≤ n := by nlinarith
    omega
  calc
    b*n.choose i*(i+1) = n.choose i*(b*(i+1)) := by ring
    _ ≤ n.choose i*(n-i) := Nat.mul_le_mul_left _ hnum

theorem coefficient_growth {n k b i h : ℕ} (hi : i ≤ h) (hh : h ≤ k) (hn : k*(b+1) ≤ n) :
    b^(h-i)*n.choose i ≤ n.choose h := by
  induction h,hi using Nat.le_induction with
  | base => simp
  | succ h hi ih =>
    rw [show h+1-i=(h-i)+1 by omega,pow_succ]
    calc
      b^(h-i)*b*n.choose i = b*(b^(h-i)*n.choose i) := by ring
      _ ≤ b*n.choose h := Nat.mul_le_mul_left _ (ih (by omega))
      _ ≤ n.choose (h+1) := coefficient_step (by omega) hn

theorem twice_last {n j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hn : 3*k ≤ n) :
    smallCount n j ≤ 2*n.choose (j-1) := by
  induction j,hj using Nat.le_induction with
  | base => simp [smallCount]
  | succ j hj ih =>
    have h1 := ih (by omega)
    have h2 : 2*n.choose (j-1) ≤ n.choose j := by
      have hh:=coefficient_step (i:=j-1) (k:=k) (b:=2) (by omega) (by omega : k*(2+1) ≤ n)
      rwa [Nat.sub_add_cancel hj] at hh
    have he : smallCount n (j+1)=smallCount n j+n.choose j := sum_range_succ ..
    rw [he,Nat.add_sub_cancel]
    omega

set_option maxHeartbeats 1500000 in
theorem rank_margin {k q l j : ℕ} (hk : 64 ≤ k) (hq : q ≤ k) (hj : 2 ≤ j) (hjl : j ≤ l) (hlk : l < k) :
    rankCut (tri k+q) l j + k/6 ≤ (k/3-1)*(k-j) := by
  let A := rankCut (tri k+q) l j
  let t := k/3
  let s := k/6
  let e := k-j
  have epos : 1 ≤ e := by dsimp [e]; omega
  have ej : e+j=k := Nat.sub_add_cancel (by omega)
  have tp : 1 ≤ t := by dsimp [t]; omega
  have tback : t-1+1=t := Nat.sub_add_cancel tp
  have tj := tri_twice (j-1)
  rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at tj
  have tk := tri_twice k
  have hs := tri_split (show 1 ≤ j by omega) hjl
  have triangle : tri l ≤ tri k := Nat.choose_le_choose 2 (by omega)
  have subbound : j*A ≤ tri k+q-tri (j-1)-tri (l-j) := Nat.mul_div_le ..
  have subadd : j*A + tri (j-1) ≤ tri k+q := by omega
  have p1 := congrArg (fun x:ℕ => x*j) (Nat.sub_add_cancel (show 1 ≤ j by omega))
  change (j-1+1)*j=j*j at p1
  have prod := congrArg (fun x:ℕ => x*(k+j+3)) ej
  change (e+j)*(k+j+3)=k*(k+j+3) at prod
  have first : 2*j*A ≤ e*(k+j+3)+4*j := by nlinarith
  have scale : e*(k+j+3)+4*j+2*j*s ≤ (2*j*(t-1))*e := by
    have pt := congrArg (fun x:ℕ=>j*x) tback
    change j*(t-1+1)=j*t at pt
    by_cases he : s+2 ≤ e
    · have hv : k+3 ≤ 2*(2*t-5) := by dsimp [t]; omega
      have hp := Nat.mul_le_mul_right (2*t-5) hj
      have hcopy : 2*t-5+5=2*t := by dsimp [t]; omega
      have pcopy := congrArg (fun x:ℕ=>j*x) hcopy
      change j*(2*t-5+5)=j*(2*t) at pcopy
      have bnd : k+3*j+3 ≤ 2*j*(t-1) := by nlinarith
      nlinarith [Nat.mul_le_mul_right e bnd,Nat.mul_le_mul_left (2*j) he]
    · have hv : 2*s+11 ≤ 2*t := by dsimp [s,t]; omega
      have hsum : k+3 ≤ 4*j := by dsimp [e,s] at he; omega
      have hn : k+j+3+2*j*(s+2) ≤ 2*j*(t-1) := by nlinarith [Nat.mul_le_mul_left j hv]
      nlinarith [Nat.mul_le_mul_right e hn,Nat.mul_le_mul_left (2*j*(s+2)) epos]
  apply (Nat.mul_le_mul_left_iff (show 0 < 2*j by omega)).mp
  change 2*j*(A+s) ≤ 2*j*((t-1)*e)
  nlinarith

end Nicklasson

/-! The high-dimension comparison. Shorter omissions spend half the comparison bound on their first rank and share the remainder among the other ranks. For maximum length, the extra events fit inside the balanced candidate’s additional binomial term. -/

namespace Nicklasson
open Finset

theorem at_least_bound (c L t : ℕ) (hc : c ≤ L+t) :
    (∑ z ∈ Icc L c,c.choose z) ≤ (c+1)^t := by
  let S := (Icc L c).image (fun z => c-z)
  have hsub : S ⊆ range (t+1) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have := mem_Icc.mp hz
    exact mem_range.mpr (by omega)
  have he : (∑ z ∈ Icc L c,c.choose z) = ∑ x ∈ S,c.choose x := by
    dsimp [S]
    rw [sum_image]
    · exact sum_congr rfl (fun z hz => (Nat.choose_symm (mem_Icc.mp hz).2).symm)
    · intro a ha b hb h
      change c-a=c-b at h
      have := (mem_Icc.mp ha).2
      have := (mem_Icc.mp hb).2
      omega
  rw [he]
  apply (sum_le_sum_of_subset (f:=fun w => c.choose w) hsub).trans
  rw [add_pow]
  apply sum_le_sum
  intro h hh
  simp only [one_pow,mul_one]
  have pos := Nat.choose_pos (show h ≤ t by have := mem_range.mp hh; omega)
  exact (Nat.choose_le_pow ..).trans (by simpa using Nat.mul_le_mul_left (c^h) (show 1 ≤ t.choose h from pos))

theorem quotient_rank {j q : ℕ} (hj : 1 ≤ j) (hq : j ≤ q) : q/j ≤ q-j+1 := by
  have h := Nat.div_mul_le_self q j
  have hr : 1 ≤ q/j := (Nat.le_div_iff_mul_le hj).mpr (by simpa using hq)
  have e := congrArg (fun t:ℕ=>q/j*t) (Nat.sub_add_cancel hj)
  change q/j*(j-1+1)=q/j*j at e
  have l := Nat.mul_le_mul_right (j-1) hr
  nlinarith [Nat.sub_add_cancel hq,Nat.sub_add_cancel hj]

theorem high_long {N k q : ℕ} (hk : 64 ≤ k) (hq : q ≤ k) (hN : k*2^(k/3) < N) :
    longSum N k q ≤ lexCount N k q := by
  unfold longSum lexCount
  apply Nat.add_le_add_left
  by_cases hsmall : q ≤ 1
  · have e : Icc 1 (q-1) = ∅ := by apply Icc_eq_empty_of_lt; omega
    simp [e]
  rw [if_neg (show q≠0 by omega)]
  let x := N-(k+1-q)
  have hnsp := Nat.mul_le_mul_left k (third_power_quadratic hk)
  have hn : k*(4*k^2+1) ≤ x := by
    dsimp [x]
    have p : 2 ≤ 4*k^2 := by nlinarith
    have hqk := Nat.mul_le_mul_left k p
    have lim : k*(4*k^2+1)+k ≤ k*(8*k^2) := by nlinarith
    have lim' : k*(4*k^2+1)+(k+1-q) ≤ N := by
      have := lim.trans (hnsp.trans hN.le)
      omega
    omega
  have hn3 : 3*k ≤ x := by nlinarith [Nat.mul_le_mul_left k (show 3 ≤ 4*k^2+1 by nlinarith)]
  let F := fun j => longEvent N k (rankCut (tri k+q) k j) j
  have each (j : ℕ) (hj : j∈Icc 1 (q-1)) : k*F j ≤ x.choose (q-1) := by
    obtain ⟨hj1,hjq⟩ := mem_Icc.mp hj
    let A := rankCut (tri k+q) k j
    have he : A=k-j+1+q/j := rankCut_max hj1 (by omega)
    have jle : j ≤ k := by omega
    have divpos : 1 ≤ q/j := (Nat.le_div_iff_mul_le hj1).mpr (by omega)
    have Ap : 1 ≤ A := by omega
    have Aj : A ≤ 2*k := by have := Nat.div_le_self q j; omega
    have hr := quotient_rank hj1 (show j ≤ q by omega)
    have Nlarge : 2*k ≤ N := by dsimp [x] at hn3; omega
    have xlarge : N-A+1 ≤ x := by dsimp [x]; omega
    have sub (h : ℕ) (hh : h∈range j) :
        (∑ z∈Icc (k-h) (A-1), (A-1).choose z) ≤ (2*k)^(q-j) := by
      have hh := mem_range.mp hh
      calc
        _ ≤ (A-1+1)^(q-j) := at_least_bound _ _ _ (by omega)
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    have small : F j ≤ smallCount x j * (2*k)^(q-j) := by
      unfold F longEvent smallCount
      rw [sum_mul]
      apply sum_le_sum
      intro h hh
      exact Nat.mul_le_mul (Nat.choose_le_choose h xlarge) (sub h hh)
    have prev := twice_last hj1 jle hn3
    have compare := coefficient_growth (b:=4*k^2) (k:=k) (i:=j-1) (h:=q-1) (by omega) (by omega) hn
    rw [show q-1-(j-1)=q-j by omega] at compare
    have powE : 2*k ≤ (2*k)^(q-j) := by
      simpa using Nat.pow_le_pow_right (show 0 < 2*k by omega) (show 1 ≤ q-j by omega)
    have eq : 4*k^2 = (2*k)*(2*k) := by ring
    rw [eq,mul_pow] at compare
    calc
      k*F j ≤ k*(smallCount x j*(2*k)^(q-j)) := Nat.mul_le_mul_left k small
      _ ≤ k*((2*x.choose (j-1))*(2*k)^(q-j)) := by gcongr
      _ = (2*k)*((2*k)^(q-j)*x.choose (j-1)) := by ring
      _ ≤ (2*k)^(q-j)*((2*k)^(q-j)*x.choose (j-1)) := Nat.mul_le_mul_right _ powE
      _ ≤ _ := by simpa [Nat.mul_assoc] using compare
  change (∑ j∈Icc 1 (q-1), F j) ≤ x.choose (q-1)
  apply (Nat.mul_le_mul_left_iff (show 0 < k by omega)).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ _j∈Icc 1 (q-1), x.choose (q-1) := sum_le_sum each
    _ ≤ k*x.choose (q-1) := by simp; gcongr; omega

theorem high_short {N k q l : ℕ} (hk : 64 ≤ k) (hq : q ≤ k) (hl : 2 ≤ l) (hlk : l < k)
    (hN : k*2^(k/3) < N) :
    shortSum N (tri k+q) l ≤ max (2^(tri k+q-1)) (lexCount N k q) := by
  let d := tri k+q
  let m := max (2^(d-1)) (lexCount N k q)
  let F := fun j => shortEvent N (rankCut d l j) j
  have hnk := two_pow_third hk
  have hn3 : 3*k ≤ N := by nlinarith [Nat.mul_le_mul_left k hnk]
  have tp : 1 ≤ k/3 := by omega
  have he : k/3 = (k/3-1)+1 := by omega
  have hb : k*(2^(k/3-1)+1) ≤ N := by
    have h := Nat.one_le_two_pow (n:=k/3-1)
    have ht : 2^(k/3-1)+1 ≤ 2^(k/3) := by
      conv_rhs => rw [he,pow_succ]
      omega
    exact (Nat.mul_le_mul_left k ht).trans hN.le
  have hentry : N.choose (k-1) ≤ m := by
    apply le_trans _ (le_max_right ..)
    apply le_trans _ (Nat.le_add_right _ _)
    exact Finset.single_le_sum (f:=fun h => N.choose h) (fun _ _=>Nat.zero_le _)
      (show k-1∈range k by simp; omega)
  have every (j : ℕ) (hj : 2 ≤ j) (hjl : j ≤ l) : (2*k)*F j ≤ m := by
    let A := rankCut d l j
    have hap : 1 ≤ A := cut_lower (by omega) hjl hlk.le
    have t := (tail_mono j (show N-A+1 ≤ N by omega)).trans (twice_last (by omega) (hjl.trans hlk.le) hn3)
    have E : F j ≤ 2^A*N.choose (j-1) := by
      change 2^(A-1)*_ ≤ _
      have := Nat.mul_le_mul_left (2^(A-1)) t
      calc
        _ ≤ 2^(A-1)*(2*N.choose (j-1)) := this
        _ = _ := by rw [←mul_assoc,←pow_succ, Nat.sub_add_cancel hap]
    have big := rank_margin hk hq hj hjl hlk
    have g := coefficient_growth (b:=2^(k/3-1)) (k:=k) (i:=j-1) (h:=k-1) (by omega) (by omega) hb
    rw [show k-1-(j-1)=k-j by omega,← pow_mul] at g
    have pa : 2^(k/6)*2^A ≤ 2^((k/3-1)*(k-j)) := by
      rw [←pow_add,add_comm (k/6) A]
      exact Nat.pow_le_pow_right (by decide) big
    calc
      (2*k)*F j ≤ 2^(k/6)*(2^A*N.choose (j-1)) := Nat.mul_le_mul (sixth_power hk) E
      _ ≤ 2^((k/3-1)*(k-j))*N.choose (j-1) := by rw [←mul_assoc]; gcongr
      _ ≤ _ := g.trans hentry
  have hd : 2 ≤ d := by dsimp [d]; have := tri_ge k; omega
  have first : (2*k)*F 1 ≤ k*m := by
    have h1 := li_one hl hd N
    have twice : 2^(d-2)*2 = 2^(d-1) := by rw [←pow_succ,show d-2+1=d-1 by omega]
    have less : 2^(d-1) ≤ m := le_max_left ..
    calc
      (2*k)*F 1 ≤ (2*k)*2^(d-2) := Nat.mul_le_mul_left _ h1
      _ = k*2^(d-1) := by rw [←twice]; ring
      _ ≤ _ := Nat.mul_le_mul_left k less
  apply (Nat.mul_le_mul_left_iff (show 0 < 2*k by omega)).mp
  change (2*k)*(∑ j∈Icc 1 l,F j) ≤ (2*k)*m
  rw [mul_sum]
  have hs := low_sum_events (fun j=>(2*k)*F j) l _ m first every
  exact hs.trans (by nlinarith [Nat.mul_le_mul_right m (show l-1 ≤ k by omega)])

end Nicklasson

/-! The unrestricted dimension comparison for k at least 64. -/

namespace Nicklasson

theorem large_numeric (N k q l : ℕ) (_hk : 2 ≤ k) (hq : q ≤ k) (hg : tri k+q ≤ N)
    (hl : 2 ≤ l) (hj : l ≤ k) (hk : 64 ≤ k) : numericBound N k q l := by
  by_cases h : N ≤ k*2^(k/3)
  · exact low_numeric hk hq hg hl hj h
  by_cases e : l=k
  · rw [numericBound,if_pos e]
    exact (high_long hk hq (lt_of_not_ge h)).trans (le_max_right ..)
  · rw [numericBound,if_neg e]
    exact high_short hk hq hl (lt_of_le_of_ne hj e) (lt_of_not_ge h)

end Nicklasson

/-! Binomial-ratio monotonicity. Finite endpoint witnesses suffice to compare sums of terms of smaller rank with a fixed binomial coefficient for all larger dimensions. -/

namespace Nicklasson
open Finset

def shortCap (d j : ℕ) := if j=1 then d-1 else (d-tri (j-1))/j
def shortEnvelope (k q n : ℕ) := ∑ j ∈ Icc 1 (k-1),
  2^(shortCap (tri k+q) j-1) * smallCount n j
def lexOffset (k q : ℕ) := k+1-q
def extraWeight (k q j h : ℕ) :=
  let A := rankCut (tri k+q) k j
  ∑ z ∈ Icc (k-h) (A-1), (A-1).choose z
def extraEnvelope (k q n : ℕ) := ∑ j ∈ Icc 1 (q-1),
  ∑ h ∈ range j, extraWeight k q j h * n.choose h

theorem finite_tri_add (a b : ℕ) : tri (a+b) = tri a + tri b + a*b := by
  induction b with
  | zero => simp [tri]
  | succ b ih =>
    rw [←Nat.add_assoc,tri_step,tri_step b,ih]
    ring

theorem rankCut_positive {d k l j : ℕ} (hl : l≤k) (hj : j≤l) (hj1 : 1≤j) (hd : tri k≤d) :
    1≤rankCut d l j := by
  have H := finite_tri_add (j-1) (l-j)
  rw [show j-1+(l-j)=l-1 by omega] at H
  have E := tri_step (l-1)
  rw [Nat.sub_add_cancel (by omega : 1≤l)] at E
  have B : tri l≤tri k := Nat.choose_le_choose 2 (by omega)
  unfold rankCut
  apply (Nat.le_div_iff_mul_le hj1).2
  rw [Nat.one_mul]
  omega

theorem finite_long_rank {k q j : ℕ} (hj : j≤k) (hj1 : 1≤j) :
    rankCut (tri k+q) k j = k-j+1+q/j := by
  have H := finite_tri_add (k-j) j
  rw [Nat.sub_add_cancel hj] at H
  have E := tri_step (j-1)
  rw [Nat.sub_add_cancel hj1] at E
  have ident : tri k + q - tri (j-1) - tri (k-j) = q+(k-j+1)*j := by
    rw [H,E,add_mul,one_mul]
    omega
  unfold rankCut
  rw [ident,Nat.add_mul_div_right _ _ hj1,Nat.add_comm]

theorem smallCount_mono (j : ℕ) : Monotone (fun n=>smallCount n j) :=
  fun _ _ h => sum_le_sum fun t _ => Nat.choose_le_choose t h

theorem short_envelope_bound {N k q l : ℕ} (hN : 1≤N) (hl : 2≤l) (hlk : l<k) :
    shortSum N (tri k+q) l ≤ shortEnvelope k q N := by
  unfold shortSum shortEnvelope
  apply (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (show Icc 1 l ⊆ Icc 1 (k-1) from fun _ hj=>mem_Icc.mpr ⟨(mem_Icc.mp hj).1,by have := (mem_Icc.mp hj).2; omega⟩)
    (fun _ _ _=>Nat.zero_le _))
  intro j hj
  obtain ⟨hj1,hjl⟩ := mem_Icc.mp hj
  have hpos := rankCut_positive hlk.le hjl hj1 (Nat.le_add_right (tri k) q)
  have hcap : rankCut (tri k+q) l j ≤ shortCap (tri k+q) j := by
    unfold shortCap rankCut
    split_ifs with he
    · subst j
      simp only [Nat.sub_self,Nat.div_one]
      have htri := tri_ge (l-1)
      omega
    · exact Nat.div_le_div_right (by omega)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hcap 1))
    (smallCount_mono j (show N-rankCut (tri k+q) l j+1≤N by omega))

theorem extra_envelope_bound {N k q : ℕ} (hq : q≤k) (hN : tri k+q≤N) :
    longSum N k q ≤ smallCount N k + extraEnvelope k q (N-lexOffset k q) := by
  unfold longSum extraEnvelope
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j hj
  obtain ⟨hj1,hjq⟩ := mem_Icc.mp hj
  have hjk : j≤k := by omega
  have hA := finite_long_rank (q:=q) hjk hj1
  have hpos := rankCut_positive (le_refl k) hjk hj1 (Nat.le_add_right (tri k) q)
  have hle : rankCut (tri k+q) k j ≤ N :=
    (Nat.div_le_self ..).trans (by omega)
  have hgap : lexOffset k q+1 ≤ rankCut (tri k+q) k j := by
    unfold lexOffset
    rw [hA]
    have hqj : j+1≤q := by omega
    have hs : k+1-q ≤ k-j := by
      simpa only [Nat.add_sub_add_right] using Nat.sub_le_sub_left hqj (k+1)
    exact (Nat.add_le_add_right hs 1).trans (Nat.le_add_right ..)
  have hx : N-rankCut (tri k+q) k j+1 ≤ N-lexOffset k q := by
    have := Nat.sub_add_cancel hle
    have := Nat.sub_add_cancel (hgap.trans hle)
    omega
  unfold longEvent
  apply sum_le_sum
  intro h _
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose h hx)

def degreeRatio (m : ℕ) (F : ℕ → ℕ) : Prop :=
  ∀ n, m≤n → F (n+1)*n.choose m ≤ F n*(n+1).choose m

theorem ratio_bin {h m : ℕ} (hm : h ≤ m) : degreeRatio m (fun n=>n.choose h) := by
  intro n hn
  apply Nat.le_of_mul_le_mul_right (c:=n+1-h) _ (by omega)
  calc
    (n+1).choose h * n.choose m * (n+1-h) =
      ((n+1).choose h * (n+1-h)) * n.choose m := by ring
    _ = (n.choose h * (n+1)) * n.choose m := by rw [←Nat.choose_mul_succ_eq]
    _ = n.choose h * ((n+1).choose m * (n+1-m)) := by rw [←Nat.choose_mul_succ_eq]; ring
    _ ≤ n.choose h * (n+1).choose m * (n+1-h) := by
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)

theorem ratio_mul (w : ℕ) {m : ℕ} {F : ℕ→ℕ} (hF : degreeRatio m F) :
    degreeRatio m (fun n=>w*F n) := by
  intro n hn
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left w (hF n hn)

theorem ratio_sum {α : Type*} (s : Finset α) (f : α→ℕ→ℕ) (m : ℕ)
    (hf : ∀ i∈s,degreeRatio m (f i)) :
    degreeRatio m (fun n=>∑ i∈s,f i n) := by
  intro n hn
  simpa only [sum_mul] using sum_le_sum (s:=s) (fun i hi=>hf i hi n hn)

theorem ratio_propagate {m n : ℕ} {F : ℕ→ℕ} (hF : degreeRatio m F) (hm : m≤n)
    (hf : F n≤n.choose m) {N : ℕ} (hn : n≤N) : F N≤N.choose m := by
  induction N, hn using Nat.le_induction with
  | base => exact hf
  | succ N hN ih =>
    have S := hF N (hm.trans hN)
    have C := Nat.mul_le_mul_right ((N+1).choose m) ih
    rw [Nat.mul_comm (N.choose m)] at C
    exact Nat.le_of_mul_le_mul_right (S.trans C) (Nat.choose_pos (hm.trans hN))

theorem shortEnvelope_ratio (k q : ℕ) : degreeRatio (k-1) (shortEnvelope k q) := by
  unfold shortEnvelope
  apply ratio_sum
  intro j hj
  apply ratio_mul
  unfold smallCount
  apply ratio_sum
  intro t ht
  have := (mem_Icc.mp hj).2
  have := mem_range.mp ht
  exact ratio_bin (by omega)

theorem extraEnvelope_ratio (k q : ℕ) : degreeRatio (q-1) (extraEnvelope k q) := by
  unfold extraEnvelope
  apply ratio_sum
  intro j hj
  apply ratio_sum
  intro t ht
  have := (mem_Icc.mp hj).2
  have := mem_range.mp ht
  exact ratio_mul _ (ratio_bin (by omega))

theorem shortEnvelope_mono (k q : ℕ) : Monotone (shortEnvelope k q) := by
  intro a b hab
  exact sum_le_sum fun j _=> Nat.mul_le_mul_left _ (smallCount_mono j hab)

theorem short_by_certificate {N k q l n : ℕ} (hN : 1≤N) (hl : 2≤l) (hlk : l<k)
    (hn : k-1≤n) (lo : shortEnvelope k q (n-1) ≤ 2^(tri k+q-1))
    (hi : shortEnvelope k q n ≤ n.choose (k-1)) : numericBound N k q l := by
  unfold numericBound
  rw [if_neg hlk.ne]
  apply (short_envelope_bound hN hl hlk).trans
  by_cases H : N<n
  · exact ((shortEnvelope_mono k q (show N≤n-1 by omega)).trans lo).trans (le_max_left ..)
  · apply (ratio_propagate (shortEnvelope_ratio k q) hn hi (by omega : n≤N)).trans
    apply (le_max_right ..).trans'
    apply (Nat.le_add_right ..).trans'
    exact single_le_sum (f:=fun t=>N.choose t) (fun _ _=>Nat.zero_le _) (mem_range.mpr (by omega))

theorem long_by_certificate {N k q : ℕ} (hk : 2≤k) (hq : q≤k) (hN : tri k+q≤N)
    (hi : extraEnvelope k q (tri k+q-lexOffset k q) ≤ (tri k+q-lexOffset k q).choose (q-1)) :
    numericBound N k q k := by
  unfold numericBound
  rw [if_pos rfl]
  apply (le_max_right ..).trans'
  apply (extra_envelope_bound hq hN).trans
  unfold lexCount
  apply Nat.add_le_add_left
  by_cases hz : q=0
  · subst q
    simp [extraEnvelope]
  rw [if_neg hz]
  apply ratio_propagate (extraEnvelope_ratio k q) _ hi
  · exact Nat.sub_le_sub_right hN _
  · have := tri_gt hk
    unfold lexOffset
    omega

end Nicklasson

/-! Exact evaluation of the finite comparisons. The product recurrence evaluates a binomial coefficient in time proportional to its lower index. The accompanying lemmas identify every evaluator with its mathematical finite sum. -/

namespace Nicklasson
open Finset

def rangeEval (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => rangeEval f t + f t

theorem rangeEval_ok (f : ℕ→ℕ) (t : ℕ) : rangeEval f t = ∑ i ∈ range t,f i := by
  induction t with
  | zero => simp [rangeEval]
  | succ t ih => rw [rangeEval,ih,sum_range_succ]

def iccEval (a b : ℕ) (f : ℕ→ℕ) := rangeEval (fun i=>f (a+i)) (b+1-a)

theorem iccEval_ok (a b : ℕ) (f : ℕ→ℕ) : iccEval a b f = ∑ i ∈ Icc a b,f i := by
  rw [iccEval,rangeEval_ok,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]

def binEval (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => binEval n j * (n-j) / (j+1)

theorem binEval_ok (n t : ℕ) : binEval n t=n.choose t := by
  induction t with
  | zero => simp [binEval]
  | succ t ih =>
    rw [binEval,ih,←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

def triEval (k : ℕ) := k*(k+1)/2

theorem triEval_ok (k : ℕ) : triEval k = tri k := by
  have H : k*(k+1) = tri k*2 := by
    induction k with
    | zero => decide
    | succ k ih => rw [tri_step]; nlinarith
  rw [triEval,H,Nat.mul_div_cancel _ (by decide)]

def shortCapEval (d j : ℕ) := if j=1 then d-1 else (d-triEval (j-1))/j

theorem shortCapEval_ok (d j : ℕ) : shortCapEval d j = shortCap d j := by
  simp only [shortCapEval,shortCap,triEval_ok]

/-- Split the exponent so both finite evaluations use the standard numeral reducer. -/
def tablePower (e : ℕ) : ℕ := (2^128)^(e/128) * 2^(e%128)

theorem tablePower_ok (e : ℕ) : tablePower e = 2^e := by
  rw [tablePower,←pow_mul,←pow_add,Nat.div_add_mod]

def shortScan (d n : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,0,0)
  | j+1 =>
    let (c,s,w) := shortScan d n j
    (c*(n-j)/(j+1),s+c,w+tablePower (shortCapEval d (j+1)-1)*(s+c))

theorem shortScan_ok (d n j : ℕ) : shortScan d n j =
    (n.choose j,smallCount n j,∑ t ∈ Icc 1 j, 2^(shortCap d t-1)*smallCount n t) := by
  induction j with
  | zero => simp [shortScan,smallCount]
  | succ j ih =>
    rw [shortScan,ih]
    simp only [tablePower_ok,shortCapEval_ok]
    rw [←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]
    have hsum (f : ℕ→ℕ) : ∑ x ∈ Icc 1 (j+1),f x = (∑ x ∈ Icc 1 j,f x)+f (j+1) := by
      have eq : Icc 1 (j+1)=insert (j+1) (Icc 1 j) := by ext i; simp; omega
      rw [eq,sum_insert (by simp),Nat.add_comm]
    rw [hsum]
    simp [smallCount,sum_range_succ]

def shortTest (k q n : ℕ) : Bool :=
  let d := triEval k+q
  let low := (shortScan d (n-1) (k-1)).2.2
  let (c,_,high) := shortScan d n (k-1)
  decide (k-1≤n ∧ low≤tablePower (d-1) ∧ high≤c)

theorem shortTest_sound {k q n : ℕ} (hc : shortTest k q n = true) :
    k-1≤n ∧ shortEnvelope k q (n-1)≤2^(tri k+q-1) ∧ shortEnvelope k q n≤n.choose (k-1) := by
  simpa only [shortTest,shortScan_ok,tablePower_ok,triEval_ok,decide_eq_true_eq,shortEnvelope] using hc

def binSymmEval (n t : ℕ) :=
  if t≤n then binEval n (min t (n-t)) else 0

theorem binSymmEval_ok (n t : ℕ) : binSymmEval n t=n.choose t := by
  unfold binSymmEval
  split_ifs with ht
  · rw [binEval_ok]
    rcases le_total t (n-t) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,Nat.choose_symm ht]
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def evalExtra (k q n : ℕ) := iccEval 1 (q-1) fun j =>
  let A := (triEval k+q-triEval (j-1)-triEval (k-j))/j
  iccEval (k-(A-1)) (j-1) fun h=>
    iccEval (k-h) (A-1) (binSymmEval (A-1)) * binEval n h

theorem evalExtra_ok (k q n : ℕ) : evalExtra k q n = extraEnvelope k q n := by
  simp only [evalExtra,extraEnvelope,iccEval_ok,triEval_ok,extraWeight,rankCut,binSymmEval_ok,binEval_ok]
  apply sum_congr rfl
  intro j hj
  have hj1 := (mem_Icc.mp hj).1
  let A := (tri k+q-tri (j-1)-tri (k-j))/j
  have sub : Icc (k-(A-1)) (j-1) ⊆ range j :=
    fun h hh=>mem_range.mpr (by have := (mem_Icc.mp hh).2; omega)
  apply sum_subset sub
  intro h hh hno
  have hjh := mem_range.mp hh
  have hzero : Icc (k-h) (A-1) = ∅ := Icc_eq_empty_of_lt (by
    by_contra! he
    exact hno (mem_Icc.mpr ⟨by omega,by omega⟩))
  change (∑ z ∈ Icc (k-h) (A-1),(A-1).choose z) * n.choose h = 0
  simp [hzero]

def longTest (k q : ℕ) : Bool :=
  let x := triEval k+q-(k+1-q)
  decide (evalExtra k q x ≤ binEval x (q-1))

theorem longTest_sound {k q : ℕ} (hc : longTest k q = true) :
    extraEnvelope k q (tri k+q-lexOffset k q)≤(tri k+q-lexOffset k q).choose (q-1) := by
  simpa only [longTest,evalExtra_ok,binEval_ok,triEval_ok,decide_eq_true_eq,lexOffset] using hc

def allThrough (p : ℕ→Bool) : ℕ→Bool
  | 0 => p 0
  | n+1 => allThrough p n && p (n+1)

theorem allThrough_elim {p : ℕ→Bool} {n i : ℕ} (h : allThrough p n=true) (hi : i≤n) : p i=true := by
  induction n with
  | zero => simpa [show i=0 by omega,allThrough] using h
  | succ n ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : i=n+1
    · simpa [he] using h2
    exact ih h1 (by omega)

end Nicklasson

/-! Integer thresholds for k below 64. Each row is independently checked by definitional equality. The proof uses the inequalities certified at these thresholds. -/

namespace Nicklasson
open Finset

/-- Integer witnesses for the two endpoint comparisons. -/
def cutWitness : ℕ → List ℕ
  | 6 => [44, 50, 58, 66, 75, 86, 98]
  | 7 => [71, 79, 88, 99, 111, 124, 138, 155]
  | 8 => [112, 123, 135, 149, 164, 181, 199, 220, 242]
  | 9 => [174, 190, 207, 225, 245, 267, 291, 316, 345, 376]
  | 10 => [270, 291, 314, 339, 366, 395, 426, 460, 496, 535, 578]
  | 11 => [415, 444, 476, 510, 546, 585, 626, 671, 719, 770, 825, 884]
  | 12 => [634, 675, 718, 765, 814, 867, 923, 982, 1046, 1113, 1186, 1262, 1344]
  | 13 => [963, 1020, 1081, 1145, 1212, 1284, 1360, 1440, 1526, 1616, 1712, 1813, 1921, 2035]
  | 14 => [1457, 1537, 1621, 1709, 1802, 1901, 2004, 2114, 2229, 2351, 2479, 2615, 2758, 2908, 3067]
  | 15 => [2196, 2307, 2424, 2546, 2675, 2811, 2953, 3102, 3260, 3425, 3598, 3780, 3972, 4173, 4385, 4607]
  | 16 => [3296, 3452, 3615, 3785, 3964, 4151, 4347, 4552, 4767, 4992, 5228, 5475, 5734, 6004, 6288, 6585, 6896]
  | 17 => [4932, 5150, 5378, 5615, 5864, 6123, 6394, 6676, 6972, 7280, 7602, 7938, 8289, 8656, 9039, 9439, 9856, 10292]
  | 18 => [7358, 7664, 7982, 8314, 8660, 9020, 9395, 9785, 10192, 10616, 11057, 11517, 11996, 12495, 13015, 13556, 14120, 14707, 15319]
  | 19 => [10947, 11377, 11823, 12287, 12769, 13270, 13790, 14331, 14894, 15478, 16085, 16716, 17372, 18054, 18762, 19499, 20264, 21059, 21885, 22744]
  | 20 => [16248, 16851, 17477, 18126, 18799, 19497, 20221, 20972, 21751, 22559, 23397, 24266, 25167, 26102, 27071, 28077, 29120, 30201, 31323, 32486, 33693]
  | 21 => [24062, 24910, 25788, 26697, 27638, 28613, 29621, 30666, 31747, 32866, 34025, 35224, 36466, 37752, 39083, 40460, 41887, 43364, 44893, 46475, 48114, 49810]
  | 22 => [35562, 36755, 37988, 39262, 40579, 41941, 43348, 44802, 46305, 47859, 49464, 51124, 52839, 54612, 56444, 58338, 60295, 62318, 64409, 66570, 68804, 71113, 73499]
  | 23 => [52459, 54138, 55870, 57658, 59503, 61408, 63373, 65401, 67494, 69654, 71883, 74184, 76558, 79008, 81536, 84146, 86839, 89618, 92486, 95446, 98501, 101653, 104907, 108264]
  | 24 => [77252, 79615, 82051, 84561, 87148, 89814, 92561, 95393, 98311, 101319, 104418, 107613, 110905, 114298, 117794, 121398, 125112, 128939, 132884, 136949, 141139, 145457, 149907, 154493, 159219]
  | 25 => [113583, 116911, 120336, 123862, 127491, 131227, 135072, 139029, 143103, 147295, 151611, 156053, 160626, 165332, 170176, 175163, 180295, 185578, 191015, 196612, 202373, 208302, 214406, 220688, 227154, 233810]
  | 26 => [166755, 171443, 176262, 181217, 186312, 191549, 196934, 202470, 208162, 214014, 220030, 226216, 232575, 239113, 245836, 252747, 259852, 267157, 274667, 282389, 290328, 298490, 306881, 315508, 324378, 333497, 342873]
  | 27 => [244484, 251089, 257873, 264840, 271995, 279344, 286890, 294641, 302602, 310777, 319173, 327796, 336652, 345748, 355089, 364682, 374535, 384654, 395046, 405719, 416680, 427938, 439500, 451374, 463569, 476093, 488956, 502166]
  | 28 => [357992, 367301, 376852, 386651, 396706, 407022, 417606, 428465, 439607, 451038, 462767, 474800, 487147, 499814, 512812, 526147, 539828, 553866, 568269, 583046, 598207, 613763, 629723, 646099, 662900, 680138, 697824, 715970, 734588]
  | 29 => [523578, 536701, 550153, 563941, 578076, 592564, 607416, 622640, 638246, 654243, 670640, 687449, 704679, 722341, 740446, 759004, 778027, 797528, 817517, 838007, 859010, 880541, 902610, 925233, 948423, 972194, 996561, 1021539, 1047142, 1073388]
  | 30 => [764910, 783412, 802362, 821771, 841649, 862007, 882859, 904214, 926086, 948488, 971431, 994929, 1018996, 1043644, 1068889, 1094745, 1121226, 1148347, 1176125, 1204575, 1233712, 1263555, 1294120, 1325423, 1357484, 1390321, 1423952, 1458396, 1493674, 1529805, 1566810]
  | 31 => [1116322, 1142414, 1169117, 1196443, 1224408, 1253027, 1282315, 1312287, 1342960, 1374350, 1406474, 1439348, 1472991, 1507420, 1542654, 1578711, 1615612, 1653374, 1692020, 1731569, 1772042, 1813461, 1855848, 1899226, 1943618, 1989048, 2035539, 2083117, 2131807, 2181636, 2232629, 2284814]
  | 32 => [1627598, 1664399, 1702034, 1740519, 1779874, 1820119, 1861274, 1903360, 1946397, 1990408, 2035413, 2081437, 2128501, 2176629, 2225845, 2276174, 2327642, 2380273, 2434094, 2489132, 2545414, 2602969, 2661826, 2722013, 2783561, 2846501, 2910864, 2976683, 3043990, 3112818, 3183203, 3255180, 3328783]
  | 33 => [2370873, 2422788, 2475839, 2530053, 2585453, 2642067, 2699921, 2759041, 2819456, 2881193, 2944283, 3008754, 3074637, 3141962, 3210762, 3281068, 3352914, 3426332, 3501359, 3578028, 3656377, 3736441, 3818258, 3901866, 3987306, 4074616, 4163838, 4255014, 4348186, 4443399, 4540696, 4640124, 4741729, 4845559]
  | 34 => [3450612, 3523856, 3598655, 3675042, 3753051, 3832715, 3914070, 3997152, 4081998, 4168644, 4257130, 4347494, 4439776, 4534017, 4630259, 4728543, 4828914, 4931415, 5036092, 5142991, 5252158, 5363644, 5477495, 5593763, 5712500, 5833756, 5957587, 6084046, 6213189, 6345074, 6479758, 6617301, 6757763, 6901207, 7047696]
  | 35 => [5018013, 5121364, 5226842, 5334494, 5444362, 5556493, 5670934, 5787732, 5906935, 6028593, 6152757, 6279479, 6408810, 6540805, 6675518, 6813006, 6953326, 7096536, 7242695, 7391864, 7544106, 7699484, 7858061, 8019905, 8185082, 8353660, 8525711, 8701306, 8880517, 9063419, 9250088, 9440601, 9635039, 9833481, 10036010, 10242710]
  | 36 => [7291800, 7437647, 7586412, 7738152, 7892927, 8050798, 8211827, 8376076, 8543611, 8714496, 8888800, 9066590, 9247936, 9432909, 9621582, 9814029, 10010325, 10210547, 10414774, 10623086, 10835565, 11052293, 11273356, 11498841, 11728836, 11963432, 12202719, 12446793, 12695748, 12949683, 13208697, 13472892, 13742372, 14017241, 14297608, 14583583, 14875277]
  | 37 => [10588215, 10794056, 11003899, 11217822, 11435903, 11658224, 11884867, 12115916, 12351457, 12591577, 12836365, 13085912, 13340310, 13599654, 13864040, 14133565, 14408330, 14688437, 14973989, 15265093, 15561856, 15864388, 16172802, 16487211, 16807733, 17134485, 17467591, 17807171, 18153354, 18506266, 18866040, 19232807, 19606705, 19987872, 20376449, 20772580, 21176412, 21588094]
  | 38 => [15364281, 15654824, 15950860, 16252495, 16559834, 16872985, 17192058, 17517164, 17848418, 18185937, 18529838, 18880242, 19237272, 19601054, 19971715, 20349386, 20734198, 21126287, 21525791, 21932849, 22347606, 22770205, 23200795, 23639529, 24086559, 24542042, 25006139, 25479011, 25960826, 26451753, 26951962, 27461631, 27980938, 28510065, 29049199, 29598527, 30158243, 30728544, 31309629]
  | 39 => [22280168, 22690303, 23107987, 23533361, 23966565, 24407743, 24857043, 25314614, 25780607, 26255178, 26738486, 27230690, 27731955, 28242447, 28762336, 29291795, 29831001, 30380133, 30939373, 31508907, 32088926, 32679621, 33281191, 33893833, 34517754, 35153160, 35800262, 36459276, 37130422, 37813921, 38510003, 39218899, 39940843, 40676078, 41424847, 42187399, 42963988, 43754873, 44560316, 45380586]
  | 40 => [32289062, 32868065, 33457451, 34057406, 34668119, 35289784, 35922596, 36566755, 37222466, 37889934, 38569372, 39260993, 39965016, 40681664, 41411162, 42153742, 42909638, 43679088, 44462336, 45259629, 46071219, 46897363, 47738321, 48594358, 49465746, 50352760, 51255680, 52174790, 53110382, 54062751, 55032198, 56019028, 57023555, 58046094, 59086970, 60146510, 61225050, 62322930, 63440497, 64578105, 65736111]
  | 41 => [46766645, 47584112, 48415867, 49262161, 50123248, 50999387, 51890840, 52797875, 53720766, 54659788, 55615224, 56587360, 57576490, 58582909, 59606919, 60648830, 61708952, 62787605, 63885113, 65001805, 66138016, 67294088, 68470367, 69667208, 70884969, 72124016, 73384721, 74667463, 75972627, 77300605, 78651795, 80026604, 81425444, 82848736, 84296906, 85770389, 87269629, 88795075, 90347185, 91926426, 93533271, 95168203]
  | 42 => [67697548, 68851773, 70025678, 71219598, 72433873, 73668852, 74924887, 76202336, 77501566, 78822948, 80166859, 81533683, 82923811, 84337640, 85775575, 87238027, 88725412, 90238157, 91776695, 93341464, 94932911, 96551493, 98197671, 99871916, 101574706, 103306528, 105067878, 106859258, 108681181, 110534167, 112418746, 114335456, 116284846, 118267473, 120283902, 122334712, 124420487, 126541824, 128699330, 130893620, 133125322, 135395075, 137703526]
  | 43 => [97943779, 99573606, 101230555, 102915075, 104627627, 106368676, 108138697, 109938173, 111767592, 113627453, 115518264, 117440538, 119394800, 121381581, 123401424, 125454877, 127542501, 129664864, 131822544, 134016129, 136246216, 138513412, 140818336, 143161615, 145543886, 147965800, 150428016, 152931204, 155476046, 158063235, 160693477, 163367486, 166085993, 168849736, 171659470, 174515958, 177419980, 180372326, 183373801, 186425221, 189527418, 192681237, 195887538, 199147192]
  | 44 => [141631056, 143932606, 146271558, 148648518, 151064104, 153518945, 156013677, 158548950, 161125421, 163743761, 166404651, 169108780, 171856852, 174649582, 177487694, 180371926, 183303028, 186281762, 189308901, 192385231, 195511554, 198688680, 201917435, 205198658, 208533203, 211921935, 215365735, 218865498, 222422133, 226036565, 229709732, 233442590, 237236107, 241091271, 245009082, 248990559, 253036736, 257148665, 261327414, 265574069, 269889734, 274275529, 278732596, 283262091, 287865191]
  | 45 => [204704626, 207954943, 211256868, 214611222, 218018836, 221480557, 224997244, 228569768, 232199018, 235885893, 239631308, 243436194, 247301493, 251228167, 255217188, 259269547, 263386250, 267568319, 271816791, 276132720, 280517178, 284971252, 289496049, 294092691, 298762319, 303506092, 308325186, 313220799, 318194144, 323246457, 328378991, 333593019, 338889837, 344270757, 349737117, 355290271, 360931600, 366662501, 372484398, 378398736, 384406983, 390510628, 396711188, 403010201, 409409230, 415909864]
  | 46 => [295728735, 300319188, 304980896, 309714965, 314522519, 319404699, 324362662, 329397585, 334510663, 339703108, 344976154, 350331050, 355769068, 361291497, 366899649, 372594853, 378378461, 384251845, 390216398, 396273537, 402424698, 408671340, 415014945, 421457020, 427999091, 434642712, 441389459, 448240932, 455198757, 462264585, 469440092, 476726982, 484126982, 491641848, 499273365, 507023342, 514893617, 522886060, 531002565, 539245058, 547615496, 556115864, 564748179, 573514490, 582416875, 591457448, 600638353]
  | 47 => [427036201, 433519686, 440101606, 446783456, 453566753, 460453038, 467443875, 474540849, 481745574, 489059684, 496484841, 504022731, 511675065, 519443580, 527330042, 535336239, 543463991, 551715142, 560091567, 568595167, 577227873, 585991645, 594888473, 603920378, 613089409, 622397650, 631847213, 641440245, 651178922, 661065458, 671102095, 681291115, 691634829, 702135587, 712795772, 723617807, 734604147, 745757287, 757079760, 768574137, 780243027, 792089080, 804114987, 816323477, 828717322, 841299337, 854072379, 867039348]
  | 48 => [616380964, 625538596, 634832284, 644264049, 653835943, 663550047, 673408475, 683413370, 693566909, 703871300, 714328784, 724941637, 735712165, 746642713, 757735656, 768993409, 780418419, 792013171, 803780188, 815722029, 827841290, 840140609, 852622660, 865290158, 878145858, 891192557, 904433092, 917870342, 931507232, 945346725, 959391834, 973645612, 988111160, 1002791624, 1017690197, 1032810119, 1048154680, 1063727216, 1079531115, 1095569815, 1111846802, 1128365619, 1145129857, 1162143163, 1179409237, 1196931836, 1214714769, 1232761905, 1251077169]
  | 49 => [889313055, 902248411, 915371916, 928686306, 942194359, 955898891, 969802761, 983908866, 998220150, 1012739596, 1027470232, 1042415131, 1057577407, 1072960225, 1088566790, 1104400358, 1120464231, 1136761758, 1153296339, 1170071420, 1187090500, 1204357129, 1221874906, 1239647486, 1257678573, 1275971929, 1294531368, 1313360760, 1332464031, 1351845167, 1371508207, 1391457253, 1411696464, 1432230062, 1453062328, 1474197605, 1495640303, 1517394892, 1539465908, 1561857955, 1584575702, 1607623886, 1631007314, 1654730861, 1678799475, 1703218175, 1727992054, 1753126277, 1778626085, 1804496797]
  | 50 => [1282590912, 1300863198, 1319395798, 1338192421, 1357256827, 1376592833, 1396204307, 1416095173, 1436269413, 1456731062, 1477484216, 1498533028, 1519881709, 1541534531, 1563495829, 1585769995, 1608361487, 1631274827, 1654514599, 1678085454, 1701992109, 1726239346, 1750832020, 1775775050, 1801073428, 1826732217, 1852756550, 1879151637, 1905922758, 1933075271, 1960614609, 1988546283, 2016875882, 2045609076, 2074751614, 2104309328, 2134288133, 2164694027, 2195533096, 2226811509, 2258535528, 2290711498, 2323345860, 2356445144, 2390015973, 2424065065, 2458599234, 2493625390, 2529150542, 2565181799, 2601726371]
  | 51 => [1849082926, 1874895161, 1901067722, 1927605638, 1954514010, 1981798008, 2009462877, 2037513933, 2065956567, 2094796246, 2124038512, 2153688984, 2183753361, 2214237422, 2245147024, 2276488108, 2308266698, 2340488900, 2373160907, 2406288998, 2439879540, 2473938989, 2508473890, 2543490880, 2578996690, 2614998141, 2651502155, 2688515745, 2726046026, 2764100210, 2802685611, 2841809644, 2881479827, 2921703787, 2962489251, 3003844060, 3045776160, 3088293610, 3131404582, 3175117361, 3219440347, 3264382059, 3309951134, 3356156330, 3403006526, 3450510726, 3498678061, 3547517786, 3597039288, 3647252085, 3698165827, 3749790298]
  | 52 => [2664806459, 2701271405, 2738235333, 2775705072, 2813687543, 2852189763, 2891218843, 2930781993, 2970886521, 3011539836, 3052749446, 3094522965, 3136868109, 3179792699, 3223304665, 3267412044, 3312122985, 3357445745, 3403388698, 3449960329, 3497169242, 3545024157, 3593533914, 3642707473, 3692553919, 3743082458, 3794302425, 3846223281, 3898854617, 3952206154, 4006287749, 4061109391, 4116681207, 4173013462, 4230116561, 4288001055, 4346677633, 4406157136, 4466450551, 4527569015, 4589523818, 4652326404, 4715988374, 4780521489, 4845937668, 4912248995, 4979467721, 5047606260, 5116677201, 5186693301, 5257667495, 5329612893, 5402542784]
  | 53 => [3839034086, 3890550049, 3942757303, 3995665126, 4049282919, 4103620209, 4158686650, 4214492027, 4271046256, 4328359385, 4386441599, 4445303218, 4504954700, 4565406645, 4626669794, 4688755033, 4751673392, 4815436053, 4880054344, 4945539748, 5011903899, 5079158591, 5147315772, 5216387555, 5286386210, 5357324177, 5429214060, 5502068633, 5575900840, 5650723802, 5726550811, 5803395343, 5881271051, 5960191772, 6040171530, 6121224535, 6203365190, 6286608089, 6370968024, 6456459984, 6543099161, 6630900947, 6719880945, 6810054964, 6901439028, 6994049374, 7087902457, 7183014954, 7279403764, 7377086016, 7476079064, 7576400499, 7678068146, 7781100071]
  | 54 => [5528800312, 5601582230, 5675322259, 5750033013, 5825727269, 5902417976, 5980118250, 6058841382, 6138600836, 6219410255, 6301283461, 6384234457, 6468277432, 6553426761, 6639697008, 6727102929, 6815659473, 6905381789, 6996285222, 7088385321, 7181697839, 7276238736, 7372024183, 7469070564, 7567394477, 7667012739, 7767942391, 7870200696, 7973805143, 8078773454, 8185123583, 8292873720, 8402042295, 8512647981, 8624709697, 8738246608, 8853278136, 8969823955, 9087904000, 9207538468, 9328747821, 9451552791, 9575974384, 9702033880, 9829752841, 9959153113, 10090256829, 10223086412, 10357664584, 10494014361, 10632159067, 10772122329, 10913928088, 11057600598, 11203164433]
  | 55 => [7959720246, 8062550238, 8166708669, 8272212702, 8379079719, 8487327330, 8596973369, 8708035903, 8820533231, 8934483888, 9049906651, 9166820537, 9285244810, 9405198981, 9526702816, 9649776334, 9774439813, 9900713794, 10028619083, 10158176754, 10289408154, 10422334905, 10556978910, 10693362353, 10831507706, 10971437730, 11113175482, 11256744314, 11402167883, 11549470149, 11698675382, 11849808168, 12002893407, 12157956322, 12315022464, 12474117711, 12635268277, 12798500713, 12963841917, 13131319129, 13300959945, 13472792316, 13646844554, 13823145337, 14001723713, 14182609107, 14365831323, 14551420548, 14739407363, 14929822741, 15122698056, 15318065087, 15515956025, 15716403476, 15919440466, 16125100449]
  | 56 => [11455860233, 11601148314, 11748279000, 11897275660, 12048161959, 12200961862, 12355699638, 12512399864, 12671087429, 12831787537, 12994525712, 13159327801, 13326219981, 13495228758, 13666380976, 13839703819, 14015224816, 14192971845, 14372973136, 14555257281, 14739853231, 14926790305, 15116098194, 15307806966, 15501947070, 15698549341, 15897645006, 16099265687, 16303443406, 16510210594, 16719600091, 16931645155, 17146379464, 17363837125, 17584052676, 17807061095, 18032897800, 18261598663, 18493200007, 18727738617, 18965251746, 19205777117, 19449352933, 19696017881, 19945811138, 20198772379, 20454941783, 20714360035, 20977068340, 21243108422, 21512522539, 21785353479, 22061644577, 22341439716, 22624783336, 22911720439, 23202296601]
  | 57 => [16482587351, 16687870528, 16895710413, 17106138851, 17319188080, 17534890740, 17753279880, 17974388958, 18198251850, 18424902852, 18654376691, 18886708522, 19121933941, 19360088987, 19601210146, 19845334360, 20092499031, 20342742027, 20596101685, 20852616824, 21112326743, 21375271231, 21641490575, 21911025560, 22183917481, 22460208148, 22739939890, 23023155565, 23309898563, 23600212816, 23894142801, 24191733551, 24493030660, 24798080288, 25106929172, 25419624628, 25736214566, 26056747487, 26381272502, 26709839329, 27042498307, 27379300403, 27720297216, 28065540991, 28415084621, 28768981658, 29127286324, 29490053512, 29857338802, 30229198463, 30605689469, 30986869500, 31372796957, 31763530965, 32159131389, 32559658837, 32965174674, 33375741027]
  | 58 => [23708024758, 23998085709, 24291695473, 24588897470, 24889735649, 25194254497, 25502499047, 25814514882, 26130348142, 26450045532, 26773654329, 27101222387, 27432798148, 27768430644, 28108169509, 28452064982, 28800167918, 29152529795, 29509202720, 29870239436, 30235693334, 30605618457, 30980069509, 31359101863, 31742771570, 32131135367, 32524250685, 32922175658, 33324969129, 33732690664, 34145400556, 34563159837, 34986030284, 35414074431, 35847355576, 36285937793, 36729885939, 37179265665, 37634143423, 38094586483, 38560662932, 39032441694, 39509992535, 39993386076, 40482693799, 40977988063, 41479342112, 41986830085, 42500527030, 43020508911, 43546852622, 44079636000, 44618937830, 45164837866, 45717416833, 46276756447, 46842939423, 47416049487, 47996171389]
  | 59 => [34091174561, 34501036039, 34915825081, 35335600928, 35760423535, 36190353575, 36625452453, 37065782312, 37511406042, 37962387286, 38418790457, 38880680740, 39348124103, 39821187309, 40299937921, 40784444317, 41274775697, 41771002090, 42273194369, 42781424261, 43295764351, 43816288100, 44343069850, 44876184840, 45415709210, 45961720016, 46514295243, 47073513811, 47639455590, 48212201409, 48791833070, 49378433359, 49972086055, 50572875947, 51180888841, 51796211576, 52418932034, 53049139156, 53686922948, 54332374503, 54985586005, 55646650748, 56315663150, 56992718759, 57677914276, 58371347562, 59073117657, 59783324790, 60502070395, 61229457126, 61965588872, 62710570768, 63464509216, 64227511897, 64999687785, 65781147165, 66572001648, 67372364187, 68182349092, 69002072049]
  | 60 => [49008256093, 49587413076, 50173414270, 50766340556, 51366273771, 51973296720, 52587493187, 53208947945, 53837746768, 54473976446, 55117724794, 55769080662, 56428133954, 57094975634, 57769697742, 58452393405, 59143156850, 59842083420, 60549269581, 61264812943, 61988812266, 62721367480, 63462579693, 64212551211, 64971385547, 65739187437, 66516062856, 67302119030, 68097464454, 68902208904, 69716463453, 70540340487, 71373953720, 72217418210, 73070850374, 73934368007, 74808090292, 75692137826, 76586632625, 77491698152, 78407459326, 79334042543, 80271575694, 81220188180, 82180010931, 83151176425, 84133818705, 85128073398, 86134077735, 87151970568, 88181892389, 89223985352, 90278393289, 91345261733, 92424737937, 93516970893, 94622111354, 95740311856, 96871726737, 98016512157, 99174826123]
  | 61 => [70433798586, 71252199904, 72080110587, 72917641128, 73764903306, 74622010196, 75489076188, 76366217002, 77253549701, 78151192710, 79059265828, 79977890247, 80907188568, 81847284815, 82798304455, 83760374410, 84733623080, 85718180354, 86714177633, 87721747843, 88741025455, 89772146502, 90815248599, 91870470958, 92937954411, 94017841424, 95110276119, 96215404294, 97333373440, 98464332762, 99608433198, 100765827441, 101936669957, 103121117007, 104319326670, 105531458858, 106757675344, 107998139779, 109253017717, 110522476634, 111806685952, 113105817065, 114420043354, 115749540217, 117094485089, 118455057468, 119831438936, 121223813187, 122632366047, 124057285503, 125498761725, 126956987095, 128432156227, 129924465999, 131434115575, 132961306434, 134506242396, 136069129650, 137650176778, 139249594789, 140867597143, 142504399778]
  | 62 => [101200171770, 102356674524, 103526393644, 104709480166, 105906086852, 107116368207, 108340480504, 109578581802, 110830831965, 112097392684, 113378427498, 114674101816, 115984582937, 117310040069, 118650644359, 120006568904, 121377988783, 122765081075, 124168024882, 125587001354, 127022193709, 128473787260, 129941969439, 131426929818, 132928860136, 134447954324, 135984408528, 137538421136, 139110192804, 140699926479, 142307827429, 143934103268, 145578963982, 147242621955, 148925292001, 150627191388, 152348539865, 154089559695, 155850475679, 157631515188, 159432908191, 161254887285, 163097687726, 164961547457, 166846707141, 168753410191, 170681902802, 172632433983, 174605255588, 176600622347, 178618791906, 180660024851, 182724584748, 184812738173, 186924754752, 189060907189, 191221471306, 193406726076, 195616953661, 197852439447, 200113472081, 202400343510, 204713349017]
  | 63 => [145369463549, 147003782747, 148656475812, 150327749313, 152017812141, 153726875535, 155455153110, 157202860881, 158970217293, 160757443245, 162564762123, 164392399820, 166240584772, 168109547981, 169999523048, 171910746199, 173843456315, 175797894965, 177774306431, 179772937745, 181794038712, 183837861949, 185904662910, 187994699925, 190108234223, 192245529975, 194406854318, 196592477395, 198802672384, 201037715536, 203297886207, 205583466894, 207894743268, 210232004215, 212595541867, 214985651639, 217402632270, 219846785856, 222318417889, 224817837296, 227345356477, 229901291345, 232485961364, 235099689588, 237742802706, 240415631079, 243118508779, 245851773637, 248615767283, 251410835184, 254237326693, 257095595092, 259985997633, 262908895583, 265864654275, 268853643144, 271876235783, 274932809982, 278023747779, 281149435509, 284310263847, 287506627863, 290738927068, 294007565463]
  | _ => []

def finiteRecord (k q : ℕ) : Bool :=
  longTest k q && (if k<6 then true else shortTest k q ((cutWitness k).getD q 0))

def finiteRow (k : ℕ) := allThrough (finiteRecord k) k

section CheckRows
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_0 : finiteRow 0 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_1 : finiteRow 1 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_2 : finiteRow 2 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_3 : finiteRow 3 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_4 : finiteRow 4 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_5 : finiteRow 5 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_6 : finiteRow 6 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_7 : finiteRow 7 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_8 : finiteRow 8 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_9 : finiteRow 9 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_10 : finiteRow 10 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_11 : finiteRow 11 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_12 : finiteRow 12 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_13 : finiteRow 13 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_14 : finiteRow 14 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_15 : finiteRow 15 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_16 : finiteRow 16 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_17 : finiteRow 17 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_18 : finiteRow 18 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_19 : finiteRow 19 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_20 : finiteRow 20 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_21 : finiteRow 21 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_22 : finiteRow 22 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_23 : finiteRow 23 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_24 : finiteRow 24 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_25 : finiteRow 25 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_26 : finiteRow 26 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_27 : finiteRow 27 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_28 : finiteRow 28 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_29 : finiteRow 29 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_30 : finiteRow 30 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_31 : finiteRow 31 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_32 : finiteRow 32 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_33 : finiteRow 33 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_34 : finiteRow 34 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_35 : finiteRow 35 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_36 : finiteRow 36 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_37 : finiteRow 37 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_38 : finiteRow 38 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_39 : finiteRow 39 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_40 : finiteRow 40 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_41 : finiteRow 41 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_42 : finiteRow 42 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_43 : finiteRow 43 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_44 : finiteRow 44 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_45 : finiteRow 45 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_46 : finiteRow 46 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_47 : finiteRow 47 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_48 : finiteRow 48 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_49 : finiteRow 49 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_50 : finiteRow 50 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_51 : finiteRow 51 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_52 : finiteRow 52 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_53 : finiteRow 53 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_54 : finiteRow 54 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_55 : finiteRow 55 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_56 : finiteRow 56 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_57 : finiteRow 57 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_58 : finiteRow 58 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_59 : finiteRow 59 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_60 : finiteRow 60 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_61 : finiteRow 61 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_62 : finiteRow 62 = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem finite_row_63 : finiteRow 63 = true := by rfl
end CheckRows

theorem finite_rows (k : ℕ) (hk : k<64) : finiteRow k = true := by
  interval_cases k
  · exact finite_row_0
  · exact finite_row_1
  · exact finite_row_2
  · exact finite_row_3
  · exact finite_row_4
  · exact finite_row_5
  · exact finite_row_6
  · exact finite_row_7
  · exact finite_row_8
  · exact finite_row_9
  · exact finite_row_10
  · exact finite_row_11
  · exact finite_row_12
  · exact finite_row_13
  · exact finite_row_14
  · exact finite_row_15
  · exact finite_row_16
  · exact finite_row_17
  · exact finite_row_18
  · exact finite_row_19
  · exact finite_row_20
  · exact finite_row_21
  · exact finite_row_22
  · exact finite_row_23
  · exact finite_row_24
  · exact finite_row_25
  · exact finite_row_26
  · exact finite_row_27
  · exact finite_row_28
  · exact finite_row_29
  · exact finite_row_30
  · exact finite_row_31
  · exact finite_row_32
  · exact finite_row_33
  · exact finite_row_34
  · exact finite_row_35
  · exact finite_row_36
  · exact finite_row_37
  · exact finite_row_38
  · exact finite_row_39
  · exact finite_row_40
  · exact finite_row_41
  · exact finite_row_42
  · exact finite_row_43
  · exact finite_row_44
  · exact finite_row_45
  · exact finite_row_46
  · exact finite_row_47
  · exact finite_row_48
  · exact finite_row_49
  · exact finite_row_50
  · exact finite_row_51
  · exact finite_row_52
  · exact finite_row_53
  · exact finite_row_54
  · exact finite_row_55
  · exact finite_row_56
  · exact finite_row_57
  · exact finite_row_58
  · exact finite_row_59
  · exact finite_row_60
  · exact finite_row_61
  · exact finite_row_62
  · exact finite_row_63

theorem finite_record_sound (k q : ℕ) (hk : k<64) (hq : q≤k) : finiteRecord k q = true :=
  allThrough_elim (finite_rows k hk) hq

theorem finite_numeric_from_small
    (small : ∀ N k q l : ℕ, 2≤k → k≤5 → q≤k → tri k+q≤N → 2≤l → l<k →
      ¬(tri k+q=7 ∧ l=2) → numericBound N k q l)
    (N k q l : ℕ) (hk : 2≤k) (hq : q≤k) (hN : tri k+q≤N) (hl : 2≤l)
    (hlk : l≤k) (hd : tri k+q<2080) (hex : ¬(tri k+q=7 ∧ l=2)) : numericBound N k q l := by
  have h64 : k<64 := by
    by_contra! H
    have HT : tri 64 ≤ tri k := Nat.choose_le_choose 2 (by omega)
    rw [show tri 64=2080 by decide] at HT
    omega
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (finite_record_sound _ _ h64 hq)
  by_cases he : l=k
  · subst l
    exact long_by_certificate hk hq hN (longTest_sound a)
  have hlk' : l<k := lt_of_le_of_ne hlk he
  by_cases hsmall : k<6
  · exact small _ _ _ _ hk (by omega) hq hN hl hlk' hex
  rw [if_neg hsmall] at b
  obtain ⟨hn,lo,hi⟩ := shortTest_sound b
  have htri := tri_ge k
  exact short_by_certificate (by omega) hl hlk' hn lo hi

end Nicklasson

/-! The shortest remaining lengths. Check dimensions through 63 directly and propagate the dimension-64 comparison to all larger dimensions. -/

namespace Nicklasson

open Finset

private def shortExactEval (N k q l : ℕ) : ℕ :=
  let d := triEval k + q
  iccEval 1 l fun j =>
    let a := (d - triEval (j-1) - triEval (l-j))/j
    2^(a-1) * rangeEval (binEval (N-a+1)) j

private def lexExactEval (N k q : ℕ) : ℕ :=
  rangeEval (binEval N) k + if q=0 then 0 else binEval (N-(k+1-q)) (q-1)

private theorem shortExact_correct (N k q l : ℕ) :
    shortExactEval N k q l = shortSum N (tri k+q) l := by
  simp only [shortExactEval, shortSum, shortEvent, rankCut, triEval_ok, iccEval_ok, rangeEval_ok,
    smallCount, binEval_ok]

private theorem lexExact_correct (N k q : ℕ) : lexExactEval N k q = lexCount N k q := by
  simp only [lexExactEval, lexCount, rangeEval_ok, smallCount, binEval_ok]

private def smallCase (k q l N : ℕ) : Bool :=
  if 2≤k ∧ 2≤l ∧ l<k ∧ triEval k+q≤N ∧ ¬(triEval k+q=7 ∧ l=2) then
    decide (shortExactEval N k q l ≤ max (2^(triEval k+q-1)) (lexExactEval N k q))
  else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem smallTable : allThrough (fun k => allThrough (fun q =>
    allThrough (fun l => allThrough (smallCase k q l) 63) k) k) 5 = true := by decide

private def tailCase (k q : ℕ) : Bool :=
  if 2≤k then
    let (c,_,s) := shortScan (triEval k + q) 64 (k-1)
    decide (s≤c)
  else true

set_option maxRecDepth 2048 in
private theorem tailTable : allThrough (fun k => allThrough (tailCase k) k) 5 = true := by decide

/-- The exact short-shape inequalities through k = 5, apart from the d = 7
two-part case which has a sharper elementary union count. At N = 64 the
coarser envelope is already below the top binomial coefficient; monotonicity
of their ratio gives the result for every larger N. -/
theorem small_short_numeric (N k q l : ℕ) (hk : 2≤k) (hu : k≤5) (hq : q≤k)
    (hN : tri k+q≤N) (hl : 2≤l) (hlk : l<k) (hex : ¬(tri k+q=7 ∧ l=2)) :
    numericBound N k q l := by
  unfold numericBound
  rw [if_neg hlk.ne]
  by_cases cut : N≤63
  · have rowK := allThrough_elim (p := fun K => allThrough (fun Q =>
      allThrough (fun L => allThrough (smallCase K Q L) 63) K) K) (n := 5) (i := k) smallTable hu
    have rowQ := allThrough_elim (p := fun Q => allThrough (fun L => allThrough (smallCase k Q L) 63) k)
      (n := k) (i := q) rowK hq
    have rowL := allThrough_elim (p := fun L => allThrough (smallCase k q L) 63)
      (n := k) (i := l) rowQ hlk.le
    have row := allThrough_elim (p := smallCase k q l) (n := 63) (i := N) rowL cut
    have enabled : 2≤k ∧ 2≤l ∧ l<k ∧ tri k+q≤N ∧ ¬(tri k+q=7 ∧ l=2) := ⟨hk,hl,hlk,hN,hex⟩
    simpa only [smallCase, triEval_ok, if_pos enabled, decide_eq_true_eq,
      shortExact_correct, lexExact_correct] using row
  · have rowK := allThrough_elim (p := fun K => allThrough (tailCase K) K) (n := 5) (i := k) tailTable hu
    have row := allThrough_elim (p := tailCase k) (n := k) (i := q) rowK hq
    have bound : shortEnvelope k q 64 ≤ (64:ℕ).choose (k-1) := by
      simpa only [tailCase, if_pos hk, triEval_ok, shortScan_ok, shortEnvelope, decide_eq_true_eq] using row
    have hpos : 1≤N := by omega
    apply (short_envelope_bound hpos hl hlk).trans
    apply (ratio_propagate (shortEnvelope_ratio k q) (by omega) bound (show 64≤N by omega)).trans
    apply (le_max_right ..).trans'
    apply (Nat.le_add_right ..).trans'
    exact single_le_sum (f:=fun t=>N.choose t) (fun _ _=>Nat.zero_le _) (mem_range.mpr (by omega))

end Nicklasson

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_11038.main :=
  Nicklasson.root_from_numeric Nicklasson.large_numeric
    (Nicklasson.finite_numeric_from_small Nicklasson.small_short_numeric)
