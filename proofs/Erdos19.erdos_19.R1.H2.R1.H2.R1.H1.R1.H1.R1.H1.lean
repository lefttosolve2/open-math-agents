import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Exact H1 via one high-degree point and a symbolic pair-budget contradiction.
    Credit: @AmfixXx (Certyfikat). The general linear packing result is classical
    (Seymour, Combinatorica 2 (1982), 91-97). We use the special hypotheses of
    this card. Fisher transport adapted from @sanchan, accepted PR 24900.
    No finite enumeration is needed. -/

namespace CertyfikatE19

open Finset
open scoped Classical

/-- Two distinct blocks cannot contain the same two distinct points. -/
lemma q0 {n : ℕ} {K : Finset (Finset (Fin n))}
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {A B : Finset (Fin n)} (hA : A ∈ K) (hB : B ∈ K) (hAB : A ≠ B)
    {x y : Fin n} (hxy : x ≠ y) (hxA : x ∈ A) (hyA : y ∈ A)
    (hxB : x ∈ B) (hyB : y ∈ B) : False := by
  have hsub : ({x,y} : Finset (Fin n)) ⊆ A ∩ B := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_inter.mpr ⟨hxA,hxB⟩
    · exact mem_inter.mpr ⟨hyA,hyB⟩
  have hcard := card_le_card hsub
  rw [card_pair hxy] at hcard
  have hlin := linear A hA B hB hAB
  omega

/-- Every ordered pair of distinct points is counted by at most one block. -/
lemma q1 {n : ℕ} (K : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    (∑ A ∈ K, (A.card * A.card - A.card)) ≤ n*n-n := by
  classical
  have hdis : (K : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.offDiag) := by
    intro A hA B hB hAB
    change Disjoint A.offDiag B.offDiag
    rw [disjoint_left]
    intro p hpA hpB
    obtain ⟨hxA,hyA,hxy⟩ := mem_offDiag.mp hpA
    obtain ⟨hxB,hyB,_⟩ := mem_offDiag.mp hpB
    exact q0 linear hA hB hAB hxy hxA hyA hxB hyB
  have hsub : K.biUnion (fun A => A.offDiag) ⊆ (univ : Finset (Fin n)).offDiag := by
    intro p hp
    obtain ⟨A,hA,hpA⟩ := mem_biUnion.mp hp
    exact offDiag_mono (subset_univ A) hpA
  calc (∑ A ∈ K, (A.card * A.card - A.card))
      = ∑ A ∈ K, A.offDiag.card := by simp only [offDiag_card]
    _ = (K.biUnion (fun A => A.offDiag)).card := (card_biUnion hdis).symm
    _ ≤ (univ : Finset (Fin n)).offDiag.card := card_le_card hsub
    _ = n*n-n := by simp


/-- If A and B are disjoint and avoid x, every x-block must hit their union.
    Linearity makes these hits disjoint, hence degree(x) ≤ |A|+|B|. -/
lemma q2 {n : ℕ} (K : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (tri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    {x : Fin n} {A B : Finset (Fin n)} (hAK : A ∈ K) (hBK : B ∈ K)
    (hAB : A ≠ B) (hdAB : Disjoint A B) (hxA : x ∉ A) (hxB : x ∉ B) :
    (K.filter (fun C => x ∈ C)).card ≤ A.card + B.card := by
  classical
  let F := K.filter (fun C => x ∈ C)
  let U := A ∪ B
  have hxU : x ∉ U := by simp [U,hxA,hxB]
  have hh : ∀ C ∈ F, (C ∩ U).Nonempty := by
    intro C hC
    obtain ⟨hCK,hxC⟩ := mem_filter.mp hC
    have hAC : A ≠ C := by intro e; exact hxA (e.symm ▸ hxC)
    have hBC : B ≠ C := by intro e; exact hxB (e.symm ▸ hxC)
    by_contra hn
    have hCU : Disjoint C U := disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp hn)
    have hCA : Disjoint C A := hCU.mono_right subset_union_left
    have hCB : Disjoint C B := hCU.mono_right subset_union_right
    exact OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1.no_triangle_edge
      K tri hAK hBK hCK hAB hAC hBC hdAB hCA.symm hCB.symm
  have hdis : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun C => C ∩ U) := by
    intro C hC D hD hCD
    obtain ⟨hCK,hxC⟩ := mem_filter.mp (mem_coe.mp hC)
    obtain ⟨hDK,hxD⟩ := mem_filter.mp (mem_coe.mp hD)
    change Disjoint (C ∩ U) (D ∩ U)
    rw [disjoint_left]
    intro y hyC hyD
    obtain ⟨hyC',hyU⟩ := mem_inter.mp hyC
    obtain ⟨hyD',_⟩ := mem_inter.mp hyD
    have hxy : x ≠ y := by intro e; exact hxU (e.symm ▸ hyU)
    exact q0 linear hCK hDK hCD hxy hxC hyC' hxD hyD'
  have hsub : F.biUnion (fun C => C ∩ U) ⊆ U := by
    intro y hy
    obtain ⟨C,hC,hyC⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp hyC).2
  change F.card ≤ A.card+B.card
  calc F.card = ∑ _C ∈ F, 1 := by simp
    _ ≤ ∑ C ∈ F, (C ∩ U).card := sum_le_sum (fun C hC => card_pos.mpr (hh C hC))
    _ = (F.biUnion (fun C => C ∩ U)).card := (card_biUnion hdis).symm
    _ ≤ U.card := card_le_card hsub
    _ = A.card + B.card := card_union_of_disjoint hdAB

/-- Integer version of the ordered-pair budget, suitable for arithmetic certificates. -/
lemma q3 {n : ℕ} (K : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    (∑ A ∈ K, (A.card : ℤ)*((A.card : ℤ)-1)) ≤ (n : ℤ)*((n : ℤ)-1) := by
  have h := q1 K linear
  have hcast : ((↑(∑ A ∈ K, (A.card*A.card-A.card)) : ℤ)) ≤
      (↑(n*n-n) : ℤ) := by exact_mod_cast h
  have heq (a : ℕ) : (↑(a*a-a) : ℤ) = (a : ℤ)*((a : ℤ)-1) := by
    rw [Nat.cast_sub (Nat.le_mul_self a), Nat.cast_mul]
    ring
  rw [Nat.cast_sum, heq n] at hcast
  simpa only [heq] using hcast

/-- Cardinality cost of a family, with a higher lower bound for large blocks.
    The two incidence subproblems need only specialize this weighted budget. -/
lemma q4 {n r s m l : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 1 ≤ r) (hrs : r ≤ s)
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hm : m ≤ K.card) (hl : l ≤ (K.filter (fun A => s ≤ A.card)).card) :
    (m : ℤ)*(r : ℤ)*((r : ℤ)-1) +
      (l : ℤ)*((s : ℤ)*((s : ℤ)-1)-(r : ℤ)*((r : ℤ)-1)) ≤
        (n : ℤ)*((n : ℤ)-1) := by
  classical
  let R : ℤ := (r : ℤ)*((r : ℤ)-1)
  let D : ℤ := (s : ℤ)*((s : ℤ)-1)-R
  let F := K.filter (fun A => s ≤ A.card)
  have hrI : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hrsI : (r : ℤ) ≤ (s : ℤ) := by exact_mod_cast hrs
  have hR : 0 ≤ R := by dsimp [R]; exact mul_nonneg (by omega) (by omega)
  have monotoneCost (a b : ℤ) (ha : 1 ≤ a) (hab : a ≤ b) : a*(a-1) ≤ b*(b-1) := by
    have h := mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ b+a-1 by omega)
    nlinarith only [h]
  have hD : 0 ≤ D := by
    dsimp [D,R]
    have h := monotoneCost (r : ℤ) (s : ℤ) hrI hrsI
    omega
  have hp : ∀ A ∈ K, R + (if s ≤ A.card then D else 0) ≤
      (A.card : ℤ)*((A.card : ℤ)-1) := by
    intro A hA
    by_cases h : s ≤ A.card
    · rw [if_pos h]
      dsimp [D,R]
      have hsI : (1 : ℤ) ≤ (s : ℤ) := by omega
      have hI : (s : ℤ) ≤ (A.card : ℤ) := by exact_mod_cast h
      have hc := monotoneCost _ _ hsI hI
      linarith only [hc]
    · rw [if_neg h, add_zero]
      dsimp [R]
      have hI : (r : ℤ) ≤ (A.card : ℤ) := by exact_mod_cast (size A hA)
      exact monotoneCost _ _ hrI hI
  have hsum := sum_le_sum hp
  rw [sum_add_distrib] at hsum
  have hconst : (∑ _A ∈ K, R) = (K.card : ℤ)*R := by simp [nsmul_eq_mul]
  have hlarge : (∑ A ∈ K, if s ≤ A.card then D else 0) = (F.card : ℤ)*D := by
    rw [← sum_filter]
    simp [F,nsmul_eq_mul]
  rw [hconst,hlarge] at hsum
  have hmI : (m : ℤ) ≤ (K.card : ℤ) := by exact_mod_cast hm
  have hlI : (l : ℤ) ≤ (F.card : ℤ) := by exact_mod_cast hl
  have hbudget := q3 K linear
  have hbound := add_le_add (mul_le_mul_of_nonneg_right hmI hR)
    (mul_le_mul_of_nonneg_right hlI hD)
  have htotal := hbound.trans (hsum.trans hbudget)
  simpa only [R,D,mul_assoc] using htotal

open Finset
open scoped Classical

/-- A star whose blocks have size at least r and avoid x consumes at least
    r-1 distinct points per block in the complement of {x,y}. -/
lemma q5 {n r : ℕ} (F : Finset (Finset (Fin n)))
    {x y : Fin n} (hxy : x ≠ y)
    (avoid : ∀ A ∈ F, x ∉ A) (common : ∀ A ∈ F, y ∈ A)
    (size : ∀ A ∈ F, r ≤ A.card)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) :
    F.card * (r-1) ≤ n-2 := by
  classical
  have hdis : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase y) := by
    intro A hA B hB hAB
    change Disjoint (A.erase y) (B.erase y)
    rw [disjoint_left]
    intro z hzA hzB
    obtain ⟨hzy,hzA'⟩ := mem_erase.mp hzA
    obtain ⟨_,hzB'⟩ := mem_erase.mp hzB
    exact q0 linear hA hB hAB hzy.symm (common A hA) hzA' (common B hB) hzB'
  have hsub : F.biUnion (fun A => A.erase y) ⊆ univ \ ({x,y} : Finset (Fin n)) := by
    intro z hz
    obtain ⟨A,hA,hzA⟩ := mem_biUnion.mp hz
    obtain ⟨hzy,hzA'⟩ := mem_erase.mp hzA
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => avoid A hA (e ▸ hzA'), hzy⟩
  calc F.card * (r-1) = ∑ _A ∈ F, (r-1) := by simp
    _ ≤ ∑ A ∈ F, (A.erase y).card := sum_le_sum (fun A hA => by
      have hs := size A hA
      rw [card_erase_of_mem (common A hA)]
      omega)
    _ = (F.biUnion (fun A => A.erase y)).card := (card_biUnion hdis).symm
    _ ≤ (univ \ ({x,y} : Finset (Fin n))).card := card_le_card hsub
    _ = n-2 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hxy]

/-- If an intersecting linear family has a block avoiding y, each member
    through y must hit that block at a distinct point. -/
lemma q6 {n : ℕ} (F : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (inter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty)
    {y : Fin n} {B : Finset (Fin n)} (hB : B ∈ F) (hyB : y ∉ B) :
    (F.filter (fun A => y ∈ A)).card ≤ B.card := by
  classical
  let S := F.filter (fun A => y ∈ A)
  have hh : ∀ A ∈ S, (A ∩ B).Nonempty := by
    intro A hA
    obtain ⟨hAF,hyA⟩ := mem_filter.mp hA
    exact inter A hAF B hB (fun e => hyB (e ▸ hyA))
  have hdis : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A ∩ B) := by
    intro A hA C hC hAC
    obtain ⟨hAF,hyA⟩ := mem_filter.mp (mem_coe.mp hA)
    obtain ⟨hCF,hyC⟩ := mem_filter.mp (mem_coe.mp hC)
    change Disjoint (A ∩ B) (C ∩ B)
    rw [disjoint_left]
    intro z hzA hzC
    obtain ⟨hzA',hzB⟩ := mem_inter.mp hzA
    have hzC' := (mem_inter.mp hzC).1
    have hyz : y ≠ z := fun e => hyB (e.symm ▸ hzB)
    exact q0 linear hAF hCF hAC hyz hyA hzA' hyC hzC'
  have hsub : S.biUnion (fun A => A ∩ B) ⊆ B := by
    intro z hz
    obtain ⟨A,hA,hzA⟩ := mem_biUnion.mp hz
    exact (mem_inter.mp hzA).2
  change S.card ≤ B.card
  calc S.card = ∑ _A ∈ S, 1 := by simp
    _ ≤ ∑ A ∈ S, (A ∩ B).card := sum_le_sum (fun A hA => card_pos.mpr (hh A hA))
    _ = (S.biUnion (fun A => A ∩ B)).card := (card_biUnion hdis).symm
    _ ≤ B.card := card_le_card hsub

/-- Intersecting family without a common point, bounded block size k. -/
lemma q7 {n k : ℕ} (F : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (inter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty)
    (size : ∀ A ∈ F, A.card ≤ k)
    (avoid : ∀ y : Fin n, ∃ B ∈ F, y ∉ B) :
    F.card ≤ 1+k*(k-1) := by
  classical
  by_cases h : F.Nonempty
  · obtain ⟨A,hA⟩ := h
    let S (y : Fin n) := (F.erase A).filter (fun B => y ∈ B)
    have hcover : F.erase A ⊆ A.biUnion S := by
      intro B hB
      obtain ⟨hBA,hBF⟩ := mem_erase.mp hB
      obtain ⟨y,hy⟩ := inter A hA B hBF hBA.symm
      obtain ⟨hyA,hyB⟩ := mem_inter.mp hy
      exact mem_biUnion.mpr ⟨y,hyA,mem_filter.mpr ⟨hB,hyB⟩⟩
    have hstar : ∀ y ∈ A, (S y).card ≤ k-1 := by
      intro y hyA
      obtain ⟨B,hBF,hyB⟩ := avoid y
      have hd := (q6 F linear inter hBF hyB).trans (size B hBF)
      have hAy : A ∈ F.filter (fun C => y ∈ C) := mem_filter.mpr ⟨hA,hyA⟩
      have heq : S y = (F.filter (fun C => y ∈ C)).erase A := by
        ext C
        simp [S, and_assoc, and_left_comm, and_comm]
      rw [heq]
      have hc := card_erase_add_one hAy
      omega
    have hc : (F.erase A).card ≤ k*(k-1) := by
      calc (F.erase A).card ≤ (A.biUnion S).card := card_le_card hcover
        _ ≤ ∑ y ∈ A, (S y).card := card_biUnion_le
        _ ≤ ∑ _y ∈ A, (k-1) := sum_le_sum hstar
        _ = A.card*(k-1) := by simp
        _ ≤ k*(k-1) := Nat.mul_le_mul_right _ (size A hA)
    have htotal := card_erase_add_one hA
    omega
  · have hF : F = ∅ := not_nonempty_iff_eq_empty.mp h
    simp [hF]

/-- Combine the common-point and no-common-point branches, without Fisher. -/
lemma q8 {n r k : ℕ} (F : Finset (Finset (Fin n)))
    (x : Fin n) (hr : 2 ≤ r)
    (avoid : ∀ A ∈ F, x ∉ A)
    (lo : ∀ A ∈ F, r ≤ A.card) (hi : ∀ A ∈ F, A.card ≤ k)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (inter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) :
    F.card ≤ max ((n-2)/(r-1)) (k*(k-1)+1) := by
  classical
  by_cases hF : F.Nonempty
  · by_cases h : ∃ y : Fin n, ∀ A ∈ F, y ∈ A
    · obtain ⟨y,hy⟩ := h
      obtain ⟨A,hA⟩ := hF
      have hxy : x ≠ y := fun e => avoid A hA (e.symm ▸ hy A hA)
      have hb := q5 F hxy avoid hy lo linear
      exact ((Nat.le_div_iff_mul_le (by omega : 0 < r-1)).mpr hb).trans (le_max_left _ _)
    · push_neg at h
      have hb := q7 F linear inter hi h
      exact (by omega : F.card ≤ k*(k-1)+1).trans (le_max_right _ _)
  · have he : F = ∅ := not_nonempty_iff_eq_empty.mp hF
    simp [he]

open Finset
open scoped Classical

lemma q9 {n : ℕ} (F : Finset (Finset (Fin n))) (E : Finset (Fin n))
    (avoid : ∀ A ∈ F, Disjoint E A)
    (size : ∀ A ∈ F, 2 ≤ A.card)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (inter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) :
    F.card ≤ n-E.card := by
  classical
  let Comp : Finset (Fin n) := univ \ E
  have hComp : Fintype.card {v : Fin n // v ∈ Comp} = n-E.card := by
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ E),
      card_univ, Fintype.card_fin]
  let e : {v : Fin n // v ∈ Comp} ≃ Fin (n-E.card) := Fintype.equivFinOfCardEq hComp
  let phi : Finset (Fin n) → Finset (Fin (n-E.card)) :=
    fun A => univ.filter (fun u : Fin (n-E.card) => (e.symm u).1 ∈ A)
  have hsubComp : ∀ A ∈ F, A ⊆ Comp := by
    intro A hA v hv
    exact mem_sdiff.mpr ⟨mem_univ v,
      fun hvE => disjoint_left.mp (avoid A hA) hvE hv⟩
  have hphi_card : ∀ A ⊆ Comp, (phi A).card = A.card := by
    intro A hA
    refine card_bij (fun u _ => (e.symm u).1) ?_ ?_ ?_
    · intro u hu; exact (mem_filter.mp hu).2
    · intro u₁ _ u₂ _ hEq
      exact e.symm.injective (Subtype.ext hEq)
    · intro v hv
      refine ⟨e ⟨v,hA hv⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> simp [hv]
  have hphi_inter : ∀ A B : Finset (Fin n), phi (A ∩ B) = phi A ∩ phi B := by
    intro A B
    ext u
    simp [phi]
  have hphi_inj : Set.InjOn phi (F : Set (Finset (Fin n))) := by
    intro A hA B hB hEq
    ext v
    constructor
    · intro hvA
      have hvC := hsubComp A hA hvA
      have hu : e ⟨v,hvC⟩ ∈ phi A := by simp [phi,hvA]
      rw [hEq] at hu
      simpa [phi] using hu
    · intro hvB
      have hvC := hsubComp B hB hvB
      have hu : e ⟨v,hvC⟩ ∈ phi B := by simp [phi,hvB]
      rw [← hEq] at hu
      simpa [phi] using hu
  have hFisher : (F.image phi).card ≤ n-E.card := by
    apply E19FiveFisher.fisher_bound (F.image phi)
    · intro X hX
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hX
      rw [hphi_card A (hsubComp A hA)]
      exact size A hA
    · intro X hX Y hY hXY
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hX
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hY
      have hAB : A ≠ B := fun h => hXY (congrArg phi h)
      rw [← hphi_inter, hphi_card (A ∩ B) (inter_subset_left.trans (hsubComp A hA))]
      exact linear A hA B hB hAB
    · intro X hX Y hY hXY
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hX
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hY
      have hAB : A ≠ B := fun h => hXY (congrArg phi h)
      obtain ⟨v,hv⟩ := inter A hA B hB hAB
      have hvC := hsubComp A hA (mem_inter.mp hv).1
      refine ⟨e ⟨v,hvC⟩, ?_⟩
      rw [← hphi_inter]
      simp [phi,mem_inter.mp hv]
  rwa [card_image_of_injOn hphi_inj] at hFisher

open Finset
open scoped Classical

lemma q10 {n r : ℕ} (K : Finset (Finset (Fin n))) (x : Fin n)
    (hr : 3 ≤ r) (gap : 2*r*r-r ≤ n)
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (tri : ¬ ∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B)
    (big : 2*n < K.card)
    (d : ℕ) (hd : d = (K.filter (fun A => x ∈ A)).card)
    (hdn : d ≤ n) (hdb : n+2*r ≤ r*d) (hdU : d ≤ (n-r)/(r-1)+1) :
    let s := (d+1)/2
    let k := s-1
    let C := min (n-1) (max ((n-2)/(r-1)) (k*(k-1)+1))
    let L : ℤ := 2*(n : ℤ)+1-d-C
    (2*(n : ℤ)+1)*r*((r : ℤ)-1) +
      L*((s : ℤ)*((s : ℤ)-1)-(r : ℤ)*((r : ℤ)-1)) ≤
        (n : ℤ)*((n : ℤ)-1) := by
  classical
  dsimp only
  let s := (d+1)/2
  let k := s-1
  let C := min (n-1) (max ((n-2)/(r-1)) (k*(k-1)+1))
  let L : ℤ := 2*(n : ℤ)+1-d-C
  let F := K.filter (fun A => x ∉ A ∧ A.card < s)
  let G := K.filter (fun A => s ≤ A.card)
  let D := K.filter (fun A => x ∈ A)
  have hs2 : d ≤ 2*s := by dsimp [s]; omega
  have hs3 : 2*s-1 ≤ d := by dsimp [s]; omega
  have hm : r ≤ 2*r*r := by nlinarith
  have hgap : 2*r*r ≤ n+r := by omega
  have hdmin : 2*r+1 ≤ d := by
    by_contra hn
    have hh := Nat.mul_le_mul_left r (show d ≤ 2*r by omega)
    nlinarith only [hh,hgap,hdb,hr]
  have hrs : r+1 ≤ s := by dsimp [s]; omega
  have hfsub : F ⊆ K := filter_subset _ _
  have hfavoid : ∀ A ∈ F, x ∉ A := fun A hA => (mem_filter.mp hA).2.1
  have hflo : ∀ A ∈ F, r ≤ A.card := fun A hA => size A (hfsub hA)
  have hfhi : ∀ A ∈ F, A.card ≤ k := by
    intro A hA
    have h : A.card < s := (mem_filter.mp hA).2.2
    dsimp [k]
    omega
  have hflin : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1 :=
    fun A hA B hB h => linear A (hfsub hA) B (hfsub hB) h
  have hfinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty := by
    intro A hA B hB hAB
    by_contra hn
    have hdAB := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn)
    have hb := q2 K linear tri (hfsub hA) (hfsub hB) hAB hdAB (hfavoid A hA) (hfavoid B hB)
    rw [← hd] at hb
    have ha := (mem_filter.mp hA).2.2
    have hc := (mem_filter.mp hB).2.2
    omega
  have hF1 : F.card ≤ n-1 := by
    have hb := q9 F {x}
      (fun A hA => disjoint_left.mpr (fun z hz hza => hfavoid A hA ((mem_singleton.mp hz) ▸ hza)))
      (fun A hA => by have h := hflo A hA; omega) hflin hfinter
    simpa using hb
  have hF2 := q8 F x (show 2 ≤ r by omega) hfavoid hflo hfhi hflin hfinter
  have hFC : F.card ≤ C := le_min hF1 hF2
  have hCn : C ≤ n-1 := min_le_left _ _
  have hcover : K ⊆ F ∪ D ∪ G := by
    intro A hA
    by_cases h : s ≤ A.card
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hA,h⟩))
    · by_cases hx : x ∈ A
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hA,hx⟩))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hA,hx,by omega⟩))))
  have hcard : K.card ≤ F.card+D.card+G.card := by
    calc K.card ≤ (F∪D∪G).card := card_le_card hcover
      _ ≤ (F∪D).card+G.card := card_union_le _ _
      _ ≤ F.card+D.card+G.card := Nat.add_le_add_right (card_union_le _ _) _
  have hdc : D.card = d := hd.symm
  let l := 2*n+1-d-C
  have hl : l ≤ G.card := by dsimp [l]; omega
  have hle : d+C ≤ 2*n+1 := by omega
  have hlI : (l : ℤ) = L := by
    dsimp [l,L]
    rw [Nat.cast_sub (show C ≤ 2*n+1-d by omega), Nat.cast_sub (show d ≤ 2*n+1 by omega)]
    push_cast
    ring
  have hB := q4 K (show 1 ≤ r by omega) (show r ≤ s by omega) size linear
    (show 2*n+1 ≤ K.card by omega) hl
  rw [hlI] at hB
  push_cast at hB
  have hB' : (2*(n : ℤ)+1)*(r : ℤ)*((r : ℤ)-1) +
    L*((s : ℤ)*((s : ℤ)-1)-(r : ℤ)*((r : ℤ)-1)) ≤ (n : ℤ)*((n : ℤ)-1) := hB
  exact hB'

open Finset
open scoped Classical

lemma q11 {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (T : Finset (Fin n)) (hT : T ∈ K) (hTc : T.card = r)
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (tri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (big : 2*n < K.card) :
    ∃ x ∈ T, let d := (K.filter (fun A => x ∈ A)).card
      d ≤ n ∧ n+2*r ≤ r*d ∧ d ≤ (n-r)/(r-1)+1 := by
  classical
  let Hit := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  let Disj := (K.erase T).filter (fun A => Disjoint T A)
  let Star (x : Fin n) := (K.erase T).filter (fun A => x ∈ A)
  let Deg (x : Fin n) := (K.filter (fun A => x ∈ A)).card
  have hpart : (K.erase T).card = Hit.card+Disj.card := by
    have heq : Disj = (K.erase T).filter (fun A => ¬ (T ∩ A).Nonempty) := by
      ext A
      simp only [Disj, mem_filter, not_nonempty_iff_eq_empty,
        disjoint_iff_inter_eq_empty]
    rw [heq]
    exact (card_filter_add_card_filter_not (s := K.erase T)
      (p := fun A => (T ∩ A).Nonempty)).symm
  have hDisj : ∀ A ∈ Disj, ∀ B ∈ Disj, A ≠ B → (A ∩ B).Nonempty := by
    intro A hA B hB hAB
    obtain ⟨hAe,hTA⟩ := mem_filter.mp hA
    obtain ⟨hBe,hTB⟩ := mem_filter.mp hB
    obtain ⟨hAT,hAK⟩ := mem_erase.mp hAe
    obtain ⟨hBT,hBK⟩ := mem_erase.mp hBe
    by_contra hn
    have hABd := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn)
    exact OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1.no_triangle_edge
      K tri hT hAK hBK hAT.symm hBT.symm hAB hTA hTB hABd
  have hsub : Disj ⊆ K := fun A hA => mem_of_mem_erase (mem_filter.mp hA).1
  have hF := q9 Disj T
    (fun A hA => (mem_filter.mp hA).2)
    (fun A hA => by have h := size A (hsub hA); omega)
    (fun A hA B hB hAB => linear A (hsub hA) B (hsub hB) hAB) hDisj
  rw [hTc] at hF
  have hrn : r ≤ n := by
    have h := card_le_univ T
    simpa [hTc] using h
  have hHit : n+r ≤ Hit.card := by
    have he := card_erase_add_one hT
    omega
  have hHitSub : Hit ⊆ T.biUnion Star := by
    intro A hA
    obtain ⟨hAe,hne⟩ := mem_filter.mp hA
    obtain ⟨x,hx⟩ := hne
    obtain ⟨hxT,hxA⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr ⟨x,hxT,mem_filter.mpr ⟨hAe,hxA⟩⟩
  have hdeg : ∀ x ∈ T, Deg x = (Star x).card+1 := by
    intro x hx
    have hmem : T ∈ K.filter (fun A => x ∈ A) := mem_filter.mpr ⟨hT,hx⟩
    have heq : Star x = (K.filter (fun A => x ∈ A)).erase T := by
      ext A
      simp [Star,and_assoc,and_left_comm,and_comm]
    rw [heq]
    exact (card_erase_add_one hmem).symm
  have hStar : ∀ x ∈ T, (Star x).card ≤ (n-r)/(r-1) := by
    intro x hxT
    have hdis : (Star x : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase x) := by
      intro A hA B hB hAB
      obtain ⟨hAe,hxA⟩ := mem_filter.mp hA
      obtain ⟨hBe,hxB⟩ := mem_filter.mp hB
      change Disjoint (A.erase x) (B.erase x)
      rw [disjoint_left]
      intro y hyA hyB
      obtain ⟨hyx,hyA'⟩ := mem_erase.mp hyA
      obtain ⟨_,hyB'⟩ := mem_erase.mp hyB
      exact q0 linear (mem_of_mem_erase hAe) (mem_of_mem_erase hBe)
        hAB hyx.symm hxA hyA' hxB hyB'
    have hOut : (Star x).biUnion (fun A => A.erase x) ⊆ univ \ T := by
      intro y hy
      obtain ⟨A,hA,hyA⟩ := mem_biUnion.mp hy
      obtain ⟨hAe,hxA⟩ := mem_filter.mp hA
      obtain ⟨hAT,hAK⟩ := mem_erase.mp hAe
      obtain ⟨hyx,hyA'⟩ := mem_erase.mp hyA
      exact mem_sdiff.mpr ⟨mem_univ _, fun hyT =>
        q0 linear hT hAK hAT.symm hyx.symm hxT hyT hxA hyA'⟩
    have hmul : (Star x).card*(r-1) ≤ n-r := by
      calc (Star x).card*(r-1) = ∑ _A ∈ Star x, (r-1) := by simp
        _ ≤ ∑ A ∈ Star x, (A.erase x).card := sum_le_sum (fun A hA => by
          obtain ⟨hAe,hxA⟩ := mem_filter.mp hA
          have hs := size A (mem_of_mem_erase hAe)
          rw [card_erase_of_mem hxA]
          omega)
        _ = ((Star x).biUnion (fun A => A.erase x)).card := (card_biUnion hdis).symm
        _ ≤ (univ \ T).card := card_le_card hOut
        _ = n-r := by rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hTc]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r-1)).mpr hmul
  have htne : T.Nonempty := card_pos.mp (by omega)
  have himg : (T.image Deg).Nonempty := htne.image _
  let D := (T.image Deg).max' himg
  have hDm : D ∈ T.image Deg := max'_mem _ _
  obtain ⟨x,hx,hxD⟩ := mem_image.mp hDm
  have hmax : ∀ y ∈ T, Deg y ≤ Deg x := by
    intro y hy
    rw [hxD]
    exact le_max' _ _ (mem_image.mpr ⟨y,hy,rfl⟩)
  have hsum : Hit.card ≤ r*(Star x).card := by
    calc Hit.card ≤ (T.biUnion Star).card := card_le_card hHitSub
      _ ≤ ∑ y ∈ T, (Star y).card := card_biUnion_le
      _ ≤ ∑ _y ∈ T, (Star x).card := sum_le_sum (fun y hy => by
        have hm := hmax y hy
        rw [hdeg y hy,hdeg x hx] at hm
        omega)
      _ = r*(Star x).card := by simp [hTc]
  have hdb : n+2*r ≤ r*Deg x := by
    rw [hdeg x hx,Nat.mul_add,Nat.mul_one]
    omega
  have hdU : Deg x ≤ (n-r)/(r-1)+1 := by rw [hdeg x hx]; exact Nat.add_le_add_right (hStar x hx) 1
  have hdiv : (n-r)/(r-1) ≤ n-r := Nat.div_le_self _ _
  exact ⟨x,hx,by change Deg x ≤ n ∧ n+2*r ≤ r*Deg x ∧ Deg x ≤ (n-r)/(r-1)+1; exact ⟨by omega,hdb,hdU⟩⟩


-- A concave quadratic is bounded below by the smaller endpoint value.
lemma q12 (n l h a b : ℤ)
    (hl : l ≤ n) (hh : n ≤ h)
    (pl : 0 < a*l-l*l+b) (ph : 0 < a*h-h*h+b) :
    0 < a*n-n*n+b := by
  by_cases hc : l+n ≤ a
  · have hm := mul_nonneg (show 0 ≤ n-l by omega) (show 0 ≤ a-n-l by omega)
    nlinarith only [hm,pl]
  · have hm := mul_nonneg (show 0 ≤ h-n by omega) (show 0 ≤ h+n-a by omega)
    nlinarith only [hm,ph]

lemma q13 (r : ℤ) (hr : 3 ≤ r) :
    0 < (2*((2*(r+1)-1)*(r-1)+1)+1)*r*(r-1)+(2*((2*(r+1)-1)*(r-1)+1)-(r+1)*(r+1))*((r+1)*((r+1)-1)-r*(r-1))-((2*(r+1)-1)*(r-1)+1)*(((2*(r+1)-1)*(r-1)+1)-1) := by
  let v : ℤ := r-3
  have hv : 0 ≤ v := by dsimp [v]; omega
  calc
    0 < 4*v^3 + 32*v^2 + 80*v + 60 := by positivity
    _ = _ := by dsimp [v]; ring

lemma q14 (r : ℤ) (hr : 3 ≤ r) :
    0 < (2*((2*(r+2)-1)*(r-1)+1)+1)*r*(r-1)+(2*((2*(r+2)-1)*(r-1)+1)-(r+2)*(r+2))*((r+2)*((r+2)-1)-r*(r-1))-((2*(r+2)-1)*(r-1)+1)*(((2*(r+2)-1)*(r-1)+1)-1) := by
  let v : ℤ := r-3
  have hv : 0 ≤ v := by dsimp [v]; omega
  calc
    0 < 6*v^3 + 56*v^2 + 146*v + 74 := by positivity
    _ = _ := by dsimp [v]; ring

lemma q15 (r : ℤ) (hr : 3 ≤ r) :
    0 < (2*((2*(r+3)-1)*(r-1)+1)+1)*r*(r-1)+(2*((2*(r+3)-1)*(r-1)+1)-(r+3)*(r+3))*((r+3)*((r+3)-1)-r*(r-1))-((2*(r+3)-1)*(r-1)+1)*(((2*(r+3)-1)*(r-1)+1)-1) := by
  let v : ℤ := r-3
  have hv : 0 ≤ v := by dsimp [v]; omega
  calc
    0 < 8*v^3 + 86*v^2 + 232*v + 16 := by positivity
    _ = _ := by dsimp [v]; ring

lemma q16 (r : ℤ) (hr : 3 ≤ r) :
    0 < (2*(2*r*((r+1)-1))+1)*r*(r-1)+(2*(2*r*((r+1)-1))-(r+1)*(r+1))*((r+1)*((r+1)-1)-r*(r-1))-(2*r*((r+1)-1))*((2*r*((r+1)-1))-1) := by
  let v : ℤ := r-3
  have hv : 0 ≤ v := by dsimp [v]; omega
  calc
    0 < 2*v^3 + 17*v^2 + 45*v + 36 := by positivity
    _ = _ := by dsimp [v]; ring

lemma q17 (r : ℤ) (hr : 3 ≤ r) :
    0 < (2*(2*r*((r+2)-1))+1)*r*(r-1)+(2*(2*r*((r+2)-1))-(r+2)*(r+2))*((r+2)*((r+2)-1)-r*(r-1))-(2*r*((r+2)-1))*((2*r*((r+2)-1))-1) := by
  let v : ℤ := r-3
  have hv : 0 ≤ v := by dsimp [v]; omega
  calc
    0 < 4*v^3 + 37*v^2 + 99*v + 64 := by positivity
    _ = _ := by dsimp [v]; ring

lemma q18 (r : ℤ) (hr : 3 ≤ r) :
    0 < (2*(2*r*((r+3)-1))+1)*r*(r-1)+(2*(2*r*((r+3)-1))-(r+3)*(r+3))*((r+3)*((r+3)-1)-r*(r-1))-(2*r*((r+3)-1))*((2*r*((r+3)-1))-1) := by
  let v : ℤ := r-3
  have hv : 0 ≤ v := by dsimp [v]; omega
  calc
    0 < 6*v^3 + 63*v^2 + 177*v + 72 := by positivity
    _ = _ := by dsimp [v]; ring

lemma q19 (r s : ℤ) (hr : 3 ≤ r) (hs : r+4 ≤ s) :
    0 < (2*((2*s-1)*(r-1)+1)+1)*r*(r-1)+(((2*s-1)*(r-1)+1)+2-2*s)*(s*(s-1)-r*(r-1))-((2*s-1)*(r-1)+1)*(((2*s-1)*(r-1)+1)-1) := by
  let v : ℤ := r-3
  let w : ℤ := s-r-4
  have hv : 0 ≤ v := by dsimp [v]; omega
  have hw : 0 ≤ w := by dsimp [w]; omega
  calc
    0 < 2*v^3 + 2*v^2*w^2 + 16*v^2*w + 46*v^2 + 2*v*w^3 + 29*v*w^2 + 135*v*w + 238*v + 2*w^3 + 25*w^2 + 103*w + 168 := by positivity
    _ = _ := by dsimp [v,w]; ring

lemma q20 (r s : ℤ) (hr : 3 ≤ r) (hs : r+4 ≤ s) :
    0 < (2*(2*r*(s-1))+1)*r*(r-1)+((2*r*(s-1))+2-2*s)*(s*(s-1)-r*(r-1))-(2*r*(s-1))*((2*r*(s-1))-1) := by
  let v : ℤ := r-3
  let w : ℤ := s-r-4
  have hv : 0 ≤ v := by dsimp [v]; omega
  have hw : 0 ≤ w := by dsimp [w]; omega
  calc
    0 < 2*v^2*w^2 + 10*v^2*w + 11*v^2 + 2*v*w^3 + 26*v*w^2 + 86*v*w + 71*v + 4*w^3 + 40*w^2 + 102*w + 42 := by positivity
    _ = _ := by dsimp [v,w]; ring

-- The small-s and large-s alternatives both contradict the single-point pair budget.
theorem q21 (r s n d c : ℤ)
    (hr : 3 ≤ r) (hrs : r+1 ≤ s)
    (hlo : (2*s-1)*(r-1)+1 ≤ n) (hhi : n ≤ 2*r*(s-1))
    (hd : d ≤ 2*s) (hc1 : c ≤ n-1) (hc2 : c ≤ (s-1)^2)
    (hb : (2*n+1)*r*(r-1)+(2*n+1-d-c)*(s*(s-1)-r*(r-1)) ≤ n*(n-1)) : False := by
  let l := (2*s-1)*(r-1)+1
  let h := 2*r*(s-1)
  let R := r*(r-1)
  let D := s*(s-1)-R
  have hD : 0 ≤ D := by
    dsimp [D,R]
    have hp := mul_nonneg (show 0 ≤ s-r by omega) (show 0 ≤ s+r-1 by omega)
    nlinarith only [hp]
  by_cases hsmall : s ≤ r+3
  · have hL : 2*n-s*s ≤ 2*n+1-d-c := by nlinarith only [hd,hc2]
    have hB := mul_le_mul_of_nonneg_right hL hD
    have hb' : (2*n+1)*R+(2*n-s*s)*D ≤ n*(n-1) := by
      have hb0 : (2*n+1)*R+(2*n+1-d-c)*D ≤ n*(n-1) := by
        simpa only [R,D,mul_assoc] using hb
      calc
        _ ≤ (2*n+1)*R+(2*n+1-d-c)*D := by
          simpa only [add_comm] using (add_le_add_left hB ((2*n+1)*R))
        _ ≤ _ := hb0
    have hpL : 0 < (2*l+1)*R+(2*l-s*s)*D-l*(l-1) := by
      have hs : s = r+1 ∨ s = r+2 ∨ s = r+3 := by omega
      rcases hs with e | e | e
      · simpa only [l,R,D,e,mul_assoc] using q13 r hr
      · simpa only [l,R,D,e,mul_assoc] using q14 r hr
      · simpa only [l,R,D,e,mul_assoc] using q15 r hr
    have hpH : 0 < (2*h+1)*R+(2*h-s*s)*D-h*(h-1) := by
      have hs : s = r+1 ∨ s = r+2 ∨ s = r+3 := by omega
      rcases hs with e | e | e
      · simpa only [h,R,D,e,mul_assoc] using q16 r hr
      · simpa only [h,R,D,e,mul_assoc] using q17 r hr
      · simpa only [h,R,D,e,mul_assoc] using q18 r hr
    have hp := q12 n l h (2*(R+D)+1) (R-s*s*D)
      hlo hhi (by nlinarith only [hpL]) (by nlinarith only [hpH])
    nlinarith only [hp,hb']
  · have hs : r+4 ≤ s := by omega
    have hL : n+2-2*s ≤ 2*n+1-d-c := by omega
    have hB := mul_le_mul_of_nonneg_right hL hD
    have hb' : (2*n+1)*R+(n+2-2*s)*D ≤ n*(n-1) := by
      have hb0 : (2*n+1)*R+(2*n+1-d-c)*D ≤ n*(n-1) := by
        simpa only [R,D,mul_assoc] using hb
      calc
        _ ≤ (2*n+1)*R+(2*n+1-d-c)*D := by
          simpa only [add_comm] using (add_le_add_left hB ((2*n+1)*R))
        _ ≤ _ := hb0
    have hpL : 0 < (2*l+1)*R+(l+2-2*s)*D-l*(l-1) := by
      simpa only [l,R,D,mul_assoc] using q19 r s hr hs
    have hpH : 0 < (2*h+1)*R+(h+2-2*s)*D-h*(h-1) := by
      simpa only [h,R,D,mul_assoc] using q20 r s hr hs
    have hp := q12 n l h (2*R+D+1) (R+(2-2*s)*D)
      hlo hhi (by nlinarith only [hpL]) (by nlinarith only [hpH])
    nlinarith only [hp,hb']

-- Derive the integer interval and both elementary upper bounds for the small-family cap.
lemma q22 {n r d : ℕ} (hr : 3 ≤ r) (hrn : r ≤ n)
    (gap : 2*r*r-r ≤ n) (hdb : n+2*r ≤ r*d)
    (hdU : d ≤ (n-r)/(r-1)+1)
    (hb : let s := (d+1)/2
      let k := s-1
      let C := min (n-1) (max ((n-2)/(r-1)) (k*(k-1)+1))
      let L : ℤ := 2*(n : ℤ)+1-d-C
      (2*(n : ℤ)+1)*r*((r : ℤ)-1) +
        L*((s : ℤ)*((s : ℤ)-1)-(r : ℤ)*((r : ℤ)-1)) ≤
          (n : ℤ)*((n : ℤ)-1)) : False := by
  let s := (d+1)/2
  let k := s-1
  let C := min (n-1) (max ((n-2)/(r-1)) (k*(k-1)+1))
  have hdle : d ≤ 2*s := by dsimp [s]; omega
  have hdge : 2*s ≤ d+1 := by dsimp [s]; omega
  have hrr : r ≤ 2*r*r := by
    have hh := Nat.mul_le_mul_right r (show 1 ≤ 2*r by omega)
    simpa [mul_assoc, mul_comm, mul_left_comm] using hh
  have hgap : 2*r*r ≤ n+r := by omega
  have hdmin : 2*r+1 ≤ d := by
    by_contra hn
    have hh := Nat.mul_le_mul_left r (show d ≤ 2*r by omega)
    nlinarith only [hh,hgap,hdb,hr]
  have hs : r+1 ≤ s := by omega
  have hks : k+1 = s := by dsimp [k]; omega
  have hk : r ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hh0 := Nat.mul_le_mul_left r hdle
  have hhi : n ≤ 2*r*k := by
    have heq : r*(2*s) = 2*r*k+2*r := by rw [← hks]; ring
    rw [heq] at hh0
    omega
  -- Multiply the upper bound on d by r-1 before casting to integers.
  have hdiv : (d-1)*(r-1) ≤ n-r :=
    (Nat.le_div_iff_mul_le (by omega : 0 < r-1)).mp (by omega)
  have hdivI : (↑(d-1 : ℕ) : ℤ)*(↑(r-1 : ℕ) : ℤ) ≤ (↑(n-r : ℕ) : ℤ) := by
    exact_mod_cast hdiv
  rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_sub hrn] at hdivI
  have hdgeI : 2*(s : ℤ)-1 ≤ (d : ℤ) := by omega
  have hprod := mul_le_mul_of_nonneg_right hdgeI (show 0 ≤ (r : ℤ)-1 by omega)
  have hloI : (2*(s : ℤ)-1)*((r : ℤ)-1)+1 ≤ (n : ℤ) := by
    simp only [Nat.cast_one] at hdivI
    calc
      _ ≤ (d : ℤ)*((r : ℤ)-1)+1 := by
        simpa only [add_comm] using (add_le_add_right hprod (1 : ℤ))
      _ = ((d : ℤ)-1)*((r : ℤ)-1)+(r : ℤ) := by ring
      _ ≤ ((n : ℤ)-(r : ℤ))+(r : ℤ) := by
        simpa only [add_comm] using (add_le_add_right hdivI (r : ℤ))
      _ = (n : ℤ) := by ring
  have hhiI : (n : ℤ) ≤ 2*(r : ℤ)*((s : ℤ)-1) := by
    have hhi' : (n : ℤ) ≤ 2*(r : ℤ)*(k : ℤ) := by exact_mod_cast hhi
    have hksI : (k : ℤ)+1 = (s : ℤ) := by exact_mod_cast hks
    have heq : (k : ℤ) = (s : ℤ)-1 := by omega
    rwa [heq] at hhi'
  have hscale := Nat.mul_le_mul_right k (show 2*r ≤ 3*(r-1) by omega)
  have hu : (n-2)/(r-1) ≤ 3*k := by
    have hlt : n-2 < (3*k+1)*(r-1) := by
      calc n-2 ≤ n := Nat.sub_le _ _
        _ ≤ 2*r*k := hhi
        _ ≤ 3*(r-1)*k := hscale
        _ = 3*k*(r-1) := by ring
        _ < (3*k+1)*(r-1) := by
          rw [Nat.add_mul,Nat.one_mul]
          omega
    have hh := (Nat.div_lt_iff_lt_mul (by omega : 0 < r-1)).mpr hlt
    omega
  have hkq : 3*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
  have hkq' : k*(k-1)+1 ≤ k*k := by
    have hh : k*(k-1)+k = k*k := by
      calc k*(k-1)+k = k*((k-1)+1) := by ring
        _ = k*k := by rw [Nat.sub_add_cancel hk1]
    omega
  have hc1 : C ≤ n-1 := min_le_left _ _
  have hc2 : C ≤ k*k :=
    (min_le_right _ _).trans (max_le (hu.trans hkq) hkq')
  have hc1I : (C : ℤ) ≤ (n : ℤ)-1 := by omega
  have hc2I : (C : ℤ) ≤ ((s : ℤ)-1)^2 := by
    have hcast : (C : ℤ) ≤ (k : ℤ)*(k : ℤ) := by exact_mod_cast hc2
    have heq : (k : ℤ) = (s : ℤ)-1 := by omega
    rw [heq] at hcast
    simpa only [pow_two] using hcast
  change (2*(n : ℤ)+1)*(r : ℤ)*((r : ℤ)-1) +
    (2*(n : ℤ)+1-(d : ℤ)-(C : ℤ))*((s : ℤ)*((s : ℤ)-1)-(r : ℤ)*((r : ℤ)-1)) ≤
      (n : ℤ)*((n : ℤ)-1) at hb
  exact q21 (r : ℤ) (s : ℤ) (n : ℤ) (d : ℤ) (C : ℤ)
    (by exact_mod_cast hr) (by omega) hloI hhiI (by omega) hc1I hc2I hb

end CertyfikatE19

open Finset

-- The exact assigned hypothesis, without relying on any unmerged reduction.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n r K hr gap pack witness size linear degree many disorder nonsplit tri
  by_contra h
  have big : 2*n < K.card := by omega
  obtain ⟨T,hT,hTc⟩ := witness
  have hrn : r ≤ n := by
    have hh := card_le_univ T
    simpa [hTc] using hh
  obtain ⟨x,hx,hdn,hdb,hdU⟩ := CertyfikatE19.q11 K hr T hT hTc size linear tri big
  have hb := CertyfikatE19.q10 K x hr gap size linear tri big _ rfl hdn hdb hdU
  exact CertyfikatE19.q22 hr hrn gap hdb hdU hb
