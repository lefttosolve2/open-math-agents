import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-!
Step H1 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1: a complete linear space on 12 points with a 6-point line `b`, all other lines of at most 4 points and one of exactly 4 points, every point of `b` on at most one 3-point line, has a proper colouring of its intersecting lines with 12
colours.

Here s is the largest number of 3-point lines through one point of `b`, t the number of points of
`b` on at least two 3-point lines, u the number on at least one.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1. New here (`E19C`, as in the accepted steps of reduction
Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1, with the point-count bound generalised to a threshold r): class-restricted catalogs. A class is cut out by a part closed under subfamilies,
checked on every candidate (`E19C.okD`), and a part closed under adding lines, reached by witness
lines added first (`E19C.pre_chain`, or `E19C.ph_chain` with witness states kept up to relabeling).
Here: bound s ≤ 1; witness line: the 4-point line. Each catalog row is checked by the
kernel (`decide +kernel`); the covering hypothesis is not used.
-/

-- Credit: @zarnab222-dev (catalog/colouring machinery, from PR #1617)


open Finset

namespace E19Catalog

/-- A state admits its large supports and all pairs compatible with them. -/
def eligible {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

/-- Following one transition per large support reaches a relabeling of the entire family. -/
theorem reaches_large_family {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (initial : ∃ i, states i = ∅)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n)))
    (large : ∀ B ∈ J, 3 ≤ B.card)
    (linear : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = J.image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨i, hi⟩ := initial
    exact ⟨i, Equiv.refl _, by simpa using hi⟩
  | @insert B J hBJ ih =>
    have sub : J ⊆ insert B J := Finset.subset_insert _ _
    obtain ⟨i,e,hi⟩ := ih (fun U hU => large U (sub hU))
      (fun U hU V hV => linear U (sub hU) V (sub hV))
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      exact linear B (Finset.mem_insert_self ..) V (sub hV) (fun h => hBJ (h ▸ hV))
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) sizeB fits
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/-- Certified coverage and proper colorings of the catalog states imply a proper coloring
of all intersecting supports in every linear family of supports of size at least two. -/
theorem color_of_catalog {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (initial : ∃ i, states i = ∅)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (colored : ∀ i, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (states i) A → eligible (states i) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let J := H.filter (fun A => 3 ≤ A.card)
  obtain ⟨i,e,hi⟩ := reaches_large_family states initial step J
    (fun B hB => (Finset.mem_filter.mp hB).2)
    (fun A hA B hB => linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
  obtain ⟨c,proper⟩ := colored i
  have included (A : H) : eligible (states i) (A.val.map e.toEmbedding) := by
    rw [hi]
    by_cases h : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨A.property,h⟩))
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        have := size _ A.property
        omega
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hBH,hbig⟩ := Finset.mem_filter.mp hB
        rw [← Finset.map_inter, Finset.card_map]
        exact linear _ A.property B hBH (fun he => h (he ▸ hbig))
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hne hmeet
  exact proper _ _ (included A) (included B)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h)))
    (by rw [← Finset.map_inter]; exact hmeet.map)

end E19Catalog

open Finset
namespace E19Mask

def encode {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode (n mask : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => mask.testBit i.val)

def count (mask : ℕ) : ℕ := mask.bitIndices.length

theorem testBit_encode_nat {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp

theorem testBit_encode {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode_nat]
  exact ⟨fun ⟨j,hj,e⟩ => (Fin.ext e : j = i) ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem encode_lt {n : ℕ} (A : Finset (Fin n)) : encode A < 2^n := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih

theorem decode_encode {n : ℕ} (A : Finset (Fin n)) : decode n (encode A) = A := by
  ext i
  simp [decode,testBit_encode]

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B eq
  simpa only [decode_encode] using congrArg (decode n) eq

theorem encode_decode {n mask : ℕ} (lt : mask < 2^n) : encode (decode n mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [testBit_encode_nat]
  by_cases hj : j < n
  · constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro hb
      exact ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ j)))
    rw [h]
    simp only [Bool.false_eq_true,iff_false,not_exists]
    rintro i ⟨hi,he⟩
    have := i.isLt
    omega

theorem encode_inter {n : ℕ} (A B : Finset (Fin n)) :
    encode (A ∩ B) = encode A &&& encode B := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,testBit_encode_nat,testBit_encode_nat,testBit_encode_nat]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨⟨i,(mem_inter.mp hi).1,e⟩,⟨i,(mem_inter.mp hi).2,e⟩⟩
  · rintro ⟨⟨i,hi,e⟩,⟨k,hk,f⟩⟩
    have eq : i = k := Fin.ext (e.trans f.symm)
    exact ⟨i,mem_inter.mpr ⟨hi,eq ▸ hk⟩,e⟩

theorem count_encode {n : ℕ} (A : Finset (Fin n)) : count (encode A) = A.card := by
  have eq : (encode A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset,Nat.mem_bitIndices,testBit_encode_nat,mem_image]
  have h := congrArg Finset.card eq
  simpa only [count,List.card_toFinset,List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode_eq_zero {n : ℕ} (A : Finset (Fin n)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin n)) = 0 := rfl
  rw [← zero,encode_injective.eq_iff]

theorem encode_nonzero_iff {n : ℕ} (A : Finset (Fin n)) : encode A ≠ 0 ↔ A.Nonempty := by
  rw [ne_eq,encode_eq_zero,nonempty_iff_ne_empty]

theorem inter_nonzero_iff {n : ℕ} (A B : Finset (Fin n)) :
    (encode A &&& encode B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode_inter,encode_nonzero_iff]

theorem encode_pair {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    encode {i,j} = 2^i.val ||| 2^j.val := by
  simp [encode,fold_insert,hne]

theorem pair_mask_iff {n : ℕ} (A : Finset (Fin n)) :
    A.card = 2 ↔ ∃ i j : Fin n, i < j ∧ encode A = 2^i.val ||| 2^j.val := by
  constructor
  · intro h
    obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo|hi
    · exact ⟨i,j,lo,encode_pair i j hn⟩
    · exact ⟨j,i,hi,(encode_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i,j,lo,e⟩
    have eq : A = {i,j} := encode_injective (e.trans (encode_pair i j lo.ne).symm)
    rw [eq,card_pair lo.ne]

theorem power_of_two_iff {n : ℕ} (A : Finset (Fin n)) :
    (encode A).isPowerOfTwo ↔ A.card = 1 := by
  constructor
  · rintro ⟨k,hk⟩
    rw [← count_encode,hk,count,Nat.bitIndices_two_pow]
    rfl
  · intro h
    obtain ⟨i,rfl⟩ := card_eq_one.mp h
    exact ⟨i.val,by simp [encode]⟩

theorem two_le_iff {n : ℕ} (A : Finset (Fin n)) :
    2 ≤ A.card ↔ (encode A &&& (encode A - 1)) ≠ 0 := by
  by_cases hz : encode A = 0
  · have he := (encode_eq_zero A).mp hz
    simp [he,encode]
  · rw [ne_eq,Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hz,power_of_two_iff]
    have ha : A.card ≠ 0 := fun h => hz ((encode_eq_zero A).mpr (card_eq_zero.mp h))
    omega

theorem two_le_inter_iff {n : ℕ} (A B : Finset (Fin n)) :
    2 ≤ (A ∩ B).card ↔
      ((encode A &&& encode B) &&& ((encode A &&& encode B) - 1)) ≠ 0 := by
  rw [two_le_iff,encode_inter]

def permute (n : ℕ) (pos : ℕ → ℕ) (mask : ℕ) : ℕ :=
  (decode n mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

theorem encode_map {n : ℕ} (A : Finset (Fin n)) (e : Fin n ≃ Fin n)
    (pos : ℕ → ℕ) (hp : ∀ i : Fin n, pos i.val = (e i).val) :
    encode (A.map e.toEmbedding) = permute n pos (encode A) := by
  rw [encode,fold_map,permute,decode_encode]
  apply fold_congr
  intro i hi
  simp [hp]

theorem equiv_of_range_image {n : ℕ} (pos : ℕ → ℕ)
    (h : (range n).image pos = range n) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos i.val = (e i).val := by
  have bound (i : Fin n) : pos i.val < n := mem_range.mp
    (h ▸ mem_image_of_mem pos (mem_range.mpr i.isLt) : pos i.val ∈ range n)
  let f (i : Fin n) : Fin n := ⟨pos i.val,bound i⟩
  have surj : Function.Surjective f := by
    intro j
    have hj : j.val ∈ (range n).image pos := h.symm ▸ mem_range.mpr j.isLt
    obtain ⟨i,hi,eq⟩ := mem_image.mp hj
    exact ⟨⟨i,mem_range.mp hi⟩,Fin.ext eq⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩,fun _ => rfl⟩

end E19Mask

open Finset
namespace E19Mask

def permuteFast (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k+1 =>
    let lower := permuteFast k pos m
    if m.testBit k then lower ||| (1 <<< pos k) else lower

private theorem testFast (n : ℕ) (pos : ℕ → ℕ) (m j : ℕ) :
    (permuteFast n pos m).testBit j = true ↔ ∃ i < n, m.testBit i = true ∧ pos i = j := by
  induction n with
  | zero => simp [permuteFast]
  | succ k ih =>
    rw [permuteFast]
    by_cases h : m.testBit k = true
    · simp only [if_pos h,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,
        Nat.testBit_two_pow,decide_eq_true_eq,ih]
      constructor
      · rintro (⟨i,hi,h1,h2⟩|hk)
        · exact ⟨i,by omega,h1,h2⟩
        · exact ⟨k,by omega,h,hk⟩
      · rintro ⟨i,hi,h1,h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact Or.inl ⟨i,hi,h1,h2⟩
        · exact Or.inr h2
    · rw [if_neg h,ih]
      constructor
      · rintro ⟨i,hi,h1,h2⟩
        exact ⟨i,by omega,h1,h2⟩
      · rintro ⟨i,hi,h1,h2⟩
        have ne : i ≠ k := fun eq => h (eq ▸ h1)
        exact ⟨i,by omega,h1,h2⟩

theorem permuteFast_eq (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) :
    permuteFast n pos m = permute n pos m := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  have bits (A : Finset (Fin n)) :
      (A.fold (fun a b : ℕ => a ||| b) 0 (fun i : Fin n => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
      simp
  rw [testFast,permute,bits]
  constructor
  · rintro ⟨i,hi,h1,h2⟩
    exact ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,h1⟩,h2⟩
  · rintro ⟨i,hi,h2⟩
    exact ⟨i.val,i.isLt,(mem_filter.mp hi).2,h2⟩

def clear (m : ℕ) : ℕ := m &&& (m-1)

theorem count_clear (m : ℕ) : count (clear m) = count m - 1 := by
  induction m using Nat.binaryRec with
  | zero => simp [count,clear]
  | bit b m ih =>
    cases b
    · by_cases h : m = 0
      · subst m; simp [count,clear]
      have pred : Nat.bit false m - 1 = Nat.bit true (m-1) := by
        change 2*m-1 = 2*(m-1)+1
        omega
      have eq : clear (Nat.bit false m) = Nat.bit false (clear m) := by
        simp only [clear,pred,Nat.land_bit,Bool.false_and]
      simpa only [eq,count,Nat.bitIndices_bit_false,List.length_map] using ih
    · have pred : Nat.bit true m - 1 = Nat.bit false m := by
        change 2*m+1-1 = 2*m
        omega
      have eq : clear (Nat.bit true m) = Nat.bit false m := by
        simp only [clear,pred,Nat.land_bit,Bool.true_and,Nat.and_self]
      rw [eq]
      simp only [count,Nat.bitIndices_bit_true,Nat.bitIndices_bit_false,List.length_cons,
        List.length_map,Nat.add_sub_cancel]

theorem count_zero_iff (m : ℕ) : count m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have empty : m.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices m
    simpa only [empty,List.map_nil,List.sum_nil] using s.symm
  · rintro rfl
    simp [count]

theorem clear_zero_test (m : ℕ) : (clear m == 0) = decide (count m ≤ 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← count_zero_iff,count_clear]
  omega

theorem clear_twice_test (m : ℕ) : (clear (clear m) != 0) = decide (3 ≤ count m) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,decide_eq_true_eq,ne_eq,← count_zero_iff,count_clear,count_clear]
  omega

end E19Mask

namespace E19Cert

structure Row where
  blocks : List Nat
  groups : List (List Nat)
  extensions : List (Nat × Nat × Nat)
deriving Inhabited

def state (n : ℕ) (row : Row) : Finset (Finset (Fin n)) :=
  row.blocks.toFinset.image (E19Mask.decode n)

def bounded (n : ℕ) (row : Row) : Bool := row.blocks.all (· < 2^n)

def pos (w i : ℕ) : ℕ := (w >>> (4*i)) % 16

def permOK (n w : ℕ) : Bool :=
  (List.range n).all fun i => pos w i < n &&
    (List.range n).all (fun j => i == j || pos w i != pos w j)

def fits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => E19Mask.count (b &&& u) ≤ 1)

def candidates (n : ℕ) (row : Row) : List Nat :=
  (List.range (2^n)).filter (fun b => 3 ≤ E19Mask.count b && fits row.blocks b)

def entryOK (n : ℕ) (rows : Array Row) (row : Row) (t : Nat × Nat × Nat) : Bool :=
  let (b,j,w) := t
  match rows[j]? with
  | none => false
  | some dst =>
    let mapped := (b :: row.blocks).map (E19Mask.permute n (pos w))
    permOK n w && mapped.all dst.blocks.contains && dst.blocks.all mapped.contains

def transitionsOK (n : ℕ) (rows : Array Row) (row : Row) : Bool :=
  row.extensions.map Prod.fst == candidates n row && row.extensions.all (entryOK n rows row)

end E19Cert

open Finset

namespace E19Cert

def colorOK (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := 2^i ||| 2^j
      !(fits row.blocks pair) || assigned pair)

theorem row_colored {n : ℕ} (hn : 0 < n) (row : Row) (hb : bounded n row = true)
    (hc : colorOK n row = true) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B, E19Catalog.eligible (state n row) A →
      E19Catalog.eligible (state n row) B → A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  simp only [colorOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨size,clean⟩,blocks⟩,pairs⟩ := hc
  have bound : ∀ u ∈ row.blocks, u < 2^n := by
    simpa only [bounded,List.all_eq_true,decide_eq_true_eq] using hb
  have covered (A : Finset (Fin n)) (hA : E19Catalog.eligible (state n row) A) :
      ∃ g ∈ row.groups, E19Mask.encode A ∈ g := by
    have casted : (row.groups.any fun g => g.contains (E19Mask.encode A)) = true := by
      rcases hA with big | ⟨hpair,linear⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp big
        have inList := List.mem_toFinset.mp hu
        rw [E19Mask.encode_decode (bound u inList)]
        exact blocks u inList
      · obtain ⟨i,j,lt,eq⟩ := (E19Mask.pair_mask_iff A).mp hpair
        have fit : fits row.blocks (E19Mask.encode A) = true := by
          simp only [fits,List.all_eq_true,decide_eq_true_eq]
          intro u hu
          have member : E19Mask.decode n u ∈ state n row :=
            mem_image_of_mem _ (List.mem_toFinset.mpr hu)
          have cap := linear _ member
          rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (bound u hu)] at cap
          exact cap
        have checked := pairs j.val (List.mem_range.mpr j.isLt) i.val (List.mem_range.mpr lt)
        rw [← eq,fit] at checked
        simpa using checked
    simpa only [List.any_eq_true,List.contains_iff_mem] using casted
  let atColor (A : Finset (Fin n)) (i : Fin n) :=
    ∃ h : i.val < row.groups.length, E19Mask.encode A ∈ row.groups[i.val]'h
  have colorExists (A) (hA : E19Catalog.eligible (state n row) A) : ∃ i, atColor A i := by
    obtain ⟨g,hg,ha⟩ := covered A hA
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨j,hj.trans_le size⟩,hj,eq ▸ ha⟩
  let c (A : Finset (Fin n)) : Fin n :=
    if h : E19Catalog.eligible (state n row) A then (colorExists A h).choose else ⟨0,hn⟩
  have assigned (A) (h : E19Catalog.eligible (state n row) A) : atColor A (c A) := by
    simpa only [c,dif_pos h] using (colorExists A h).choose_spec
  refine ⟨c,?_⟩
  intro A B a b ne meet eq
  obtain ⟨ha,haMem⟩ := assigned A a
  have bh : atColor B (c A) := eq ▸ assigned B b
  obtain ⟨_,hbMem⟩ := bh
  have pair := clean _ (List.getElem_mem ha) _ haMem _ hbMem
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at pair
  exact pair.elim (fun h => ne (E19Mask.encode_injective h)) ((E19Mask.inter_nonzero_iff A B).mpr meet)

end E19Cert

open Finset
namespace E19Cert

private theorem witness_equiv {n w : ℕ} (ok : permOK n w = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos w i.val = (e i).val := by
  simp only [permOK,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  let f (i : Fin n) : Fin n := ⟨pos w i.val,(ok _ i.isLt).1⟩
  have inj : Function.Injective f := by
    intro i j he
    have eq : pos w i.val = pos w j.val := congrArg Fin.val he
    exact Fin.ext (((ok _ i.isLt).2 _ j.isLt).resolve_right (fun h => h eq))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj), fun _ => rfl⟩

private theorem row_step {n : ℕ} (rows : Array Row) (i : Fin rows.size)
    (hb : bounded n rows[i] = true) (ok : transitionsOK n rows rows[i] = true)
    (B : Finset (Fin n)) (large : 3 ≤ B.card)
    (linear : ∀ U ∈ state n rows[i], (B ∩ U).card ≤ 1) :
    ∃ (j : Fin rows.size) (e : Fin n ≃ Fin n),
      state n rows[j] = (insert B (state n rows[i])).image (Finset.map e.toEmbedding) := by
  classical
  let row := rows[i]
  have boundedB (u) (hu : u ∈ row.blocks) : u < 2^n := by
    exact of_decide_eq_true (List.all_eq_true.mp hb u hu)
  have fitsB : fits row.blocks (E19Mask.encode B) = true := by
    apply List.all_eq_true.mpr
    intro u hu
    have member : E19Mask.decode n u ∈ state n row :=
      mem_image_of_mem _ (List.mem_toFinset.mpr hu)
    have cards := linear _ member
    rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (boundedB u hu)] at cards
    exact decide_eq_true cards
  have cand : E19Mask.encode B ∈ candidates n row := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (E19Mask.encode_lt B),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simpa only [E19Mask.count_encode] using large),fitsB⟩⟩
  obtain ⟨entries,valid⟩ := Bool.and_eq_true_iff.mp ok
  change (row.extensions.map Prod.fst == candidates n row) = true at entries
  rw [← beq_iff_eq.mp entries] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  change entryOK n rows row (E19Mask.encode B,j,w) = true at check
  dsimp only [entryOK] at check
  split at check
  · contradiction
  · rename_i dst hd
    obtain ⟨hj,hdst⟩ := Array.getElem?_eq_some_iff.mp hd
    let idx : Fin rows.size := ⟨j,hj⟩
    have di : rows[idx] = dst := hdst
    obtain ⟨a,backward⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨pw,forward⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨e,hpos⟩ := witness_equiv pw
    refine ⟨idx,e,?_⟩
    rw [di]
    have decoder (u : ℕ) (hu : u ∈ E19Mask.encode B :: row.blocks) :
        E19Mask.decode n (E19Mask.permute n (pos w) u) = (E19Mask.decode n u).map e.toEmbedding := by
      have hlt : u < 2^n := (List.mem_cons.mp hu).elim
        (fun h => h ▸ E19Mask.encode_lt B) (boundedB u)
      have eq := E19Mask.encode_map (E19Mask.decode n u) e (pos w) hpos
      rw [E19Mask.encode_decode hlt] at eq
      rw [← eq,E19Mask.decode_encode]
    have seteq : insert B (state n row) =
        (E19Mask.encode B :: row.blocks).toFinset.image (E19Mask.decode n) := by
      simp [state,E19Mask.decode_encode]
    change state n dst = (insert B (state n row)).image (Finset.map e.toEmbedding)
    rw [seteq]
    ext A
    constructor
    · rintro hA
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      have hm' := List.contains_iff_mem.mp (List.all_eq_true.mp backward m (List.mem_toFinset.mp hm))
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm'
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hu),(decoder u hu).symm⟩
    · intro hA
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := List.contains_iff_mem.mp
        (List.all_eq_true.mp forward _ (List.mem_map_of_mem hu'))
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr member,decoder u hu'⟩

end E19Cert

namespace E19Cert

def quickFits (blocks : List ℕ) (b : ℕ) : Bool :=
  blocks.all (fun u => E19Mask.clear (b &&& u) == 0)

def quickCandidates (n : ℕ) (row : Row) : List ℕ :=
  (List.range (1 <<< n)).filter (fun b =>
    E19Mask.clear (E19Mask.clear b) != 0 && quickFits row.blocks b)

def quickEntry (n : ℕ) (blocks : Array (List ℕ)) (row : Row) (t : ℕ × ℕ × ℕ) : Bool :=
  let (b,j,w) := t
  match blocks[j]? with
  | none => false
  | some dst =>
    let mapped := (b :: row.blocks).map (E19Mask.permuteFast n (pos w))
    permOK n w && mapped.all dst.contains && dst.all mapped.contains

def quickColor (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := (1 <<< i) ||| (1 <<< j)
      !(quickFits row.blocks pair) || assigned pair)

def quick (n : ℕ) (blocks : Array (List ℕ)) (row : Row) : Bool :=
  let bound := row.blocks.all (· < (1 <<< n))
  let transitions := row.extensions.map Prod.fst == quickCandidates n row &&
    row.extensions.all (quickEntry n blocks row)
  (bound && transitions) && quickColor n row

private theorem quickFits_eq (blocks : List ℕ) (b : ℕ) : quickFits blocks b = fits blocks b := by
  simp only [quickFits,fits,E19Mask.clear_zero_test]

private theorem quickCandidates_eq (n : ℕ) (row : Row) : quickCandidates n row = candidates n row := by
  simp only [quickCandidates,candidates,Nat.shiftLeft_eq,one_mul,E19Mask.clear_twice_test,quickFits_eq]

private theorem quickEntry_eq (n : ℕ) (rows : Array Row) (row : Row) (t : ℕ × ℕ × ℕ) :
    quickEntry n (rows.map Row.blocks) row t = entryOK n rows row t := by
  rcases t with ⟨b,j,w⟩
  have perm : E19Mask.permuteFast n (pos w) = E19Mask.permute n (pos w) :=
    funext (E19Mask.permuteFast_eq n (pos w))
  simp only [quickEntry,entryOK,Array.getElem?_map]
  cases h : rows[j]? <;> simp only [Option.map_none,Option.map_some,perm]

private theorem quickColor_eq (n : ℕ) (row : Row) : quickColor n row = colorOK n row := by
  simp only [quickColor,colorOK,quickFits_eq,Nat.shiftLeft_eq,one_mul]

theorem quick_eq (n : ℕ) (rows : Array Row) (blocks : Array (List ℕ)) (row : Row)
    (h : blocks = rows.map Row.blocks) :
    quick n blocks row = ((bounded n row && transitionsOK n rows row) && colorOK n row) := by
  subst blocks
  have agree : quickEntry n (rows.map Row.blocks) row = entryOK n rows row :=
    funext (quickEntry_eq n rows row)
  simp only [quick,bounded,transitionsOK,quickCandidates_eq,agree,quickColor_eq,Nat.shiftLeft_eq,one_mul]

end E19Cert

namespace E19Catalog

/-- Adding lines of size `3..M` one at a time to a reached family of at least two lines. -/
theorem reaches_from {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (M : ℕ)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 2 ≤ (states i).card → 3 ≤ B.card → B.card ≤ M →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (F0 : Finset (Finset (Fin n))) (h2 : 2 ≤ F0.card)
    (base : ∃ (i : ι) (e : Fin n ≃ Fin n), states i = F0.image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n))) (disj : ∀ B ∈ J, B ∉ F0)
    (large : ∀ B ∈ J, 3 ≤ B.card) (small : ∀ B ∈ J, B.card ≤ M)
    (linear : ∀ A ∈ F0 ∪ J, ∀ B ∈ F0 ∪ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = (F0 ∪ J).image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using base
  | @insert B J hBJ ih =>
    have sub : F0 ∪ J ⊆ F0 ∪ insert B J :=
      Finset.union_subset_union (subset_refl _) (Finset.subset_insert _ _)
    obtain ⟨i,e,hi⟩ := ih (fun U hU => disj U (Finset.mem_insert_of_mem hU))
      (fun U hU => large U (Finset.mem_insert_of_mem hU))
      (fun U hU => small U (Finset.mem_insert_of_mem hU))
      (fun U hU V hV => linear U (sub hU) V (sub hV))
    have memB : B ∈ F0 ∪ insert B J := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have card2 : 2 ≤ (states i).card := by
      rw [hi, Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
      exact h2.trans (Finset.card_le_card Finset.subset_union_left)
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have smallB : (B.map e.toEmbedding).card ≤ M := by
      simpa using small B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      refine linear B memB V (sub hV) ?_
      intro hBV
      rw [← hBV] at hV
      rcases Finset.mem_union.mp hV with h|h
      · exact disj B (Finset.mem_insert_self _ _) h
      · exact hBJ h
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) card2 sizeB smallB fits
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.union_insert]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/-- From the start transition of a line `b0` and one transition from a one-line state. -/
theorem reaches_two {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (K L1 H1 : ℕ)
    (start : ∀ B : Finset (Fin n), B.card = K → ∃ (j : ι) (e : Fin n ≃ Fin n),
      states j = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding))
    (step1 : ∀ (i : ι) (B : Finset (Fin n)), (states i).card ≤ 1 → L1 ≤ B.card → B.card ≤ H1 →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (b0 b1 : Finset (Fin n)) (h0 : b0.card = K) (l1 : L1 ≤ b1.card) (u1 : b1.card ≤ H1)
    (lin : (b1 ∩ b0).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = ({b0, b1} : Finset _).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨i,e,hi⟩ := start b0 h0
  have card1 : (states i).card ≤ 1 := by
    rw [hi, Finset.image_singleton, Finset.card_singleton]
  have fits : ∀ U ∈ states i, (b1.map e.toEmbedding ∩ U).card ≤ 1 := by
    intro U hU
    rw [hi, Finset.image_singleton, Finset.mem_singleton] at hU
    rw [hU, ← Finset.map_inter, Finset.card_map]
    exact lin
  obtain ⟨j,g,hj⟩ := step1 i (b1.map e.toEmbedding) card1 (by simpa using l1) (by simpa using u1) fits
  refine ⟨j, e.trans g, ?_⟩
  rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.pair_comm]
  simp only [Function.comp_def, Finset.map_map]
  rfl

/-- A reached relabeling of all large lines, with coloured states, colours the family. -/
theorem color_of_reached {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (colored : ∀ i, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (states i) A → eligible (states i) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (reached : ∃ (i : ι) (e : Fin n ≃ Fin n),
      states i = (H.filter (fun A => 3 ≤ A.card)).image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨i,e,hi⟩ := reached
  obtain ⟨c,proper⟩ := colored i
  have included (A : H) : eligible (states i) (A.val.map e.toEmbedding) := by
    rw [hi]
    by_cases h : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨A.property,h⟩))
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        have := size _ A.property
        omega
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hBH,hbig⟩ := Finset.mem_filter.mp hB
        rw [← Finset.map_inter, Finset.card_map]
        exact linear _ A.property B hBH (fun he => h (he ▸ hbig))
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hne hmeet
  exact proper _ _ (included A) (included B)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h)))
    (by rw [← Finset.map_inter]; exact hmeet.map)

end E19Catalog


namespace E19Mask

theorem count_mono {a b : ℕ} (h : ∀ j, a.testBit j = true → b.testBit j = true) :
    count a ≤ count b := by
  have ha := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := a))
  have hb := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := b))
  rw [count, count, ← ha, ← hb]
  apply Finset.card_le_card
  intro j hj
  simp only [List.mem_toFinset, Nat.mem_bitIndices] at hj ⊢
  exact h j hj

end E19Mask

namespace E19B

open E19Cert

/-- Certificate rows stored in a Braun tree, so that row `k` is found in logarithmic time. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → Row → Tree → Tree

def Tree.get : Tree → ℕ → Option Row
  | .leaf, _ => none
  | .node l v r, k =>
    if k == 0 then some v else if k % 2 == 1 then l.get (k / 2) else r.get (k / 2 - 1)

def Tree.all (p : Row → Bool) : Tree → Bool
  | .leaf => true
  | .node l v r => l.all p && p v && r.all p

theorem Tree.all_get {p : Row → Bool} :
    ∀ {T : Tree} {k : ℕ} {r : Row}, T.all p = true → T.get k = some r → p r = true
  | .leaf, _, _, _, h => by simp [Tree.get] at h
  | .node l v r', k, r, ha, h => by
    simp only [Tree.all, Bool.and_eq_true] at ha
    simp only [Tree.get] at h
    split at h
    · cases h; exact ha.1.2
    · split at h
      · exact Tree.all_get ha.1.1 h
      · exact Tree.all_get ha.2 h

theorem Tree.all_node_of {p : Row → Bool} {l r : Tree} {v : Row} (hl : l.all p = true)
    (hv : p v = true) (hr : r.all p = true) : (Tree.node l v r).all p = true := by
  simp [Tree.all, hl, hv, hr]

/-- All masks below `2^i` (with `cur` on top) whose lines fit the blocks, by pruned search. -/
def gen (blocks : List ℕ) : ℕ → ℕ → List ℕ
  | 0, cur => [cur]
  | i+1, cur =>
    gen blocks i cur ++
      (if quickFits blocks (cur ||| (1 <<< i)) then gen blocks i (cur ||| (1 <<< i)) else [])

def clearN : ℕ → ℕ → ℕ
  | 0, m => m
  | k+1, m => clearN k (E19Mask.clear m)

/-- `lo ≤ |b| ≤ hi` for `1 ≤ lo`, by clearing low bits. -/
def isIn (lo hi b : ℕ) : Bool := clearN (lo-1) b != 0 && clearN hi b == 0

/-- Candidate lines of a row: sizes `L1..H1` from a one-line row, sizes `3..M` otherwise. -/
def cands (n L1 H1 M : ℕ) (blocks : List ℕ) : List ℕ :=
  (gen blocks n 0).filter (fun b => if blocks.length ≤ 1 then isIn L1 H1 b else isIn 3 M b)

def bits (L : List ℕ) : ℕ := L.foldr (fun m acc => acc ||| (1 <<< m)) 0

def permFull (n w : ℕ) : Bool :=
  E19Mask.permuteFast n (pos w) ((1 <<< n) - 1) == (1 <<< n) - 1

def entryQ (n : ℕ) (T : Tree) (blocks : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match T.get t.2.1 with
  | none => false
  | some dst =>
    permFull n t.2.2 &&
      bits ((t.1 :: blocks).map (E19Mask.permuteFast n (pos t.2.2))) == bits dst.blocks

def rowQ (n L1 H1 M : ℕ) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    (row.extensions.map Prod.fst == cands n L1 H1 M row.blocks &&
      row.extensions.all (entryQ n T row.blocks))) && quickColor n row

def startQ (n K : ℕ) (T : Tree) (ext : List (ℕ × ℕ × ℕ)) : Bool :=
  ext.map Prod.fst == (gen [] n 0).filter (isIn K K) && ext.all (entryQ n T [])

theorem count_clearN (k m : ℕ) : E19Mask.count (clearN k m) = E19Mask.count m - k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [clearN, ih, E19Mask.count_clear]
    omega

theorem clearN_zero (k m : ℕ) : (clearN k m == 0) = decide (E19Mask.count m ≤ k) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← E19Mask.count_zero_iff, count_clearN]
  omega

theorem isIn_iff {lo hi b : ℕ} (hlo : 1 ≤ lo) :
    isIn lo hi b = true ↔ lo ≤ E19Mask.count b ∧ E19Mask.count b ≤ hi := by
  rw [isIn, clearN_zero, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    ← E19Mask.count_zero_iff, count_clearN]
  omega

theorem testBit_bits (L : List ℕ) (m : ℕ) : (bits L).testBit m = true ↔ m ∈ L := by
  induction L with
  | nil => simp [bits]
  | cons a L ih =>
    simp only [bits, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

theorem witness_full {n w : ℕ} (ok : permFull n w = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos w i.val = (e i).val := by
  have eq : E19Mask.permuteFast n (pos w) (2^n - 1) = 2^n - 1 := by
    simpa [permFull, Nat.shiftLeft_eq] using ok
  have key (j : ℕ) : (∃ i < n, pos w i = j) ↔ j < n := by
    have h := E19Mask.testFast n (pos w) (2^n-1) j
    rw [eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    rw [h]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,by rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hi,he⟩
    · rintro ⟨i,hi,_,he⟩
      exact ⟨i,hi,he⟩
  have bound (i : Fin n) : pos w i.val < n := (key _).mp ⟨i, i.isLt, rfl⟩
  let f (i : Fin n) : Fin n := ⟨pos w i.val, bound i⟩
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨i,hi,he⟩ := (key j.val).mpr j.isLt
    exact ⟨⟨i,hi⟩, Fin.ext he⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj, surj⟩, fun _ => rfl⟩

theorem quickFits_mono {blocks : List ℕ} {a b : ℕ} (hb : quickFits blocks b = true)
    (h : ∀ j, a.testBit j = true → b.testBit j = true) : quickFits blocks a = true := by
  rw [quickFits_eq] at hb ⊢
  simp only [fits, List.all_eq_true, decide_eq_true_eq] at hb ⊢
  intro u hu
  refine le_trans (E19Mask.count_mono ?_) (hb u hu)
  intro j hj
  rw [Nat.testBit_and, Bool.and_eq_true] at hj ⊢
  exact ⟨h j hj.1, hj.2⟩

theorem mem_gen (blocks : List ℕ) (i : ℕ) : ∀ (cur m : ℕ), (∀ j < i, cur.testBit j = false) →
    m < 2^i → quickFits blocks (cur ||| m) = true → cur ||| m ∈ gen blocks i cur := by
  induction i with
  | zero =>
    intro cur m _ hm _
    have : m = 0 := by simpa using hm
    subst this
    simp [gen]
  | succ i ih =>
    intro cur m hc hm hf
    have hr : m % 2^i < 2^i := Nat.mod_lt _ (Nat.two_pow_pos i)
    have high (j : ℕ) (hj : i < j) : m.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hj))
    simp only [gen, List.mem_append]
    by_cases hbit : m.testBit i = true
    · right
      have eq : cur ||| m = (cur ||| 1 <<< i) ||| m % 2^i := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow]
        rcases lt_trichotomy j i with h|rfl|h
        · simp [h, h.ne']
        · simp [hbit]
        · simp [Nat.lt_asymm h, h.ne, high j h]
      have hf' : quickFits blocks (cur ||| 1 <<< i) = true := by
        refine quickFits_mono hf ?_
        intro j hj
        rw [eq, Nat.testBit_or, hj, Bool.true_or]
      rw [if_pos hf', eq]
      refine ih _ _ ?_ hr (eq ▸ hf)
      intro j hj
      simp only [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, hc j (by omega)]
      simp [hj.ne']
    · left
      have eq : cur ||| m = cur ||| m % 2^i := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow]
        rcases lt_trichotomy j i with h|rfl|h
        · simp [h]
        · simp [hbit]
        · simp [Nat.lt_asymm h, high j h]
      rw [eq]
      exact ih _ _ (fun j hj => hc j (by omega)) hr (eq ▸ hf)

theorem mem_gen_zero {blocks : List ℕ} {n m : ℕ} (hm : m < 2^n) (hf : quickFits blocks m = true) :
    m ∈ gen blocks n 0 := by
  have h := mem_gen blocks n 0 m (fun j _ => Nat.zero_testBit j) hm (by rwa [Nat.zero_or])
  rwa [Nat.zero_or] at h

/-- The rows stored in the tree. -/
def InTree (T : Tree) := {r : Row // ∃ k, T.get k = some r}

theorem entry_sound {n : ℕ} {T : Tree} {blocks : List ℕ} {b j w : ℕ}
    (hb : ∀ u ∈ b :: blocks, u < 2^n) (h : entryQ n T blocks (b,j,w) = true) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n), state n d.val =
      ((b :: blocks).toFinset.image (E19Mask.decode n)).image (Finset.map e.toEmbedding) := by
  classical
  unfold entryQ at h
  split at h
  · contradiction
  · rename_i dst hd
    obtain ⟨pw,heq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,hpos⟩ := witness_full pw
    have same (m : ℕ) : m ∈ dst.blocks ↔ m ∈ (b :: blocks).map (E19Mask.permuteFast n (pos w)) := by
      rw [← testBit_bits, ← testBit_bits, beq_iff_eq.mp heq]
    refine ⟨⟨dst,j,hd⟩,e,?_⟩
    have decoder (u : ℕ) (hu : u ∈ b :: blocks) :
        E19Mask.decode n (E19Mask.permuteFast n (pos w) u) =
          (E19Mask.decode n u).map e.toEmbedding := by
      have eq := E19Mask.encode_map (E19Mask.decode n u) e (pos w) hpos
      rw [E19Mask.encode_decode (hb u hu)] at eq
      rw [E19Mask.permuteFast_eq, ← eq, E19Mask.decode_encode]
    change dst.blocks.toFinset.image (E19Mask.decode n) = _
    ext A
    constructor
    · rintro hA
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((same m).mp (List.mem_toFinset.mp hm))
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hu),(decoder u hu).symm⟩
    · intro hA
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := (same _).mpr (List.mem_map_of_mem hu')
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr member,decoder u hu'⟩

theorem fits_of_linear {n : ℕ} {blocks : List ℕ} (bound : ∀ u ∈ blocks, u < 2^n)
    (B : Finset (Fin n))
    (linear : ∀ U ∈ (blocks.toFinset.image (E19Mask.decode n)), (B ∩ U).card ≤ 1) :
    quickFits blocks (E19Mask.encode B) = true := by
  rw [quickFits_eq]
  apply List.all_eq_true.mpr
  intro u hu
  have cards := linear _ (mem_image_of_mem _ (List.mem_toFinset.mpr hu))
  rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (bound u hu)] at cards
  exact decide_eq_true cards


theorem state_card {n : ℕ} {row : Row} (nd : row.blocks.Nodup)
    (bound : ∀ u ∈ row.blocks, u < 2^n) : (state n row).card = row.blocks.length := by
  rw [state, Finset.card_image_of_injOn, List.toFinset_card_of_nodup nd]
  intro a ha b hb h
  simp only [Finset.mem_coe, List.mem_toFinset] at ha hb
  rw [← E19Mask.encode_decode (bound a ha), ← E19Mask.encode_decode (bound b hb)]
  exact congrArg E19Mask.encode h

theorem tree_step {n L1 H1 M : ℕ} {T : Tree} (hL1 : 1 ≤ L1)
    (hall : T.all (rowQ n L1 H1 M T) = true) (i : InTree T) (B : Finset (Fin n))
    (sel : if (state n i.val).card ≤ 1 then L1 ≤ B.card ∧ B.card ≤ H1
      else 3 ≤ B.card ∧ B.card ≤ M)
    (linear : ∀ U ∈ state n i.val, (B ∩ U).card ≤ 1) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = (insert B (state n i.val)).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowQ, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd,hb⟩,keys,valid⟩,_⟩ := q
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have card := state_card (of_decide_eq_true nd) bound
  have fitsB := fits_of_linear bound B linear
  have cand : E19Mask.encode B ∈ cands n L1 H1 M row.blocks := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) fitsB, ?_⟩
    show (if row.blocks.length ≤ 1 then isIn L1 H1 (E19Mask.encode B)
      else isIn 3 M (E19Mask.encode B)) = true
    change (if (state n row).card ≤ 1 then L1 ≤ B.card ∧ B.card ≤ H1
      else 3 ≤ B.card ∧ B.card ≤ M) at sel
    rw [card] at sel
    split_ifs at sel ⊢
    · rw [isIn_iff hL1, E19Mask.count_encode]; exact sel
    · rw [isIn_iff (by norm_num), E19Mask.count_encode]; exact sel
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  have hb' : ∀ u ∈ E19Mask.encode B :: row.blocks, u < 2^n := fun u hu =>
    (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt B) (bound u)
  obtain ⟨d,e,hd⟩ := entry_sound hb' check
  refine ⟨d,e,?_⟩
  rw [hd]
  congr 1
  simp [state, E19Mask.decode_encode]

theorem tree_start {n K : ℕ} {T : Tree} {ext : List (ℕ × ℕ × ℕ)} (hK : 1 ≤ K)
    (h : startQ n K T ext = true) (B : Finset (Fin n)) (hB : B.card = K) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨keys,valid⟩ := Bool.and_eq_true_iff.mp h
  have cand : E19Mask.encode B ∈ (gen [] n 0).filter (isIn K K) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) (by simp [quickFits]), ?_⟩
    rw [isIn_iff hK, E19Mask.count_encode, hB]
    exact ⟨le_refl K, le_refl K⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  have hb' : ∀ u ∈ [E19Mask.encode B], u < 2^n := fun u hu =>
    (List.mem_singleton.mp hu) ▸ E19Mask.encode_lt B
  obtain ⟨d,e,hd⟩ := entry_sound hb' check
  refine ⟨d,e,?_⟩
  rw [hd]
  congr 1
  simp [E19Mask.decode_encode]

/-- Colouring from a checked bounded catalog. The family has a line `A0` of size `K`; its other
large lines have size at most `M`; either it has no other large line, or it has one, `A1`, of
size `L1..H1` (the first line added after `A0`). -/
theorem solve2 {n K L1 H1 M : ℕ} (hn : 0 < n) (hK : 3 ≤ K) (hL1 : 3 ≤ L1) (T : Tree)
    (ext : List (ℕ × ℕ × ℕ))
    (hall : T.all (rowQ n L1 H1 M T) = true) (hstart : startQ n K T ext = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (A0 : Finset (Fin n)) (hA0 : A0 ∈ H) (cA0 : A0.card = K)
    (rest : ∀ A ∈ H, A ≠ A0 → 3 ≤ A.card → A.card ≤ M)
    (first : (∃ A1 ∈ H, A1 ≠ A0 ∧ L1 ≤ A1.card ∧ A1.card ≤ H1) ∨
      (∀ A ∈ H, A ≠ A0 → A.card < 3)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have start := fun B hB => tree_start (T := T) (by omega) hstart B hB
  have colored : ∀ i : InTree T, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      E19Catalog.eligible (state n i.val) A → E19Catalog.eligible (state n i.val) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
    intro ⟨row,k,hk⟩
    have q := Tree.all_get hall hk
    simp only [rowQ, Bool.and_eq_true] at q
    obtain ⟨⟨⟨_,hb⟩,_⟩,hc⟩ := q
    refine row_colored hn row ?_ (quickColor_eq n row ▸ hc)
    simpa [bounded, Nat.shiftLeft_eq] using hb
  apply E19Catalog.color_of_reached (fun i : InTree T => state n i.val) colored H size linear
  have mem0 : A0 ∈ H.filter (fun A => 3 ≤ A.card) := Finset.mem_filter.mpr ⟨hA0, by omega⟩
  rcases first with ⟨A1, hA1, ne, l1, u1⟩ | none
  · have mem1 : A1 ∈ H.filter (fun A => 3 ≤ A.card) := Finset.mem_filter.mpr ⟨hA1, by omega⟩
    have two := E19Catalog.reaches_two (fun i : InTree T => state n i.val) K L1 H1 start
      (fun i B c l u f => tree_step (by omega) hall i B (by rw [if_pos c]; exact ⟨l,u⟩) f)
      A0 A1 cA0 l1 u1 (linear A1 hA1 A0 hA0 ne)
    let R := ((H.filter (fun A => 3 ≤ A.card)).erase A0).erase A1
    have eq : ({A0, A1} : Finset (Finset (Fin n))) ∪ R = H.filter (fun A => 3 ≤ A.card) := by
      ext A
      simp only [R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ((rfl|rfl)|⟨_,_,h⟩)
        · exact mem0
        · exact mem1
        · exact h
      · intro h
        by_cases h0 : A = A0
        · exact Or.inl (Or.inl h0)
        · by_cases h1 : A = A1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr ⟨h1, h0, h⟩
    rw [← eq]
    refine E19Catalog.reaches_from (fun i : InTree T => state n i.val) M
      (fun i B c l u f => tree_step (by omega) hall i B (by rw [if_neg (by omega)]; exact ⟨l,u⟩) f)
      {A0, A1} (Finset.card_pair ne.symm).ge two R ?_ ?_ ?_ ?_
    · intro B hB
      simp only [R, Finset.mem_erase] at hB
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h|h)
      · exact hB.2.1 h
      · exact hB.1 h
    · intro B hB
      simp only [R, Finset.mem_erase, Finset.mem_filter] at hB
      exact hB.2.2.2
    · intro B hB
      simp only [R, Finset.mem_erase, Finset.mem_filter] at hB
      exact rest B hB.2.2.1 hB.2.1 hB.2.2.2
    · rw [eq]
      intro A hA B hB
      exact linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
  · have eq : H.filter (fun A => 3 ≤ A.card) = {A0} := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hA, h3⟩
        by_contra h
        have := none A hA h
        omega
      · rintro rfl
        exact ⟨hA0, by omega⟩
    rw [eq]
    exact start A0 cA0

/- Packed certificate rows: a row is one natural number (see the generator notes). -/

def takeN (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, y => y % (1 <<< w) :: takeN w k (y >>> w)

def pairsOf (n : ℕ) (blocks : List ℕ) : List ℕ :=
  (List.range n).flatMap fun j => ((List.range j).filter fun i =>
    quickFits blocks ((1 <<< i) ||| (1 <<< j))).map fun i => (1 <<< i) ||| (1 <<< j)

def addAt (a : ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | 0, g :: gs => (a :: g) :: gs
  | k+1, g :: gs => g :: addAt a k gs

def assign : List ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | [], _, gs => gs
  | a :: as, x, gs => assign as (x >>> 4) (addAt a (x % 16) gs)

def digitSum : ℕ → ℕ → ℕ
  | _, 0 => 0
  | w, k+1 => w % 16 + digitSum (w >>> 4) k

def fullW (n w : ℕ) : ℕ := w ||| ((n * (n-1) / 2 - digitSum w (n-1)) <<< (4*(n-1)))

def exts (n jb : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | k+1, y => (y % (1 <<< n), (y >>> n) % (1 <<< jb),
      fullW n ((y >>> (n+jb)) % (1 <<< (4*(n-1))))) :: exts n jb k (y >>> (5*n + jb - 4))

def unpackAux (n jb nb ne y : ℕ) : Row :=
  ⟨takeN n nb y,
    assign (takeN n nb y ++ pairsOf n (takeN n nb y)) ((y >>> (n*nb)) >>> (ne*(5*n+jb-4)))
      (List.replicate n []),
    exts n jb ne (y >>> (n*nb))⟩

def unpack (n jb x : ℕ) : Row := unpackAux n jb (x % 32) ((x >>> 5) % 256) (x >>> 13)

end E19B

namespace E19C

open E19Cert E19B

/- Class-restricted catalogs. A leaf class is `D ∧ Up`: `D` (bounds on the number of 3-lines
through a point of a `K`-line, and on the number of 3-lines missing a `K`-line) is closed under
taking subfamilies and relabelings; `Up` is reached by a short chain of witness lines added first
(prefix rows, kept in role order). Main rows need transitions only for candidates whose addition
keeps `D`. -/

def badS (n K s : ℕ) (L : List ℕ) : Bool :=
  (List.range n).any fun x =>
    (L.any fun a => isIn K K a && a.testBit x) &&
      decide (s < (L.filter fun a => isIn 3 3 a && a.testBit x).length)

def badF (K f : ℕ) (L : List ℕ) : Bool :=
  L.any fun A => isIn K K A &&
    decide (f < (L.filter fun a => isIn 3 3 a && (a &&& A) == 0).length)

def badT (n K t r : ℕ) (L : List ℕ) : Bool :=
  L.any fun A => isIn K K A &&
    decide (t < ((List.range n).filter fun x => A.testBit x &&
      decide (r ≤ (L.filter fun a => isIn 3 3 a && a.testBit x).length)).length)

def okD (n K s f t r : ℕ) (L : List ℕ) : Bool := !badS n K s L && !badF K f L && !badT n K t r L

def candsD (n K M s f t r : ℕ) (blocks : List ℕ) : List ℕ :=
  (gen blocks n 0).filter (fun b => isIn 3 M b && okD n K s f t r (b :: blocks))

def rowD (n K M s f t r : ℕ) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    (row.extensions.map Prod.fst == candsD n K M s f t r row.blocks &&
      row.extensions.all (entryQ n T row.blocks))) && quickColor n row

/-- The downward closed part of a leaf class. -/
def Dset {n : ℕ} (K s f t r : ℕ) (S : Finset (Finset (Fin n))) : Prop :=
  (∀ x : Fin n, (∃ A ∈ S, A.card = K ∧ x ∈ A) →
    (S.filter fun a => a.card = 3 ∧ x ∈ a).card ≤ s) ∧
  (∀ A ∈ S, A.card = K → (S.filter fun a => a.card = 3 ∧ Disjoint a A).card ≤ f) ∧
  (∀ A ∈ S, A.card = K →
    (A.filter fun x => r ≤ (S.filter fun a => a.card = 3 ∧ x ∈ a).card).card ≤ t)

theorem Dset_mono {n K s f t r : ℕ} {S T : Finset (Finset (Fin n))} (h : S ⊆ T)
    (hT : Dset K s f t r T) : Dset K s f t r S :=
  ⟨fun x ⟨A, hA, hc, hx⟩ => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ h))
      (hT.1 x ⟨A, h hA, hc, hx⟩),
    fun A hA hc => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ h))
      (hT.2.1 A (h hA) hc),
    fun A hA hc => le_trans (Finset.card_le_card (fun _x hx => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, le_trans (Finset.mem_filter.mp hx).2
        (Finset.card_le_card (Finset.filter_subset_filter _ h))⟩))
      (hT.2.2 A (h hA) hc)⟩

theorem filt_map_le {n : ℕ} {S : Finset (Finset (Fin n))} (e : Fin n ≃ Fin n) (x : Fin n) :
    ((S.image (Finset.map e.toEmbedding)).filter fun a => a.card = 3 ∧ x ∈ a).card ≤
      (S.filter fun a => a.card = 3 ∧ e.symm x ∈ a).card := by
  classical
  refine le_trans (Finset.card_le_card (t := (S.filter fun a => a.card = 3 ∧ e.symm x ∈ a).image
    (Finset.map e.toEmbedding)) ?_) Finset.card_image_le
  intro B hB
  obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB1
  rw [Finset.card_map, Finset.mem_map_equiv] at hB2
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, hB2⟩)

theorem Dset_map {n K s f t r : ℕ} {S : Finset (Finset (Fin n))} (e : Fin n ≃ Fin n)
    (hS : Dset K s f t r S) : Dset K s f t r (S.image (Finset.map e.toEmbedding)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨A', hA', hc, hx⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.mem_map_equiv] at hx
    rw [Finset.card_map] at hc
    exact (filt_map_le e x).trans (hS.1 _ ⟨A, hA, hc, hx⟩)
  · intro A' hA' hc
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.card_map] at hc
    refine le_trans (Finset.card_le_card (t := (S.filter fun a => a.card = 3 ∧ Disjoint a A).image
      (Finset.map e.toEmbedding)) ?_) (Finset.card_image_le.trans (hS.2.1 A hA hc))
    intro B hB
    obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB1
    rw [Finset.card_map, Finset.disjoint_map] at hB2
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, hB2⟩)
  · intro A' hA' hc
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.card_map] at hc
    refine le_trans (Finset.card_le_card (t := (A.filter fun x =>
      r ≤ (S.filter fun a => a.card = 3 ∧ x ∈ a).card).map e.toEmbedding) ?_)
      ((Finset.card_map _).trans_le (hS.2.2 A hA hc))
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    rw [Finset.mem_map_equiv] at hy1 ⊢
    exact Finset.mem_filter.mpr ⟨hy1, le_trans hy2 (filt_map_le e y)⟩

theorem length_filter {n : ℕ} {L : List ℕ} (nd : L.Nodup) (bound : ∀ u ∈ L, u < 2^n)
    (p : ℕ → Bool) (P : Finset (Fin n) → Prop) [DecidablePred P]
    (hp : ∀ a ∈ L, p a = true ↔ P (E19Mask.decode n a)) :
    (L.filter p).length = ((L.toFinset.image (E19Mask.decode n)).filter P).card := by
  classical
  have eq : (L.toFinset.image (E19Mask.decode n)).filter P =
      (L.filter p).toFinset.image (E19Mask.decode n) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hP⟩
      exact ⟨a, ⟨ha, (hp a ha).mpr hP⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hpa⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, (hp a ha).mp hpa⟩
  rw [eq, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (nd.filter p)]
  intro a ha b hb h
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ha hb
  rw [← E19Mask.encode_decode (bound a ha.1), ← E19Mask.encode_decode (bound b hb.1), h]

theorem disj_enc {n : ℕ} (U V : Finset (Fin n)) :
    ((E19Mask.encode U &&& E19Mask.encode V) == 0) = true ↔ Disjoint U V := by
  rw [beq_iff_eq, ← E19Mask.encode_inter, E19Mask.encode_eq_zero,
    Finset.disjoint_iff_inter_eq_empty]

theorem length_range_filter {n : ℕ} (A : Finset (Fin n)) (pb : ℕ → Bool) (q : Fin n → Prop)
    [DecidablePred q] (hq : ∀ x : Fin n, pb x.val = true ↔ q x) :
    ((List.range n).filter fun x => (E19Mask.encode A).testBit x && pb x).length =
      (A.filter q).card := by
  classical
  have nd : ((List.range n).filter fun x => (E19Mask.encode A).testBit x && pb x).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup nd, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext y
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    Finset.mem_map, Finset.mem_filter, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hy, hA, hp⟩
    refine ⟨⟨y, hy⟩, ⟨?_, ?_⟩, rfl⟩
    · exact (E19Mask.testBit_encode A ⟨y, hy⟩).mp hA
    · exact (hq ⟨y, hy⟩).mp hp
  · rintro ⟨x, ⟨hxA, hqx⟩, rfl⟩
    exact ⟨x.isLt, (E19Mask.testBit_encode A x).mpr hxA, (hq x).mpr hqx⟩

theorem okD_of_Dset {n K s f t r : ℕ} (hK : 1 ≤ K) {L : List ℕ} (nd : L.Nodup)
    (bound : ∀ u ∈ L, u < 2^n)
    (hD : Dset K s f t r (L.toFinset.image (E19Mask.decode n))) : okD n K s f t r L = true := by
  classical
  have dec (a) (ha : a ∈ L) : E19Mask.encode (E19Mask.decode n a) = a :=
    E19Mask.encode_decode (bound a ha)
  have cd (k) (hk : 1 ≤ k) (u) (hu : u ∈ L) : isIn k k u = true ↔ (E19Mask.decode n u).card = k := by
    rw [isIn_iff hk, ← E19Mask.count_encode, dec u hu]
    omega
  have h1 : badS n K s L = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [badS, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at h
    obtain ⟨x, hxn, ⟨a, ha, hka, hxa⟩, hlt⟩ := h
    let xf : Fin n := ⟨x, hxn⟩
    have tb (u) : u.testBit x = true ↔ xf ∈ E19Mask.decode n u := by
      simp [E19Mask.decode, xf]
    have len := length_filter nd bound (fun a => isIn 3 3 a && a.testBit x)
      (fun A => A.card = 3 ∧ xf ∈ A)
      (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, tb u])
    have := hD.1 xf ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha),
      (cd K hK a ha).mp hka, (tb a).mp hxa⟩
    omega
  have h2 : badF K f L = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [badF, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨A, hA, hkA, hlt⟩ := h
    have dj (u) (hu : u ∈ L) : ((u &&& A) == 0) = true ↔
        Disjoint (E19Mask.decode n u) (E19Mask.decode n A) := by
      have := disj_enc (E19Mask.decode n u) (E19Mask.decode n A)
      rwa [dec u hu, dec A hA] at this
    have len := length_filter nd bound (fun a => isIn 3 3 a && (a &&& A) == 0)
      (fun B => B.card = 3 ∧ Disjoint B (E19Mask.decode n A))
      (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, dj u hu])
    have := hD.2.1 _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hA)) ((cd K hK A hA).mp hkA)
    omega
  have h3 : badT n K t r L = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [badT, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨A, hA, hkA, hlt⟩ := h
    have tb (u) (x : Fin n) : u.testBit x.val = true ↔ x ∈ E19Mask.decode n u := by
      simp [E19Mask.decode]
    have cnt (x : Fin n) : (L.filter fun a => isIn 3 3 a && a.testBit x.val).length =
        ((L.toFinset.image (E19Mask.decode n)).filter fun a => a.card = 3 ∧ x ∈ a).card :=
      length_filter nd bound _ _ (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, tb u x])
    have len := length_range_filter (E19Mask.decode n A)
      (fun x => decide (r ≤ (L.filter fun a => isIn 3 3 a && a.testBit x).length))
      (fun x => r ≤ ((L.toFinset.image (E19Mask.decode n)).filter fun a => a.card = 3 ∧ x ∈ a).card)
      (fun x => by rw [decide_eq_true_eq, cnt x])
    rw [dec A hA] at len
    have := hD.2.2 _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hA)) ((cd K hK A hA).mp hkA)
    omega
  simp [okD, h1, h2, h3]

theorem tree_stepD {n K M s f t r : ℕ} {T : Tree} (hK : 1 ≤ K)
    (hall : T.all (rowD n K M s f t r T) = true) (i : InTree T) (B : Finset (Fin n))
    (s3 : 3 ≤ B.card) (sM : B.card ≤ M)
    (linear : ∀ U ∈ state n i.val, (B ∩ U).card ≤ 1)
    (hD : Dset K s f t r (insert B (state n i.val))) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = (insert B (state n i.val)).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowD, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd,hb⟩,keys,valid⟩,_⟩ := q
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have fitsB := fits_of_linear bound B linear
  have notin : E19Mask.encode B ∉ row.blocks := by
    intro h
    have hm : B ∈ state n row := by
      have := Finset.mem_image_of_mem (E19Mask.decode n) (List.mem_toFinset.mpr h)
      rwa [E19Mask.decode_encode] at this
    have := linear B hm
    rw [Finset.inter_self] at this
    omega
  have nd' : (E19Mask.encode B :: row.blocks).Nodup :=
    List.nodup_cons.mpr ⟨notin, of_decide_eq_true nd⟩
  have bound' : ∀ u ∈ E19Mask.encode B :: row.blocks, u < 2^n := fun u hu =>
    (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt B) (bound u)
  have hst : (E19Mask.encode B :: row.blocks).toFinset.image (E19Mask.decode n) =
      insert B (state n row) := by
    simp [state, E19Mask.decode_encode, Finset.image_insert]
  have okB : okD n K s f t r (E19Mask.encode B :: row.blocks) = true :=
    okD_of_Dset hK nd' bound' (by rw [hst]; exact hD)
  have cand : E19Mask.encode B ∈ candsD n K M s f t r row.blocks := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) fitsB, ?_⟩
    rw [Bool.and_eq_true, isIn_iff (by norm_num), E19Mask.count_encode]
    exact ⟨⟨s3, sM⟩, okB⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  obtain ⟨d,e,hd⟩ := entry_sound bound' check
  refine ⟨d,e,?_⟩
  rw [hd, hst]

/-- Adding lines of size `3..M` that keep `D`, from a reached family. -/
theorem reaches_fromD {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (M K s f t r : ℕ)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → B.card ≤ M →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) → Dset K s f t r (insert B (states i)) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (Fall : Finset (Finset (Fin n))) (hD : Dset K s f t r Fall)
    (F0 : Finset (Finset (Fin n)))
    (base : ∃ (i : ι) (e : Fin n ≃ Fin n), states i = F0.image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n))) (disj : ∀ B ∈ J, B ∉ F0) (sub : F0 ∪ J ⊆ Fall)
    (large : ∀ B ∈ J, 3 ≤ B.card) (small : ∀ B ∈ J, B.card ≤ M)
    (linear : ∀ A ∈ F0 ∪ J, ∀ B ∈ F0 ∪ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = (F0 ∪ J).image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using base
  | @insert B J hBJ ih =>
    have sub' : F0 ∪ J ⊆ F0 ∪ insert B J :=
      Finset.union_subset_union (subset_refl _) (Finset.subset_insert _ _)
    obtain ⟨i,e,hi⟩ := ih (fun U hU => disj U (Finset.mem_insert_of_mem hU))
      (sub'.trans sub)
      (fun U hU => large U (Finset.mem_insert_of_mem hU))
      (fun U hU => small U (Finset.mem_insert_of_mem hU))
      (fun U hU V hV => linear U (sub' hU) V (sub' hV))
    have memB : B ∈ F0 ∪ insert B J := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have smallB : (B.map e.toEmbedding).card ≤ M := by
      simpa using small B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      refine linear B memB V (sub' hV) ?_
      intro hBV
      rw [← hBV] at hV
      rcases Finset.mem_union.mp hV with h|h
      · exact disj B (Finset.mem_insert_self _ _) h
      · exact hBJ h
    have dB : Dset K s f t r (insert (B.map e.toEmbedding) (states i)) := by
      rw [hi, ← Finset.image_insert]
      apply Dset_map
      apply Dset_mono _ hD
      intro A hA
      apply sub
      rcases Finset.mem_insert.mp hA with rfl|h
      · exact memB
      · exact sub' h
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) sizeB smallB fits dB
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.union_insert]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/- Prefix rows: witness lines added first, in role order. Role 0 is the `K`-line. -/

/-- Witness kinds (role 0 is the `K`-line `k`): `4` a 4-point line; otherwise a 3-point line which
`0` meets `k` in one point, `2` misses `k`, `3` meets `k` in one point lying on no earlier 3-point
witness line, and `10 + r` meets `k` where the line of role `r` does. -/
def pred (code : ℕ) (bl : List ℕ) (c : ℕ) : Bool :=
  match bl with
  | [] => false
  | k :: rest =>
    if code = 4 then isIn 4 4 c
    else isIn 3 3 c &&
      (if code = 0 then isIn 1 1 (c &&& k)
       else if code = 2 then (c &&& k) == 0
       else if code = 3 then isIn 1 1 (c &&& k) &&
         rest.all (fun w => !isIn 3 3 w || ((c &&& k) &&& w) == 0)
       else match (k :: rest)[code - 10]? with
         | some w => (c &&& k) == (w &&& k)
         | none => false)

def spred {n : ℕ} (code : ℕ) (Ws : List (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  match Ws with
  | [] => False
  | K :: rest =>
    if code = 4 then B.card = 4
    else B.card = 3 ∧
      (if code = 0 then (B ∩ K).card = 1
       else if code = 2 then Disjoint B K
       else if code = 3 then (B ∩ K).card = 1 ∧ ∀ W ∈ rest, W.card = 3 → Disjoint (B ∩ K) W
       else match (K :: rest)[code - 10]? with
         | some W => B ∩ K = W ∩ K
         | none => False)

theorem pred_of_spred {n : ℕ} (e : Fin n ≃ Fin n) (code : ℕ) (Ws : List (Finset (Fin n)))
    (B : Finset (Fin n)) (h : spred code Ws B) :
    pred code (Ws.map fun A => E19Mask.encode (A.map e.toEmbedding))
      (E19Mask.encode (B.map e.toEmbedding)) = true := by
  have c3 : ∀ k : ℕ, 1 ≤ k → (isIn k k (E19Mask.encode (B.map e.toEmbedding)) = true ↔ B.card = k) :=
    fun k hk => by rw [isIn_iff hk, E19Mask.count_encode, Finset.card_map]; omega
  have one (K : Finset (Fin n)) : isIn 1 1 (E19Mask.encode (B.map e.toEmbedding) &&&
      E19Mask.encode (K.map e.toEmbedding)) = true ↔ (B ∩ K).card = 1 := by
    rw [← E19Mask.encode_inter, isIn_iff (le_refl 1), E19Mask.count_encode,
      ← Finset.map_inter, Finset.card_map]
    omega
  match Ws, h with
  | [], h => exact h.elim
  | K :: rest, h =>
    simp only [List.map_cons, pred]
    simp only [spred] at h
    by_cases h4 : code = 4
    · rw [if_pos h4] at h ⊢
      exact (c3 4 (by norm_num)).mpr h
    rw [if_neg h4] at h ⊢
    obtain ⟨hc, h⟩ := h
    rw [Bool.and_eq_true]
    refine ⟨(c3 3 (by norm_num)).mpr hc, ?_⟩
    by_cases h0 : code = 0
    · rw [if_pos h0] at h ⊢
      exact (one K).mpr h
    rw [if_neg h0] at h ⊢
    by_cases h2 : code = 2
    · rw [if_pos h2] at h ⊢
      rw [disj_enc, Finset.disjoint_map]
      exact h
    rw [if_neg h2] at h ⊢
    by_cases h3 : code = 3
    · rw [if_pos h3] at h ⊢
      rw [Bool.and_eq_true, one K, List.all_eq_true]
      refine ⟨h.1, ?_⟩
      intro w hw
      obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hw
      rw [Bool.or_eq_true, Bool.not_eq_true']
      by_cases hW3 : W.card = 3
      · right
        rw [← E19Mask.encode_inter, disj_enc, ← Finset.map_inter, Finset.disjoint_map]
        exact h.2 W hW hW3
      · left
        rw [Bool.eq_false_iff]
        intro hi
        rw [isIn_iff (by norm_num), E19Mask.count_encode, Finset.card_map] at hi
        omega
    rw [if_neg h3] at h ⊢
    rw [show (E19Mask.encode (K.map e.toEmbedding) ::
        List.map (fun A => E19Mask.encode (A.map e.toEmbedding)) rest) =
        (K :: rest).map (fun A => E19Mask.encode (A.map e.toEmbedding)) from rfl,
      List.getElem?_map]
    revert h
    cases (K :: rest)[code - 10]? with
    | none => intro h; exact h.elim
    | some W =>
      intro h
      simp only [Option.map_some]
      rw [beq_iff_eq, ← E19Mask.encode_inter, ← E19Mask.encode_inter, ← Finset.map_inter,
        ← Finset.map_inter, h]

def precands (n M code : ℕ) (bl : List ℕ) : List ℕ :=
  (gen bl n 0).filter (fun c => isIn 3 M c && pred code bl c)

def preEntry (n : ℕ) (pre : List Row) (bl : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match pre[t.2.1]? with
  | none => false
  | some dst => permFull n t.2.2 &&
      (bl ++ [t.1]).map (E19Mask.permuteFast n (pos t.2.2)) == dst.blocks

def preQ (n M P : ℕ) (codes : List ℕ) (pre : List Row) (T : Tree) (row : Row) : Bool :=
  (row.blocks.all (· < (1 <<< n)) &&
    row.extensions.map Prod.fst ==
      precands n M (codes.getD (row.blocks.length - 1) 0) row.blocks) &&
    row.extensions.all (fun t => if row.blocks.length < P then preEntry n pre row.blocks t
      else entryQ n T row.blocks t)

def startP (n K : ℕ) (pre : List Row) (ext : List (ℕ × ℕ × ℕ)) : Bool :=
  ext.map Prod.fst == (gen [] n 0).filter (isIn K K) && ext.all (preEntry n pre [])

theorem preEntry_sound {n : ℕ} {pre : List Row} {bl : List ℕ} {c j w : ℕ}
    (h : preEntry n pre bl (c,j,w) = true) :
    ∃ dst ∈ pre, ∃ e : Fin n ≃ Fin n,
      dst.blocks = (bl ++ [c]).map (E19Mask.permuteFast n (pos w)) ∧
      ∀ i : Fin n, pos w i.val = (e i).val := by
  unfold preEntry at h
  split at h
  · contradiction
  · rename_i dst hd
    obtain ⟨pw, heq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e, hpos⟩ := witness_full pw
    exact ⟨dst, List.mem_of_getElem? hd, e, (beq_iff_eq.mp heq).symm, hpos⟩

theorem perm_enc {n w : ℕ} {e : Fin n ≃ Fin n} (hpos : ∀ i : Fin n, pos w i.val = (e i).val)
    (A : Finset (Fin n)) :
    E19Mask.permuteFast n (pos w) (E19Mask.encode A) = E19Mask.encode (A.map e.toEmbedding) := by
  rw [E19Mask.permuteFast_eq, E19Mask.encode_map A e (pos w) hpos]

theorem pre_start {n K : ℕ} {pre : List Row} {ext : List (ℕ × ℕ × ℕ)} (hK : 1 ≤ K)
    (h : startP n K pre ext = true) (B : Finset (Fin n)) (hB : B.card = K) :
    ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      row.blocks = [B].map fun A => E19Mask.encode (A.map e.toEmbedding) := by
  classical
  obtain ⟨keys,valid⟩ := Bool.and_eq_true_iff.mp h
  have cand : E19Mask.encode B ∈ (gen [] n 0).filter (isIn K K) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) (by simp [quickFits]), ?_⟩
    rw [isIn_iff hK, E19Mask.count_encode, hB]
    exact ⟨le_refl K, le_refl K⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  obtain ⟨dst, hdst, e, hd, hpos⟩ := preEntry_sound check
  refine ⟨dst, hdst, e, ?_⟩
  rw [hd]
  simp [perm_enc hpos]

theorem pre_step {n M P : ℕ} {codes : List ℕ} {pre : List Row} {T : Tree}
    (hall : pre.all (preQ n M P codes pre T) = true) (row : Row) (hrow : row ∈ pre)
    (Ws : List (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hbl : row.blocks = Ws.map fun A => E19Mask.encode (A.map e.toEmbedding))
    (B : Finset (Fin n)) (s3 : 3 ≤ B.card) (sM : B.card ≤ M)
    (linear : ∀ U ∈ Ws, (B ∩ U).card ≤ 1)
    (hp : spred (codes.getD (Ws.length - 1) 0) Ws B) :
    (Ws.length < P → ∃ row' ∈ pre, ∃ e' : Fin n ≃ Fin n,
      row'.blocks = (Ws ++ [B]).map fun A => E19Mask.encode (A.map e'.toEmbedding)) ∧
    (P ≤ Ws.length → ∃ (d : InTree T) (e' : Fin n ≃ Fin n),
      state n d.val = (Ws ++ [B]).toFinset.image (Finset.map e'.toEmbedding)) := by
  classical
  have q := List.all_eq_true.mp hall row hrow
  simp only [preQ, Bool.and_eq_true] at q
  obtain ⟨⟨hb,keys⟩,valid⟩ := q
  have hlen : row.blocks.length = Ws.length := by rw [hbl, List.length_map]
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have lin' : ∀ U ∈ row.blocks.toFinset.image (E19Mask.decode n),
      (B.map e.toEmbedding ∩ U).card ≤ 1 := by
    intro U hU
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hU
    rw [List.mem_toFinset, hbl, List.mem_map] at hu
    obtain ⟨A, hA, rfl⟩ := hu
    rw [E19Mask.decode_encode, ← Finset.map_inter, Finset.card_map]
    exact linear A hA
  have fitsB := fits_of_linear bound (B.map e.toEmbedding) lin'
  have cand : E19Mask.encode (B.map e.toEmbedding) ∈
      precands n M (codes.getD (row.blocks.length - 1) 0) row.blocks := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt _) fitsB, ?_⟩
    rw [Bool.and_eq_true, isIn_iff (by norm_num), E19Mask.count_encode, Finset.card_map, hlen]
    refine ⟨⟨s3, sM⟩, ?_⟩
    rw [hbl]
    exact pred_of_spred e _ Ws B hp
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨c,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change c = E19Mask.encode (B.map e.toEmbedding) at eq
  subst c
  have check := List.all_eq_true.mp valid _ he
  constructor
  · intro hP
    rw [if_pos (hlen ▸ hP)] at check
    obtain ⟨dst, hdst, e2, hd, hpos⟩ := preEntry_sound check
    refine ⟨dst, hdst, e.trans e2, ?_⟩
    rw [hd, hbl]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
      perm_enc hpos, Finset.map_map]
    rfl
  · intro hP
    rw [if_neg (by omega)] at check
    have bound' : ∀ u ∈ E19Mask.encode (B.map e.toEmbedding) :: row.blocks, u < 2^n :=
      fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt _) (bound u)
    obtain ⟨d, e2, hd⟩ := entry_sound bound' check
    have hset : (E19Mask.encode (B.map e.toEmbedding) :: row.blocks).toFinset.image
        (E19Mask.decode n) = (Ws ++ [B]).toFinset.image (Finset.map e.toEmbedding) := by
      rw [hbl]
      ext X
      simp only [Finset.mem_image, List.mem_toFinset, List.mem_cons, List.mem_map,
        List.mem_append, List.mem_nil_iff, or_false]
      constructor
      · rintro ⟨a, (rfl | ⟨A, hA, rfl⟩), rfl⟩
        · exact ⟨B, Or.inr rfl, (E19Mask.decode_encode _).symm⟩
        · exact ⟨A, Or.inl hA, (E19Mask.decode_encode _).symm⟩
      · rintro ⟨A, (hA | rfl), rfl⟩
        · exact ⟨_, Or.inr ⟨A, hA, rfl⟩, E19Mask.decode_encode _⟩
        · exact ⟨_, Or.inl rfl, E19Mask.decode_encode _⟩
    refine ⟨d, e.trans e2, ?_⟩
    rw [hd, hset, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

theorem not_mem_take {α : Type*} {ws : List α} (nd : ws.Nodup) (k : ℕ) (hk : k < ws.length) :
    ws[k] ∉ ws.take k := by
  intro h
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_take] at he
  have hi' : i < k := by simp at hi; omega
  have := (nd.getElem_inj_iff (i := i) (j := k) (hi := by omega) (hj := hk)).mp he
  omega

theorem take_succ_eq {α : Type*} (ws : List α) (k : ℕ) (hk : k < ws.length) :
    ws.take k ++ [ws[k]] = ws.take (k+1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rfl

/-- Following the witness chain from the start line `b`. -/
theorem pre_chain {n K M P : ℕ} {codes : List ℕ} {pre : List Row} {T : Tree}
    {ext : List (ℕ × ℕ × ℕ)}
    (hK : 1 ≤ K) (hall : pre.all (preQ n M P codes pre T) = true)
    (hstart : startP n K pre ext = true)
    (b : Finset (Fin n)) (hb : b.card = K) (ws : List (Finset (Fin n)))
    (hlen : ws.length = P) (hP : 1 ≤ P)
    (size : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M)
    (linear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, (ws[k] ∩ U).card ≤ 1)
    (hp : ∀ k (hk : k < ws.length), spred (codes.getD k 0) (b :: ws.take k) ws[k]) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = (b :: ws).toFinset.image (Finset.map e.toEmbedding) := by
  have claim : ∀ k, k < P → ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      row.blocks = (b :: ws.take k).map fun A => E19Mask.encode (A.map e.toEmbedding) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using pre_start hK hstart b hb
    | succ k ih =>
      intro hk
      obtain ⟨row, hrow, e, hbl⟩ := ih (by omega)
      have hk' : k < ws.length := by omega
      have l1 : (b :: ws.take k).length - 1 = k := by simp; omega
      have := (pre_step hall row hrow (b :: ws.take k) e hbl ws[k]
        (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (linear k hk')
        (by rw [l1]; exact hp k hk')).1 (by simp; omega)
      obtain ⟨row', hrow', e', hb'⟩ := this
      refine ⟨row', hrow', e', ?_⟩
      rw [hb', List.cons_append, take_succ_eq ws k hk']
  obtain ⟨row, hrow, e, hbl⟩ := claim (P-1) (by omega)
  have hk' : P - 1 < ws.length := by omega
  have l1 : (b :: ws.take (P-1)).length - 1 = P - 1 := by simp; omega
  have := (pre_step hall row hrow (b :: ws.take (P-1)) e hbl ws[P-1]
    (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (linear _ hk')
    (by rw [l1]; exact hp _ hk')).2 (by simp; omega)
  obtain ⟨d, e', hd⟩ := this
  refine ⟨d, e', ?_⟩
  rw [hd, List.cons_append, take_succ_eq ws _ hk', show P - 1 + 1 = ws.length by omega,
    List.take_length]

theorem colored_of {n K M s f t r : ℕ} (hn : 0 < n) {T : Tree}
    (hall : T.all (rowD n K M s f t r T) = true) (i : InTree T) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      E19Catalog.eligible (state n i.val) A → E19Catalog.eligible (state n i.val) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowD, Bool.and_eq_true] at q
  obtain ⟨⟨⟨_,hb⟩,_⟩,hc⟩ := q
  refine row_colored hn row ?_ (quickColor_eq n row ▸ hc)
  simpa [bounded, Nat.shiftLeft_eq] using hb

/-- Final assembly, from a reached state `F0` (the start line and the witness lines). -/
theorem finish {n K M s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {T : Tree}
    (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n))
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card))
    (F0 : Finset (Finset (Fin n))) (hbF : b ∈ F0) (F0H : F0 ⊆ H.filter fun A => 3 ≤ A.card)
    (base : ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = F0.image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let F := H.filter fun A => 3 ≤ A.card
  have reached := reaches_fromD (fun d : InTree T => state n d.val) M K s f t r
    (fun i B s3 sM lin hDi => tree_stepD hK hall i B s3 sM lin hDi) F hD F0 base (F \ F0)
    (fun B hB => (Finset.mem_sdiff.mp hB).2)
    (Finset.union_subset F0H Finset.sdiff_subset)
    (fun B hB => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB).1).2)
    (fun B hB => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hB
      obtain ⟨h1, h3⟩ := Finset.mem_filter.mp h1
      exact rest B h1 (fun h => h2 (h ▸ hbF)) h3)
    (fun A hA B hB => by
      rw [Finset.union_sdiff_of_subset F0H] at hA hB
      exact linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
  rw [Finset.union_sdiff_of_subset F0H] at reached
  exact E19Catalog.color_of_reached (fun d : InTree T => state n d.val)
    (colored_of hn hall) H size linear reached

/-- A leaf with a witness chain `ws` after the start line `b`. -/
theorem solveW {n K M P s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row}
    {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hpre : pre.all (preQ n M P codes pre T) = true) (hstart : startP n K pre ext = true)
    (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card))
    (ws : List (Finset (Fin n))) (hlen : ws.length = P) (hP : 1 ≤ P)
    (wsH : ∀ B ∈ ws, B ∈ H) (wsnd : (b :: ws).Nodup) (ws3 : ∀ B ∈ ws, 3 ≤ B.card)
    (hp : ∀ k (hk : k < ws.length), spred (codes.getD k 0) (b :: ws.take k) ws[k]) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have bnot : b ∉ ws := (List.nodup_cons.mp wsnd).1
  have wnd : ws.Nodup := (List.nodup_cons.mp wsnd).2
  have base := pre_chain hK hpre hstart b hb ws hlen hP
    (fun B hB => ⟨ws3 B hB, rest B (wsH B hB) (fun h => bnot (h ▸ hB)) (ws3 B hB)⟩)
    (fun k hk U hU => by
      have mk := List.getElem_mem hk
      rcases List.mem_cons.mp hU with rfl | hU
      · exact linear _ (wsH _ mk) _ hbH (fun h => bnot (h ▸ mk))
      · exact linear _ (wsH _ mk) _ (wsH _ (List.mem_of_mem_take hU))
          (fun h => not_mem_take wnd k hk (h ▸ hU)))
    hp
  refine finish hn hK hall H size linear b rest hD (b :: ws).toFinset
    (List.mem_toFinset.mpr (List.mem_cons_self ..)) ?_ base
  intro A hA
  rcases List.mem_cons.mp (List.mem_toFinset.mp hA) with rfl | hA
  · exact Finset.mem_filter.mpr ⟨hbH, by omega⟩
  · exact Finset.mem_filter.mpr ⟨wsH A hA, ws3 A hA⟩

/-- A leaf without witness lines. -/
theorem solveD {n K M s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hstart : startQ n K T ext = true) (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  refine finish hn hK hall H size linear b rest hD {b} (Finset.mem_singleton_self _) ?_
    (tree_start hK hstart b hb)
  intro A hA
  rw [Finset.mem_singleton.mp hA]
  exact Finset.mem_filter.mpr ⟨hbH, by omega⟩

theorem card_le_big {n : ℕ} (hn : n ≤ 12) (S : Finset (Finset (Fin n))) : S.card ≤ 4096 := by
  have h1 := Finset.card_le_univ S
  rw [Fintype.card_finset, Fintype.card_fin] at h1
  have h2 : 2 ^ n ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hn
  omega

/-- The downward part of a leaf class, from bounds on the counts in a family with one `K`-line. -/
theorem Dset_of {n K s f t r : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (only : ∀ A ∈ L, 3 ≤ A.card → A.card = K → A = b)
    (hs : ∀ x ∈ b, ∀ S : Finset (Finset (Fin n)), (∀ a ∈ S, a ∈ L ∧ x ∈ a ∧ a.card = 3) →
      S.card ≤ s)
    (hf : ∀ S : Finset (Finset (Fin n)), (∀ a ∈ S, a ∈ L ∧ Disjoint a b ∧ a.card = 3) →
      S.card ≤ f)
    (ht : ∀ T : Finset (Fin n), (∀ x ∈ T, x ∈ b ∧ ∃ S : Finset (Finset (Fin n)), r ≤ S.card ∧
      ∀ a ∈ S, a ∈ L ∧ x ∈ a ∧ a.card = 3) → T.card ≤ t) :
    Dset K s f t r (L.filter fun A => 3 ≤ A.card) := by
  classical
  refine ⟨fun x ⟨A, hA, hc, hx⟩ => ?_, fun A hA hc => ?_, fun A hA hc => ?_⟩
  · obtain ⟨hAL, h3⟩ := Finset.mem_filter.mp hA
    have := only A hAL h3 hc
    subst this
    refine hs x hx _ fun a ha => ?_
    obtain ⟨haF, hc3, hxa⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_filter.mp haF).1, hxa, hc3⟩
  · obtain ⟨hAL, h3⟩ := Finset.mem_filter.mp hA
    have := only A hAL h3 hc
    subst this
    refine hf _ fun a ha => ?_
    obtain ⟨haF, hc3, hda⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_filter.mp haF).1, hda, hc3⟩
  · obtain ⟨hAL, h3⟩ := Finset.mem_filter.mp hA
    have := only A hAL h3 hc
    subst this
    refine ht _ fun x hx => ?_
    obtain ⟨hxb, h2⟩ := Finset.mem_filter.mp hx
    refine ⟨hxb, _, h2, fun a ha => ?_⟩
    obtain ⟨haF, hc3, hxa⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_filter.mp haF).1, hxa, hc3⟩

theorem card_le_n {n : ℕ} (hn : n ≤ 4096) (T : Finset (Fin n)) : T.card ≤ 4096 :=
  (Finset.card_le_univ T).trans (by rw [Fintype.card_fin]; exact hn)

/- Phase rows: witness states kept up to relabeling (compared as sets), with witness kinds that
do not depend on the labels. -/

def cnt3 (L : List ℕ) (x : ℕ) : ℕ := (L.filter fun a => isIn 3 3 a && a.testBit x).length

/-- Witness kinds on masks: `4` a 4-point line; `2` a 3-point line missing a `K`-line; `20 + c`
a 3-point line through a point of a `K`-line that is on exactly `c` 3-point lines. -/
def wantB (n K code : ℕ) (bl : List ℕ) (c : ℕ) : Bool :=
  if code = 4 then isIn 4 4 c
  else isIn 3 3 c &&
    (if code = 2 then bl.any fun A => isIn K K A && (c &&& A) == 0
     else bl.any fun A => isIn K K A && (List.range n).any fun x =>
       A.testBit x && c.testBit x && cnt3 bl x == code - 20)

def wantS {n : ℕ} (K code : ℕ) (S : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  if code = 4 then B.card = 4
  else B.card = 3 ∧
    (if code = 2 then ∃ A ∈ S, A.card = K ∧ Disjoint B A
     else ∃ A ∈ S, A.card = K ∧ ∃ x ∈ A, x ∈ B ∧
       (S.filter fun a => a.card = 3 ∧ x ∈ a).card = code - 20)

theorem filt_map_eq {n : ℕ} (S : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n) (x : Fin n) :
    ((S.image (Finset.map e.toEmbedding)).filter fun a => a.card = 3 ∧ e x ∈ a).card =
      (S.filter fun a => a.card = 3 ∧ x ∈ a).card := by
  classical
  have eq : (S.image (Finset.map e.toEmbedding)).filter (fun a => a.card = 3 ∧ e x ∈ a) =
      (S.filter fun a => a.card = 3 ∧ x ∈ a).image (Finset.map e.toEmbedding) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hc, hx⟩
      rw [Finset.card_map] at hc
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hx
      exact ⟨a, ⟨ha, hc, hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hc, hx⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, by rw [Finset.card_map]; exact hc, ?_⟩
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
      exact hx
  rw [eq, Finset.card_image_of_injective _ (Finset.map_injective _)]

theorem wantS_map {n K code : ℕ} {S : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (e : Fin n ≃ Fin n) (h : wantS K code S B) :
    wantS K code (S.image (Finset.map e.toEmbedding)) (B.map e.toEmbedding) := by
  unfold wantS at h ⊢
  by_cases h4 : code = 4
  · rw [if_pos h4] at h ⊢
    rw [Finset.card_map]; exact h
  rw [if_neg h4] at h ⊢
  obtain ⟨hc, h⟩ := h
  refine ⟨by rw [Finset.card_map]; exact hc, ?_⟩
  by_cases h2 : code = 2
  · rw [if_pos h2] at h ⊢
    obtain ⟨A, hA, cA, dA⟩ := h
    exact ⟨A.map e.toEmbedding, Finset.mem_image_of_mem _ hA, by rw [Finset.card_map]; exact cA,
      by rw [Finset.disjoint_map]; exact dA⟩
  rw [if_neg h2] at h ⊢
  obtain ⟨A, hA, cA, x, hxA, hxB, hcnt⟩ := h
  refine ⟨A.map e.toEmbedding, Finset.mem_image_of_mem _ hA, by rw [Finset.card_map]; exact cA,
    e x, Finset.mem_map_of_mem _ hxA, Finset.mem_map_of_mem _ hxB, ?_⟩
  rw [filt_map_eq]; exact hcnt

theorem wantB_of_wantS {n K code : ℕ} (hK : 1 ≤ K) {L : List ℕ} (nd : L.Nodup)
    (bound : ∀ u ∈ L, u < 2^n) (B : Finset (Fin n))
    (h : wantS K code (L.toFinset.image (E19Mask.decode n)) B) :
    wantB n K code L (E19Mask.encode B) = true := by
  classical
  have dec (a) (ha : a ∈ L) : E19Mask.encode (E19Mask.decode n a) = a :=
    E19Mask.encode_decode (bound a ha)
  have cd (k) (hk : 1 ≤ k) (u) (hu : u ∈ L) : isIn k k u = true ↔ (E19Mask.decode n u).card = k := by
    rw [isIn_iff hk, ← E19Mask.count_encode, dec u hu]
    omega
  have cB (k) (hk : 1 ≤ k) : isIn k k (E19Mask.encode B) = true ↔ B.card = k := by
    rw [isIn_iff hk, E19Mask.count_encode]; omega
  unfold wantS at h
  unfold wantB
  by_cases h4 : code = 4
  · rw [if_pos h4] at h ⊢
    exact (cB 4 (by norm_num)).mpr h
  rw [if_neg h4] at h ⊢
  obtain ⟨hc, h⟩ := h
  rw [Bool.and_eq_true]
  refine ⟨(cB 3 (by norm_num)).mpr hc, ?_⟩
  by_cases h2 : code = 2
  · rw [if_pos h2] at h ⊢
    obtain ⟨A', hA', cA, dA⟩ := h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA'
    have ha' := List.mem_toFinset.mp ha
    rw [List.any_eq_true]
    refine ⟨a, ha', ?_⟩
    rw [Bool.and_eq_true, cd K hK a ha']
    refine ⟨cA, ?_⟩
    have := disj_enc B (E19Mask.decode n a)
    rw [dec a ha'] at this
    exact this.mpr dA
  rw [if_neg h2] at h ⊢
  obtain ⟨A', hA', cA, x, hxA, hxB, hcnt⟩ := h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA'
  have ha' := List.mem_toFinset.mp ha
  rw [List.any_eq_true]
  refine ⟨a, ha', ?_⟩
  rw [Bool.and_eq_true, cd K hK a ha', List.any_eq_true]
  refine ⟨cA, x.val, List.mem_range.mpr x.isLt, ?_⟩
  have tb (u) : u.testBit x.val = true ↔ x ∈ E19Mask.decode n u := by
    simp [E19Mask.decode]
  have len := length_filter nd bound (fun a => isIn 3 3 a && a.testBit x.val)
    (fun A => A.card = 3 ∧ x ∈ A)
    (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, tb u])
  simp only [Bool.and_eq_true, beq_iff_eq, cnt3]
  refine ⟨⟨(tb a).mpr hxA, (E19Mask.testBit_encode B x).mpr hxB⟩, ?_⟩
  rw [len, hcnt]

def entryL (n : ℕ) (pre : List Row) (blocks : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match pre[t.2.1]? with
  | none => false
  | some dst => permFull n t.2.2 &&
      bits ((t.1 :: blocks).map (E19Mask.permuteFast n (pos t.2.2))) == bits dst.blocks

def phQ (n K M P : ℕ) (codes : List ℕ) (pre : List Row) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    row.extensions.map Prod.fst == (gen row.blocks n 0).filter (fun c => isIn 3 M c &&
      wantB n K (codes.getD (row.blocks.length - 1) 0) row.blocks c)) &&
    row.extensions.all (fun t => if row.blocks.length < P then entryL n pre row.blocks t
      else entryQ n T row.blocks t)

def startPh (n K : ℕ) (pre : List Row) (ext : List (ℕ × ℕ × ℕ)) : Bool :=
  ext.map Prod.fst == (gen [] n 0).filter (isIn K K) && ext.all (entryL n pre [])

theorem entryL_sound {n : ℕ} {pre : List Row} {blocks : List ℕ} {b j w : ℕ}
    (hb : ∀ u ∈ b :: blocks, u < 2^n) (h : entryL n pre blocks (b,j,w) = true) :
    ∃ dst ∈ pre, ∃ e : Fin n ≃ Fin n, state n dst =
      ((b :: blocks).toFinset.image (E19Mask.decode n)).image (Finset.map e.toEmbedding) := by
  classical
  unfold entryL at h
  split at h
  · contradiction
  · rename_i dst hd
    obtain ⟨pw,heq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,hpos⟩ := witness_full pw
    have same (m : ℕ) : m ∈ dst.blocks ↔ m ∈ (b :: blocks).map (E19Mask.permuteFast n (pos w)) := by
      rw [← testBit_bits, ← testBit_bits, beq_iff_eq.mp heq]
    refine ⟨dst, List.mem_of_getElem? hd, e, ?_⟩
    have decoder (u : ℕ) (hu : u ∈ b :: blocks) :
        E19Mask.decode n (E19Mask.permuteFast n (pos w) u) =
          (E19Mask.decode n u).map e.toEmbedding := by
      have eq := E19Mask.encode_map (E19Mask.decode n u) e (pos w) hpos
      rw [E19Mask.encode_decode (hb u hu)] at eq
      rw [E19Mask.permuteFast_eq, ← eq, E19Mask.decode_encode]
    change dst.blocks.toFinset.image (E19Mask.decode n) = _
    ext A
    constructor
    · rintro hA
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((same m).mp (List.mem_toFinset.mp hm))
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hu),(decoder u hu).symm⟩
    · intro hA
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := (same _).mpr (List.mem_map_of_mem hu')
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr member,decoder u hu'⟩

theorem ph_start {n K : ℕ} {pre : List Row} {ext : List (ℕ × ℕ × ℕ)} (hK : 1 ≤ K)
    (h : startPh n K pre ext = true) (B : Finset (Fin n)) (hB : B.card = K) :
    ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      state n row = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨keys,valid⟩ := Bool.and_eq_true_iff.mp h
  have cand : E19Mask.encode B ∈ (gen [] n 0).filter (isIn K K) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) (by simp [quickFits]), ?_⟩
    rw [isIn_iff hK, E19Mask.count_encode, hB]
    exact ⟨le_refl K, le_refl K⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  have hb' : ∀ u ∈ [E19Mask.encode B], u < 2^n := fun u hu =>
    (List.mem_singleton.mp hu) ▸ E19Mask.encode_lt B
  obtain ⟨d,hd,e,hde⟩ := entryL_sound hb' check
  refine ⟨d,hd,e,?_⟩
  rw [hde]
  congr 1
  simp [E19Mask.decode_encode]

theorem ph_step {n K M P : ℕ} (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row} {T : Tree}
    (hall : pre.all (phQ n K M P codes pre T) = true) (row : Row) (hrow : row ∈ pre)
    (W : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hst : state n row = W.image (Finset.map e.toEmbedding))
    (B : Finset (Fin n)) (s3 : 3 ≤ B.card) (sM : B.card ≤ M) (hBW : B ∉ W)
    (linear : ∀ U ∈ W, (B ∩ U).card ≤ 1)
    (hp : wantS K (codes.getD (W.card - 1) 0) W B) :
    (W.card < P → ∃ row' ∈ pre, ∃ e' : Fin n ≃ Fin n,
      state n row' = (insert B W).image (Finset.map e'.toEmbedding)) ∧
    (P ≤ W.card → ∃ (d : InTree T) (e' : Fin n ≃ Fin n),
      state n d.val = (insert B W).image (Finset.map e'.toEmbedding)) := by
  classical
  have q := List.all_eq_true.mp hall row hrow
  simp only [phQ, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd,hb⟩,keys⟩,valid⟩ := q
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have hlen : row.blocks.length = W.card := by
    rw [← state_card (of_decide_eq_true nd) bound, hst,
      Finset.card_image_of_injective _ (Finset.map_injective _)]
  let B' := B.map e.toEmbedding
  have lin' : ∀ U ∈ state n row, (B' ∩ U).card ≤ 1 := by
    intro U hU
    rw [hst] at hU
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
    rw [← Finset.map_inter, Finset.card_map]
    exact linear V hV
  have fitsB := fits_of_linear bound B' lin'
  have want : wantB n K (codes.getD (row.blocks.length - 1) 0) row.blocks (E19Mask.encode B') =
      true := by
    apply wantB_of_wantS hK (of_decide_eq_true nd) bound
    change wantS K _ (state n row) B'
    rw [hst, hlen]
    exact wantS_map e hp
  have cand : E19Mask.encode B' ∈ (gen row.blocks n 0).filter (fun c => isIn 3 M c &&
      wantB n K (codes.getD (row.blocks.length - 1) 0) row.blocks c) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt _) fitsB, ?_⟩
    rw [Bool.and_eq_true, isIn_iff (by norm_num), E19Mask.count_encode, Finset.card_map]
    exact ⟨⟨s3, sM⟩, want⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨c,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change c = E19Mask.encode B' at eq
  subst c
  have check := List.all_eq_true.mp valid _ he
  have bound' : ∀ u ∈ E19Mask.encode B' :: row.blocks, u < 2^n :=
    fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt _) (bound u)
  have hset : (E19Mask.encode B' :: row.blocks).toFinset.image (E19Mask.decode n) =
      (insert B W).image (Finset.map e.toEmbedding) := by
    rw [Finset.image_insert, ← hst]
    simp [state, E19Mask.decode_encode, Finset.image_insert, B']
  constructor
  · intro hP
    rw [if_pos (hlen ▸ hP)] at check
    obtain ⟨dst, hdst, e2, hd⟩ := entryL_sound bound' check
    refine ⟨dst, hdst, e.trans e2, ?_⟩
    rw [hd, hset, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl
  · intro hP
    rw [if_neg (by omega)] at check
    obtain ⟨d, e2, hd⟩ := entry_sound bound' check
    refine ⟨d, e.trans e2, ?_⟩
    rw [hd, hset, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

theorem filter_toFinset_card {n : ℕ} {L : List (Finset (Fin n))} (nd : L.Nodup)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (L.toFinset.filter P).card = (L.filter fun a => decide (P a)).length := by
  classical
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext a
  simp

/-- Following a witness chain of phase rows from the start line `b`. -/
theorem ph_chain {n K M P : ℕ} {codes : List ℕ} {pre : List Row} {T : Tree}
    {ext : List (ℕ × ℕ × ℕ)}
    (hK : 1 ≤ K) (hall : pre.all (phQ n K M P codes pre T) = true)
    (hstart : startPh n K pre ext = true)
    (b : Finset (Fin n)) (hb : b.card = K) (ws : List (Finset (Fin n)))
    (hlen : ws.length = P) (hP : 1 ≤ P) (nd : (b :: ws).Nodup)
    (size : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M)
    (linear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, (ws[k] ∩ U).card ≤ 1)
    (hp : ∀ k (hk : k < ws.length), wantS K (codes.getD k 0) (b :: ws.take k).toFinset ws[k]) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = (b :: ws).toFinset.image (Finset.map e.toEmbedding) := by
  classical
  have ndk (k : ℕ) : (b :: ws.take k).Nodup :=
    List.Nodup.sublist (List.Sublist.cons₂ _ (List.take_sublist _ _)) nd
  have cardk (k : ℕ) (hk : k ≤ ws.length) : (b :: ws.take k).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup (ndk k)]; simp; omega
  have notin (k : ℕ) (hk : k < ws.length) : ws[k] ∉ (b :: ws.take k).toFinset := by
    intro h
    have hnd := List.nodup_cons.mp nd
    rcases List.mem_cons.mp (List.mem_toFinset.mp h) with h | h
    · exact hnd.1 (h ▸ List.getElem_mem hk)
    · exact not_mem_take hnd.2 k hk h
  have ins (k : ℕ) (hk : k < ws.length) :
      insert ws[k] (b :: ws.take k).toFinset = (b :: ws.take (k+1)).toFinset := by
    rw [← take_succ_eq ws k hk]
    ext A
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons, List.mem_append,
      List.mem_singleton]
    tauto
  have claim : ∀ k, k < P → ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      state n row = (b :: ws.take k).toFinset.image (Finset.map e.toEmbedding) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using ph_start hK hstart b hb
    | succ k ih =>
      intro hk
      obtain ⟨row, hrow, e, hst⟩ := ih (by omega)
      have hk' : k < ws.length := by omega
      have c1 : (b :: ws.take k).toFinset.card - 1 = k := by rw [cardk k (by omega)]; omega
      have := (ph_step hK hall row hrow _ e hst ws[k]
        (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (notin k hk')
        (fun U hU => linear k hk' U (List.mem_toFinset.mp hU))
        (by rw [c1]; exact hp k hk')).1 (by rw [cardk k (by omega)]; omega)
      obtain ⟨row', hrow', e', hb'⟩ := this
      exact ⟨row', hrow', e', by rw [hb', ins k hk']⟩
  obtain ⟨row, hrow, e, hst⟩ := claim (P-1) (by omega)
  have hk' : P - 1 < ws.length := by omega
  have c1 : (b :: ws.take (P-1)).toFinset.card - 1 = P - 1 := by
    rw [cardk _ (by omega)]; omega
  have := (ph_step hK hall row hrow _ e hst ws[P-1]
    (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (notin _ hk')
    (fun U hU => linear _ hk' U (List.mem_toFinset.mp hU))
    (by rw [c1]; exact hp _ hk')).2 (by rw [cardk _ (by omega)]; omega)
  obtain ⟨d, e', hd⟩ := this
  refine ⟨d, e', ?_⟩
  rw [hd, ins _ hk', show P - 1 + 1 = ws.length by omega, List.take_length]

/-- A leaf with a witness chain of phase rows after the start line `b`. -/
theorem solvePh {n K M P s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row}
    {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hpre : pre.all (phQ n K M P codes pre T) = true) (hstart : startPh n K pre ext = true)
    (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card))
    (ws : List (Finset (Fin n))) (hlen : ws.length = P) (hP : 1 ≤ P)
    (wsH : ∀ B ∈ ws, B ∈ H) (wsnd : (b :: ws).Nodup) (ws3 : ∀ B ∈ ws, 3 ≤ B.card)
    (hp : ∀ k (hk : k < ws.length), wantS K (codes.getD k 0) (b :: ws.take k).toFinset ws[k]) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have bnot : b ∉ ws := (List.nodup_cons.mp wsnd).1
  have wnd : ws.Nodup := (List.nodup_cons.mp wsnd).2
  have base := ph_chain hK hpre hstart b hb ws hlen hP wsnd
    (fun B hB => ⟨ws3 B hB, rest B (wsH B hB) (fun h => bnot (h ▸ hB)) (ws3 B hB)⟩)
    (fun k hk U hU => by
      have mk := List.getElem_mem hk
      rcases List.mem_cons.mp hU with rfl | hU
      · exact linear _ (wsH _ mk) _ hbH (fun h => bnot (h ▸ mk))
      · exact linear _ (wsH _ mk) _ (wsH _ (List.mem_of_mem_take hU))
          (fun h => not_mem_take wnd k hk (h ▸ hU)))
    hp
  refine finish hn hK hall H size linear b rest hD (b :: ws).toFinset
    (List.mem_toFinset.mpr (List.mem_cons_self ..)) ?_ base
  intro A hA
  rcases List.mem_cons.mp (List.mem_toFinset.mp hA) with rfl | hA
  · exact Finset.mem_filter.mpr ⟨hbH, by omega⟩
  · exact Finset.mem_filter.mpr ⟨wsH A hA, ws3 A hA⟩

/-- A star witness from a count on the list of earlier witness lines. -/
theorem wantS_star {n K c : ℕ} {Ws : List (Finset (Fin n))} (nd : Ws.Nodup) {A B : Finset (Fin n)}
    {x : Fin n} (hA : A ∈ Ws) (cA : A.card = K) (hxA : x ∈ A) (hxB : x ∈ B) (cB : B.card = 3)
    (hcnt : (Ws.filter fun a => decide (a.card = 3 ∧ x ∈ a)).length = c) :
    wantS K (20 + c) Ws.toFinset B := by
  classical
  unfold wantS
  rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨cB, A, List.mem_toFinset.mpr hA, cA, x, hxA, hxB, ?_⟩
  rw [filter_toFinset_card nd]
  simpa using hcnt

theorem wantS_free {n K : ℕ} {Ws : List (Finset (Fin n))} {A B : Finset (Fin n)}
    (hA : A ∈ Ws) (cA : A.card = K) (cB : B.card = 3) (dB : Disjoint B A) :
    wantS K 2 Ws.toFinset B := by
  unfold wantS
  rw [if_neg (by omega), if_pos rfl]
  exact ⟨cB, A, List.mem_toFinset.mpr hA, cA, dB⟩

theorem wantS_four {n K : ℕ} {S : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (cB : B.card = 4) : wantS K 4 S B := by
  unfold wantS
  rw [if_pos rfl]
  exact cB

end E19C

private abbrev c1aN := E19B.Tree.node

private abbrev c1aZ := E19B.Tree.leaf

private abbrev c1aU := E19B.unpack 12 10

set_option maxRecDepth 100000 in
private def c1aTLLLLL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xaec860a2e0ac4d0a264eca304ec428668134f0c8a42616fc20d4c3b2a1810ea6903350eca82461ac1304d43b2290986ba483a41520c0889060438007e087) c1aZ)
 (c1aU 0x1c293383a92b2423141bac38b1b22a098904d3c31aa1084bb321530eca864032dcc254c3b2a1810cb730534f1664a2092c4c054c3b211a883c1209530ec8462a0f04814d3c3291a083ab10934f0ca46280eac414d3c3292081bc710334cf084a60301c224d33c212818c0708572f0c684a210da425cbc31a10a8436905370ec468a210f1824dc3b11a0a843c60534f0ca648211f0c24d3c32990a047c305811440c20a8259007e226) (c1aN c1aZ
 (c1aU 0x6ec0a82ecca4c468eca822c442a66801530eca82641d830454c3b2a1890760c09530ec8a4261d628454c3b228918758a099416210828a05044c038007e088) c1aZ))
 (c1aU 0x2a4c0a6c20ac28ca644c8ac8a6864217530ca86402a14215d4c32a1908285082f52d0a68402a12413d4b429a1082849034ed306a8402a118153b4c1aa108284603a41520c9038807e0c5) (c1aN (c1aN c1aZ
 (c1aU 0x6caee0ca8cea270c8aa8ec62b08ec482624152f0c480a27c6440d4b43821289f15083730ec84a027c6280dcc33a02909f14883805441210c2090878007e087) c1aZ)
 (c1aU 0xbc028b01329abb123293c3b2891a218854bc30a92185b5105730eca284616d2814dc3b2a190859e485734ec6824a1470a144bd32190a851c185883411240c0892070207e0a7) (c1aN c1aZ
 (c1aU 0xca4ce70cb0488c62ea68ed0e64886422a0152f0c6a4821eaa414d3b42992087aa485821441211182c08a8070007e048) c1aZ)))
 (c1aU 0x232834c2289ba2940bb4acb98c1b42349a3918904c53b2a1188171209314eca842605c4814c3d32a19081cce8130f4ca860424d3824c3d32a1900934e0530f4ca864204cb80c3b54aa19081cae01314eca860424ab424c53b2a190092ad050f6d2a826407234043d4b2a190813ec910f52ca8604252b2243d4b2a190094ac850f72ca8264071b205d43b2a11881c4c09750eca84260713015d43b2a10819c2c02f512c86a420702a844bd329a0109bea8912f4ca684026faa13dc53109aa01bca81316ec48a6206ea824c5bb1228981baa05316ec68a2046e280cc3d31aa10816690930f4c6a824059a415cbb4121a8811888972ed04862a04622153c4b1a29081c06c130f4c6a80426f9a24c3d31aa1009be6856f14c246a806f1a044dbb2129881ba609136ec84a2606e98144dbb21a8811b860312f4ca684205994244bd329a09016650536ed0846a20461224dbb42118a8118485316cea84620448a24c5b3aa109811228584142118231007e525) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xe2a0ea6ea02c902ca848ceca688644261570ec24a807a1180cdbc310aa18684505811441284c2098230807e047) c1aZ)
 (c1aU 0x10e264c0682cec64eaca68cae2e4c8a84260ed15264a2093cc843b454990a824f3208ed1526420a93cc814db5411a082cf0c1136d5046280b3c3024db54118822cf0c05881500b406a018207e0c6) (c1aN c1aZ
 (c1aU 0xe10a402e80a4e8ac4c8a8ca6c8264261530eca86421e7c40c54bb2a0109f5108352f0c280a65dea40c4dbb218812f86603809411204c20a9058834007e088) c1aZ))
 (c1aU 0x80cae0af0c680ca86ea8cd250e34a8704264421530ec46a8210f46254c3b11aa08439185752ec842a610d46054bc32a109842f10552f0ca862050a440d4bb42a1098339085530ec8a640301ac854c3b2a1908408b04f2d148a6240fc2c0544bb0a29183dea05350ec86a420f02684d43b2299083c8991350ec6a8402eb2613cd431a10a839498172f0c284a60dda415cbc30a1a8135690372ed0284a60bea214d3c3289a1041c505530ec462a80f48c154b43909aa02e4185841421210c0868207e286) (c1aN (c1aN c1aZ
 (c1aU 0xe02caac8e0ca682ead08e2cace868424461530ec6a8421d1d0454c3b22990874b111530eca84621cd24454c3b22989071e6118412030a0c82a0850438007e088) c1aZ)
 (c1aU 0x32bb042a1b141aa93c222bb19c0bc8a19108543b4990a8265b08380944122111088470207e027) (c1aN c1aZ
 (c1aU 0x870c2ecaca824ca2ececa484a2866401841202c82a2091060850438007e009) c1aZ))))
 (c1aU 0xace8650e0ca86842b0c430ce8ac48e30ae8246152ed0a642083451054bb41a90820d142152ed064a2083450454bb4190a820d14094f2d0a642083449053cb41a90820d12214f2d064a2083448453cb4190a820d120950ed2a642081f430543b49a908207d0a150ed264a2081f424543b4990a8207d08972ed0a6420824b105cbb41a9082092c2172ed064a20824b045cbb4190a82092c096f2d0a6420824a905bcb41a9082092a216f2d064a20824a845bcb4190a82092a0990488278007e284) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xcaceb286470e8ad0a68ecb0248c4e4286201350ec468a219c5024d43b11a0a867140534f0c86a241aca824d3c321a9086b2a05350eca68241aaa424d43b29a1086aa90552f0c6842a17498254bc31a12885d2605530ec8642a17294254c3b2192885ca5058112411030a0c8238007e147) c1aZ)
 (c1aU 0xc0a91068ceb212a8c24eae8cea870c46e26442150f2c64a2810bc4154bb41a10a8335085530eca86402c53813c34d29a0904e0e01512ec86a420e9b28544bb21a900ba8c84f152c8462a137b2054c3b2989204dac05530eca6240930b00d44bb1a8920376a0572cf04628a0b42214d43b190a2846a60530f4c6248a11c1414d33c1892284d648581144122090838207e1c6) (c1aN c1aZ
 (c1aU 0x8c0e8ac0c8f042ca8a68e4a6d02a646421811403209104c40a2038207e008) c1aZ))
 (c1aU 0x8c248d0e2b20e2a8cc68ed04ae8a64a6621530eca84620d8e0254c3b2a10983638056f50c468a20d42825bd4311a0a8350a05712ec4a8206d4a80dbc531922883509096f14c6482a0d42415c3cb292081b529036f30ca84620aa2225bcc32a10982a8885156ec4a8620d6982455bb12a09835a60514f6ca48620d6942453db29209835a505483241120c1039007e1c6) (c1aN (c1aN c1aZ
 (c1aU 0x2ceb0090cea0b028eca68acc6f086464421209105082c10a4052039007e008) c1aZ)
 (c1aU 0xac0a8c60ca8eace5086cea4e6d06284421809485241120c10b0207e007) (c1aN c1aZ
 (c1aU 0xc2aeca6e8ac2aeae430ce4848626840136cf024860bec5444b543a0a811faf5018412030a0c82a1090860438007e049) c1aZ)))
 (c1aU 0x90ce2a4a030ed2c0a28ee8b048c6e8a6c46621530eca862409a64454c3b2a0990269908d52f66420a899e405c4bb1aa100955811712ec6a48025560254c3b2a108195d80352f0c86a42052c4454bc321928814b109734ec8a6402782845cd3b2291809e0a09734ec8a426078a815d3cb1aa010a3a91174f2c6a08428ea425d3cb1a0829214905730d468a02447a245cc351a028911e889356eca684025e1844d5bb29920097860936f0c86a4206f9444dbc32192881be509485240c2038207e285) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x3ab20233ac1b2c238a39a9ac3241b89911084d43b2298815a520352f0ca802476a440cd3c3228918588c830f52c64a803c0b205cb3c00a91a700c0352d0e40268b51a40d4b3c0a01a9540883350ce04a62957980cd3b420a98155a483811405088a4052038407e127) c1aZ)
 (c1aU 0xae0d028f0c840c8a6b024c2caea70e6426481530ec842a615360254c3b2109a854d805350ec824a61535024d43b2091a854d40552f0ca648215644254bc32990a0559105350eca4628150a824d43b291a08542a05530eca642815098254c3b2992085426052030c0c8292051038007e147) (c1aN c1aZ
 (c1aU 0xca80ca886e2c8e6c50ce864ae6c602442a16f30ca48261eaa8153cb41a290874c285841481211108c2098270007e048) c1aZ))
 (c1aU 0x2ba280a33ba043149932293ab32299099884c3d3121a88421108f530c86a204c6b82433cd90982a480e01530eca86420e8b024dc3b2a18813b6c03512ec68a420dea8244d3b192a0847e609172ec68a2411f1813cc53229180c7450914f2ca682411914135c4b91a280ad648988541124092038207e166) (c1aN (c1aN c1aZ
 (c1aU 0x32182b10328b3a91b8ab138b092a19a04d3c32a18907628a1a41521082c0491048838007e028) c1aZ)
 (c1aU 0xe4c68e2c0a4ee708a70ca4ca68a826421530ec6a8241a344154c3b1aa08168d103350ce8462a17ac214d433a11882deb08352f0c62a84194a4154bc318aa01652903350ec624a81a19814d43b189282686603530ec2648a19f8c154c3b099202e7e303811421240c08aa059007e147) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLLLLR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x6ad0f224e6c8aca8ac3030c8a648e8244601730cea6402976e905cc3399200add1a10f714c28a461a96804d3c32118a865d841350ec8642a18ec904d43b2190a861320334f0c8462a1b64504d3c32118a86d3103350ec8642a15e43054c3b211a8869aa41404c8290862051038007e147) c1aZ)
 (c1aU 0x302a4032a4389c22cbb13a42ab9a31c13989108543cb1920a842d10550f2c64820b0b440d4bb41a10a833308552ed068420accc20d4c3b2a1900b16e05530eca86420c5b80bc34d2280994d0e01512eca68420eeb28544bb21a900bbcc85512ec86a420ef320bc54b1900aa4cec81530eca624813330154c3b2989024ccc03512ec6a2480dd281544bb1a8902374a0372cf04628a0b3a215cb3c118a02ace883350ec6428a1169814d43b190a02c5a60312f4c6428a11814144bd3190a02c6050334cf06428a12f9214d33c190a02cbe48381144122090839007e2e6) (c1aN c1aZ
 (c1aU 0x2c04b0e2c02acc4a8c6ee8c6648a8621512ec46a803e1a80dbc4b28921877c903841483211108c0462038407e048) c1aZ))
 (c1aU 0xb2c392b1a28c33a94303b229439a21909844d3b219028b1f205134ec86402ac7480cd43b22990831b183752f00428a6c646044bd3229180b1710912f4c8a4206c5440d4b3c1a10a831308552cf06a4028c4420bcd4329a0812f4602f52d0a86204b5920b3c5491a082aa6183841420d04a8831007e166) (c1aN (c1aN c1aZ
 (c1aU 0xcad02ae0b06e2e0c28aac46e84c4862864180544122118291088860207e008) c1aZ)
 (c1aU 0xa4ceca4e08ea6ca88ea2d04ec68262641530eca864217cc614d5c3a0091adf118150f2c4862a17a441543cb12a081deb10352ed06842a17842154bc32918a05c2c0534d0e6248a1639214bb54190a2852a185841411220a8290874007e107) (c1aN c1aZ
 (c1aU 0xae2cc8aeca82cae28708c6a6842464018212030c0c82a0461050838007e009) c1aZ)))
 (c1aU 0xc8ea500aec84ea8c686ac09046a6d0e262241134cea8462065c8244d33aa1098197205134cea8420665c80cd433aa18109fd189350cea864027f4614d433aa19081fd183356f0a684208b4604c3d329920816110930f4ca64280584414c3d329908216110330ed4a6842058c24543b4a9920815908950ed2a6428056421543b4a9908215908352d0e6a08427fb0254b439a81209fec0552d0e6a04287fb00d4b3c1a82109e288952cf06a048278a2154b3c1a810a1e288334d0e6a0842749424d3439a81209d250534d0e6a042874940cd33c2a118821418934cf0a84260850614d33c2a1081a14183841420b106c007e345) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x2a13b432bb2c211b1a94389a11b2b988a10055b4389201aebb51156d0e420a69ac5425b4c3a10a986ff501350ec68a4219850454c3b1a28906fd111530ec8a6421be440d4c3b1a29086a3091530eca82641b618454c3b2a099063a511841220c82a0890438007e127) c1aZ)
 (c1aU 0x2a438b32a300ba40232b98cc2ab219918910544b3a2918851d5034f6d2a2684146d404dc3b0a129851940334f0c462a8145c40d45b3990a285145912f50c86a421449603dcc321a900d105032110c0c08a8292060407e0e7) (c1aN c1aZ
 (c1aU 0xc80ca8ea2cc2ea642ceae46c246a6481883409211104c20a4078007e008) c1aZ))
 (c1aU 0x41b030caa1c2132bb18baab921bb2910a18054c3b2a099040ec11530eca8624103b0254c3b2a190840ec05530eca82640ca24454c3b2a1890328909530eca86420ca24154c3b2299084528c1530eca8264113a2454c3b2a189044e889530eca8642113a2154c3b2a0990416611530eca862410598254c3b2a1908416605a215410824a038007e1a6) (c1aN (c1aN c1aZ
 (c1aU 0x102850e0c4aace280e2ac4e8ca8462661811409303084c82a4052007e008) c1aZ)
 (c1aU 0xcac0a8500ace86ae690f062c86cae6428241530eca846219c42254c3b2a109867108534f0c8462a19b2824d3c3211a8866ca05350ec8462a19aa424d43b211a8866a90552f0c4862a19b18254bc3121a8866c605530ec4862a19a94254c3b121a8866a505841421211102c8238007e147) (c1aN c1aZ
 (c1aU 0x4a0a820e4a8ac4ac8ca6ec2864261809411205102c20a9058834007e009) c1aZ))))
 (c1aU 0x238b4292b243b823298c29a4c9c10bc29a1190b054c3b2a1908153211530eca8462054c8254c3b2a1098153205530eca8642054480d4bc32a190815311152f0ca8462054c4254bc32a109815310552f0ca8642054440d4c3b2a190814f091530eca8462053c2254c3b2a109814f08534f0c462a80532844d3c311a8a014ca0934f0c46a820532814d43b118aa014c911350ec46a280532424d43b11aa0814c90552f0c642a805318454bc31928a014c60952f0c64a8205318154c3b190aa014c511530ec64a2805314254c3b192a0814c505841420c8238007e2e5) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x60a2ed0acf0528ca824cf0628e86ac842640174cf028064bb9e485d33c082192ee791172cf042086bb964235cbc2081a96e3901530eca826414960854c3b28a190525811350eca82641a85084d43b28a1906a141134f0c8a2461b84484d3c320a9186e1111530eca6842169a8854c3b2a19085a6a11530eca6824150a4854c3b2a18905429112030c0c8260850438007e1c7) c1aZ)
 (c1aU 0x802d0a08ce308b0e404aceae4ceca2466261134cea86240bb48144d33aa18812ed202f2d50a68240bb4413cb5429a0812ed103570eca86240bb30155c3b2a18812ecc036d3506a8240bb2415b4d41aa0812ec902d6f14a68240bb12135bc529a0812ec4832f7146a8240bb0a14bdc51aa0812ec283889440a2070819007e186) (c1aN c1aZ
 (c1aU 0xc30a086caecae28c2e4d0906e4486246a134f0c86a241e6c4454c3b1a2908729091530eca86421e628454c3b2a1890778911841421202c8260850438007e088) c1aZ))
 (c1aU 0x8caac048f008eca24ec8b046eca6824662152f0c864a20d8c4254bc32190a8363105712ec4a6820f22825c4bb1298a03c8a05712ec4a6208f1a80dc3cb12a1883c490970f2c4a8260f12415c3cb12a081bc290372ed0468a20c9a225cbb411a0a8326885734ec864a20ee1825cd3b2190a83b8605730eca64820ed9425cc3b2990a03b6505821483240c1039007e1c6) (c1aN (c1aN c1aZ
 (c1aU 0x3b2983a8b2b239c32a1c32229c2091910843d34a1a88173ad01805441110a2088860238407e028) c1aZ)
 (c1aU 0x1b029c3b0a03b429b9c11ba443122a0a910854bb42a1081e33083530ec64208b86a80d4bc31900a2e1a90352ed020648b55a20cd43b118822e1a60334f0c46028b86940cd3b4009922d56483841421211108c0438407e0e7) (c1aN c1aZ
 (c1aU 0x3b0c0a9233a329aa3b338ac222919810854bb42a10987ae483805421209180c40a8091070407e029) c1aZ)))
 (c1aU 0x2029b8b4c1bb2a4c193abaa18c332a1a0b43908103db54a99082263440f6d526a420898d083db54992882263410f6d52642a0898d0233c5ca190829f5140cf17268420a7d44833c5c9920829f5110cf17264280a7d4423c355a19082a510c0f0d5668420a944283c355992082a51090f0d5664280a944223c355990822a2b08530d5686420a642304c3559a10829908a130d5664820a642244c355990a02990888d1572a642087c8d03455c9a90821f2320d157264a2087c8c43455c990a821f2309a00d0468018207e2a5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x3822b3013a401b2a0c2ba2a33b293a190891854c3b2a190866f441530ec8a64217543054c3b129a086eca41530ec4a682192a5054c3b0a29906ee641809221110c8250438007e0a7) c1aZ)
 (c1aU 0xe2ca0a630ceca8c9270e308a70aec8644421530ec846a21644c0dcbb52899025a7301512eca8240769480cd3c3228811da1103530ce204a6966b00d4bc3228918598a8934f0c8a246163aa0c53cb092281d7aa81712ec60482b57a80d4bb40a1a815188830f52c68420b458c0bcd341a1082d3c28380540909094062058407e187) (c1aN c1aZ
 (c1aU 0xe08ca806caec8ae4d0f0284c6e8426264a1350eca86421e6d0454c3b29a108727091530eca84621e0a8454c3b2a118878e911821241102c8260850438007e088) c1aZ))
 (c1aU 0xd004ae881046ea0ca8ec50aac82e4aec862246172d0e64a028ffe445cb4399028a3ff908f730c8642a12964054c3b219288399811530ec86a420e660254c3b1aa1084a3111530ec6a482128c4254c3b2a19084a1103530eca86420fd42454c3b2a11883f5089350ec8a26411ca844d43b229890472a09350ec8a2640db2444d43b22989036c909350ec8a4621279844d43b22990849e609421240c8250438007e206) (c1aN (c1aN c1aZ
 (c1aU 0x342a821bb032a1233c40aba3942918a091854c3b21a90876f1038094112410a0c8250438007e028) c1aZ)
 (c1aU 0x8d2b0a08cecae80c8a75302e4a8f042466421712ec8a2641a24645cc3b2a1890689189752ec248a619946054c3b11a28862d103512ec268a41a227054c3b18aa106889a1152ec8a2461992605cc3b22918862c903805441220c10a0868207e107) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLLLL : E19B.Tree :=
  c1aN c1aTLLLLL (c1aU 0xca8028cb0e52b30c862e492cf074e6ad0b264e6421314ec86a420254844c53b219288095209314ec8642a0254814c3b52a1908092f0130f4ca8642024ba054b43aa019087ae1152d0ea860421eb8254b43aa190087ae0552d0ea864201e380c3b54aa1908090e01530cea806421d34454c33aa1810874d09530cea864021d34143db4aa190808ed01530eca806421d32454c3b2a1810874c89530eca864021d32143dcb2a190808ec81750eca86420233045d43b2a118808cc09750eca84260233015d43b2a108188ac0334ed0a86420222c84d3b4228190886b1134ed08a604221ac24d3b4229900886b04f70d424a860212c04d3c32a1908088aa134f0c8a064221aa44d3c3229810886a8934f0c8a640221aa13dc53092a18084a81712ec68a42020a845c4bb1a1288082a09712ec6842a020a815c4bb1a9082080a0372f0c68a420192445cbc31a128806490972f0c6842a0192415cbb41a290806489172ed0684a20192225cbb41a10a806488552ed08a6420221d054bb42a019088671152ed0a86042219c254bb42a19008867056f0d442a860211c054bc32299080886c152f0ca80642219a454bc32a181088668952f0ca86402219a15bc5310aa18084681172ec86a4202098445cbb219288082609172ec8642a02098145cbb29908208060336f0c86a420191444dbc321928806450936f0c8642a0191414dbb421a90806449136ed0864a20191224dbb42190a8064485530eca864201f8c454c3b2a118807e309530eca842601f8c154c33aa190807e291530cea846201f8a254c33aa109807e28584142118207e884) c1aTLLLLR

set_option maxRecDepth 100000 in
private def c1aTLLLRL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x2b230ac3a2b13b9a30ba1a9312b9099a0054c3b2a09905bc911530eca862416f24254c3b2299086ca8c1530eca82641b0a2454c3b2a18906c2889530eca846217418454c3b2a19085d0609a21541082c044a038007e0e7) c1aZ)
 (c1aU 0x100e8c2a8a102cef0a6c72ea88d302ca8664424170cf284a602b64c15c33ca129882d930374cf24a2087304c0534c39aa0902e32054d30e6a8204b8c80cb3d41228984bf1052cf5048a2072fc40d33c49aa0902df0854cf126a8204b7c20d343c922980ad8d054d0f248a620b6340c353ca90821cc0d0172d0ea68240b8b015cb43a9a0812e2c036ed5084a2612fa415bb54212881cbe9036ed12a68240b7a215bb44a9a0812de88370f4c2a8460ad9415c3d30aa101ab65032f14ca28460ad8c14bc5328a101ab6303809440a2068819007e2c6) (c1aN c1aZ
 (c1aU 0x2ac6c44cea0ac2ec3090a8684628a6150f2c64a821e0600bd45b018a12f7c5033156c60824bdf0c0bd4db10aa187221834092a1140cc0a1092060407e088) c1aZ))
 (c1aU 0x1008a6ed0e0ca86c6ea8a8c6e70c84ae6b0c424421512ec64a820a5482544bb1928a0295205512ec64a208a5480d43cb211a8828f10950f2c8462a0a3c41543cb211882a8f10350ed2846a20a3c22543b4a118a828f08550ed284620aa3c20dcc3b11aa08294c09730ec46a280a53015cc3b11a882294c036f12c486a20a3a425bc4b1218a828e9056f12c48620aa3a40dbc34921a8828e8896f0d24862a0a3a215bc34921882a8e883811440a2078007e245) (c1aN (c1aN c1aZ
 (c1aU 0xc84c7530eb02c642eac64e2a8ca8e22a86401530ec8642a1c7300d44bb1a10a871ca0350f2c6482a1c7240d43b4990a2871c88380544122111108878007e087) c1aZ)
 (c1aU 0x1c282a3b082933213aa8b38c33910a1a1854c3b2a1908586a11350eca862416f2284d43b2291885be89152f0c8a64217413054bc32a11885da491941621082c0450838007e0a7) (c1aN c1aZ
 (c1aU 0xac2a4cac6c4a66c2a2ca464828801891541208e2090448238007e008) c1aZ)))
 (c1aU 0x28b421d493b2a39b4a142132cbaa0c12b9b099004d43b2a09901ed811350eca862407b6024d43b2a19081ed805570ce6a42088258855c3391a082a03611570ce46280a80d8255c33918822a036056d530a864207cd8055b43a9908220954156d0e64820a80d4455b43990a02a0350956d0e64208a80d415b4d42299081f3501530eca8264071d0454c3b2a18901c7409530eca8642071d014d3c3118aa01eb21134f0c46a2807ac824d3c311aa081eb20534f0c24a86076c80cd43b190aa01eb111350ec64a2807ac424d43b192a081eb105350ec42a86076c40d4c3b2a09901c9091530eca862407242254c3b2a19081c9085530eca864206018454c3b2a1188180609530eca842606018154bc322990818051152f0c8a46206014254bc3229098180504c82a4092038007e425) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x80cae60b0e4c0ca90e2c8c86f284e664224a1530ec864a219b60454c3b21a90866d809530eca86421acc2454c3b2a11886b308934f0c8a2641b72844d3c32298906dca09350eca82641882444d43b2a189062090934f0c8a2641be1844d3c32298906f8609441203120c8250438007e147) c1aZ)
 (c1aU 0x90ed0e0ca86cea2890c6aa86d030c6ae46224150f2c64a28141c41543cb19288250710350ed28642a141421543b4a19082d05083530eca624813fb0154c3b2989024fec03512ec6a24813fa81544bb1a89024fea03530cea824613ea2154c33aa0901cfa88381144122090878007e146) (c1aN c1aZ
 (c1aU 0xcec8b0e8ac06c2a4ea8ca862486642152ed0a86403ddc20d43cb0811a2f8c903152ec02648be3180c3d4b08192a79e303841421209110c04a9058807e088) c1aZ))
 (c1aU 0x108ace0a9270604ec8aaec902d0e728b0e42624136cf0624a09125424db3c18902a4495054f2d08a642111d404d43b19228839d409350ec6482a0e750154bc31a128844510952f0c6842a11144154c3b22990843f10334f0c68a240fc2824d3c31a29083f0a05350ec6a8240fd2424d43b1aa1083f490552f0c8642a0c118254bc3219288304605530ec8642a0c214254c3b2192883085058112210c0c8238007e206) (c1aN (c1aN c1aZ
 (c1aU 0xca4e0c8a4ce8ea2cf04aca828646621530f642860bd4cc04d43b2a0099751203809411084a9094062058207e048) c1aZ)
 (c1aU 0x28843b24b22832a438b2c31939a93399091a054c3b2a1098665205530eca8642198c80d4bc32a109864d10552f0ca8642188c40d4c3b2a10985ad085530ec8a2641972414d43b2a189065c505821440c82a0861038007e0e7) (c1aN c1aZ
 (c1aU 0xcae4a8ecca8c68eae2486ae628244601821241102c8290861050438007e009) c1aZ))))
 (c1aU 0x10eca8706e2a8ec486a6a9432c4e8a42d0c86424201314cea8064224cc44c533aa1810893309314cea8640224cc14c533aa190809330374ed2a86420424c04c53b2a0190893291314eca8604224ca24c53b2a1900893285314eca8642024ca0dd3cb2a1908109281314eca8642041c844c53b2a1188107209314eca8426041c814c53b2a108190720330f4c86a420414444c3d321928810510930f4c8642a0414414c3d321908290510330ed486a420414244c3b521928810508930ed48642a0414214c3b5219082905083512ec6a842040a84544bb1a9208102a09512ec6a428040a81544bb1a9082102a03152eca6842040984454bb299208102609152eca6428040981454bb299082102603530eca86420400c454c3b2a1188100309530eca84260400c154c3b2a1081900303530cea86420400a454c33aa1188100289530cea84260400a154c33aa1081900283841420d8007e4c4) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xc6a0c68ea8a4ecaec62a684ec4a4282601530eca84621b0b0454c3b2a19086c2c09530eca842617e24454c3b2a09185f8909530eca846217c18454c3b2a19085f0609a215410828844a038007e0c7) c1aZ)
 (c1aU 0xce8ace6a90490e6ca8a6f0c2a52b0846426201350ec648a20e85024d43b1920a83a1405530eca846211142254c3b2a109844508534f0c86a24128a824d3c321a9084a2a05350ec68a24128a424d43b1a29084a290552f0c6842a13798254bc31a12884de605530ec8642a13794254c3b2192884de505811241120c8238007e186) (c1aN c1aZ
 (c1aU 0x238b30ab29b83210a2bab9b129a1908544bb228109f97803411209104c40a2098868207e028) c1aZ))
 (c1aU 0xe0c2b2ce48a08a6ed0ca286e30a72ca6e648241530eca86420e748254c3b2a189039d205530eca86420e6c80d4bc32a190839d10952f0ca86240e744154bc32a190839b10334f0c6482a0c2a824d3c319228830aa05350ec6482a0c2a424d43b19228830a90552f0c4682a0c298254bc311a28830a605530ec4682a0c294254c3b11a28830a505841421090c8238007e1c6) (c1aN (c1aN c1aZ
 (c1aU 0x30b22b8c12bb02329cba0c3c32a1a9190854c3b22899072c991512eca86241cb2623d4c310aa18738981409211103084c20a4068207e068) c1aZ)
 (c1aU 0xf00682cc8ea0ca686430ee2acae4c64a26481530ec8a246188d0854c3b20a918623411530eca864218844854c3b29a108621111530eca864215342854c3b29a10854d091530eca6842184a8854c3b2a1908612a11530eca682418298854c3b2a189060a611841202c8290850438007e147) (c1aN c1aZ
 (c1aU 0xc404c8c2aca8e8a4e8aca82662461803405209090a2098468254007e009) c1aZ)))
 (c1aU 0xe0ac82c8f02a08ae6b086ce83250c70a464421314eca84260624814c53b2a108198920350ed28620a44d421543b4a18812935083750ec8a4260623015d43b229081988c036f0d26820a44d2215bc349a0812934882f752c8602a44d1413dd4b2180929345031572c6802a44d0c1455cb1a0092934303174eca824609806145d3b2a0901a60183911440a2068807e1c5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xe8ca68cb0eae68c490cea2ce64a904262401530ec8a64219ad1054c3b2a190866b421530ec6a842172c3054c3b29a1085cb0a1530ec46a821b729054c3b192a086dca21530ec46a8219225054c3b192a08648921530ec46a821b799054c3b192a086de621809211102c8250438007e147) c1aZ)
 (c1aU 0x283c0b832a01a4943b1b22bab12b39992090854c3b2a190852d4836f52c64a8035b52054bb4192a0856b40350ed2648a2159c20dbcc3229188562a036f12ca8462158a40dcc33a11a8855e60372d0e486a2157940dcbb4192288522483805241120c0889038407e127) (c1aN c1aZ
 (c1aU 0x420a260c64ecaa28cc4a8ca868421530cea24861daa2154c33a89201f6a883350ec2a4861da9414d43b0a9201f6a503821441211188c08b406a007e088) c1aZ))
 (c1aU 0x690acf00c8e2ae0ac86ca90924caf064426421314ec6a842122c814c53b1aa100c8b203134ec68a2411844144d3b1a2881461103134ce68a2411842144d339a2881461083314ce6a8402ee3414c5339aa1083b8d02f12d4a24087223404c53b1aa100bb8c85314ec6a8420ee320bc4d3289021c88c81750ec6a842121b015d43b1aa100c86c03750eca48260da2415d43b292081b68903750cea48260da2215d433a92081b68883570ec4a2860d314155c3b128a01b4c503570ce4a2860d312155c33928a01b4c483809440a2061038807e2c6) (c1aN (c1aN c1aZ
 (c1aU 0xec30c2a8ec6aea68c864f0ca426684a40214f30c2684a1d7a8153cc309a102f5ea03314cea26481d20a14c533a89902748283841481211108c2098074007e088) c1aZ)
 (c1aU 0xc486ccea6300e4a8c6e8ab0846a862421530eca86241a442154c3b2a1881691082f350c468a217a9813cd4311a280dea602f530c468a21799213d4c311a280de6482f152c46a8217f0c13c54b11aa00dfc302f134c46a8217d0613c4d311aa00df4183809421241110d40aa007e147) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLLLRR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x10e8b00c86e0ca86ce831284ecae648264a421350eca468217a2c83cc352299086b4b0134f0ca846219eaa854c3b2a1188678a88f314c6a84219baa0544bb18902a61aa03841421211108c0458207e0c7) c1aZ)
 (c1aU 0xb3068062eca8c4aeca2e6e4a8cec42428601530eca8064314c2454c3b2a1810c53089530eca8640314c2154c3b2a1908453083530eca864212bb0454c3b2a11884aec09530eca842612bb0154c3b2a1081caec0352f0ca864212524454bc32a118849490952f0ca842612524154bc32a1081c94903350ec8a6421251844d43b229188494609350ec8a4261251814d43b229081c94603a415208a04c038007e206) (c1aN c1aZ
 (c1aU 0xa024d306eec88ca8aceae28cae68264460152f0c2648a1dfe014d3c318a12877f405530ec8642a1e248154bc310a1a8731085102c82a2090864051038007e088) c1aZ))
 (c1aU 0xe8cb100cae86eca8468eac0ca8655302a264421530eca84620d1c615d4b3992a0834318150f2c64a280ce441543b4aa109833508550ed2a84206cbc20d44bb21a908322ca1512ec86a402c73213b54c2118a8304c81530eca62480beb0154c3b1a2908322ac1530ec68a402c72a13d34c1218a8304a81512ec6a2480bea81543b4aa09902d088550ed2a82604b0220d4b3c0992a02e04854d2f0624a80b80a14bb54190a282ac18581144122090870207e246) (c1aN (c1aN c1aZ
 (c1aU 0xc2e4ca20c46a4f08e62c8caa8686421530eca86043cbe00d44bb2a1081f2d20314f2c2480a7c9140d44bb1a010af22303409105090c20a4098868407e088) c1aZ)
 (c1aU 0x3b29b82b4232814c38a2c1239b32a18a19108543b4990a8260308350f2c846a217d388543cb2921885e2e02f0d5284062b74b80544bb121a885f4d41512ec4a862178b40bc53492018add2d0152ed06402a95a300d3cb40190aa550a034ed306042a954240d4c3398902a5a860352d0e2640a96a140cc3b51900aa53448380941124112088439007e1a7) (c1aN c1aZ
 (c1aU 0x4cca0c46c4a8ee62a8ac2a8686421805403109090c20a4098268807e009) c1aZ)))
 (c1aU 0x2182c3b1c3ab24b830ca42ca9b3a32941a1289108544bb192a081e9209512ec64a2807a48154bc3291a0823f10952f0ca462808fc4154bb4291a0823f08952ed0a462808fc21544b3a9a010954d09512cea68402553413c4b528a19024cd01512eca6804255322544bb29a100954c84f134ca28640933205d43b11a28824ac09750ec4682a092b015cc3b11a882224c036f12c486a2051a425bc4b1218a81469056f0d2486a2051a225bc349218a8146885530eca486207718254c3b2920981dc60556f0c684a208d94255bc31a10a823650556ed0684a208d92255bb41a10a8236485811440a2038207e325) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x1a42b230babb13409a33992b138909aa0054c3b2a08196cb089530eca82605b2c2154c3b2a09906cb08352f0ca84621aba4254bc32a10986ae90552f0ca84207aba40cd43b2291886ae609350ec8a4261ab9814d43b229081eae603a41520c108a04c038007e127) c1aZ)
 (c1aU 0x2a3822c39382329bb229322c3c2b1899190854c3b2a1908539205730ec6a824146a415cc339a8a1051a885370eca68241469414dc33a98a1051a485c03111088a4062038007e0a7) (c1aN c1aZ
 (c1aU 0xe8c6ac2ca4e8ea4e2a86c4284286a60134f0c8a4207d84214d3c3229098761083530ec8a4261ea14154c3b229081fa8503941620c08a108a04c038007e088) c1aZ))
 (c1aU 0xc070af224904eaae86d0c24f2ca248ac6826401730ce0a642914e885d3b400a99244fa1174ed0026a4913e825d3b400992a44fa0514d6ea642091068054bc310aa1843381152f0c428a610ce0254bc310a1a8433805370cea0642914d9055bb408299244f61156ed0206a4913d8255bb408192a44f60550d6e6a4209105804d3c3092a1843341134f0c248a610cd024d3c30921a8433405530ec86a420e0c8454c3b219288383209530ec8642a0e0c8154bc321a90834109152f0c864a20d042254bc32190a8341085350ec462a810aa844d43b11a8a042aa09350ec46a8210aa8154c3b190aa042a611530ec64a2810a98254c3b192a0842a605102c8294052038007e386) (c1aN (c1aN c1aZ
 (c1aU 0xc4e6c4aeac60c82ac6684b02a886241512ec8a0427d7600d4c33aa189072d083411209104c40a2098870207e048) c1aZ)
 (c1aU 0xca60e2ac08eca8ac4e6caeca86846242180944122111098468207e007) (c1aN c1aZ
 (c1aU 0xe2c2c8ca8ace2ac86ce8aa864604421811421281104c40b0088860259007e00a) c1aZ))))
 (c1aU 0x83b283ac14b18b2a39032a19ba5414a312ba190854c3b2a18109b1189530eca864026c46154c3b2a19081b11837530ca806426bc604c3d32a11881ad10930f4ca842606b4414c3d32a10819ad10350ed2864a2068c22543b4a190a81a308550ed286420a68c20cd43b1aa10819cd21152ce68a42065b42454b39a2890196d05152ce68a20465b40c353caa019098cd01530eca684205f30254c3b29a09017cc05530eca682045f300cc53b29a10819cb41134ce86a42065ac244d33a1a890196b05134ce86a20465ac0c533ca2819098cb01512ec6a84205f282544bb1aa09017ca05512ec6a82045f280cd433a1a9081629c1314ce68a42058a6854c33a1a908158989530ce86a2405626154c33a1a881158983152eca806425426054c3b2a1908144909530eca862405124154c3b2a1881144903530cea864204b22254c33aa189012c885530cea862044b220cd43b1aa108172509350ec6a82405c9414d43b1aa081172503314eca684205c8c24c53b29a090172305314eca682045c8c0d4c3b2a1908122189530eca862404886154c3b2a188112218381144122069007e5e5) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x3029a3c2a49b9432a31239c0bb22b189099005cb3c01209aef591172d0e640a29b9e4235cbc1209a86f3901530ec8a642149e044d43b2299086a3411350ec86a241bc4444d43b2a09906e1103530eca864216aa8454c3b2a189055c9112410a0c8260850438007e127) c1aZ)
 (c1aU 0x82c3b22a3c1b229bbb2a3b0922c41a3111810855c3b229081cf1891570ec8a24073c62255c3b228811cf1885530eca864213be2054c3b2a19084e7811530eca8462139e0254c3b2a10984e7805530eca8420735600c3d34aa190830d0910f4d2a84620c342243d34aa109830d08574ed28a6420c32245d3b4a2918830c88974ed28a4260c32214c3db2a19084e819130f6ca846213a0624c3db2a10984e8185441300d00a2068207e226) (c1aN c1aZ
 (c1aU 0xe881064c0ca8e62b0a86e8ae46a64224c1809441221110c8250438007e008) c1aZ))
 (c1aU 0x93b2c0338ba93232a322cc1c21baa19908544bb2a1900c19509512eca86043065414c5bd00a192c17501350ce64a80301d024d433992820c07405530ec64820b05500d4c3b2a19084131a1530eca862410446254c3b2a1908411185356f002864b03c6053c4b211a883171094f12c8462a0c5c4153c34a1298831f0894f0d284a260c7c2153c34a92081b2508370ed2684a20d12225c3b49a10a834488534f0ca64820bd9424d3c32990a02f650550cf2486a20b60625433c9218a82d8185811240c20b0269007e2a6) (c1aN (c1aN c1aZ
 (c1aU 0xec68aec480ca682ec6c4f06eaca24264812111210c0c82a0860438007e008) c1aZ)
 (c1aU 0xace708c2a6ad008c4eaec8e86a4286421530ec4268a19460154c3b0a1a8164f203411140c08a2098268407e047) (c1aN c1aZ
 (c1aU 0xc6d0e8acb084ea90a62e84c64628a2401809441221103090c8250438007e009) c1aZ)))
 (c1aU 0x100ce8a648ea72ce708c4aca906b0ec28506e24201530eca864208a60854c3b29a108229811530eca648208a60254c3b2990a0229805350eca864208a5084d43b29a108229411350eca648208a5024d43b2990a0229405530eca864208c42854c3b29a108231091530eca648208c42254c3b2990a023108534f0ca28640922884d3c32a0990248a1134f0ca86240922824d3c32a1908248a05350eca2864089a484d43b2a0990226911350eca8624089a424d43b2a190822690552f0ca286409218854bc32a099024861152f0ca862409218254bc32a1908248605530eca286408994854c3b2a0990226511530eca862408994254c3b2a1908226505241102c8238007e385) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x28c1b420baa3b2b29c128c3b4b9b2a01219084bb5c21a90870a1912ed70864a21c28624bb5c2190a870a185881441300d00a2068207e067) c1aZ)
 (c1aU 0xec6a06c4608a4c8aed0c6aea86c824e241809505240c20a8219007e007) (c1aN c1aZ
 (c1aU 0xc2eaca70e8ca82a9042cee864a46824601811221140c8260450838007e008) c1aZ))
 (c1aU 0x3843298b04192a2a3b1ba0c4a8b3ba9a31209905d3b412081acb1a2174ed042806b2c6845d3b410821acb1a09730ce6420a92be8134c53a10829cada01530ec64a820e4e0854c3b1a9208393811530ec6a8420e4e0254c3b2299084a1221530ec86a4212848454c3b2192884a1209530ec8a6420fbc2854c3b21a9083ef091530ec864a20fbc224d3c328a190476a2134f0ca826411da844d3c32a1890476a0934f0ca286410ca484d3c32a099043291134f0ca862410ca424d3c32990a048c62134f0ca46281231844d3c32909a048c609441102c8250438007e2e6) (c1aN (c1aN c1aZ
 (c1aU 0xa6c0ae68cc8ae8c468ca26ca4282640194162108288850449038007e008) c1aZ)
 (c1aU 0x2caeec6490a0ca90c6492f0268ec668424a172ed064802bac6845cbb419020aeb1a0972ed06420a9abe813d34c290821eada01530ec684a217360454c3b1a29085cd809530ec68a421aac8454c3b1a12886ab20934f0c8a26415fa844d3c322989057ea0934f0c8a26416da444d3c32298905b690934f0ca84261a81844d3c32a09186a06094211030c0c8250438007e1c7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLLLR : E19B.Tree :=
  c1aN c1aTLLLRL (c1aU 0x1002a728ec6eca52850eca8730eca886c432a9064201750ce86420a376905d4339a10828dda21750ce64820a376845d433990a028dda093174ca8640235e805d343a190828dd94174d0e68420a376485d3439920828dd91174d0e64280a376424c55b2a19008d7901530eca6428019e1054c3b1a90a0067821530ec64a28019e0454c3b190aa0067809570ce86420a3759055c339a10828dd621570ce64820a3758455c33990a028dd6091374ca8640235d8055b43a190828dd54156d0e68420a3754855b439920828dd51156d0e64280a3754244d5b2a19008d7501350eca6428019d104d43b1a90a0067421350ec64a28019d044d43b190aa0067409530eca642802d49054c3b1a90a00b5221530ec64a2802d48454c3b190aa00b5209530ec8642a028c80d4bc32990a00b514152f0c6a42802d44854bc31928a00b511152f0c642a802d44254bc32190a80a310334f0c2a864030a904d3c328a1900c2a2134f0ca8264030a844d3c32a18900c2a09350ec2a864030a504d43b28a1900c2921350eca8264030a444d43b2a18900c290952f0c2a86403099054bc328a1900c262152f0ca826403098454bc32a18900c2609530ec2a86403095054c3b28a1900c2521530eca826403094454c3b2a18900c2509084c8238007e6c4) c1aTLLLRR

set_option maxRecDepth 100000 in
private def c1aTLLL : E19B.Tree :=
  c1aN c1aTLLLL (c1aU 0x49c133aa81239c343832a191b3924aa131c4c2a3b0885d3438aa19003324174d0ea286400cc885d343aa099003321174d0ea862400cc825d343aa1908033205750ce2a86400cc505d433a8a190033121750cea826400cc445d433aa1890033109750cea864200cc415d43b0aa1900330c1750eca286400cc285d43b2a0990033091750eca862400cc225d43b2a190803308534d0e2a86400ca904d343a8a190032a2134d0ea826400ca844d343aa1890032a0934d0ea864200ca814d4338aa190032941350cea286400ca484d433aa0990032911350cea862400ca424d433aa1908032905350ec2a86400ca304d43b28a1900328a1350eca826400ca244d43b2a1890032889350eca864200ca2154b438aa19003264152d0ea286400c98854b43aa099003261152d0ea862400c98254b43aa1908032605530ce2a86400c95054c33a8a190032521530cea826400c94454c33aa1890032509530cea864200c94154c3b0aa1900324c1530eca286400c92854c3b2a0990032491530eca862400c92254c3b2a1908032485c0238007e5a3) c1aTLLLR

set_option maxRecDepth 100000 in
private def c1aTLLRLL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x13b2822b2bb12b2318a43c23a98a1990854c3b2a19086c7189350ce8a6421b1460d4dc3a08129ec318134f0c4a82617f4414d3c312a081de910352ed064820b7b420d4bb40a9a015c888334f0ca6480370940d4b43990a8258a183821441210c08b4068407e127) c1aZ)
 (c1aU 0x9c03210290c3b22b1b3c18a41a2baa11884d33c19228843b08934cf06482a10ec214d33c192082c3b08374d0e468a210ea425d34391a0a843a90574d0e46820b0ea40cdc3b2a1188414609370eca84261051814dc3b2a1081c1460336d0e86a4212f16454c3b2a1810cba589530eca864032e96154c3b2a19084ba5832d70ea864212b9604db43a192883be50936d0e8642a0ef9414db43a19082bbe50356cf0684a20ef92255b3c1a10a83be48556cf068420aef920d4b43aa190848218952d0ea862412086154b43aa1881482183811421340c40aa007e2e6) (c1aN c1aZ
 (c1aU 0x138b32a01b8c3342b8a32a2cbc2299189054bc322918878129156f2c46a029dfca054c3b19200af7c6c1530ec64802bde9a0cc3d329081a778681803409140c10a2098830407e0a8) c1aZ))
 (c1aU 0xe0ca8ec0a9304704ad2b068f0ca8652864ec2642150f2c864a20a6c42543cb2190a829b10550f2c86420aa6c40d43b4a1928829b08950ed28642a0a6c21543b4a19082a9b083530ec86a420a530254c3b21a890294c05530ec86a204a5300d44bb1a2908294a09512ec68a240a5281544bb1a2881294a03530eca86420a3a4254c3b2a189028e905530eca86204a3a40d4c33aa190828e889530cea86240a3a2154c33aa188128e88381144122078007e245) (c1aN (c1aN c1aZ
 (c1aU 0xaed0e08ca6ca8ee2c6b0a6c86cf082468224152ed0a84207c7420d4c3b091822f18a0352f0c24068bc6240d4bb4081922f14883841421211108c0478007e087) c1aZ)
 (c1aU 0xe030a690eac086cac4e306c2f048ce48624a1530ec6a84217751054c3b29a1085dd421530ec6a842174c5054c3b29a1085d3121530ec468a215fa9054c3b19228857ea21530ec468a215325054c3b19228854c921530ec62a8414919054c3b09aa10524621809203090c8250438007e147) (c1aN c1aZ
 (c1aU 0xe8ca684ce0ca866e2cead0ac504262a481241121090c82a0850438007e008) c1aZ)))
 (c1aU 0xc2ac0ae2473104ae86ca28ee490d086a8642150f2c68a4206dc44543cb1a12881b710952d0ea8260466b8454b43aa188119ae08d0f366420a880b804d3b429a010a00c1134ed0a60842803025d3c32a10981fec0552f0c8a42067f2c854bc32a18811fab1152f0ca826047eac234c3d91882a1f8b01730ec86a402552845cc3b219280954a09512ec8a420657a80dc3cb1a29081e091170f2c684a20782425c3cb2a10981d290572ed068a4205b2245cbb41a128816c889370ec68a4025e1844dc3b1a1280978609314ec6a84206f8c44c53b1a92081be30984142128458207e305) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x283390233a8132bc0b2a3c21b4ac118a1990854c3b122818e3f103530ce48a0638fc20dcc3b28921861a903730cea2486186a20dcc3b10a821ef6603730ec8a6403b6940dcc33a29900eda483805409240c10a2038807e0e7) c1aZ)
 (c1aU 0x690ecb0eca868e6a26ca48ae82ceca64424201530eca864213ee0154c3b2a1900cfb8034ed30648a213e44153b4c192280cf91034ed1264a8213e42153b44992a00cf9083730ec8a64213e3015cc3b229900cf8c03712eca864213e2815c4bb2a1900cf8a0344122091088878007e146) (c1aN c1aZ
 (c1aU 0x40ec8c402acca8e6e90ac8e6a6286241530eca80463e5c40d4c33aa0118f5d083370eca62049e4940cc5bb1a900a786303805409210c40a2098868407e088) c1aZ))
 (c1aU 0xc2a0a50084aecae2c870eca2d048e8642614f2d08640a2cf42153cb421900ab3d08372f0c6840a2cf2415cbc31a100ab3c903530eca48260f998154c3b292081be660356f0c6840a2bf94155bc31a100aafe5032f6d08640a2bf8a14bdb421900aafe283530eca84260bb06154c3b2a1081aec183811441308c88a2007e186) (c1aN (c1aN c1aZ
 (c1aU 0xca8e8c28e4ca4c8c82aca304426a6601350eca86241d0a2854bc32289907424c1941621082c04a1050838007e048) c1aZ)
 (c1aU 0xacc0e6a900ac630e84aeec86b04682864421841421211108c0438207e007) (c1aN c1aZ
 (c1aU 0xca06ec44eec2a4a8cae8c2846a8621809441285120c04a0261058207e009) c1aZ))))
 (c1aU 0x3aca131c3192c23842a1931b8cc23b22cb1aba08905d3b42190828e3a4174ed068420a38e885d3b41920828e3a1174ed064280a38e82545b4aa19008f7a0152f0ca642802c61054bc31a90a00b182152f0c64a2802c60454bc3190aa00b180956ed086420a38d9055bb41a10828e362156ed064820a38d8455bb4190a028e3609156d2a864023dd804d3c32990a00b144134f0c6a42802c5084d3c31928a00b141134f0c642a802c50254c3b2990a00f5241530ec6a42803d48854c3b1928a00f5211530ec642a803d48254bc32190a80ef20352f0c8642a02d43054bc31a10a80b50a152f0c6482a02d42454bc3190a280b508934f0c2a8640352904d3c328a1900d4a2134f0ca82640352844d3c32a18900d4a09350ec2a86402e2504d43b28a1900b8921350eca826402e2444d43b2a18900b890952f0c2a86403519054bc328a1900d462152f0ca826403518454bc32a18900d4609530ec2a86402e15054c3b28a1900b8521530eca826402e14454c3b2a18900b8509104c8238007e564) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xc8ae0c8a604c6b04aec6d0850a642c426e281530ec6a4821adb0254c3b1a90a06b6c0550ed264a821afa22543b49928a06be88514f2ca4682176142453cb2918a05d8505811441221180b0268007e0c7) c1aZ)
 (c1aU 0xe06caa070e2c0ad06e8690ed2846af08482442152f0ca84260d7c4154bc32a1081b5f10352ed0a84260d7c2154bb42a1081b5f083730ec2684a121a815cc3b09a102c86a03530ec2a684130a4154c3b0a9a014c2903530ce2a684130a2154c338a9a014c2883370ec6284a1219814dc3b18a102c86603350eca26841309414d43b289a014c2503350cea26841309214d433a89a014c2483841421210c0838807e206) (c1aN c1aZ
 (c1aU 0xc0a2e704ea6ec8a2ca2acec846e84268401241120c82a1090860438007e008) c1aZ))
 (c1aU 0x4ba32b0229bc43a291a3b280b2a392b41899108543cb2a118838b185752ec64a820e24604c3d31920a838710550f2c64a208e0440d43b4a190a837f08572f0c8426a0ddb015bcc31209a8376a0550f2ca82460b42214c3d30992a036a5052f14c624a80da8c14bb54190a282ca18581144122090868207e166) (c1aN (c1aN c1aZ
 (c1aU 0x22b3b03a2a840a3b2a23b1b9ab0991910843d349828a1732d01805421110a408886023a007e028) c1aZ)
 (c1aU 0x3aba0132c1932c32c13b2a0a2c38a19188544bb219280dfaca0d156e62048b76b205cc3b211a885c8c05530ec684a037eab03545b898122ddaa81712ec486a2172281543b4aa1180d3288380944122118491070207e0e7) (c1aN c1aZ
 (c1aU 0xc2d0ea0ca8e2c66a2f0c6ae86a4244818114212030c0c82a0850438007e009) c1aZ)))
 (c1aU 0x382b1d4894241b2a3b2a1b218c218abaa3b1091005cb3c08299227191172cf0206a489c6425cb3c08192a2719053156c8a64209ce404d3c3118aa01bd81134f0c46a2806f6024d3c311aa081bd80536ed002a6489c5844dbb4009a9227160936ed00264a89c58144dd32a1908273601530ec642a806f50454c3b1928a01bd409530ec64a8206f5014d3c3118aa024121134f0c46a280904824d3c311aa0824120534f0c24a86087480d4c3b190aa0241111530ec64a2809044254c3b192a08241105530ec42a86087440d4c3b2a0990259091530eca862409642254c3b2a190825908552f0c86a4206024454bc321928818090952f0c8642a0602414d43b1a2908180611350ec684a20601824d43b1a10a8180604c82a4052038007e3e5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xe0a8ca06ce8086ca430ceea6cc46ea4622481530ec8a64219b51054c3b2a190866d421530ec8a642174c3054c3b2a19085d30a1530ec468a21baa9054c3b1922886eaa21530ec468a218825054c3b19228862092152f0c26a841b799054bc318aa106de621809203110c8250438007e147) c1aZ)
 (c1aU 0xc30aee030a80ca8cb04e9246b08c6e6844621530eca8640359e00d44bb2a1908565203405111088c20a4058207e047) (c1aN c1aZ
 (c1aU 0xc40c6a04e66acca82ca482a868421530cea24807db220cdc3b0a9201f68503821441211188c08b4068407e048) c1aZ))
 (c1aU 0xe0b1262c870ae0ca862a8d0304ecec4a8424861530ec64a280e360454c3b190aa038d809350ec4286a11b4844d43b109a2846d209350ec8642a117480cd3c30921a846d11134f0c2468a11b4424d3c31a10a845d103350ec6482a0a94244d43b190a282a508952f0c684a20f518454bc31a29083d4609530ec864a20f514454c3b21a9083d4509404c82a4092038007e1c6) (c1aN (c1aN c1aZ
 (c1aU 0xbb1308293313aa329c29a3a9a2190854bc30a11a876b2a1530ec2a6481da4a0cd3dc288121f61281530ec6a2841d7480d4c338a1281f2b08374f0ca60285d5920d4c3381a128f24283841405110c20a0898474007e0e8) c1aZ)
 (c1aU 0xea4cace80ea48aec2d046e6c8a286642134f0ca84261a2c414d3c32a1081e8b103350cea462817f4214d433a918825fd08352f0ca268418aa4154bc3289a0162a903152ec6248a1a1981454bb189202e86603134ec264a81a08c144d3b099282682303841421210c08aa059007e147) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLLRLR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xe8e0ca862eca2c6b0e4a26a6ec4264c481530ec6248a1a7a8154bc309922869e905883411241120c0878007e047) c1aZ)
 (c1aU 0xc508aec8a64f0b08e6e6490eca28ad06262401530ec64a82133e0854c3b1a92084cf811530ec6a842133e0254c3b2a19084a1421530eca684212850454c3b2992084a1409530ec8a64213442854c3b21a9084d1091530ec864a213442254c3b2921884c4a21530eca846213128454c3b2a19084c4a09530eca84260e0a4854c3b292098382911530eca42860e0a4254c3b292188488621530eca846212218454c3b2a1908488609241102c8250438007e246) (c1aN c1aZ
 (c1aU 0xa4cec4ae2ac0ae8c46ae68c62886241409211104c20a4098268407e008) c1aZ))
 (c1aU 0xac2f00ca8f0d264086eca63092c54b22e68424150f2ca84620cfc61543cb2a118833d183752eca84620cec604c3d31920a833910530f4c64a208cdc40d43b4aa109833108550ed2a84206cb420d3b44990a282b4885512eca86420c9968544bb229908316591512ec8a6420c51614b53c2118a830a58130f4c6248a0bc1414d33c1892282dc485530ec8a6420c98f054c3b2a1908316391530eca86420c50e14d33c1218a830a3812f14c2648a0bc0c14b53c0992282dc2852ed506428a0b18614bb54190a822ba183811441220e0290807e2c6) (c1aN (c1aN c1aZ
 (c1aU 0x2bb23243a9b2a12a389bb423129098990054c3b2299087271038112210c0c8260850438007e028) c1aZ)
 (c1aU 0x12c3382b203b289a2bbb2a243118a191884c3d32a18905f710530f4c86a2057f440d43b4aa18905e308550ed286a2057d420dcb3c109a2853288530f4c246a816b9414d33c118a28588485811421240e029083a007e0e7) (c1aN c1aZ
 (c1aU 0xaccae906ca84a8e6ec28e4a4286264018112411030a0c8260850438007e009) c1aZ)))
 (c1aU 0x3944a8a3322993c29a430c21bcbb28a3992989005d3b421081aa2da4174ed048206a8b6885d3b410a01aa2da1174ed042086a8b6825cc3399082a22fa04f4d706420a88ae8054c3b12a188221841530eca486208860854c3b2a1188221811530eca864208860255bb429908219f64156ed06a420867d8855bb419288219f61156ed0642a0867d8244b5b99082a233601530eca864207bd1054c3b2299081ef421530ec86a4207bd0454c3b2192881ef409530eca8642089c9054c3b229908227221530ec86a42089c8454c3b219288227209530eca8642088c3054c3b2299082230a1530ec86a42088c2454c3b219288223089530ec4a86208729054c3b29218821ca21530eca846208728454c3b2a190821ca09530eca642806ba5054c3b1a90a01ae921530ec64a2806ba4454c3b190aa01ae909530ec4a86207699054c3b2921881da621530eca846207698454c3b2a19081da609102c8250438007e4e5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x1b24b3aa023a92a141aa0bba1290989b04d3c32299085ef083530eca80463aeb00d4c3b228091ef4503941620a0489048838007e067) c1aZ)
 (c1aU 0x3213c2b0aac391829339a3b32a09a19085c3cb2a118852d805530ec8a24074ad00d44bb2a0901d2b203111088c40a2098268407e067) (c1aN c1aZ
 (c1aU 0x2ba1b3882b130bab9318c3b110a299a054c3b2a0811fa64c1a41520c0290489060838007e028) c1aZ))
 (c1aU 0xecb046d04a8e8b0e6cc2a702a52e52286286401530ec4a8620cec4254c3b12a09833b105530ce4a8620cec2254c3392a09833b085730eca48620cea425cc3b29209833a905730cea48620cea225cc33a9209833a885370eca84620ce9424dc3b2a109833a505370cea84620ce9224dc33aa109833a485c03240a2061038007e186) (c1aN (c1aN c1aZ
 (c1aU 0x281b40bb39c23228ab40a2bb9a2a10919005d33c0a819275392172cf042086bd6642355bc0811a2f49901530eca82641c7e084d43b22899073f421350eca82641cec4854c3b289a107309212030c0c82a1060850438007e0e8) c1aZ)
 (c1aU 0x3012c2a3381b392a0bb394232a18a1918853c4b2918a0679105530cea642817942154bc3298920654c05314ec2468a19d1814bc53118a28626305841411220a9090858207e0a7) (c1aN c1aZ
 (c1aU 0x68eac8ec4c2a8a4c8ec4a42a626801a41520c109088846024c038007e009) c1aZ))))
 (c1aU 0x40b3a2c8422b1983932a4ac3b220c9baaa4c118904dbb411a88219361136ed0462a0864d824dbb411882a19360550cf2a86420645804db3c11a88219351136cf0462a0864d424db3c11882a19350550ed2a86420645404d43b21a90814f411350ec864a2053d024d43b2190a814f405530ec6a842063c8454c3b1a920818f209530ec6a428063c8154c3b22990818d20352f0c6a842063c4454bc31a920818f10952f0c6a428063c4154bc322990818d10334f0c8a26405aa844d3c322989016aa0934f0c8a64205aa814d43b22899016a911350ec8a62405aa424d43b22990816a90552f0c642a804718454bc31928a011c60952f0c64a8204718154c3b190aa011c511530ec64a2804714254c3b192a0811c5058410a0c8238007e3e5) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x28b13aa884313833992bb223a99a1209854c3b192a086d7805530ec64a803b5e00d4c3b2a1900dc4705530eca86421711c0cb43d992a086e4701570ec8a6421a098155c3b229900e8260336f0ca84621a09414dbc32a1180e82503370eca86421661214dc3b2a1900d984834f30c64a821838c153cc3192a00e0e303411221188c08a9094007e1a7) c1aZ)
 (c1aU 0x2ba1b0320ab923b2b2a0aa139c3b0a10998054bc32a0901b1908552f0ca82460c6420d4c3b2a09903fec05530eca82604ffb00d4c3b2a0990480905530eca8260520240cd43b2a11884a84c1350ec8a2461299214d43b228901ca6483a4152088861038007e126) (c1aN c1aZ
 (c1aU 0xc02e808ac0c8a24cf0a62e6e4ca46a2648134f0c6a8241e744454c3b1a2908747091350ec8a4261de24454c3b2a1188798611841421202c82a0850438007e088) c1aZ))
 (c1aU 0x4232832a42ba30cb24b89280a49bc299309199054bc30a92183db105730eca28460f6a8154c3b2a19083d8781530eca86402c01c154c3b2a19082fe70350ed2a86420f59c055bc32a118835a6a172f0c8a4602de9a14bc5b2099283d4681174eca86240f498145d3b2a1900bd0603370ec8a6420d697054c3b2a1900b7a5854f70c2846a0f51604dbd32289903d250536f4c8a4602f4140cdc3b2a19082dc48556f0c8a4620ed8e44dc3b2a19083b6389530eca86402e88e14dc3b192a08390380f752ca86420d90c13dd4b2a1900b48303536ec6824a0a78a144bdb2190a829e185883411240c0892007e326) (c1aN (c1aN c1aZ
 (c1aU 0xe2ce02cace8a09250a2c8650a6c86a44621805403111088c20a4058407e008) c1aZ)
 (c1aU 0xd030d28ae090eacc0ae24b0686eb046482461134ec48a2618f3223c5cb0a1a9063ac81370ec2a08658e300c54bb120a9863ca90f712c28a6418eaa04c5bb0aa019638a0380541120918294062007e0c7) (c1aN c1aZ
 (c1aU 0x8eaac06c4cea62ec4ae4c426862a81a21541082c049088904a038007e009) c1aZ)))
 (c1aU 0x39c32b832a08123b29b0ba4211b3489a4109a854c3b2a0990265091530eca862409942254c3b2a190826508552f0ca8620464a4454bc32a098119290952f0ca8206464a4154c3b2290819f68a1530eca842067e22454c3b2a09019f8889530eca820467e2214d43b229881192611350ec8a2604649824d43b22881919260534f0ca842067d9304d3c32290819f849134f0c8a24067e1224d3c32288119f8485a41520c0238007e225) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xaec8ca86e8c6ed0a88e2ac5106e4a24604214f2d048a6217642253cb41228985d908572ed084a621762225cbb42128985d8885530eca84621c206254c3b2a1098708185811441300d00a2068207e0c7) c1aZ)
 (c1aU 0x80a330ec6aec8c4aec28eec4b0ae86424660152f0c462a815e6024db43a1018ad9554136d0e260a49635425c53b22909858550134f0c462a8144d024d43b109aa05ab209350ec4268a169c80cd3c3109aa055d10934f0c4268a150c40d4bc3229188572509084c82a4092061038007e147) (c1aN c1aZ
 (c1aU 0x6eac80a8ec4aca82a84ceca442626801530ec8a6421d4c20d4c3b2a0901fa6c03a415209088906044c038007e048) c1aZ))
 (c1aU 0xd0ea10e2ca6ca8ea912e64e46c8a7250862421530eca862410b44154c3b2a188142d103530cea862410b42154c33aa188142d083530ce86a420efad054c33a1a900bc0b05530ce86a420f02c0bcc352028994a0b01530ec86a420efab054c3b21a900bc0a85530ec86a420f02a0bcc532028994a0a81512ec824a6125a81544bb209281c96a03530eca26840dd24154c3b289a01374903530cea26840dd22154c33a89a01374883350ec246a81229814d43b091a8248a603512ec624a811a0c1544bb189282468303512ce624a811a0a1544b3989282468283821441210c085a007e306) (c1aN (c1aN c1aZ
 (c1aU 0xc40ea268e4cad08e8b04ce88a2646214f0d246820bdd420d4bb411882a72ac03350ce6420a9d3980c3cb5118822f2c283811409221140b0888459007e088) c1aZ)
 (c1aU 0x2bb0829333a9030a98ac3a432139a10a184c533992a00db5083750ec84a6036d240d5c3b121a80db4503316cea864036d0a0d4c3b2a1900d76183821441304c84a0861007e0a7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLLRL : E19B.Tree :=
  c1aN c1aTLLRLL (c1aU 0x60c90552a2e4f2cb08eca86a86313062ca64c8a2401730cea6420838e905cc339a90820e3a21730ce64a20838e845cc33990a820e3a09730ce64208a3868153c34aa19008dfa0172cf0a64208376505cb3c1a90820dd92172cf064a208376445cb3c190a820dd9092d4f0a8640236e4054c3b12a1880bd841530eca486202f60854c3b2a11880bd811530eca864202f6024dc33a990820d9641370ce6a4208365884dc339928820d9611370ce642a0836582435bcaa19008d7601530ec4a86202151054c3b292188085421530eca846202150454c3b2a1908085409530ec4a86203549054c3b2921880d5221530eca846203548454c3b2a19080d5209530eca8642034c80d4c3b12a1880b9141530eca486202e44854c3b2a11880b9111530eca864202e44254c3b2a19080a7103530ec4a862030c3054c3b2921880c30a1530eca8462030c2454c3b2a19080c3089530eca6428031a9054c3b1a90a00c6a21530ec64a28031a8454c3b190aa00c6a0952f0ca642801ca5054bc31a90a007292152f0c64a2801ca4454bc3190aa0072909350eca64280239904d43b1a90a008e621350ec64a280239844d43b190aa008e608c8250438007e644) c1aTLLRLR

set_option maxRecDepth 100000 in
private def c1aTLLRRL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x3b2830a9ba432940a33a192ba931099a0054c3b2a09905d0c11530eca862417430254c3b2a0990594911530eca862416524254bc32299085fe8c1530eca826417c22454c3b2a18905f0889a215410826044a038007e0e7) c1aZ)
 (c1aU 0x2a10ec4e0b0620c48acae8e84c8ca6864261134ec684a20f0c8244d3b1a10a83c3205134ec68420af0c80cc3d32192883c310930f4c8642a0f0c414c3d3219082bc310330ed4a84620c84224c3b52a109832108530ed4a84206c8420dd43b2a1188482c09750eca8426120b015d43b2a1081c82c0330f4c86a420d4a424c3d321a89035290530f4c86a204d4a40c4d3b1a2908352609134ec68a240d498144d3b1a2881352603821440ac05a031007e246) (c1aN c1aZ
 (c1aU 0xe202e50c60c4aca48acea68ca6848261516ec60a825e1a80dcc3b2010a9f7a903730ec6a4209c9220cd43b01209af805038054412111a0c2068430807e088) c1aZ))
 (c1aU 0x8ec2b08f302d0c0e324aea4ca708ca86646421530eca86420b460154c3b2a1900acf8036f30ca84602a9d215c54b1922882cd48152ed064a820b2d0154bb4192a00ac940350ed2648a20b1c215bcc32290982c4a056f12ca84260b12415cc339229882c260572d0e84a620b09414d3b42a10982a2485241120c0889038207e186) (c1aN (c1aN c1aZ
 (c1aU 0xe02a880c2b0ca80b0e62ca886ecc6464421350ec6a8025c8aa13cc53109aa0720a81203105088c4092061058207e048) c1aZ)
 (c1aU 0x2b9302b0b1a42ba3292a3b923420991884c3d32a18905ed10530f4c8a62057ac40d43b4aa18905e108550ed28a620579c20dcb3c118a2852c88512f4c6248a16b94154b43891aa0588485811441220e0290839007e0e7) (c1aN c1aZ
 (c1aU 0x3ac32032a3a8b29c3ab930943b1909990a03dd4b2a19087ad881409211104c20a4090278007e028) c1aZ)))
 (c1aU 0xc10a8e208a4c330e68eca12ea31068ce6ca8642414f30c86a042704a253cc321a9009c12854f30c86a420704a0dcc530812a1a1d281314eca8462086c824c53b2a109821b205314eca8420686c80cc3d32a118817310930f4ca842605cc414c3d32a108197310350ed2864a2048c22543b4a190a812308550ed286420a48c20cd43b229908120e09350ec8a6240483814d43b229881120e030cf34a02864863805cc3b2192881c2c09730ec8642a070b015cc3b2190829c2c03530eca8642085ab04d3c3229908214a8934f0c8a6240852a14d3c3229881214a8314f2c402a8684aa04bdc3212988210a092f70c84a260842814bdc3212881a10a032f14ca486206e2424bc532920981b89052f14ca482066e240dc3b4a11a8820e88970ed28462a083a215c3b4a11882a0e883134ec68a4204d98244d3b1a2890136605134ec68a2044d980cb5bc1922881142892d6f06482a0450a14b5bc1920829142838214405a031007e505) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x303a883ab402b1a43b2a2439929421a11890854c3b212980e45103530ce84a60391420dcc3b121a80e44903730ce486a0391220cdc3b192a00ef6603530eca86403ba140d4c33aa1900ee8483805409220c10a4038407e0e7) c1aZ)
 (c1aU 0x322c342b923a4940b2b2a1a941ba3a90b19088054bc322918850c90952f0c8a42614324154bc3229081d0c903350ec648a21421824d43b1920a8508605350ec64820b42180cd3c311a28850050934f0c4682a1401414d3c311a082d00503c81241120a1038007e126) (c1aN c1aZ
 (c1aU 0xc850e28ad0c8a82c26af0ec4a66a246401530eca84261e650854bc322899078f121530ec8a6421c7c2854c3b2990a077e921841202c82a0461050838007e088) c1aZ))
 (c1aU 0x10ea4c6e0e6b088ea4c6b0ce3284ca826421134ce6a82051446144d339aa0904511837530e820a6513c6053c4b2992083cf10950f2ca64280ed441543cb2990823b5103530cea84260f342154c33aa1081bcd083152eca8624101981454bb2a1881406603152ce6a8042c8921454b39aa009322483134eca68042c78c144d3b29a00931e303530eca86240c486154c3b2a1881312183811421240d40a8807e206) (c1aN (c1aN c1aZ
 (c1aU 0x4c2c62ec6884cc2a46ae8a64a2814d0f228a605d5420dc33ca0a990754885809441304d02a2068819007e048) c1aZ)
 (c1aU 0xe2acaf06920a8c4d02ec2a9084d0a4682461530ec6a84219b45054c3b29a10866d121530ec8a64217743054c3b2a19085dd0a1530ec468a2199a9054c3b192288666a21530ec42a86188a5054c3b092a18622921530ec468a219799054c3b19228865e621809411202c8250438007e147) (c1aN c1aZ
 (c1aU 0xc8c2ae4c0ac86c8eea68a64286421811409203104c40a2098869007e009) c1aZ))))
 (c1aU 0x1c0b4a3ab3aa18c4aa43b1c3948a32a19398aa310804d43b299082111241350ec6a4208444884d43b192882111211350ec642a08444824d43b19082a11120534f0ca64208424504d3c31a908210912134f0c64a208424444d3c3190a8210910934f0c6420a8424415d43b299082110a41750ec6a4208442885d43b192882110a11750ec642a08442825d43b19082a110a0574f0ca64208422505d3c31a908210892174f0c64a208422445d3c3190a8210890974f0c6420a8422414dc3b29908210c641370ec6a4208431884dc3b19288210c611370ec642a08431824dc3b19082a10c605c8050238007e324) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x331903ac4a48241398b2b93242abb18aa19083cd430a91a0690e20f34d024a681a43843b54c0a192867ce030ed526a84039c3803cc532891a0690d40f2d5042a681a43443b4d420992867cd030f4d2a684039c3403cc352909a0690cc0f2d144a2681a43283b4c521892867cc830f52ca864039c32054c3b190aa065ac03512ec864a2180a80d43cb1a128860290350ed2648a2180a20c54bb2990a060460314f2c6a428181140c53b49928a060448380940524112109038407e267) c1aZ)
 (c1aU 0x10e8a84aec70a8710e6a4d08caec248ae246021314eca8642111c844c53b2a1188447209314eca8426111c81544bb2299084e4a11512ec8a462139282544bb2290984e4a0570d2e68a42139a445c34b9a12884e690970d2e6842a139a414c533aa19084e2291314cea84621388a24c533aa10984e2285841421180c8070207e186) (c1aN c1aZ
 (c1aU 0x328338ab22c2bb21c123cac123a1189908544bb2a1009f96991530ec8a0427e5a62454bb10aa18794981803409211104c20a4068207e068) c1aZ))
 (c1aU 0x3830a833aa1ab09ba2bc09a2b43b191218904c3d32a18813b3103152ce8642a0ec42154c33aa1081baf083350cea86024eb300cc533a298093aca03350cea86204ea120cc533a298813a828381144122098870407e0e6) (c1aN (c1aN c1aZ
 (c1aU 0xace0ca880b0e2d06ac8c4ac4e624686421805403111088c20a403a007e008) c1aZ)
 (c1aU 0x8aed0c8eb2ae8a0e28c4c907046ae246642152f0c48a0278b440d4bc3022909d5108352f0c2846a18aab054bc31a0928628a82f512ca42087882a05c4bb28821961aa03730ce804a2755220cd43b010a1ae10603530ec64a803820c0d44b3990a82540283805441208c2091058807e147) (c1aN c1aZ
 (c1aU 0xc24cc042ec8a6eb04e2c86a4882a61530eca86421ec9644b5c3aa09907b05818114412a1104c20b4088860207e049) c1aZ)))
 (c1aU 0xe8c250ae08ca5122a5068a508c70ec26e92a60240ed152a642089cc903b4549a9082273220ed15264a2089cc843b454990a8227320972d50a642089bb105cb541a908226ec2172d5064a2089bb045cb54190a8226ec09530eca642809fad054c3b1a90a027eb21530ec64a2809fac454c3b190aa027eb09712eca864209f2c04bd45a19082a62a412f51668420a98a884bd45992082a62a112f51664280a98a8253c5ca990822569414f1726a420895a4853c5c9928822569114f172642a0895a4253c5c990822a32904f1572a64208640d03c55c9a9082190320f157264a208640c43c55c990a8219030988150068418207e345) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x8eacc0e2a90a0690e8e6cace686ac62444210f52c42a861c1b2054c3b10aa01f00c03811409084a4052038207e047) c1aZ)
 (c1aU 0xc2e50aac2e48ec064aeac6eca8688426152ed0248a0763d00cd45b8091aa58d2814f2d0248a0762c80cc3b510aa18589085821140a0898270449007e087) (c1aN c1aZ
 (c1aU 0xbb1384310aac131b8a33a9a29a1209854c3b2a190876a705530eca86421db1c0cb43daa19087a8701750ec4086a3e4980cd3c3011a28f9250352ed0a84261d5920d4c3b192a00f803038054412091a0c20ac091007e0e8) c1aZ))
 (c1aU 0xca0b0ce26e0cb0826ac3308f084d286e4864241350ce84a6210eac84d433992a00c3cb05350ce64a8210f2c0c5bb4a29810c8cb01350ec84a6210eaa84d43b192a00c3ca85350ec64a8210f2a0c5bcb229810c8ca81730ec2a846122a815cc3b0aa101c8aa03730ec2a486106a415cc3b0a9201c1a903730ce2a486106a215cc338a9201c1a883530ce48a6210e9d054c3391aa00c3c705530ce46a8210f1c0dc3b4aa1810c8c701530ec48a6210e9b054c3b11aa00c3c685530ec46a8210f1a0dc3cb2a1810c8c681370eca28461229814dc3b28a101c8a603370eca24861069414dc3b289201c1a503370cea24861069214dc33a89201c1a483314ec6428a0d28c14c53b190a02b4a303314ce6428a0d28a14c533990a02b4a283841421211188c0807e406) (c1aN (c1aN c1aZ
 (c1aU 0x2b3b029a3832a14b8a43ab2313a918a091854c3b2a19087712038094411110a0c8250438007e028) c1aZ)
 (c1aU 0x33a2832a3a042993230c438930c39a091992854c338a921869d085730eca28461a724154c3b2a19085a260552f0c6248a1469415cbb409a12851a485c03211140a088a038007e0a7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLLRRR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x31023b11c02b9aba0b39943429a2a1889054c3b1a92086ccb21530ec6a4821b12c134c3d990a826b0b01730eca842619da815c4bb2a1881686a03730ec286a41942415cc338a1a905c288534f0c62a841b514154c3b1aa09063c305809421241182c1068807e127) c1aZ)
 (c1aU 0x3c028a31b4c0a82bb09422bb23b1a994c19210854c3b2a19083a3884f752c64a8213762054c3b192a084db805530ec64a80333600d4bc31a128836b10552d0e4a2860b2c215cc3b21a90836aa05730cea48260b2a214dc3b2a189046a60556f0c8a26411a9414dc3b2a19084d6485411240c0892038207e166) (c1aN c1aZ
 (c1aU 0x382c31a032a3422933ba8b193439089992054c3b22990878f103841220c8290861050438007e028) c1aZ))
 (c1aU 0x382328c234c28b3a2a8438c93239ca91b9199084dc3b2a1900b5b885370eca86420d6e20c4dd318092a359881530ec64a820d5e0154c3b192a00b5780352f0ca24860d544154bc3289201b5510352f0ca26840ae42154bc3289a012b9083530eca86420d4aa44d3c31a2900b50a8534f0c68a420d42a0bd44b082921b4ea81712ec68a240d32815c4bb1a288134ca03730ce48a260aea215cc33922881aba883572eca84260d298155cbb2a1081b4a6036f50c6284a0d20c15bd4318a102b48303516ce8426a0ad8a1545b3a10982ab6283411220c089405a007e2e6) (c1aN (c1aN c1aZ
 (c1aU 0xc2eca8c104e20b2270ea48eec868a646421530cea86421cb9c254c33aa118872a70530ed424a681ca1c054c3b2a118872e691530eca86421ca9a14c3d3091aa0728681805403111088c20a4098207e0c8) c1aZ)
 (c1aU 0x308318c3ac32a1231c2c1a3cd3a0b21a910854bb42a1900e0508352f0c64a8217aab054bc32921885fca8952f0ca486217a2a0bcb5420190adcca81530ec40628b6c280d4c3b1922885ea9c1530eca468217f26454c3b291a085e8982f34d080462b7326054bc31009a2db090352ed002648b59a20cd3b4081922d36483314ce64028b680a0cc353990822da0183821441211108c0472007e1e7) (c1aN c1aZ
 (c1aU 0xecaca8e0ca68f04268ce8e4c4826264a18212031110c0c8290850438007e009) c1aZ)))
 (c1aU 0xf0c8086c4af13250c2a8eac6f0e8cb2a6842642152f0ca846206cc4254bc32a10981b310552ed0a846206cc2254bb42a10981b3085314eca8640256b824c53b2a181095ae050ed52a86420953804c53b21a881158d11314eca8620455b424c53b2a1809156d050f4d2a8642093b404c533a1a881158c91314cea8620455b224c533aa1809156c850f52ca8642093b2054c3b2a190824ac09530eca8624092b0154c3b2a1881246c03512eca684207a282544bb29a0901e8a05530ec6a84208fa4254c3b1aa09023e905530ce6a84208fa2254c339aa09023e885152ec6a84207a182454bb1aa0901e8605350eca684208f9424d43b29a09023e505350cea684208f9224d433a9a09023e48584142121038207e3c5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x1ab01b282ba3229a2b0ab21209109854bb4292009ec508372f0c4a8207b1240cdc3b2a1081ec8603811441308c20a8459007e067) c1aZ)
 (c1aU 0x43b09a32438a9823c0aa342b3b229a91910854c3b192a00d47803316ce28a46151480d44b3922818d17083570ec6482a145340bc4b529900a542d01570ec824a6150300dcbc32809a153e903572ec68a20544140d5cb41aa00953c483409140a108a060438807e127) (c1aN c1aZ
 (c1aU 0xcae0ca808e6d0e8d0e6a4e70c24624842a1730ce268a41eaa214d43b128a18764505809411241180c20b0268007e048) c1aZ))
 (c1aU 0x32902b43a1c8439aa2b13bb18c1a428a19084c533a1a900c50d21350ec68a40313342344bd99082a448d01530ec6a48210e30254c3b1a90a043cc05350ce68a403142d04c53b21a900c4cb08d30f64620a9122c0544bb299208438a09512eca642810f281543cb2a118838a90950f2ca86204d8a40d4c33aa118834688914f2ca468210814243d4b129a0842030981144122118468207e1e6) (c1aN (c1aN c1aZ
 (c1aU 0xabb3a42a9bb22c0a31944b12a1218990055b3c11a88276351156d0e24680bd85424bd34210298f5f501530ec86a241d6d0454bc322990873d111530eca84621cfa4454c3b22909871e5118412030a0c82a0860438007e0e8) c1aZ)
 (c1aU 0x283931c3c32832893a32312aa1b0a119884c53b2a0990685205152eca82407a0c80c4bd322899068110514f2ca824079fc40cd3c322899058908572f0c48a26187a4155c3b229098642605811408c82a4052038807e0e7) c1aZ)))
 (c1aU 0x3422c91aa43b42194bb2b20aabc8c10b213c8990054c3b21a908185111530ec864a206144254c3b2190a8185105530ce86a4206142454c33a19288185089530ce8642a0614215cc3b1a2908184911730ec684a20612425cc3b1a10a8184905730ce68a420612245cc339a1288184889730ce6842a0612214dc3b21a9081a6611370ec864a20699824dc3b2190a81a6605530eca864204c14454c3b2a1188130509530eca842604c14154c33aa1908130491530cea846204c12254c33aa1098130485c03240a2038007e2a5) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xac250eeac8ec86a26ac8c270a4e866824401530eca8642199d0854c3b29a108667411530eca86421bac4854c3b29a1086eb111530eca864215fc2854c3b29a10857f091530eca4862184a4854c3b2a1188612911530eca68241a598854c3b2a1890696611841202c82a0850438007e147) c1aZ)
 (c1aU 0x328b292b91c300bb1c1aba10b229a10a044d33aa08194f668350f2c42a8613d1a045d3b2a0918418605174eca8240703180bdc3529a00932a490f70d486402ac6920cc5b51a820932a289316d468042ac68a0cbb5c21810acec183885441310d08a2007e126) (c1aN c1aZ
 (c1aU 0xc0e48c402ac8cea4e6b0a6e8a6286241805409210c20a4098268407e008) c1aZ))
 (c1aU 0xc60e832b0ae7080a8d3024ec2ace64ad0424681730cea60429006905cc339a810a401a21730ce64082b03e8245b5390a1a83fba0152f0c8246a0e3e1054bc30a11a838f821350ec8624a0db4904d43b1a092836d221350ec8624a0d3c80cd3c321892843514134f0c6824a10d4484d3c3218928433103350ec8624a0bcc304d43b1a09282f30a1530ec8a6420f529054c3b2a19083d4a21530ec8a46210799054c3b2a118841e621404c8291050838007e246) (c1aN (c1aN c1aZ
 (c1aU 0xac2ec4ea0ac40a2c28aece8468428661821441302c82a0861018407e008) c1aZ)
 (c1aU 0x22bb3b422c2a32820b14ba31993c2891990854bc30a1928654ac0f512c84a26192aa05c4bb21289863ea03805441210c2090858207e067) (c1aN c1aZ
 (c1aU 0xce8cac8aeca806e8246ca246a86421841421205109090c02b1068807e009) c1aZ)))
 (c1aU 0x1082cae6a4cf12cf0a68e0a864c6a490c68f204220ed152a642089ec903b4549a908227b220ed15264a2089ec843b454990a8227b2092f15686420a95a304bc559a1082a568a12f15664820a95a244bc55990a02a56888f317486420a959503cc5d1a1082a56520f317464820a959443cc5d190a02a565090f572a64208940d043d5c9a90822503210f57264a208940c443d5c990a82250308f1536a64208940b03c54d9a90822502a0f153664a208940a43c54d990a82250289901480e0418207e285) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xc2462e68c8c4028acc4a68a64a21885441310d08a2068207e007) c1aZ)
 (c1aU 0x4e82d0c2a04c6a90ceecb0268ca686421530ec6482a17260154c3b192082dc780352f0c8a4621714a454c3b2a19085c128552f7002486b6f4a0544bb0aa1185af205530ce4a86214ac2154c339aa100d2f083370ec84a2616412145d3b1a2890514285409140c10a2098870207e147) (c1aN c1aZ
 (c1aU 0x106caec0ae20a6ceca486eaf084c42886421821441204c02a0861038207e008) c1aZ))
 (c1aU 0x21b4038a813aa32b0ba32a13c3b28909a184d3c322881940f08934f0c8a260503c214d3c322899040f08352f0ca8462110a4254bc32a109844290552f0ca8420710a40d4c3b2a19083fc609530eca86240ff18154c3b2a18813fc603530ec8a64212b9284d3c32a11884b048934f0ca842612c1214d3c32a1081cb0483a21540c108c038007e1a6) (c1aN (c1aN c1aZ
 (c1aU 0x2b3ba2b32ba03192b2a4398a0921990854b4389a281777083809411221140c049a070207e028) c1aZ)
 (c1aU 0x432a2c38b2a41ba8b19bc132b2093c989120053c34a129886a50894f0d284a261a94215bcb42129886be8896f2d084a261afa215bcb421a8816bc88350ed2a4862161062543b4a92098584185811503240c20b0068007e0e7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLLRR : E19B.Tree :=
  c1aN c1aTLLRRL (c1aU 0x100ec864ac60f04a80a4e8684ead0a6ceca862240f2d5064a20833d043cb54190a820cf408f2d506420a833d013b4d41928820cf210ed350642a0833c823b4d419082a0cf204d0f3602a6481ec24343cd809a9207b088d0f360264a81ec215cb541928820cec1172d50642a0833b025cb5419082a0cec056d35064a20833a845b4d4190a820cea096d3506420a833a81543cd80a99207a89150f36026a481ea22543cd80992a07a884f4d7220a6481e9443d35c881a9207a508f4d722064a81e9413b55c88299207a310ed572206a481e8c23b55c88192a07a3059406a018207e304) c1aTLLRRR

set_option maxRecDepth 100000 in
private def c1aTLLR : E19B.Tree :=
  c1aN c1aTLLRL (c1aU 0x84c10e3526b226aec506c28aeea86430ca8644eca8020f314c2a86400fe503cc5328a19003f920f314ca826400fe443cc532a189003f908f314ca864200fe4135d3caa19080579012ed50a64208156104bb541a90820558212ed5064a208156044bb54190a820558092ed506420a8156014bc530aa19003f5412f14ca286400fd484bc532a099003f5112f14ca862400fd424bc532a190803f5056d4f2a8642015d403cb54299082055440f2d506a4208155083cb54192882055410f2d50642a08155023cb5419082a05540530f4c2a86400fcd04c3d328a19003f32130f4ca826400fcc44c3d32a189003f30930f4ca864200fcc15d33caa1908057300ed350a64208154903b4d41a9082055220ed35064a208154843b4d4190a82055208ed3506420a81548143b5ca990820531410ed726a420814c4843b5c9928820531110ed72642a0814c4243b5c99082a0531050ed36a642081443043b4d9a90820510a10ed3664a2081442443b4d990a820510890ed366420a81442153b5ca9908204e9414ed726a420813a4853b5c99288204e9114ed72642a0813a4253b5c99082a04e904f4d72a64208139503d35c9a908204e520f4d7264a208139443d35c990a8204e508f4d726420a8139413b55ca9908204e340ed5726a4208138c83b55c99288204e310ed572642a08138c23b55c99082a04e304e8018207e743) c1aTLLRR

set_option maxRecDepth 100000 in
private def c1aTLL : E19B.Tree :=
  c1aN c1aTLLL (c1aU 0x2a10854c3b1c21d314b1a94c382bb21c239cacc3b089045d338aa19003b941174cea286400ee4845d33aa099003b911174cea862400ee4245d33aa190803b904d52f6a8642010e4045d3b0aa19003b8c1174eca286400ee2845d3b2a099003b891174eca862400ee2245d3b2a190803b884d536ea8642010e2043b54a9908202b8410ed526a42080ae0843b5499288202b8110ed52642a080ae0243b5499082a02b805714ce2a86400ed505c533a8a19003b521714cea826400ed445c533aa189003b509714cea864200ed41534bdaa1908043501714ec2a86400ed305c53b28a19003b4a1714eca826400ed245c53b2a189003b489714eca864200ed21534dbaa1908043480f0d52a642080ad103c3549a908202b420f0d5264a2080ad043c354990a8202b408f0d526420a80ad015d4338aa19003b341750cea286400ecc85d433aa099003b311750cea862400ecc25d433aa190803b30552cf6a8642010cc05d43b0aa19003b2c1750eca286400eca85d43b2a099003b291750eca862400eca25d43b2a190803b28552d6ea8642010ca03b454a9908202b240ed1526a42080ac883b45499288202b210ed152642a080ac823b45499082a02b2050ed72a642081045043b5c9a90820411210ed7264a2081044443b5c990a820411090ed726420a81044143b4da990820410c10ed366a42081042843b4d9928820410910ed36642a081042243b4d99082a0410852ed74a64208082504bb5d1a90820209212ed7464a208082444bb5d190a820209092ed746420a8082414bb55a990820208c12ed566a4208082284bb559928820208912ed56642a08082224bb5599082a020884f2d74a64208081503cb5d1a9082020520f2d7464a208081443cb5d190a82020508f2d746420a8081413cb55a990820204c0f2d566a4208081283cb55992882020490f2d56642a08081223cb5599082a020484ed374a64208080d03b4dd1a9082020320ed37464a208080c43b4dd190a82020308ed3746420a8080c13b4d5a990820202c0ed3566a4208080a83b4d5992882020290ed356642a08080a23b4d599082a020284e0218207eb63) c1aTLLR

set_option maxRecDepth 100000 in
private def c1aTLRLLL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x33a29b381ba33128aa3239a891a1085d43391aa00ec4c09811441308a2098468207e027) c1aZ)
 (c1aU 0x2ba1c02b09b42923a12b3b28a3c091909a004d3c3229081c0b08534f0c8a426102c20d4c3b2a0990448c05530eca8260512300d4bc32a190848050552f0ca8640320140d4c3b2a19084924c1530eca862412992154c3b2a18814a6483941620a0889038007e126) (c1aN c1aZ
 (c1aU 0xc8e0c6b00ca84730ec26b30a8ce26a8442134ed0a84621dd2c854bc32a0990776b08f30d46a8403dc2c04d3c32a1908774aa152ed0a86241ddaa43cc531a9200f70a81841421205111088c0258407e0c8) c1aZ))
 (c1aU 0x10ec68a68cea85270ece8c64c6ea4290c2a642201350cea6804262d424d433a9a10098b505350cea6842062d40dbd349a2908297501350eca6804262d224d43b29a10098b485350eca6842062d20dbd4b1a2908297481350ec648a20a55024d43b1920a8295405350ec64820aa5500d3c4b211a8828d1094f12c8462a0a344153c4b211882a8d1034f0d2846a20a342253c34a118a828d0854f0d284620aa3420c54bb292188292609152eca48260a4981454bb292081a9260336f0c864a20a21424dbc32190a828850536f0c86420aa2140cdbb421928828848936ed08642a0a21214dbb4219082a88483811240c20b8007e345) (c1aN (c1aN c1aZ
 (c1aU 0x12e6e8cb0e2a4cea50c8104c82ca864482a62130ed464280bc7420cc3b5099022f124832f0d462408bc48a0cbb45190822f12183809441221110f0088407e087) c1aZ)
 (c1aU 0x38b29a32c3aba1b210c34a8b393a991a090055bb42990825d164156ed06a42097458844b538811a2dcf601530ec8a64217351054c3b2a19085cd421530ec8a642172c9054c3b2a19085cb22152f0c468a215ea9054bc319228857aa2152f0c468a216da5054bc31922885b692152f0c42a8614919054bc3092a18524621809103090c8250438007e1a7) (c1aN c1aZ
 (c1aU 0xc8ae8a6ec70ae88caeeca2d08626424401530ec6a4281d16014d3c31a892074b40552f0c8a4261cea414d43b2289187326052411030a0c82a1050838007e088) c1aZ)))
 (c1aU 0x1208ec4a0ca88472aed1006c2af2ae86ad04e62421730ce6a80425e4c25cc339aa100979305370d4264a807acc05cc3b1aa010979289730ec6a84025e4a14dc530992a01eb281314ec648a207a4824c53b1920a81e9205314ec64a20879c80d4bc3291a0817510952f0ca462805d44154bb4291a0817508952ed0a462805d4215d43b11a2881e4c09750ec4682a07930154c33aa19081e2711530cea86042781c254c33aa19009e070530ed4a28640779c054c3b2a19081e2691530eca86042781a254c3b2a19009e068530f4ca28640779a045cbb2192881dc609172ec8642a07718145d3b2a18811ce603570ec684a206e94255c3b1a10a81ba505570ce684a206e92255c339a10a81ba485314eca46820500c24c53b2918a0140305314cea46820500a24c533a918a0140285811440a2098207e445) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x2e80a4cc40306eea82e8cac8a66a4826134f0c82a46185c414d3c320a901e17103750ec28a46185a815d43b0a2901e16a03370ec648a219f9814dc3b192280e7e60356f0c468a219f94155bc311a280e7e503370ec648a21649214dc3b192280d924838114212c0c409a030807e147) c1aZ)
 (c1aU 0xcea828a4ceac6ce62ae48a6ca2464280134d0e68a4033d4424d3439a2810cf5105750ce86a4033d2825d433a1a810cf4a05891640d2048238007e086) (c1aN c1aZ
 (c1aU 0xcae40ca24eaace64ec86a8e86246821350ec8a4603e8440cd43b228091f4f083730ec68402be4b00bcd432081a977c303809411204a9092064058807e088) c1aZ))
 (c1aU 0x43288329031423a0abb3a2b1948d1aa1909853cb41a2810c230854f2d048a20708420dcbb421a900c2288972ed084a02708220d4c3b2a1908418691530eca86421031a0cc3db190aa03f8681530eca48206f8980cd3b41a9200b5a48956ed068402ade920dbd34299020b5a2852f6d086420ade8a0d4c3b2a1081ae8183811441308d04a2007e1a6) (c1aN (c1aN c1aZ
 (c1aU 0x100e2ce50a0ca842cea2a6d06eac86426481530ec68a421d1c80cd3c321a890747103841421090c82a0850438007e048) c1aZ)
 (c1aU 0xc0b064e850eaa8e6c4ec70ca272c842826401530eca428619260254c3b2909a0649805350eca24861925024d43b2891a064940552f0c864a215b42254bc32190a856d085350eca46281902824d43b291a08640a05530eca642819018254c3b299208640605241102c8292051038007e147) (c1aN c1aZ
 (c1aU 0xc4aeb08cca88ac62ece4a68628246401821241102c82a0861050438007e009) c1aZ))))
 (c1aU 0xe30ca872870eca44a7308d30eca6e8330a7248420174ed0a64208386905d3b41a90820e1a2174ed064a208386845d3b4190a820e1a0974ed06420a838681545b4aa19080f1a0152f0ca864202761054bc322990809d82152f0c86a4202760454bc321928809d80952f0c8642a02760155bb42990820e164156ed06a42083858855bb41928820e161156ed0642a083858255bb419082a0e1605156d2a864203c5804d3c32a190809d44134f0c8a6420275084d3c321a90809d41134f0c864a20275024d3c32190a809d405530eca864203bc9054c3b2299080ef221530ec86a4203bc8454c3b2192880ef209530ec8642a03bc8154bc32a19080a30c152f0c8a642028c2854bc321a9080a309152f0c864a2028c2254bc32190a80a308534f0c2a864034a904d3c328a1900d2a2134f0ca8264034a844d3c32a18900d2a0934f0ca8642034a814d43b0aa1900a6941350eca2864029a484d43b2a09900a6911350eca8624029a424d43b2a19080a690552f0c2a86403499054bc328a1900d262152f0ca826403498454bc32a18900d260952f0ca864203498154c3b0aa1900a6541530eca286402994854c3b2a09900a6511530eca862402994254c3b2a19080a6505102c8238007e684) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x3a29b30a943239a3939b0a30c29909aa004d43b229081dd1085350ec8a426174420d4bc32a10986a850552f0ca84207aa140d4c3b2299086ae4a1530eca86421ac12154c3b2a1900eb0483921640c08a108c038007e0e7) c1aZ)
 (c1aU 0xce6a920e86ca8eca64330eaa8d0c48b042246156ed086240b0059055bb41a0902c0162130d6e4268a13958054c3b229188395441530eca84620e550854c3b2291884df241530eca8462137c8854c3b2a11884c7203530ec8a4620c143054c3b2a11883050a152f0c46a8211ca9054bc3192a08472a2152f0c46a8210d25054bc3192a0843492152f0c26a8411b19054bc318aa1046c621811108c8250438007e206) (c1aN c1aZ
 (c1aU 0xc20a2c04630ecc4a8ace8ace4a868621152ec86a205e4980bdc4b2091a877a503883405211140c08a2038407e048) c1aZ))
 (c1aU 0xe0c2aaec65010ca846cb0e9290c4648b286422130f4ca86240dfc414c3d32a188137d10330ed4a86240dfc214c3b52a188137d0832ed50264a80b1a414bb450992a02c6884f2d50624a80b19413cb451892a02c6484ed350642a80b18c13b4c5190aa02c6285841421210e0218807e146) (c1aN (c1aN c1aZ
 (c1aU 0xe830c6ec68aac868c22acee6a8a4244601530eca82461c86084d43b22891873542134f0ca82641ccc4854c3b298920730a212030c0c8291060450838007e088) c1aZ)
 (c1aU 0x100a6c8ec8e6ae68c50c7268430ca862424a0172d0e64082b7e6425d343988122def904f16d2a846217664054c3b1a90a05b980536d0e64802b7e54455b43989022def5050f6d2a86421765404d43b1a89205b9405530ec6a42815bc4154c3b229908559103350eca846216aa4154c3b2a19085aa5052410a0c82a1060838007e187) (c1aN c1aZ
 (c1aU 0x23282b093338ab3a93893109a19aa054bc32a18907b08c1a21541082c089046104a038007e029) c1aZ)))
 (c1aU 0x12ea0862d08c650ea0a86d3042ec2a90eeca84246174ed082064a99e905d3b40a0192a67a2174ed020864a99e845d3b41081aa26ba04f4d36642a8098e805cb3c28819227594172cf02a06489d6485cb3c082992275910d0f726428a09ce4054c3b1aa10811d841530eca684204760854c3b2a190811d811570ce86402a9c59055c339a100aa71621570ce64802a9c584343d4990aa026f601530ec864a205ad1054c3b1a128816b421530ec648a205ad0454c3b21928823d241530ec684a208f48854c3b19228823d211530ec864a2086480d4c3b219288245141530ec684a209144854c3b192288245111530ec864a2088c40d4c3b2990a0258a41530ec6a42809628854c3b1928a0258a1152f0ca642804a25054bc31a90a012892152f0c64a2804a2444d43b2990a01c8641350ec6a4280721884d43b1928a01c8611088c8250438007e485) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x22c33832a02338ac22b12b399c392891990854bc3120298e1b10352d0e084a2755c20dcc3b28209963ea03730ce80a4275a220cd43b01289a6da60374f0c60284bba140cd33c2980a1700483805441210c209083a007e0e7) c1aZ)
 (c1aU 0x43a8a32b20bc380b422a31a2c32a1991910854c3b192a00d5f802f12d486a4215734055c3b20a91855ac03411140a088a060438207e067) (c1aN c1aZ
 (c1aU 0xe8aa8cea4ece8c62c6e84ca442662801530eca84261d9a4454c3b2a1908762611a21541082c088844a038007e048) c1aZ))
 (c1aU 0x2610aece0d22a408cab0d268ca8e8e650846241350ec6a842120ca85d3c31a9200c7d28574f0c6a48211f4a0dd3cb1280a1c77281512ec6a28411a481544bb1a8a0146920352f0c6a2840f444154bc31a8a013d1103530ec4a2860b8c2154c3b128a01ae3083750eca6842120ab04d3c3299200c7ca8534f0ca648211f2a0c53cb2900a1c76a81712eca628411a2815c4bb298a01468a0372f0ca62840f42415cbc3298a013d0903730eca42860b8a215cc3b290a01ae2883174ec648a20d298145d3b192280b4a603316ce6428a0a80a14c5b3990a02aa0283811440c2059030807e306) (c1aN (c1aN c1aZ
 (c1aU 0x3139b101ababa0b29b4193a28a218905cbc30a29187692a13516e84206bd8ca0544bb1a00a975d203841411108c20a0498274007e068) c1aZ)
 (c1aU 0xa0ec40a8ed046a0ea288e4cc8a628646214f12ca46281a3c4153c4b29188268f103530cea642817d42154c33a990825f508352f0ca624818ab0154bc329890262ac03134ec246a819f98144d3b091a8267e6032f14c642a81890c14bc53190a82624303841411220a909085a007e147) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLRLLR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x300c4a80cae247302cea8ecec8a84a6621512ec2468a1b528153cc30992826d6a034f30ca48621801d053cc32921885fa70530cf6264a09aa1c0454bb1a289064260534f0c4862a18c14143d4b1928a063c3050f52c64a209858c0cc533a918a0590285841483209110c2098807e147) c1aZ)
 (c1aU 0x2a0bc3321a93c3c1b20c192cbb28ba299909005cbb412081aca9a2172ed042806b2a6845cbb410821aca9a0972ed06420a9256813cb5429081a4d3a01530ec64a820c0e0854c3b1a9208303811530ec6a8420c0e0255bb40a990241762156ed026a40905d8455bb4099282417608d0f52a420873558054c3b2a19083ef421530eca68420fbd0454c3b2992083ef409530eca864213448854c3b29a1084d1211530eca64821344824d3c328a1904c0a2134f0ca82641302844d3c32a18904c0a0952f0ca84260d024854bc329209834091152f0ca42860d024254bc328a19045e62152f0ca826411798454bc32a189045e6091030c0c8250438007e366) (c1aN c1aZ
 (c1aU 0xae2cc4ae0c8aa30e6ca2ef06c48642648152f0ca84261e2c4154c3b2a1098739085350eca86421de28154c3b229188778605821441202c8290851038007e088) c1aZ))
 (c1aU 0xeca2ea604330ca90c4ce870312e8ca8686424130f4ca86240cbc414c3d32a188132f10330ed4a86240cb4214c3b52a188132d083350ec6a8420c8348454b39a2908312d05152ce68a402c4b40c353c9900aa306d0152d0e4628a0b8b0154b43918a02ae2c03314eca68420c82d044d33a1a908312b05134ce86a402c4ac0c533c9180aa306b014d30e6428a0b8a81534c3990a02ae2a032ed50642a80b22414bb54190a822c89032ed14642a80aaa214bb45190a822aa882f2d50642a80ae1413cb54190a822b8502ed350462a80ae0c13b4d4118a822b830381144122069018807e306) (c1aN (c1aN c1aZ
 (c1aU 0xa50ea0e2d00c86eca8a4c88ec68266442180544122091088860238407e008) c1aZ)
 (c1aU 0xeac500a8cca48eca604c8b06e282684621530eca864037ec6154dbc18210adf918150f2c4a82617dc4154bb42a10985e508552ed0a842077d420d4bc32989205c8c0552cf0426a81639214bb54190a28530185841411220a9090870207e107) (c1aN c1aZ
 (c1aU 0x20c4eaceca40e4a82c8ea8a6864261209105082c10a2098868454007e009) c1aZ)))
 (c1aU 0x1002eca84f2ca86b0846cee830cca865270ea6420172cf068420a826485cb3c192082a0991172cf064280a826425cb3c190822a09904f14d2a642088ce4054c3b2a190818d821530eca684206360454c3b29920818d809530eca64280636014db3c1a1082a0952136cf064820a825444db3c190a02a0950936cf064208a8254143d34a99082233501350eca86420635084d43b29a10818d411350eca64820635024d43b2990a018d40552f0c8a64208c44854bc321a90823111152f0c864a208c44254bc32190a823110534f0ca2864088a884d3c32a0990222a1134f0ca8624088a824d3c32a1908222a05350eca28640862484d43b2a0990218911350eca86240862424d43b2a190821890552f0ca286408898854bc32a099022261152f0ca862408898254bc32a1908222605530eca286408614854c3b2a0990218511530eca862408614254c3b2a19082185052030c0c8238007e4c5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x382a31822b14032a2b8b4339ab91b2990892054c3b29a10866f809530eca86421ad4224d3c32298906eca09350ec86a24192a424d43b1aa0906fc609441211120c8250438007e0a7) c1aZ)
 (c1aU 0xaf30290e2a6c40e27106aea8c8ca66484c21730ec6480a348e00cdc3b190228d234031410a0c04a1060838207e047) (c1aN c1aZ
 (c1aU 0x3b1ab2921bac3232b8b1ac1ba4209099004db43909a827a75096d2f028a641ead4054c3b2299087a31038112210c0c82a0890438007e068) c1aZ))
 (c1aU 0x30c2039930c9b392b142bab39a4c0d212a19084c3b52a189045708530ed4a8620515c20c54bb121a883ceca114f2c468a20f3b243d4c3121a883b4c84f530c486a02ed320c354b9aa010b9ac81530eca64820cdb0154c3b299200b36c03134ec846a20f3ab043d4b1922883cea90f350c846a20ed2a13cd43211a80bb4a8314d2ea68042e6aa0544bb1a9208336a05512ec6a4802cda80c4bd32192883ce9c10f34c684a20f3a683cc532192883b4984f314c864a02ed260c54b3aa1810b9a98150f2c64a820cda41543cb192a00b36903530eca86420df22154c3b2a1900b7c883350ec4a8620cb1214d43b12a180b2c483314eca48620cb0a14c53b292180b2c28330f4ca84620cb0614c3d32a1180b2c18380944122111070807e3e6) (c1aN (c1aN c1aZ
 (c1aU 0xe70a0ca880ea6c2cf0ce266290c284644a1c03211140a088a060438007e008) c1aZ)
 (c1aU 0xa2cce2a0b0c2e44ae64ec8a8c64688621370eca842619d18155bc3228918674505885411240c0892038207e047) (c1aN c1aZ
 (c1aU 0xecca4c86b0e8caea2e8e6a88264264018112411030a0c82a0890438007e009) c1aZ))))
 (c1aU 0x33a412b82329823a8b1a43c291a2c1b1099084c53b2a1188165209314eca84260594814c53b2a108196520314f2c86a42058c4454bc32a118816110952f0ca842605844154bc32a108196110314ed286a42058c2454bb42a118816108952ed0a842605842154bb42a108196108372d0e680a4257a425cb439a012895e90572d0e68042a57a40dcb3c1a029095e88972cf06804a257a215cb3c1a010a95e88336d0e680a42571424db439a012895c50536d0e68042a57140cdb3c1a029095c48936cf06804a2571214db3c1a010a95c483821440e103c007e2e5) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x340a3aa32bbc1b23a8b2a10c311aa118990055b3c1298825bd52156cf046a2096f5445c53b1882a16e3501350ec8a624199d084d43b21a89066741152f0c8a6421b744854bc321a9086dd111530eca864215ec2854c3b29a10857b091530eca68421b4a8854c3b2a19086d2a11530eca482618294854c3b2a109860a511841202c8290860438007e1a7) c1aZ)
 (c1aU 0x3b1a3832a183c1b0a320ac2a14324093b0a91185cd3b2299083faa11734ec8a4620fea825cd3b2290983faa05730d468a4211ea245cc351a128847a889730d46842a11ea214d5bb29a1084e4611356eca64821391824d5bb2990a04e4605356eca6420934980cdc3b21a90830c511370ec864a20c31424dc3b2190a830c505903481240c2038007e1a6) (c1aN c1aZ
 (c1aU 0x2b0ecace8c8ae30b0e4872ec86464824601530eca84261e544154c3b2a109875b085350eca86421e624154c3b229188798505821441202c82a0861038007e088) c1aZ))
 (c1aU 0xe0a4c06aec2ac904d06e88ca70e48a86242130f4ca86420f3c424c3d32a18903cf10530f4ca86204f3c40d4c33aa19083cb089530cea86240f2c2154c33aa18813cb083530ce86a420efb0254c33a1a8903bec05530ce86a204efb00d4c339a29083ba889530ce68a240eea2154c339a28813ba883134ce86a420f198244d33a1a8903c6605134ce86a204f1980c4d339a29083c2289134ce68a240f08a144d339a28813c2283821441210b405a007e246) (c1aN (c1aN c1aZ
 (c1aU 0xca0cae2e90c8c6aea7052d0e4884266421530eca86421caa60bd4c3091a8273c981805403111088c20a4068407e048) c1aZ)
 (c1aU 0x2310432a382ba40bb1a23931b2289299885bcc320a918628a056f30c84a6038aa80dbc4b0a29186289056f12c48a6038aa40d4c3b2a1890532885530ec64a2818798154bc311a8a061e505811483241120c0838807e0e7) (c1aN c1aZ
 (c1aU 0x8ea6eacc4ac82eca488e4426826a01a21541082c088846104a038007e009) c1aZ)))
 (c1aU 0xea86c0846ecb0ae90286ec4c26eb02ca824601530eca826406642454c3b2a1890199089530eca86420664214d3c32298811f8c1134f0c8a26047e3024d3c32288191f8c0534f0c8a620499a444d3c322898126690934f0c8a206499a414d3c3229081a2c8a1530eca8620494a2454c3b2a0981252889530eca8206494a214d43b229081a02611350ec8a2406809824d43b228811a02605a4152048238007e205) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xea68c0ca868eca50e8ca8ce2aa6e4c240246150f2c648a21afe02543cb1920a86bf805730ec48a621bcb025cc3b1228986f2c04d70f2486a21c212235c3c9218a8708485441221180a8291070007e0c7) c1aZ)
 (c1aU 0xe2cac0b06e2a8ce6f2308ca868f0c8644241314ec8a26416a480cc3d32289905a1103530ec8a264164aa24d3c32a091858aa8314f2c428a075faa05c4bb1a0902d5aa0370f2c68240b46240d43b490aa01d70883172ec68204b51180c3d349a010ad10283805409090c4058432007e147) (c1aN c1aZ
 (c1aU 0xc8ae308ab0ec2ae6ca2ce490c4642664081530ec4268a1e960154c3b109a02fa5803370ec826a41d21214dc3b209a81748483411289140c08a2098070007e088) c1aZ))
 (c1aU 0xec1046a0ca4a8ec6082ace50686a8e826241730ec8a6043044c25cc3b229900c11305530f664a2092a4c04c53b211a883ab209314ec8462a0eac814c53b292081bbf20352f0c64a820ef44254bc31928a03bd10552ed064a820c7c2254bb41928a031f085730ec6a48210db025cc3b1a90a0436c05370ec864a21191424dc3b2190a8464505314eca64820dc0c24c53b2990a0370305811440a2098269007e206) (c1aN (c1aN c1aZ
 (c1aU 0x13382b23123a81b8a1b2bb2a09aa11884c3b510a982775083811409221140b028845a007e028) c1aZ)
 (c1aU 0xae2d124aca4e0c2a86ecae427526842861314ce64a8038c420dd433a12988630885570ce486a218c1214c5b3aa1900e30283821441304d02a0861007e087) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLRLL : E19B.Tree :=
  c1aN c1aTLRLLL (c1aU 0xf12a68c8640b0ed2c6f0a0b425308e8ca7068c42421530cea8264021cc454c33aa1890087309530cea8642021cc15cc3510aa180b9301530eca8264021ca454c3b2a1890087289530eca8642021ca15cc5310aa180b9281314ec86a4202dc844c53b2192880b7209314ec8642a02dc81544bb2a10818a520350f2c68a4201c444543cb1a128807110950f2c6842a01c441543b49a290807109150ed2684a201c422543b49a10a8071085350ec8a62041a3844d43b228981068e09350ec8a20641a381433d4aa19080b4e01730ec68a420233045cc3b1a128808cc09730ec6842a0233014d343a2908189eb2152f0ca862042cac454bc32a09810b2b0952f0ca820642cac1453b4a299080b0b0134cf08a420627aa854bb42a18810b2a9152ed0a826042caa254bb42a08190b2a8514f2c8a64202c2a05c4bb1a29080aea11712ec684a202ba825c4bb1a10a80aea05712ec6a42082b280dc3cb1a29080aa91170f2c684a202aa425c3cb1a10a80aa90570ed268a4202aa245c3b49a12880aa88970ed26842a02aa214d43b29a108082611350eca64820209824d43b2990a0082605530eca864202a0c454c3b2a11880a8309530eca842602a0c154c33aa19080a8291530cea846202a0a254c33aa10980a828584142058207e6c4) c1aTLRLLR

set_option maxRecDepth 100000 in
private def c1aTLRLRL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x3108398ab11bb3a8ba312a32a1a1084d433992a00ec7409350ce64a083b1d0154c3b192082ecf40372ed046a821802225cbb411a8a0600885350ec846a21711424d43b2118a85c45058112411a0c20b0269007e0e7) c1aZ)
 (c1aU 0xe1082accae6900a86d04ea22ec706c4ea462481530ec6a8420e5d1054c3b29a108397421530eca86420e5d0454c3b1aa1084c7141530eca6842131c4854c3b2a19084c7111530ec6a8420c1c3054c3b29a1083070a1530eca86420c1c2454c3b121a88476a41530ec846a211da8854c3b219288476a11530ec486a20d3a5054c3b211a8834e921530ec864a20d3a4454c3b210a9845c641530ec482a611718854c3b10a29845c611809202c8250438007e246) (c1aN c1aZ
 (c1aU 0xcb0e42caec6a828aca28ee46c886246401350ec8a2461de50854c3b229908785121530eca86421cd42854c3b29218877e621841202c82a1090850438007e088) c1aZ))
 (c1aU 0xa830ecca8d208502e0702eb2ca84ae8c646421530eca86420ad60154b43992a082b360552d0e64a802ac580dbb54992a082af601530ec8a6420ab50154c3b229900aab403512eca86420ab481544bb2a1900aab203530cea86420aa1c254c33aa11882a670530ed4648a20a91c054c3b2a11882a8691530eca86420a99a14c3d3192a082a4681152ec64a820a8981454bb192a00aa060352f0c486a20a794154bb412298829e4854f30c846a20a78c153cb421298829e285111088c40a2098207e286) (c1aN (c1aN c1aZ
 (c1aU 0xcb0e28e8b0ca82690a82cea8c664244601530ec8a6421c8480d4bc322918871f1038410a0c8290461050838007e048) c1aZ)
 (c1aU 0x204ecac6c90ea20468eec8aeca486a4260f134c48a26179c413c4d311a082de5102f30d484a20778c20b54c3990a02d8a602d2f14264a094c120b3cd418928252a303811421240d40a8418807e0c7) (c1aN c1aZ
 (c1aU 0x10c6e0ca86ae2ce8c50c84a82aec8a244261403205111088c20a4078007e008) c1aZ)))
 (c1aU 0xca8c050a86f0e42ac62aeac2e70e64d02648150f2c86a42083444543cb21928820d10950f2c8642a08344154c3b22990818ac11530ec8a462062b0254c3b22909818ac05512eca8642062a84544bb2a118818aa09512eca8426062a8154c3b2a19081cc911530eca846207324254c3b2a10981cc90588344122078007e185) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xad0860a2e8eca484caea26cce42426860152f0c8a64037e42154bc32299085f9083530eca82641ae30154c3b2a09816b8c0352f0ca86421b994154bc32a1900ee6503941620a088904c038007e0c7) c1aZ)
 (c1aU 0x1008ec6ae0ca86cb088acf02c8a4b024ec244261530cea86402fae4154c33aa19083eb902f74d2a684214364054c3b2a1900beb885530eca86420fae20bdd4b29a10850d881530eca8642142e0154c3b2a1900d0b803530ec468a213f44154c3b11a280cfd103530ce468a213f42154c3391a280cfd083730ec8a46213f2415cc3b229180cfc903730ce8a46213f2215cc33a29180cfc883441220c10a0878007e206) (c1aN c1aZ
 (c1aU 0x42ecc10e2caeac8b28306ec870a8664241570ec064a83e1c7055c3b0982a1793191734eca68421e64604dc3b182920f869a1370ec62a085e4a6244d3b1a9208798981803409220c10a4068250407e0c8) c1aZ))
 (c1aU 0xea8700ac20aec850c4ace2a892502c42686134f0c8a4206c3c214d3c322909830f083530ec8a642110a2854c3b2a1908448885530eca8640312220cd3c32290983f850534f0c8a4206fe140cd43b2a11883fc4c1350ec8a2460ff9214d43b228901bfe483941620c08a1038007e146) (c1aN (c1aN c1aZ
 (c1aU 0x4e2c0c2ecae48ea2aec88caa8664261152eca80463d4480d43cb2a1018f5110352f0c26a085c9240cd43b0982a1724603809411084c20a9058834007e088) c1aZ)
 (c1aU 0x20cae0af08728caa4ec902ed0490ea4682461530ec6a84219ac9054c3b29a10866b221530ec6a84217343054c3b29a1085cd0a134f0c26a84199a904d3c318aa10666a2152f0c42a86198a5054bc3092a1866292152f0c268a419799054bc318a29065e621809411102c8250438007e147) (c1aN c1aZ
 (c1aU 0xc20ce42c4c62e48eaa8e6a84668a21803441289120c08a0461058207e009) c1aZ))))
 (c1aU 0xc108ea60a84730ec708cb2e65090aec64d2a68e2421512ec68a42041c84544bb1a1288107209512ec6842a041c81544bb1a108290720350f2c68a42041c44543cb1a128810710950f2c6842a041c41543cb1a108290710350ed268a42041c24543b49a128810708950ed26842a041c21543b49a1082907083730ec68a42042b045cc3b1a128810ac09730ec6842a042b015cc3b1a108290ac03712ec68a42043a845c4bb1a128810ea09712ec6842a043a815c4bb1a108290ea0370f2c68a42043a445c3cb1a128810e90970f2c6842a043a415c3cb1a108290e90370ed268a42043a245c3b49a128810e88970ed26842a043a215c3b49a108290e88384142078007e384) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x323830a9ba3b293a98b29b9210b10aa18054c3b2a09906cac11530eca86241b2b0254c3b2a19086cac05350ec8a26417fa444d43b2298905fe909350ec8a64217fa4154bc32a09905fe61152f0ca862417f98254bc32a19085fe605a415210828a04c038007e127) c1aZ)
 (c1aU 0xca86a0c6e20ce6882caee48caae2c428461530eca8640312c2154c3b2a190844b083530eca864212d30154c3b2a1900cb4c0352f0ca8642129a4154bc32a1900ca6903350ec8a4621299814d43b229180ca6603a4152089048838007e106) (c1aN c1aZ
 (c1aU 0xe4c8c20a4e8aec4e6acc68aa6286421530ec6a2841e5c80d4c3b0a1a8172b08372f0c0a2847e4940d4c3b2a1900f7a303841405110c20a089846c007e088) c1aZ))
 (c1aU 0x2042b012a33b82329931a40cc3b1b39a11908a854bc32a11883a110952f0ca84260e844154c3b2a190839f103530eca84620e742254c3b2a109839d08534f0c8462a0e52824d3c3211a88394a05350ec6482a0e62424d43b19228839890552f0c4862a0e518254bc3121a88394605530ec4682a0e614254c3b11a288398505841421210c8238007e1a6) (c1aN (c1aN c1aZ
 (c1aU 0xeacc028b00a904ecca8f046c6ea26846421403205111088c20a403a007e008) c1aZ)
 (c1aU 0x490e2cac2c46e0e28acae8d0a6a68462152f0c4628a18ae0154bc3118a02e2b80350f2ca2486189441543cb289201e2510352f0ca248614bc2154bc3289201d2f083172ec4826a18598145cbb120982e166033750c28a461838c14dd430a2901e0e303411220c08a909405a007e147) (c1aN c1aZ
 (c1aU 0xae808acc4aa8c2a4c8ca4426626801a215410829088906044a038007e009) c1aZ)))
 (c1aU 0x38341ca8a1c214ab3b2a1aa0b4389a291b3a909005cb43a1081aa6b94172d0e48206a9ae485cb4390a01aa6b91172d0e42086a9ae423c4db19082a279901530ec4a862084e1054c3b292188213821530eca8462084e0454c3b2a1908213809530eca864207451054c3b2299081d1421530ec86a4207450454c3b2192881d1409530eca864209245054c3b229908249121530ec86a4209244454c3b219288249109530eca864208643054c3b2299082190a1530ec86a4208642454c3b21928821908934f0c2a8640872904d3c328a19021ca2134f0ca82640872844d3c32a189021ca0952f0ca642804f25054bc31a90a013c92152f0c64a2804f24454bc3190aa013c90952f0c2a86407699054bc328a1901da62152f0ca826407698454bc32a18901da609202c8250438007e425) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x2bb0a328bba9c2411b43b299c30a29a110084d43b29a1086ad409350eca68241ab5014d43b29a0816ad403712ec8a642173a425c4bb2298905ce905712ec8a620573a40cdc33a11a886e2489370ce8462a1b89214dc33a11882ee2483821241180c10a8072007e127) c1aZ)
 (c1aU 0xad029230c4ae8cae0a4d30ec668ae4668241370ce84a6215de40bdd34a9a108575900f536ca684215ce2054c3b2a1908571803530ec248a614f440dcc3b22891853c903441220c10a0868218407e0c7) (c1aN c1aZ
 (c1aU 0x32a438ab29bb230ab90a421933918a190055b3c0a990276752136cf026a409d85445c53b18290a7a5501350ec8a4261e650854bc3229188791121530eca86421cfc2854c3b28a19077e521841202c82a1090860438007e0e8) c1aZ))
 (c1aU 0xf048ac8ace0eac4c8a4f0268aa8e6266421512eca86241014c2544bb2a1908405305530f664a20924cc04c53b211a883c9209314ec8462a0f248154bc3291a083a710952f0ca46280e9c4154bc32918823c310352ed0a46820c8c2254bb42918a0323085730ec4a86210f3025cc3b12a09843cc0572f0c8a4621191425cbc32290984645054f30ca48620d40c253cc3292098350305841410a2099068207e206) (c1aN (c1aN c1aZ
 (c1aU 0xeacc08a6e06ca8304e6c86e4ec8482624a1530eca86421dc51054c3b129a0874aa41530ec4a6821cda5054bc30a29907266418092031110a0c8250438007e088) c1aZ)
 (c1aU 0x3a3282b3a143ab232a20b1c4941ca891989054c3b20a9906151c1752eca24861a6460543cb2a1908695103530eca86421a026454c3b2a0918684985152ec42a8619a2605cbc318902a608903809411204c4068232007e0e7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLRLRR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xce270a8caee690cca3064a32b0846482640156cf04a6209b0d4855b3c11a8826c351136d0e264a09b2d42545b3a08129ead501530ec8a246198d0854c3b20a91866341152f0c8a64219244854bc321a908649111530eca864216dc2854c3b29a1085b7091530eca48621b4a4854c3b2a11886d2911530eca48261a594854c3b2a1098696511841202c82a0860438007e1c7) c1aZ)
 (c1aU 0x2eca850eca2708ee6a50ceca70ad0624648021314eca86421104844c53b2a1188441209314eca84261104814c53b2a1081c41203512eca8642134a84544bb2a11884d2a09512eca8426134a81544bb2a1081cd2a0370d2e86a421352445c34ba192884d490970d2e8642a1352415c34ba19082cd4903314cea86421328a44c533aa11884ca289314cea84261328a14c533aa1081cca283821441180c8072007e206) (c1aN c1aZ
 (c1aU 0x660b02ecae070c9084e4c86c6e882ca4421841421211109084c0238207e008) c1aZ))
 (c1aU 0x30c08ec2a64af00aec48ca4f0eca248662130f4ca86420cf4424c3d32a189033d105530ec6a8420bfb0254c3b1aa0902fec05512eca68420bfa82544bb29a0902fea04d70f2486a02bb12235c3c921828aec484d16f2846a02bb0a2345bca11828aec284d0f52a84602ac062343d4aa1018ab018588344122091070207e186) (c1aN (c1aN c1aZ
 (c1aU 0xcae0c4a0ce6a2ac4846aeac8246886216f30c8a2641cba80dbc4b2a099072e903811483241120c0488838407e048) c1aZ)
 (c1aU 0x328320c2bc3a934a1ab9941ab39b218a1108543b4990a02e0508350f2ca4862179b88543cb2129885e0e02f0d5264802b72b80544bb12a1885e6d41512ec48a62178340bc53491a00adcad0152ed06402a95ab00d3cb40118aa562a034ed304062a958a40d4c3390982a5a460352d0e2460a969140c4bb5190822d3448380941124112088438807e1a7) (c1aN c1aZ
 (c1aU 0xe4caac80ca868ec2ec64e8c2862644a12211030c0c82a1090860438007e009) c1aZ)))
 (c1aU 0x328c23833a0aaba31a1ab00c39a421b9191084c53b2a1098195205314eca8420665480d4c3b2a19009fb185530eca864207ec60d4dc3992a0825318150f2c864a2058442453cb21892815710514f2c86240a55c40c53b49a290816109150ed26842a055c21543b49a1082957083750eca84260803015d43b2a1081a00c0352cf06a20847822154b3c1a88121e088334d0ea60284781414d343a980921e050352d0ea842608e86154b43aa1081a3a183841420b1068807e265) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xa4ec0c86e0ca870e2c4e86c4ce46a2684a2134d0e846a21adc424d343a118a86b710574cf0486a21ada225d33c1218a86b6885370eca84621bf9824dc3b2a10986fe605811421280c40b0058207e0c7) c1aZ)
 (c1aU 0xea6a8c0ac48ee6ac80846e6a8c24c6241485241120c10b0288807e007) (c1aN c1aZ
 (c1aU 0xacceb06480ca904e26c87086ce682424a1530eca68421dc6024d3c321a890744a09350ec86a241cda424d3c31aa0907a2609441203121090c8250438007e088) c1aZ))
 (c1aU 0x2b3b024ac1182990b44a93a3b21c392b0a190854bb42a1098459085314ec864a02ed38243d4b2a1180bb2e050ed52a86421113804c3d321a900bb4d110f34ca86402ecb4143d34aa1188444d0152f0c86a402ec32454c3b219280bb0c89314eca84602ebb2143d4b192a083a0c81530eca86420e1b0154c3b2a1900b5ec03512eca684210ba81543cb29920842e905530ec46a820cd221454bb1aa10842e60514f2c6a48210b9414d43b192a0833448584142121110838207e266) (c1aN (c1aN c1aZ
 (c1aU 0x4eca8eaceca906c2aa28c6a30f228664401c03209120a1094060438007e008) c1aZ)
 (c1aU 0x33ab2a03a9b22bb0981aa3121bc192089053cc3219082e7d083809411241120c84b0207e027) (c1aN c1aZ
 (c1aU 0x422664a2ce8ca848c6aa4c8218114412a1104c20b4088860259007e00a) c1aZ))))
 (c1aU 0x2823451c90b93243ba329b8b28c29a4b3922899005cb4382190a99f92172d0e20a648666445cb43881a9219990972d0e2064a8666414d5b422990819190134f0c462a805de044d3c311a8a017780934f0c46a8205de014db43a0190a99f54136d0e02a648665444db43809a9219950936d0e0264a86654154db42a190819150152f0c642a805dd0454bc31928a017740952f0c64a8205dd0154bc32a09901b521152f0ca862406d48254bc32a19081b520552f0ca864206bc80d4c3b2a0990149111530eca862405244254c3b2a1908149105530eca864204f440d4c3b2a0990129091530eca862404a42254c3b2a1908129085530eca684206024454c3b299208180909530eca64280602414d43b1aa108180511350ec6a4820601424d43b1a90a0180504c82a4062038007e425) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xe608cb008c60ca68ae6cf02c46ca4e422a48156cf024860b6fd445c53b190aa06f3501350ec68a2419a50454bc321a9086ed11152f0ca86421bac40d4c3b21a90857d091530eca86421b628454c3b2a0918636511841220c8290860438007e107) c1aZ)
 (c1aU 0x2bb0a33a0c1ab23a8229bc4892a329b2101910854c3b2a18814f2b11530eca826053cac254c3b2a08194f2b05512eca864213bac054db3aa19083f6a11536cea84620fda8254db3aa10983f6a057152c68a42138a445c54b1a12884e29097152c6842a138a415c54b1a90824ca9030f72ca684211e8c443dcb29920847a3090f72ca642811e8c14bb541a29084e81912ed50684a213a0624bb541a10a84e8185881501240c2068207e226) (c1aN c1aZ
 (c1aU 0xa8ca50e6af28d0ea248704eac6464c28201841421211109084c8238007e008) c1aZ))
 (c1aU 0xec2a0ca8ca62512f0a8e6cf286312a8468424150f2c64a80308c61543cb192a084231833750c6042a90ac604c3d31920a842910530f4c64820b0a440d4bb42190a832d08552ed086420acb420d4bc31a092841ac0552f0c68240b06b00d4c3b29a108324711530ec86a402c89c154c3b21a90832270330cf4a08264fc9c0454bb1892283d0605152ec62480af4180d4c3b21a9083c25c1530eca68420ee96454c3b21a900ba6585530ec86a420e9960cc53b1018aa39658112f4c6248a0da14144bd3189202b6850334d0e6248a0b79214d343989202ade4832f14c6248a0d50c14bc53189202b543032ed504268a0ae0614bb54109a02ab8183811421240aa090807e386) (c1aN (c1aN c1aZ
 (c1aU 0x80a330ec6aeca8ec28ec8b08ac642466401530ec6284a1cc480d4bc3099228731103084c82a4092061050838007e048) c1aZ)
 (c1aU 0xad02e210ec80c4a8cb0b2ec707084e86464211536ca864219662054c3b2a1908657803530ec8a462193a64544bb2a190864e988f530c42a86193260543cb2190a8618903409211104c20a4068207e0c7) (c1aN c1aZ
 (c1aU 0xc08e204aca8e6ec8aeca8a86246421821441205111088c02b406a007e009) c1aZ)))
 (c1aU 0x90ace500e8a6cac0902ee468c6f04aca86426421530eca8462092c8254c3b2a109824b20552f0ca8462092c4254bc32a109824b10552ed0a8462092c2254bb42a109824b085730eca4862092a825cc3b29209824aa0572f0ca4862092a425cbc329209824a90572ed0a4862092a225cbb429209824a885370ec4a8620929824dc3b12a09824a60536f0c4a8620929424dbc312a09824a50536ed04a8620929224dbb412a09824a485841420c1038207e245) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xeac242ae84eac8caecb062a4c86086642114d2e6824a1c30614534b9a0902f0c183881501240c20b1068807e047) c1aZ)
 (c1aU 0xe80a2d0c8ea0ca693024e62c8ee4c846264a1370ce26a4096fd844dc33909a02dbd6092ed504826a16ed8054bc321a8905ad411530ec8a64215848454c3b2a190854d20352f0c8a64216e44454bc32a19085b7103530eca864215e28454c3b2a18905126118410a0c8290850438007e147) (c1aN c1aZ
 (c1aU 0x8caac30c2ae8c8e62a4cf06ea442664801530ec4268a1eae014dc3b209a9074c485411283140c08a2098070007e048) c1aZ))
 (c1aU 0x32a2a0bc204398aba1c490c1b2cbb2a1990b1054b439a29084ab11152d0e684a212ac4254b439a10a84ab10514f2ca6842129144453cb2992084a450914f2ca6428129141453cb29908249050314ed2a68420fd924453b4a992083f648914ed2a64280fd92154bc32a190847a31152f0ca846211e8c254bc32a109847a305841421282e0098007e1a6) (c1aN (c1aN c1aZ
 (c1aU 0x3101b12b1ba1ab0ab33a128a18a105cc3b0929a0768c05841411221184a8290874007e028) c1aZ)
 (c1aU 0x380ab1b44a12832a09433a09bc3b1a1a109285cb4390a01aea991172d0e42086baa6423544b9a88216bd901530ec864a217760454c3b21a9085dd809530ec6a8421acc4454c3b1a92086b3109350ec8a26415ea844d43b22989057aa09350ec8a2641532444d43b22989054c909350eca86241a81844d43b2a09906a06094212030c0c8250438007e1a7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLRLR : E19B.Tree :=
  c1aN c1aTLRLRL (c1aU 0x12a0864ce07124ea8e0ca86a864d04ec9126cae82421350cea6428032c904d4339a90a00cb221350ce64a28032c844d433990aa00cb20934d0ea6428032c504d3439a90a00cb12134d0e64a28032c444d343990aa00cb10934ed0a642801dc304d3b41a90a00770a134ed064a2801dc244d3b4190aa0077089750cea6428032a905d4339a90a00caa21750ce64a28032a845d433990aa00caa0974d0ea6428032a505d3439a90a00ca92174d0e64a28032a445d343990aa00ca90974ed0a642801da305d3b41a90a00768a174ed064a2801da245d3b4190aa0076889370cea64280241904dc339a90a0090621370ce64a280241844dc33990aa009060936d0ea64280241504db439a90a009052136d0e64a280241444db43990aa0090509c0248438007e404) c1aTLRLRR

set_option maxRecDepth 100000 in
private def c1aTLRL : E19B.Tree :=
  c1aN c1aTLRLL (c1aU 0x7124aed00ec84a6c408e70aa6e4930c8eca86422174d30a806420dc845d34c2a181083720974d30a864020dc815d34c2a1908037203752d0a806420dc445d4b42a1810837109752d0a864020dc415d4b42a19080371037530ca806420dc245d4c32a18108370897530ca864020dc215d4c32a1908037082f4d30a806420da843d34c2a1810836a08f4d30a864020da813d34c2a1908036a02f52d0a806420da443d4b42a1810836908f52d0a864020da413d4b42a1908036902f530ca806420da243d4c32a1810836888f530ca864020da213d4c32a19080368834ed30a806420d98453b4c2a18108366094ed30a864020d98153b4c2a19080366034f2d0a806420d94453cb42a18108365094f2d0a864020d94153cb42a19080365034f30ca806420d92453cc32a18108364894f30ca864020d92153cc32a1908036483c403a007e483) c1aTLRLR

set_option maxRecDepth 100000 in
private def c1aTLRRLL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xca808b06ec4ca90e6a284ca4c8e246620152f0ca8246176b0454bc32a109858ca11350eca826417e22854c3b2a11885ee89194162108250448838007e087) c1aZ)
 (c1aU 0xcaa8e6530c4c730ea8e270cb024eca830286401530ec6a84210928254c3b1aa090424a0552f0ca684210924254bc329a09042490552ed0a864210922254bb42a1890424885350ec6a8421091824d43b1aa09042460534f0ca68421091424d3c329a09042450534ed0a86421091224d3b42a1890424485c0324112109038007e186) (c1aN c1aZ
 (c1aU 0xe06c30808ca8acce24e2aca50ce4a266481530eca82461de50854bc3228990783121530ec8a6421c842854c3b2a109877ea21841202c8290461050838007e088) c1aZ))
 (c1aU 0x804b0ed0e08ca6a90eb2e6c450ca68c70e8a26421530ec84a620a548254c3b212898295205530ec84a206a5480d4bc321298829510952f0c84a260a544154bc3212881a9510352ed084a620a542254bb421289829508552ed084a206a5420dcc3b122988294a09730ec48a260a52815cc3b122881a94a0372f0c48a620a52425cbc312289829490572f0c48a206a5240dcbb412298829488972ed048a260a52215cbb4122881a94883811440c2078007e245) (c1aN (c1aN c1aZ
 (c1aU 0x8d0ae0ca8ca8ea8ec850ca670aec42466421530ec468a21c6440d4c3391a288719083730ec8a4621c6240dcc33a29188718883805441220c10a0878007e087) c1aZ)
 (c1aU 0x32b8c2029bb0232894bc2b0a4392b391a091854c3b2a19085df241530eca8642177480d4c3b1a29085d7141530eca6842173440d4c3b11a288582a4152f0c26a8416b2504d43b129a085286418094110a0c8250438007e0e7) (c1aN c1aZ
 (c1aU 0xc26ea8ae2cae2d10ca86ecaca8608464421881501240e0092049038207e008) c1aZ)))
 (c1aU 0x438290b0438b29b2a3aa14d398c9a3143192a19084d3c31aa108207321730ce8a60427fcc25cc33a299009ff305730ce8a64207fcc0dcc350a82191ef30134ed06a842081ca85cc3b2298109ff289730ec8a64027fca15cc3b2299081ff2837314c2a08647bca054c3b2921881e7209530eca4826079c8154c3b2920819e720352f0ca486205f44254bc329209817d10552f0ca482065f440d4bb429218817d08952ed0a482605f42154bb429208197d08374f0ca6842081ad054c33aa18109feb09530cea864027fac154c33aa19081feb02f30d4a208647bac05d3b429a108206ac1530eca860427faa254c3b2a19009fea85530eca864207faa0bcc532882191eea81730ec4a862079a825cc3b12a0981e6a05730ec4a820679a80dcbc312a18817c90972f0c4a82605f2415cbc312a08197c90372ed04a86205f2225cbb412a09817c88572ed04a82065f220cdc3b2a11881d6609370eca84260759814dc3b2a10819d6603530eca86420708c254c3b2a18901c2305530eca86204708c0d4c33aa19081c2289530cea86240708a154c33aa18811c2283811440c2059007e5e5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x31ac3b2c38322882b39a42291a3c312109908544bb229009ed1103512ce8a4027b4420d4c33aa1908686705512ce8a6241a21c0d3c34892821ef8701530eca86421a19a1544bb2298906886834f12c24a087be1a044dbb18a012ef6603530ec68a4038e140d4c339a2900e38483512eca46803840c0d44b3a91a00e10283805409210c40a2098807e1a7) c1aZ)
 (c1aU 0x120c490eca82f068ca0286ecca8648cea662a42130f4ca86241414414c3d32a188150510330ed4a8624140c214c3b52a18815030832ed50264a813e2414bb540992824f8902f2d50624a813e1413cb541892824f8502ed350642a813e0c13b4d4190a824f8303841421210e8018807e146) (c1aN c1aZ
 (c1aU 0xca0ae208acace86ec4886ae84266421530eca86205dd420d43cb018922f96903350ec2406a9e3180d43cb0109a2fa0303821441211108c04a885a007e088) c1aZ))
 (c1aU 0xb08ce0c8a6ae2d0c2a62c64f06aec426448152f0c864a2109c4254bc32190a8427105512eca84620faa82544bb2a10983eaa0572f0c846a20f62425cbc32118a83d8905883421240c1078007e0c6) (c1aN (c1aN c1aZ
 (c1aU 0x8293ab8b0291bb2a13a31b29b221098454bb228118f4f203809411084c40a9058232007e028) c1aZ)
 (c1aU 0xca04cae90c0e2a8a46ec8ea68b024866216f30c846a21952815bc4b121a88654905809485241120c1038207e047) (c1aN c1aZ
 (c1aU 0xaea4ce0ca8cae30e6ce46ca862426481821441211102c82a0460838007e009) c1aZ))))
 (c1aU 0x439aa043aa318a11c3b29ac0ba193b0cb2a1908054c3b2a01908d9091530eca860423642254c3b2a19008d9085530eca8642036420dd3b421a9080fcc9174ed0864a203f3225d3b42190a80fcc8574ed086420a3f320c54bda299080fac81530eca8064239b0454c3b2a18108e6c09530eca8640239b0154c3b2a19080e6c03350ec8a0642372444d43b2298108dc909350ec8a6402372414d43b2299080dc90334f0ca86420382284d3c32281908e289134f0c8a604238a224d3c32299008e288534f0c8a642038a20d4bc32a01908dc61152f0ca860423718254bc32a19008dc60552f0ca8642037180d4c3b2299080e04c1530eca806423892454c3b2a18108e2489530eca864023892154c3b2a19080e2483a4152038007e3e4) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x32a01ba32aba1b21b0bb2b92232909890054c3b2a19086c0c05350ec8a64217ba4154bc32a11885ee605a4152108289048838007e067) c1aZ)
 (c1aU 0x10ae728610aecc0e62b126b0ea8c50468c28442152f0ca84260e1c4154bb42a1098387085530ec2486a1262815cbc30a12984da90572ed0284a6136a214d43b10a1a849860536f0c824a61369414dbb42092984da485841421210c0838207e106) (c1aN c1aZ
 (c1aU 0xea8ce8caace68842d0ea8ac84646226401821241110c8290850438007e008) c1aZ))
 (c1aU 0x30a923409cbb00ba1c1baa9339a3a921a8854c3b2a190838b809530eca86204e1600dbcc3122980b6ea09712ec68a240dc2815bc4b212980b6e90970f2c86a240dc2415bcc32a1900aa6889172ec48a620de98245bcb21298837a509485241120c1038207e126) (c1aN (c1aN c1aZ
 (c1aU 0xe2caca8ea4106ce8ed0ea8ca8684626421403211140c04a088a038207e008) c1aZ)
 (c1aU 0x2b40a2cb3b830aa033ac132a1c1b92992091844d3b122898616c89134ec28a64185320bc5cb081a92612c81370ec280a4784300c54bb120a98616a91152ec286a41852a0bdc4b082992612a81316ec28a04784280d4c33902a09d1e883172ec24068b81940cd43b2101a8d44483136ec24608b818c0cc53b211828d442838054112091a094062007e1a7) (c1aN c1aZ
 (c1aU 0xeca090e0ca86e2acac8eeca86824244618212031110c0c82a0850438007e009) c1aZ)))
 (c1aU 0x321aba03a9b02ba1b412c38b48b23c0a12c8911854bc329a10818511152f0ca648206144254bc32990a018510552ed086a42072c2454bb42192881cb08952ed08642a072c215cc3b1aa108184a11730ec6a4820612825cc3b1a90a0184a0572cf068a42072a245cb3c1a12881ca88972cf06842a072a214dc3b21a908130611370ec864a204c1824dc3b2190a813060556f0c68a4204c14455bc31a128813050956f0c6842a04c1414dbb421a90825c49136ed0864a20971224dbb42190a825c485c0324092038007e2a5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x3b20a832a1a438931bb2234189ab391900928543cb1922886bd80950f2c6482a1af601543cb192082ebd803730ec84a621b8b025cc3b2128986e2c05730ec84a207b8b00b5c3ca11a88704488d70f28462a1c112135c3ca11882f04483421241180aa091070007e127) c1aZ)
 (c1aU 0x82bb03b42a2900bb42439a32b9aa3219190854c3b2a1900d6b803405111088c20a4038207e027) (c1aN c1aZ
 (c1aU 0xac882ecac4ec68e2ce6a442c4266a801350ec8a4621d82444d43b22990876090952f0ca84621d818454bc32a1908760609a41521082c048a04c038007e088) c1aZ))
 (c1aU 0x8cae06a9004b0c6e90a62ce2ad0ce27224648152ed0a846210942254bb42a1098425085530ec6a8420f5a8254c3b1aa0903d6a0552f0ca68420f5a4254bc329a0903d6905530ce64a820ba98254c339928a02ea60552d0e46a820ba94254b4391a8a02ea50534ed0648a20ab9224d3b41920a82ae485c0324112089038007e186) (c1aN (c1aN c1aZ
 (c1aU 0xf068d0aeca86e850ae2aec4e6c42682401530eca86421dbd1054c3b11aa08744a41530ec46a821cf25054c3b12a188726641809221103090c8250438007e088) c1aZ)
 (c1aU 0xca0a6ce28ea4c0cea6ec68a68e862442130ed4a86421a44214c3b52a1900e91083530eca86421a330154c3b2a1900e8cc034f12c486a21a2a4153c4b121a80e8a902f530c84a621a29813d4c3212980e8a6030f52c64a821a38c143d4b192a00e8e303821441211108ac05a007e147) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLRRLR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xa06d3024ece708a8c82eb02ac6508a824460174ed0a206497e6905d3b40a81925f9a2172ed0640a297fe823d4db081aa16bda0152f0ca82641a5e1054bc322899069782134f0ca82641b4d104d3c32289906d3421530eca864219049054c3b22990864122152f0ca8642169c3054bc32299085a70a1530ec8246a18ba9054c3b0a11a862ea21102c8291060450838007e1c7) c1aZ)
 (c1aU 0x82eca0ea92690eca2b064ceca70ca630846024152f0c68a4211044454bc31a128844110952f0c6842a11044154bc31a1082c4110334cf086a4212b3044d33c2192884acc0934cf08642a12b3014d33c219082cacc0372ed068a421242245cbb41a128849088972ed06842a1242215cbb41a1082c90883370ec68a421349844dc3b1a12884d2609370ec6842a1349814dc3b1a1082cd2603841421280b2058007e206) (c1aN c1aZ
 (c1aU 0xec84ac104684ecaeac2c6a82a686421530ec2a6841e3480d4c3b0a1281f2f08372f0c4a0827e1940d4c3b2a1900f7c303841405110c20a0898469007e088) c1aZ))
 (c1aU 0x2cb08a2c52ee4c6a04eacca87082c864621530eca86420d1e0254c3b2a1881345803134eca86402cab2844d3b229900b1ac88cf57042068ac3b205cc3b1229882f4c09730ec68a240bdb01454bb229900b2aac1152eca86402c6aa2353dc0901a2b0ea81712ec84a620bd2825c4bb21a8902f6a05730cea84602a9a225cc33aa18812a8882d70f2486a02ba122345bca11a80ae828944122118491070207e206) (c1aN (c1aN c1aZ
 (c1aU 0x30b930a8311a9423b98b232aa1a190854c3b2a0118f2b803411105088c20a4099068207e028) c1aZ)
 (c1aU 0x310980abb1a3933ab28a12b22990a04c53b2192885fb209314ec8642a1804814bd43292180dc0a09314ec86a20571280dc33ca11a88596889821441182d046a031007e0a7) (c1aN c1aZ
 (c1aU 0x4cc20c4aa48ec86ceae6a62886421805403111088c20a4098268407e009) c1aZ)))
 (c1aU 0x860b0ecc0ea691486eb2cea6b02c84e8704c24421730ec8a62405b4c25cc3b22990816d30572d142a8640914c0544bb192a0817f209512ec64a2805fc815c4bb21a9081d31a1712ec8a6240784625c4bb2299081e11857350c264a8090c60543cb211a8823f10950f2c8462a08fc41543cb29188221b10350ed2846a204bc22543b4a118a812f085512eca862405b342544bb2a190816cd04ed314a28640913405cc3b11aa0817ec09730ec46a2805fb0154c3b1a29081d29c1530eca862407826254c3b2a19081e0984f530c624a8090a605bc4b121a8823e9096f12c4862a08fa415bc4b12988221a9036f0d2486a204ba225bc349218a812e88574f0c4a68206e9425d3c31298a01ba5052f50ca468206e8c24bd432918a01ba305530eca846208d06254c3b2a1098234185811440a2068207e445) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x3298bb43243a8cbc0a1aab193b2c1a2190900454bb2a19086fe609152eca86241bf981454bb2a18816fa603152ec6a8421a9142454bb1aa0906a4505134cea68421a90a244d33a9a0906a4285811421241182c80b0007e0e7) c1aZ)
 (c1aU 0x230bb2a338412081c0bcaaa313aa3299190854c3b2a1900d37803512eca864034d480d4c33aa189052e709530cea842614a9c0cc3b511aa00d24701530eca826414b9a454c3b2a091852a68330f4c468a03491a045cbb02190ad2260336f0c8a420746140cdbb4228901d18483314eca62409458c0cc533a99082516283405111088c20a4098407e1a7) (c1aN c1aZ
 (c1aU 0xac8704ecacf090a46eaec28a6e62842401530ec8a6421dbe024d3c31a289074aa09350ec68a241cf2424d43b29a1087a2609421241103090c8250438007e088) c1aZ))
 (c1aU 0xca6f0a520a48ecc0ae6904ea86d08486422150f2c4a8620cfa42543b492a18833e88914f2ca48620cf942453b4a9218833e4890f52ca84620cf8c243d34aa118833e289841421211184e0207e0c6) (c1aN (c1aN c1aZ
 (c1aU 0x2831a3c021bb32a22b18c2a42b1890919385cb4399020af53908d56f0a24681d36404d43b2289907331032410a0c82a1060850438007e068) c1aZ)
 (c1aU 0x3ab1323a83b122b8b1bc12b2a18a199084d3c329209867b105350cea642817a42154bc3298a10654905350ec4628a19d981544bb109aa0674305841411220c08a9058207e0a7) (c1aN c1aZ
 (c1aU 0xf0cae6aec48ca62a6ec50eca682424801841411283108c20a0498070007e009) c1aZ))))
 (c1aU 0x4943a8b49aa00b2b82b1c20ac3b1931ba219084d33c2288191a130934cf08a2604684c14d33c2289901a130372f1480a64267cc04d343a288191a128934d0e8a2604684a14d343a289901a128372f5080a64267ca0544bb299208165209512eca6428059481544bb29908216520352f0c86a420674445434ba9920819710950d2ea6428065c415434ba9908219710352ed086a420674245433ca9920819708950cf2a6428065c215433ca9908219708314f2c6a08425b942453cb1a812096e50514f2c6a04285b940c53b49a821096e48914ed26a04825b921453b49a810a16e483530eca84620480c254c3b2a1098120305530eca84206480c0d4c33aa1188120289530cea84260480a154c33aa1081920283821440e109c007e3e5) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x3832a2010b3c0342b9a319a2b21bc2989290854c3b2a1188674c890f52c42a861bb32054c3b2082996dac03811405208a4052038207e067) c1aZ)
 (c1aU 0x2ba1b03a8c1923b2b2a09a3294318b90a1804d3c322881932908934f0c8a2604ca4214d3c3228990329083530eca84620ff30254c3b2a10983fcc05530eca84206ff300d4c3b2a1188484909530eca842612124154c3b2a1081c84903350eca86421251284d43b2a1188492489350eca84261249214d43b2a1081c92483a215408c061038007e1a6) (c1aN c1aZ
 (c1aU 0xac0a68cee8b04ac902d0ece48a46282461530ec6a8421dbc3054c3b11a28879ca4152f0c2a6841e52504d43b11aa0879a641809421211102c8250438007e088) c1aZ))
 (c1aU 0x42820b39b3c92a032a09343cc0b9ab9b29909205d3b409201abffa1174ed024086affe825d3b411882a3fda04f6d308642a0fee805cb3c18a8123f991172cf0620a48fe6423db44a190a83f7901530ec864a20c2e0454c3b21a90830b809530ec68a420fd48454c3b1a12883f5209530eca86420fcc80d4c3b1aa1083f1111530ec6a4820fc44254c3b2a19083ef10334f0c8a2640b52844d3c32298902d4a09350ec8a2640bca444d43b2298902f2909350ec8a6240fb1844d43b2289903ec6094210c0c8250438007e2a6) (c1aN (c1aN c1aZ
 (c1aU 0x28e0ca880f064cea6cca86a6846a4c2421805403111088c20a4038407e008) c1aZ)
 (c1aU 0xc08ae0e30a808aec50ca8a6ec4d0682646420f752c842a6191e2054c3b2a0990645803409205110c40a2038207e047) (c1aN c1aZ
 (c1aU 0x9188131b1a312a8a33229a920854bb42a10987b24838054412091a0c20ac091070407e029) c1aZ)))
 (c1aU 0xe2ca8cea8408e6a804c6b0ac4ea8e664220ed15264a2089a4843b454990a822692092f15620864a66a244bc55881a1299a888f317402864a669443cc5d009a1299a508d13740a42687f0c8344dd01a0929fa310d137406284a7e8c2434d5a8109a1fc2c10d35660824a7e8a4434d5980a129fa2899414a0e0418207e185) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x32b83238a923ab2b212a30c3a8990a198054bb41a882170ec85530f6428a07c332054c3b2a1908586c05350eca84261652284d43b22990858c88552f0c8a24616513054bc32a118858c485941621082a1050838007e0e7) c1aZ)
 (c1aU 0x42a33832a1844b9a30ac3b2899a8bb099112054bc32a109859d105530ce826a4168a8154c338a992051a88536f0ca48261469414d3b4092298574485c0321108894062038007e0a7) (c1aN c1aZ
 (c1aU 0xe08ca08c60ca68e42cae6c6ca4e4622a48134f0c68a241e750454c3b21a90874b091530ec8a4621e124454bc322891878e611841203120c82a0850438007e088) c1aZ))
 (c1aU 0x103a1b42cb2b9a4c2a30aa1c2133c39b10891805d433a00992ca7a41750ce08264b29e885d43388129a4a9a08d714e42a6812968054bc329892046d84152f0c6a24811b6084d3c329892049f44134f0c6a248127d084d43b2091a849b241350ec2846a126c8854bc321892848920352f0c8624a11bc3054bc31a092846f0a1530ec8a6420de29054c3b2a1908378a21530ec8a46210c25054c3b2a1188430921104c8261050838007e226) (c1aN (c1aN c1aZ
 (c1aU 0xc40c48aec2cae868ea8704ea826624152d0e24a807dcc20d4c3b0811aa75ca0334ed046208bca920d44b3989022f50283809411221140c0499070807e088) c1aZ)
 (c1aU 0xae8c0ca82eac2cea6e2c50e4b062466481530ec468a21a7c415cc3b22918869e905883441220c10a0878007e047) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLRRL : E19B.Tree :=
  c1aN c1aTLRRLL (c1aU 0xa280730ec80730ec212eca690ca6f0e4a684d0a4421350cea80642306444d433aa18108c1909350cea86402306414d433aa19080c1903172d420a86434e404d43b2a01908c1891350eca86042306224d43b2a19008c1885350eca8642030620c5cd3082a190d3881730eca864202b6045cc3b2a11880ad809730eca842602b6015cc3b2a10818ad803530cea806423054454c33aa18108c1509530cea864023054154c33aa19080c1503712d420a86434d4054c3b2a01908c1491530eca860423052254c3b2a19008c1485530eca8642030520dc4d3082a190d3481370eca864202b5044dc3b2a11880ad409370eca842602b5014dc3b2a10818ad4030f34c86a42016c4443cd321928805b1090f34c8642a016c4143cd321908285b1030f2d486a42016c2443cb521928805b0890f2d48642a016c2143cb521908285b083734eca86420202845cd3b2a1188080a09734eca84260202815cd3b2a1081880a0374f2c68a42025a445d3cb1a128809690974f2c6842a025a415d3cb1a108289690374ed268a42025a245d3b49a128809688974ed26842a025a215d3b49a1082896883374eca86420201844dd3b2a1188080609374eca84260201814dd3b2a108188060356f2c68a4202594455bcb1a128809650956f2c6842a02594155bcb1a108289650356ed268a4202592455bb49a128809648956ed26842a02592155bb49a1082896483240c203a007e784) c1aTLRRLR

set_option maxRecDepth 100000 in
private def c1aTLRRRL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x180bb328438b1232ca438ba29b21c1229190854bc32291886d72c1530eca86421b54a0d5bcb28091a6d3281512ec806a25b4480d4c33a01289d37083530ec8264a1719c154c3b2099285c870350ed260a483a81c054c3b20992862a691530ec8264a1949a154c3b20992865468330f4c40a287979a055c3b010a1ae3860334f0c60824ba4940cdc33a9882159a483530ec64a803818c0dc4b3990a82544283805421110c40a089a007e227) c1aZ)
 (c1aU 0x382b22031c3aa83cc093321bb2a1aa1c1099108543cb1928a042910550f2c64a2090a440d4bb42190a832f08552ed086420acbc20d4c3b2a1900b26e05530eca86420c9b80bc34d2820994c8e01512ec68a420f0b30544bb1a2900bc4c85512ec68a420f1320bc54b1018aa4c6c8172f0c4826a130b015cbc3120982cc2c03512eca42680d5a81544bb290982356a0372cf06428a0b02215cb3c190a02ac0883350ec6248a11a1814d43b189202c6860330f4c426a81181414c3d3109a8246050352d0e426a812f92154b43909a824be4838114212409083a007e2e6) (c1aN c1aZ
 (c1aU 0xcaee0ca8a082cf06ecca84f0a6424866421811409205102c20a403a007e008) c1aZ))
 (c1aU 0xe8c2b0ed082aae8c4b0c80ca863270f4466421530eca86420c062154c3b2a19082ff882f752ca86420bf62054c3b192a082fb805530ec64a802be600dcc3b2299082f7189730ec8a4620bd4615d4b40a12982f318152f0c2a4860bc44154b43929a082c508552d0e4a6802ae420d4bc32a11882f6a9152f0ca86420bd2a13d34c20a9182f2a81730eca28460bc2815cc33a921882c4885730cea48602ae220cdc3b2a19082da485714ce4a2680a78a14c353a918a029e185411240c0892070207e286) (c1aN (c1aN c1aZ
 (c1aU 0xc90e0ac8e0c8a62ecac2b10ae2626464481c0321110892088464038007e008) c1aZ)
 (c1aU 0xe4c60ace86ac4ceac2a8e4a2864281314ec6840a37cc814c5bb1a28815c0a03841421182d0468831007e047) (c1aN c1aZ
 (c1aU 0x2bb09b2bb1bac132a1a3a940a9b2191088054bc3192a00fac503c81209120a1094060438007e028) c1aZ)))
 (c1aU 0x43aa0b0a043b2b02c49ba229b9bb294b12199108544bb1922881e7209512ec6482a079c81544bb1920829e720352f0ca4682087c4254bc32918a021f10552f0ca4620887c40d4bb4291a0821f08952ed0a4628087c2154bb429188221f083730ce8a6042573425cc33a2990095cd05730ce8a642057340bc4b5288219226d01730ec8a6042573225cc3b22990095cc85730ec8a642057320bc4d3288219226c81750ec468a20893025d43b11a0a8224c05750ec46820a89300dbc4b121a881449096f12c4862a0512415bc4b1218829449036f0d2486a20512225bc349218a81448856f0d248620a51220d4c3b2a11881ce609530eca842607398154c3b2a10819ce60356f0c684a208414255bc31a10a821050556f0c68420a84140d5bb41a128821048956ed06842a08412155bb41a1082a10483811440a2039007e465) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x242b39b2a2b949c3238b229c29b21108990054c3b2a10986fd805350eca84261bbd0154c3b2a10986f1085530ec8a46219198154bc32a1908646505221140c82a0891038007e0a7) c1aZ)
 (c1aU 0xca0eac49270ac6e4a904d0ce86f064a828642150ed28642a143c21543b4a19082d0f083530ec864a2141b0154c3b219280d06c03512ec684a2141a81544bb1a1280d06a0350f2c648a2141a41543cb192280d06903530eca864214122154c3b2a1900d0488380944122111078007e146) (c1aN c1aZ
 (c1aU 0xc8f22b06ca8ca24aec2ea7084c42648601350ec2468a1dfc80cd3c310a1a877f103404c82a2094060851038007e048) c1aZ))
 (c1aU 0x104caa06ce8c6a064e8c4a8c8c2a286421350cea68241134844c53b2a1098451205712ce68a04300a845cc33aa1009c04a0370d2e68a0430324454c33aa190831a291841421182c8470807e0c6) (c1aN (c1aN c1aZ
 (c1aU 0xe0c260ec28ca8c2b30670caa86ea846442134cf068a205d5ca85d3cb1a80a173f28174d0e86a025d5ad0453b4a9820973eb01811441108c2088460259007e088) c1aZ)
 (c1aU 0xc30a924c06d0a88ce273028ed0e6a64a824152f0ca864219c44254bc32a189067110534f0c8462a1732824d3c3211a885cca05350ec6482a1772424d43b1922885dc90552f0c4862a17318254bc3121a885cc605530ec4682a17714254c3b11a2885dc505841421203090c8238007e147) (c1aN c1aZ
 (c1aU 0xcaca0c6a8ec48e90e2e864c8426264a1811421241102c82a0890438007e009) c1aZ))))
 (c1aU 0x2881c3b04a941a0329b9cc3b0c3b1a293b2a2109043cd32a181093f2890f34ca864024fca143cd32a190813f28352f6ca806424f4a04c53b2a118813b209314eca842604ec814c53b2a108193b2030f52ca860424fc6243d4b2a190093f1850f52ca864204fc60d4dbb2a019093d18130f4ca846204ec424c3d32a109813b10530f4ca842064ec40cc3b521928813908930ed48642a04e4214c3b52190829390832f70c4a86204da824bdc312a098136a052f70c4a82064da80cbc5b12a1881369092f16c4a82604da414bc5b12a081936902f370ca486204d9823cdc3292098136604f370ca482064d980bcc5b292188136508f316ca482604d9413cc5b2920819365030f52ca84620450a243d4b2a10981142850f52ca84206450a0c3cd32a11881141890f34ca842604506143cd32a1081914183841420c9031007e465) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x90ceaa04c90ec108e30a8ae6ce8ca62646421530eca84603a5440cd43b229900da5083152eca82641a0b224c53b2a0918684c830f52c42a807b73205cc3b288211edac03512ec42068b82240d4c3b1201a8d40883134ec82a0478e180cd433812a09d22483811405208a4052038407e147) c1aZ)
 (c1aU 0xacee0c2a8c8b040e508c2ec8b04b2642866152ed068a0433b320c3d4b118228ceac817530c8a6204ba300d4c3daa1018ad8885530d664a028b5a20cd3c5a29180ad848934d1646a208b5920bb54c1a2900cec383530ec460a833a8e04c5d32298092e83030f536a84602b60a24354d9928822d6282f13568a4062b6061344d591a80a2d6183909605090a2054007e1c6) (c1aN c1aZ
 (c1aU 0xc0cf06a860c902e4ecae4a90a862a864421841421211109084c023a007e008) c1aZ))
 (c1aU 0xae4cca8d06ae2e068caa90644ec86682421530ec864a20ed442543cb2a1009bb3103530ce864a20ed422543b4aa1009bb3083152ec6a8024c5140c54b39aa009314483134eca68024c50c0c4d33a9a009314283811441220e0898407e106) (c1aN (c1aN c1aZ
 (c1aU 0x60aece0a300ac87108acea8e68c82464421803441210a0888452038207e008) c1aZ)
 (c1aU 0x328b813282b10ac391cabb2321b9a10a184c53b0a2918615205314ec48a60385c80dd3c3289218630905374ec4286a1879814dd4318a12860c30570f4c6a4209838c0dd4b390aa185142858114091a0c82a2054007e0e7) (c1aN c1aZ
 (c1aU 0x2ec4ec8c8af0c2b0e69286caa68426401821441203090c82a0460838007e009) c1aZ)))
 (c1aU 0xc4eb0632900e2528a6ce528ead028caeca8606241570ec8642a0a063055c3b1a10a82818a1570ec6482a0a062455c3b190a28281889530eca864209f6204bb5c219082a7b8412ed7068420a9ee084bb5c192082a7b8112ed7064280a9ee024bb5c190822a79804ed37086420a9cc903b4dc1a1082a73220ed37064820a9cc843b4dc190a02a73208f0d5686420a7cc303c3559a10829f30a0f0d5664820a7cc243c355990a029f308952d7086420a9cb1054b5c1a1082a72c2152d7064820a9cb0454b5c190a02a72c092d15686420a7ca304b4559a10829f28a12d15664820a7ca244b455990a029f2889500b0068418207e345) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xeca860cae0ace250ae8ce6c88506a2648421805441210c2090838207e007) c1aZ)
 (c1aU 0x2383a30ac30aa3cba429032a1ca9c1118b19054c3b2a190859ec830f52ca86421673205d3b410aa01d9ac03350ec48a261642623dcb40a129857898152cf0280a6551220d4bc3210a985906916ed3082a4615e1a04d3b420a819544483811409303084a4052007e127) (c1aN c1aZ
 (c1aU 0x8e4cec290e0ca8a8ca8c706ea4a2664421803411240c08a2050438807e008) c1aZ))
 (c1aU 0x381b420cac2131acb2a0baa328b3a1bc11091805d433a0811ac93a41750ce28046b24e885d43388211ac93a11750ce42068b2568135c5390829a491a0152f0ca426811761054bc31289a045d82152f0c42a681176044d3c32909a048d44134f0c4a2681235084d3c310a9a048d411530eca864212249054c3b229908489221530ec86a4212248454bc32a189045f0c152f0c8a624117c2854bc321a89045f091530ec6a8420d629054c3b29a108358a21530eca86420d628454c3b1aa09042a941530eca682410aa4854c3b2a189042a911102c8260850438007e2e6) (c1aN (c1aN c1aZ
 (c1aU 0x32ba9343a2b1b2939a30b3aa0919a0804d3c32a11887668a1a41521082c0461048838007e028) c1aZ)
 (c1aU 0xca0ca8ad12e248102ceb0e2726c84e2864641530eca86421a79e054c3b2a19085b470350ed2a86421a71c054c3b2a190863068550f6ca86421a69a045d3b2a1908692603314ec28a64187970544bb1209a8642591316ec82a641971603dc4b0aa019606503350ec826a41878e854c3b2118a8642389370ec286a41970e03c5cb288219606303883409211104c20a4007e1c7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLRRRR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xc208f042c0a4ecae842f06a8ca6a864621530ec6a4821b3ac84d4339a12886c6b05350ce684a03b1ac0b4c3d992a086aeb01730ec8a4261a1a815cc3b229081e86a03730ec482a6194a415cc3b120a81e52903730ce482a6171a215cc33920a81dc6883350ec428a61b59414d43b10a281ed6503530ec6a8241858c154c3b1aa081616303809421241190c1068807e1c7) c1aZ)
 (c1aU 0x8a0c704608eca04ac8ace284ecca862e4261134ec8640a2ef48144d3b21900aba920330f4c684a02ef4424c3d31a1082ba910330ed4a84206c4420dd43b2a1081c7ec032f14c6a8204dba40bcd4329a00936e603841420a8858431007e106) (c1aN c1aZ
 (c1aU 0x3298bc429bb2a0aa3ab8a41a13210b190054c3b229908791103841220c82a1090850438007e028) c1aZ))
 (c1aU 0x39b2b401aba29943a3b299cc38b2b4210a1108543cb2a1900b6318550f2ca86420d8c60dd4bb21a810b6118130f4c6482a0d7c414c3d3192082b5f10350ed28642a0d7421543b4a19082b5d08372f0c8624a0d5b015cbc3218902b56c036f30c6824a0d5a815bcc31a0902b56a0350f2ca82460b0221543cb2a0901ac088330f4c2648a0d31414c3d3099202b4c5032f14c6248a0d30c14bc53189202b4c3032ed506428a0af0614bb54190a02abc18381144122090868807e266) (c1aN (c1aN c1aZ
 (c1aU 0xe2c40ea6c2ac4e804ca68e2ca4688261805483241120c10b0288807e008) c1aZ)
 (c1aU 0x32a033992ba1ac338b0b21c14c0b9899212854c33aa1098539085530ec6284a16ca415cc3398a1285a2885350ec2684a16c9414dc3389a1285a2485c03209110a4062038007e0a7) (c1aN c1aZ
 (c1aU 0xc0e6aa8e6ec8aca28aceec868242644012031210c0c82a1090860438007e009) c1aZ)))
 (c1aU 0xa12e8c63090122ec66d0e2b328cee6a8ca86444210f74ca862049870243dd32a1809261c050f74ca8620497f00bb5d4aa190825dc012d4f68a620496e224b53da2980925b884f752ca826409662053cc32a19082358094f30ca862408d60153cc32a188120f802d356e86a20496d4234d5ba1a80925b5056f4d2a28640965403d4b429a108235408f52d0a682408d5013d4b429a08120f4032f14ca86420464424bc532a1890119104f30d4a68420464223cc3529a0901190851374e68a20496b8244dd39a280925ae050ed522a8640963805d34c1aa108234c0974d306a82408d3015d34c1aa08120ec036f50c8a6420462825bd43229890118a0572d146a8420462225cb451aa090118884f74d086a420461823dd3421a89011860536d5068a420461424db541a289011850524092049038207e445) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x4e806ae06c4a28c84acac862a6842152ed04a8603b1c2254bb412a018ec708572f0ca48603b1a425cbc3292018ec6905370eca84621b31824dc3b2a10986cc605811421340c40aa058207e0c7) c1aZ)
 (c1aU 0xab3c38b22832a2a49c3b13b1b429121990854c3b229900d55803512eca8642154c80dcbc3021a90d4890372ed008a64352220c5cbb20190ad1e6032f50c86402b4f8c0cbd3421810ad3e283405111088c40a205a007e0e7) (c1aN c1aZ
 (c1aU 0xca68ac0ea6c84e826ec6e8c428624a1941620c04a1088248838007e008) c1aZ))
 (c1aU 0x86caf0ca900ae84d2026caeac870e84c246421530ec64a821076014d43b29a10846528952f0c8a46031d4a155bcb092298473281530ec2a48611c48154c3b121a80c61203530ce4a2860ab42154c3b2a1900af470530ed482a4611b9c04d43b21a9083506c1530eca86420db9a14c3d328a11846c681174ec8a24611a98145d3b229180c6860316f2ca84260f49414dc3b2a10982e0484f370ca42860d90c144d3b2918a02c2285411140c08a2098207e246) (c1aN (c1aN c1aZ
 (c1aU 0x32b89a8bc2c3b341ab22998b413a101a10854c3b192a08765805530ec64a803d7e00cdc3b2a1908740485409221180c10a8094070207e068) c1aZ)
 (c1aU 0xa0e4c0ac28c4ae0ec6aec848ae686246214f12c6842a1a2c4153c4b1a1082e8b103530ce8642a179c2154c33a19082de708352f0c6a248194b0154bc31a8902652c03530ec2468a1a098154c3b091a02e826030f34c6428a1890c143cd3190a02e24303821411240a909085a007e147) c1aZ)))
 (c1aU 0xc2a10c8a4c08a6e6ae250a264ce50e8c6482130ed486a4206ac244c3b52192881ab089512ec6a804262284544bb1a8210988a0950f2c6a804262244543cb1a8210988909152eca6804262184454bb29821098860914f2ca6804262144453cb298210988509314cea864204d0a44c533aa118813428930d4ea864204d0644c353aa1188134189841421304c8207e1c5) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x3a31c2a0b2130c3cc30a9aa3c239ab128981044d3b2192886a5209134ec8642a1a94813cd4329a1086f2608f350ca68241bc9813cd4329a0816e2602f52d0a86421611223d4b42a1890584485841421182d00a8031007e0e7) c1aZ)
 (c1aU 0x82caee8ac65010c84eaca866a4e904eac064221536eca864212928454dbb2a11884a4a09536eca84261292815cd341aa1084e2891734d06a482138a225cd341a90a04e2885356cea86421291844d5b3aa11884a4609356cea84261291814dd431aa1084e25113750c6a4821389424dd431a90a04e2505901481240c2038207e186) (c1aN c1aZ
 (c1aU 0xca0ca408acc6ae8e2a8a68e82466241821441211108c04a825a007e008) c1aZ))
 (c1aU 0xea2c0c4aec8a25120ca82506a8eca6864621512eca8462108c42544bb2a1098423105750ec6a84210f3025d43b1aa09043cc05750ec8a62050eb00dcc339aa108412741512cea86043011c2544b3aa1900c047052d0f664a208ff1c055c3b2a11883b8609570eca84260ee18155bc31a128837050956f0c6842a0dc14155bc3129882352503570ce684a20bd92255c339a10a82f6485712ec648a20d68c25c4bb1920a835a305841411282a2099007e246) (c1aN (c1aN c1aZ
 (c1aU 0xad028eacca68eea2c824f0c64a4682640156cf046a209d0d44544bb19020af49501350ec8a6241d1d0454bc3229908745111530eca86421cfa8454c3b2290987205118412030a0c8290860438007e0c8) c1aZ)
 (c1aU 0x22b030aa933a39341cab932429918a1885c4bb12a180e42a03174ec84a6218f1813dd4b2a190860c305885411240c0892058207e067) (c1aN c1aZ
 (c1aU 0x64ece20a4ec4ae8ceca8a82684261841403110c20a089826c030407e009) c1aZ)))
 (c1aU 0x10e42ca0cb062c8ea40a64ecaec28ca86864217530ca80642a04245d4c32a1810a810897530ca86402a04215d4c32a1908281082ed350a806429fb043b4d42a1810a7ec08ed350a864029fb013b4d42a190827ec0352cf0a806429f8c454b3c2a1810a7e30952cf0a864029f8c154b3c2a190827e303a015009c06a007e185) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x80aece0ca890ca4ac82ef0ac24c8ea62442614ed30648a21c5440d3b44992a08715083730ec8a6421c5300dc4bb2a1908714a0380544122091088878007e087) c1aZ)
 (c1aU 0xeac900cae8e8ca48eac0c8a72306942466421730ec8246a1724685d4b3920a985b918152d0e086a2554420d4bc30a19285c8ac114d2e84a2616e2a05cc33a02989550883805441210c2090870207e0c7) (c1aN c1aZ
 (c1aU 0xcaaf026ace8226ea8846ed0e86486424c0152f0c6a4821e924154bc31a9200fa490334ed0a64821e91214d3b4299200fa4483821441211188c08a8070007e088) c1aZ))
 (c1aU 0x2a328239b01b23a9ba20b2b2a10919084c53b2a109844d20552d0e6a20852e3015d43b2a1081cb6c0352cf06a208500a214d343a980a1402505841421182b1068807e0a6) (c1aN (c1aN c1aZ
 (c1aU 0x3929b38391b1b2132a0ab8a29920854c3b09298276cc03841411221182a9090870407e028) c1aZ)
 (c1aU 0x32a030abb409ba1ba329c3938931c190922854bb4192a086a508952ed064a281a94215cc3b2291886b6c09730ec8a4261adb015cc3b229081eacc03750ec684a216e9425d43b1a10a85ba505811441302a2098068007e0e7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTLRRR : E19B.Tree :=
  c1aN c1aTLRRRL (c1aU 0xa20c86f070ce28b210ec492b0e64ca8e8a504261172eca642803a55045cbb1a90a00e9521172ec64a2803a54445cbb190aa00e95094f6d26420a8385403db54a990820c1440f6d526a4208305083db549928820c1410f6d52642a083050233c5d21081a89f140cf17448206a27c4833c5d10a01a89f110cf17442086a27c423b45c9908228a1104f0d56a64208224303c3559a90820890a0f0d5664a208224243c355990a82089089572eca642803a35055cbb1a90a00e8d21572ec64a2803a34455cbb190aa00e8d090f6d26420a83834045b54a990820c0c4116d526a42083030845b549928820c0c1116d52642a08303024bc5d21081a89e9412f17448206a27a484bc5d10a01a89e9112f17442086a27a425345c9908228a090530d56a64208222304c3559a90820888a130d5664a208222244c355990a82088888d517284206a189503545c92081a862520d517242806a189443545c90821a862508d157284206a1a8d03455c92081a86a320d157242806a1a8c43455c90821a86a309a0268418207e584) c1aTLRRRR

set_option maxRecDepth 100000 in
private def c1aTLRR : E19B.Tree :=
  c1aN c1aTLRRL (c1aU 0x528cb0e6b072e48ccea8527130682eca8642e70ac420174f0c0a864215c905d3c328219085722174f0ca8064215c845d3c32a181085720974f0ca8640215c815d3c32a1908057203750ec0a864215c505d43b282190857121750eca8064215c445d43b2a1810857109750eca8640215c415d43b2a190805710334f0c0a864215a904d3c3282190856a2134f0ca8064215a844d3c32a1810856a0934f0ca8640215a814d3c32a1908056a03350ec0a864215a504d43b282190856921350eca8064215a444d43b2a1810856909350eca8640215a414d43b2a190805690352f0c0a86421599054bc328219085662152f0ca806421598454bc32a181085660952f0ca864021598154bc32a1908056603530ec0a86421595054c3b282190856521530eca806421594454c3b2a1810856509530eca864021594154c3b2a1908056503c8038007e483) c1aTLRRR

set_option maxRecDepth 100000 in
private def c1aTLR : E19B.Tree :=
  c1aN c1aTLRL (c1aU 0x300aa49b9451924ac3c3b2a193b14a2c218b493b298805cc33a9908204ba41730ce6a420812e885cc3399288204ba11730ce642a0812e825cc3399082a04ba050d72ea86420126805cb43a9908204b94172d0e6a420812e485cb4399288204b91172d0e642a0812e425cb4399082a04b9050d36ea86420126404d43b0aa190039841350eca286400e6084d43b2a0990039811350eca862400e6024d43b2a1908039805370cea6420812d904dc339a908204b621370ce64a20812d844dc33990a8204b609370ce6420a812d81345cbaa190804960136d0ea6420812d504db439a908204b52136d0e64a20812d444db43990a8204b50936d0e6420a812d41344dbaa1908049501530ec2a86400e51054c3b28a190039421530eca826400e50454c3b2a1890039409530eca864200e50154bc30aa19004724152f0ca2864011c8854bc32a099004721152f0ca8624011c8254bc32a190804720552f0ca8642010c80d4c3b0aa190047141530eca2864011c4854c3b2a0990047111530eca8624011c4254c3b2a1908047105530eca8642010c40d4c3b0aa19002f0c1530eca286400bc2854c3b2a099002f091530eca862400bc2254c3b2a190802f08534f0c2a864009a904d3c328a190026a2134f0ca8264009a844d3c32a1890026a0934f0ca8642009a814d43b0aa190026941350eca2864009a484d43b2a0990026911350eca8624009a424d43b2a190802690552f0c2a86400999054bc328a19002662152f0ca826400998454bc32a189002660952f0ca864200998154c3b0aa190026541530eca286400994854c3b2a0990026511530eca862400994254c3b2a1908026504c8238007e8e3) c1aTLRR

set_option maxRecDepth 100000 in
private def c1aTL : E19B.Tree :=
  c1aN c1aTLL (c1aU 0xea8d453027530eca86426c24a842e86c264ecaa86304014d30e0a864205710534c3a82190815c214d30ea8064205704534c3aa1810815c094d30ea8640205701534c3aa1908015c02ed752a8642006f0054b4382a190815a4152d0ea086420568854b43aa0190815a1152d0ea860420568254b43aa1900815a0552d0ea8642005680bdb54aa190801ba01530ce0a86420565054c33a82190815921530cea806420564454c33aa1810815909530cea864020564154c33aa1908015902f74d2a8642006e4054c3b02a1908158c1530eca086420562854c3b2a0190815891530eca860420562254c3b2a1900815885530eca8642005620bdd4b2a190801b880d75300a86420661035d4c282190819820d7530a806420660435d4c2a1810819808d7530a864020660135d4c2a19080198036d5300a864205d105b54c2821908174216d530a8064205d045b54c2a18108174096d530a8640205d015b54c2a190801740374d300a864205c905d34c28219081722174d30a8064205c845d34c2a181081720974d30a8640205c815d34c2a1908017203752d00a864205c505d4b4282190817121752d0a8064205c445d4b42a1810817109752d0a8640205c415d4b42a19080171037530c0a864205c305d4c32821908170a17530ca8064205c245d4c32a18108170897530ca8640205c215d4c32a1908017082ed5300a864205b103b54c282190816c20ed530a8064205b043b54c2a1810816c08ed530a8640205b013b54c2a1908016c02f4d300a864205a903d34c282190816a20f4d30a8064205a843d34c2a1810816a08f4d30a8640205a813d34c2a1908016a02f52d00a864205a503d4b4282190816920f52d0a8064205a443d4b42a1810816908f52d0a8640205a413d4b42a1908016902f530c0a864205a303d4c32821908168a0f530ca8064205a243d4c32a1810816888f530ca8640205a213d4c32a190801688278007ea42) c1aTLR

set_option maxRecDepth 100000 in
private def c1aTRLLLL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xf0a048aec0c8a648ce62ce90ec824662a1530eca864216fa444d3c32a18906c28a1530eca86421b022454c3b2a19085da611a41521082c0448838007e087) c1aZ)
 (c1aU 0x422b2a340322c39a9a384389a3b11a9891084d33c121882c3908374d0e84602b0e240cdc3b2a1081c08603530eca864212d9644db439aa0814b85832d70e642a812d1604db43aa1018bc850536d0ea64208eb140d5b3c229180bc848956cf06a4028eb120d4b43aa188147e183811441308c20a8407e166) (c1aN c1aZ
 (c1aU 0x9009b2192b9ba92b33a8ab21920854bc309a128768c05530ec24a609dab00d4b43989228754485841411221182a9090874007e068) c1aZ))
 (c1aU 0xe0b048d2c8e2b08eca60ca864a870ef062c862421314eca86042734a24c53b2a19009cd285314eca86420734a0dd3cb2a1908291281314eca84620a3c824c53b2a109828f205314eca84206a3c80cc3d32a118828d10930f4ca84260a34414c3d32a1081a8d10330ed4864a20a2c224c3b52190a828b08530ed486420aa2c20cc53b1aa108288a09314ec6a8240a22814c53b1aa081288a03134eca68420a218244d3b29a090288605134eca68204a2180cc533aa1188286289314cea84260a18a14c533aa1081a86283841420d8031007e2c5) (c1aN (c1aN c1aZ
 (c1aU 0xace2f04ca8b0c84e6ec4ca8684ea2c684220152f0ca28461c6a4154bc328a101f1a903350ec2a4861c69814d43b0a9201f1a603c81211108a4052038007e087) c1aZ)
 (c1aU 0xeca608ea4cae86cea0a68c6ead02846421885411240c0892070207e007) (c1aN c1aZ
 (c1aU 0xa04cee10a208aecc68e6c8a4eac82664421841421082c10a0850439007e008) c1aZ)))
 (c1aU 0x43b2a0832a49c2a38b2b238c1cb239249929910854c33a1a81097b309530ce86a4025ecc154c33a1a90817b303370d4402a8676cc054c3b21a81097b289530ec86a4025eca154c3b21a90817b2833714c402a8676ca04c53b11a2881d9209314ec4682a0764814c53b11a0829d920352f0c486a205cc4254bc31218a817310552f0c48620a5cc40d4bb4121a8817308952ed04862a05cc2154bb4121882973083750ec648a2075b025d43b1920a81d6c05750ec64820a75b00d4c33aa19081d4711530ce86a042749c254c33a1a9009d2705530ce86a420749c0cc3b5082a191d0701530eca86420751a454c3b21a8109d2689530ec86a402749a154c3b21a9081d268330f4c20a864741a045cbb1922881ce609172ec6482a07398145cbb1920829ce603570ec846a206e14255c3b2118a81b8505570ec84620a6e140d5c33a11a881b8489570ce8462a06e12155c33a118829b8483314ec486a204d8c24c53b1218a8136305314ec48620a4d8c0cc533921a88136289314ce4862a04d8a14c533921882936283811420a409a007e5a5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xa68ececa808ca4eac2ce4b04ec6426268134f0c8a264163420d4c3b2a18906a6c03530eca86421b993054bc3228118ef4483a4152090889060438007e087) c1aZ)
 (c1aU 0xacf062e684c70a4cf08c2ace42aca88420612cf7064820b3ce044b3dc190a02cf38092cf7064208b3ce0134d5c192082cf2610d357064280b3c98234d5c190822cf26055012c0ca0b0018207e0c6) (c1aN c1aZ
 (c1aU 0x283b182a30392a2b0a33b2298a119098453cb229009fa1103809411204c4099068232007e028) c1aZ))
 (c1aU 0x80ca7122e54ecae8ca6a2e82c690e8a4c26440134f0c6842a107e024d3c31a128841f80536d0e82064b05d504db3c10829a40b50936cf04206a902d415cd439aa1083f750152f0c6842a0f550254bc31a12883d540534f0c6482a10c4824d3c319228843120534f0c426a810ac80cd43b1920a8379109350ec648a20de4414d43b109aa0359103530eca86240b9c2254c3b2a19082e708552f0c8a4620f814254bc32290983e0504c82a4092061038007e246) (c1aN (c1aN c1aZ
 (c1aU 0xbb2a32bba29b18ab43b29b3a19a10910054c3b2a19087451038212110c0c82a0850438007e028) c1aZ)
 (c1aU 0x32a823b41832c89b93a31a2c43b190a1910854bb42a1081e5b083530ec6042a98fa80d4bc318092a63e90352ed020648b5a220cd43b1810aa64460334f0c6024a991140cd3b4009922d6a483841421211108c043a007e0e7) (c1aN c1aZ
 (c1aU 0x2a6440d0e28ecaca26a8ec684a2861803411221188c08a9094030407e009) c1aZ))))
 (c1aU 0x3c8321c02141bb2caa1b4c38d4131ba9c34a392890854c3b29a1080a5211530eca648202948254c3b2990a00a5205530eca6420829480d4bc329a1080a511152f0ca648202944254bc32990a00a510552f0ca6420829440d4bb429a1080a509152ed0a648202942254bb42990a00a508552ed0a6420829420d4c3b229908062e11530ec8a462018b8254c3b229098062e05530ec8a420618b80c3b54a821908eee0152f0c8a642018b4454bc3229188062d0952f0c8a426018b4154bc3229081862d030f4d2a086423bb4054bb4229908062c9152ed08a462018b2254bb4229098062c8552ed08a420618b20c3d4b2821908eec81750ec86a4203b3045d43b2192880ecc09750ec8642a03b3015d43b2190828ecc03530ec68a4202b28454c3b1a12880aca09530ec6842a02b28154c3b1a10828aca0352f0c68a4202b24454bc31a12880ac90952f0c6842a02b24154bc31a10828ac90352ed068a4202b22454bb41a12880ac88952ed06842a02b22154bb41a10828ac883350eca68420269844d43b29920809a609350eca64280269814d43b29908209a60334f0ca68420269444d3c329920809a50934f0ca64280269414d3c329908209a50334ed0a68420269244d3b429920809a48934ed0a64280269214d3b429908209a4838414203a007e6e4) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x40b83a9b21c3b28aa3b323928c32a1921809054c3b2992086acc09530eca64281ab30154c3b2990826acc0350ed264a821af222543b49928a06bc88550ed264a209af220c53cb129a085ce50914f2c4a628173941453cb1298825ce503811421241180b2068007e127) c1aZ)
 (c1aU 0x6c50e8b2e86ca8cb0ea306e68acec69022440152f0ca642811ce1054bc31a90a047382136ed0a62048c65904dbb41a881231962150f6c4268a138d804d3c329892047944134f0c6a24811e50854c3b2899204dd241530ec2a6481374884d3c32189284c520334f0c8624a1364304d3c31a09284d90a1350ec6a48210c2504d43b299208430921530ec6a8420de19054c3b29a108378621104c82a1050838007e206) (c1aN c1aZ
 (c1aU 0xa0cf042086cec8a28ec30ce4690682446a1530eca84261e3e084d43b2a091879142134f0c8a2641cec2854c3b298920788a21241102c8291060450838007e088) c1aZ))
 (c1aU 0x83c2a33b2cc2422b2832094b3a1c219291990854c3b2a190837b8851374c2846a0de62054c3b192a08377805530ec64a802dd600d4bc30a921837310552f0c2a6840b142154c3b2a1188370a9152f0ca86402dbaa13d44b20a91836ca81712eca68240daa815c4bb29a100b68a03730cea48260b1a2155cbb2290983666056f50c2684a0d90c1545b39a09282c2285411240c0892058207e1e6) (c1aN (c1aN c1aZ
 (c1aU 0xae90ca0ec8c10e28e8a6d0e6a8c26464421803441210a088845203c007e008) c1aZ)
 (c1aU 0x830ecace704f0ca6c2ea506926a8c642840174d0e20864b7fe445d33c100a9a5f190974cf04026a97c6413c5b4a11882dcf901530ec842a616de0254c3b2109a85b780556d0e28064b7fd4855b3c10829a5f150956cf04206a97c54143db4a19082dcf501350ec824a616dd024d43b2091a85b7405530eca648215b44254c3b2990a056d105350eca4628169a424d43b291a085a6905530eca642816994254c3b2992085a65052030c0c82a2061038007e247) (c1aN c1aZ
 (c1aU 0x2bb3a89a8bc339ab22998b3aa189102105d3b410aa01faec03809411303084a2098068054007e029) c1aZ)))
 (c1aU 0x823b2c382a134823b2893a2c299331a39198854c3b2a188126d911530eca826049b64254c3b2a081926d904d52f66a42089ae4054c3b29a10815f811530eca6482057e0254c3b2990a015f80552f0c86a4204fc4454bc321928813f10952f0c8642a04fc415cd3b21a9081d2a11734ec864a2074a825cd3b2190a81d2a05734eca8420675280dcc531aa0812149117314c6a2804852425cc531a882121490574f2c68420a85a40dcbb51aa08112089172ed46a2804482225cbb51a8821120885374ec86a4205e9844dd3b21928817a609374ec8642a05e98155c3b29a1081c0511570eca648207014255c3b2990a01c0505483240c203a007e365) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x20328c3ac3b1bb21aa0ab39a0c339a19091005d33c12980a59592174cf046a029656444353ca88219705901530ec8a64215fe0854c3b21a90857f811350ec8a62415ed084d43b21a89057b41134f0c8a2461c0c484d3c320a918703111350eca4826150a484d43b2a1098542911530eca486216998854c3b2a11885a66112030c0c82a0850438007e1a7) c1aZ)
 (c1aU 0x2823b3832a0323c0c92329a293c31a891990854c3b2a10985334836f52c64a0835652054bb4192a0855740350ed2648a2155420dbcc3229908550a036f12ca8642154240dcc33a91a0854660372d0e4a682151940dcbb4192a08520483805241120c0889038807e127) (c1aN c1aZ
 (c1aU 0xe8a0ca808ca68ce2c6e84e8c426624a1a41521082c0489048838007e008) c1aZ))
 (c1aU 0x28b3128409bc82ba0bb2a3123a329a1198844d3b219288423209134ec8642a108c8153c4b1aa09032ad094f12c6a8420cab41344bd91a882484d01750eca84620edb025d43b2a10983b6c054f70ca648211928253dc32990a0464a052f50ca8620519a80dbc5321928847c9096f14c8642a11f2414c3d311a082c829036f30ca86420b62225bcc32a18902d888512f6ca68420d694244bdb29a09035a50581148312064039007e226) (c1aN (c1aN c1aZ
 (c1aU 0x19309281bab1a8a3132a20ab219054c3b192a00f69803409285140c10a2098870207e028) c1aZ)
 (c1aU 0x60cae0ca208eaace870e4c8a6e88426421530ec6a82419ec4154c3b1aa08168b103350cea462817b42154bc311aa08650905152ec6428a1a21814d43b091aa0680305811421240c08a8259007e0c7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRLLLR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x328312a83a0b3392449ab92329a21099885bcc309a9206d4a054f30ca468217c9d04c33d8118aa6a6701134ec68a40387980c3d4b109aa0614305841485211108c2098207e0a7) c1aZ)
 (c1aU 0x28ecb06ec90ad068aae5092902c4ace646240156ed0a6420903d9055bb41a908240f62156ed064a20903d844c35b9081aa4d3601530ec6a8420e4d1054c3b29a108393421530eca86420e4d0454c3b1aa1084cf241530eca6842133c8854c3b2a19084cf211530ec6a8420c0c3054c3b29a1083030a1530eca86420c0c2454bc3121a88462a4152f0c846a2118a8854bc3219288462a1152f0c486a210ca5054bc3211a8843292152f0c864a210ca4454bc3190aa045c64152f0c462a811718854bc3109aa045c611809102c8250438007e2c6) (c1aN c1aZ
 (c1aU 0xe08acb0e80ca69042ceaceeca464622648152f0c86a241e2d0454c3b21a908737091530ec8a6421e128454bc3228918782611841203120c8290850438007e088) c1aZ))
 (c1aU 0x133c20b2a0230b9aba0b3a32c149b9a90984d3c322988132b28534f0c8a6240caca0dcbd4200a99329281134ec8a4062c9c8144d3b229009b2720312f4c6a4820c944244bd31a1028b2310512f4c68402ac8c40d4bb421928832108950cf2a64280c4c215433ca99082313082f314c4a8062bd9413cc5312a009af6502d4f3064a082b6121353cc19280a2d8482cf5124680a2aa0a133d4491a00aaa8283821440e089c031007e226) (c1aN (c1aN c1aZ
 (c1aU 0x4f0d008cae02ca68cec8a6eac8286464218054212409108886023a007e008) c1aZ)
 (c1aU 0x20ec486e0aec26f0a490c8a84eca864260f134c4682a17d4413c4d311a082df5102f30d46482a17d4213cc35192082df5082d530e642a8164981354c3990a82592602d2f14246a814b92134bc5091a8252e482cf350426a814b8c133cd4109a8252e303811421240d40aa018807e147) (c1aN c1aZ
 (c1aU 0xa2ece8acca902a428cec48a4862664018212030c0c8290461050838007e009) c1aZ)))
 (c1aU 0x943b2818c4b2293c54a184329bc3b2a219084c53b2a190819d211314eca84620674824c53b2a109819d205314eca8420667480d4c3b2a0190a05191530eca860428146254c3b2a1900a05185530eca8642081460d4dc3aa190822f18152f0ca8642058c4454bc32a118816310952f0ca8426058c4154bc32a108196310334ed08a642058c244d3b422918816308934ed08a426058c214d3b4229081963083750eca8642081b045d43b2a1188206c09750eca8426081b015d43b2a1081a06c0352cf086a4207522454b3c2192881d488952cf08642a07522154b3c2190829d488334d0e68a420751444d3439a12881d450934d0e6842a0751414d3439a10829d450352d0ea864208586454b43aa118821618952d0ea842608586154b43aa1081a16183821440b406a007e425) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x4eca8f0c4a6ca8ea64f0c2a66ec906282401530ec684a219ae0454c3b1a290866b809530eca86421aac2454c3b2a11886ab08934f0c8a2641baa844d3c32298906eaa09350eca82641922444d43b2a1890648909350eca84621be1844d43b2a19086f8609421241102c8250438007e147) c1aZ)
 (c1aU 0x33c0a2c38b1a103c18a9c2a3b232999292085cc3b192820d21803370ec640a8348500cc5bb192a00d1f20370f2ca8462144240dc3b4a2918851088316f2ca8642144140c5bb4a299085104831410a0c04a1060838407e0e7) (c1aN c1aZ
 (c1aU 0x1b0bb29242bb18ba33b28c1c2a229099004db3c10a182fa951156cf006248be9d415b4bc0a99027a5501350eca84261ca50154bc32189287a3105530ec8a6421cf98154c3b2299087345058212030c0c82a1090838007e0e8) c1aZ))
 (c1aU 0xc4280c26e6caa64f0c4a8cec82a86421512ce86a42114484544b3a19288451209350ce6842a115481544b3a9a100c10a11512cea6480304282544b3a99082412a0370d2e86a043062445c34ba18290c18909530cea86420ca8a454c33aa118832a289821441182c8472007e146) (c1aN (c1aN c1aZ
 (c1aU 0x30832a1a0c3b39b2b40caa3a9c1aa109104d43b2a1018f50591350eca84063d3960cc53b09182a746581803409211084a8894062007e068) c1aZ)
 (c1aU 0x3282c239382329ab1244093b123b2990a09854c3b2a190867308534f0ca468219ba814d43b29218866e90552f0c4a68219b98154c3b12a18866e505841421211108c8238007e0a7) (c1aN c1aZ
 (c1aU 0x10c0ec24ac0ac6ac8c68a684284261809411203104a2099068854007e009) c1aZ))))
 (c1aU 0x1040e2caca270e0ea830ca690e8a65068c86421314eca8246056c814c53b2a090195b20330f4c864a20564424c3d32a109815710530f4ca8420655c40cc3b521928815908930ed4a8426055c214c3b52a108195708350d2e8a2064552415434ba2881195490350cf28a2064552215433ca2881195488314d2ea82064551414534baa081195450314cf2a82064551214533caa0811954483841420e0839007e205) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xad0eca8f00a8c40d082a86ac490e62646421530eca84603b4600d4c33aa0901d35083530eca862416b9c0d43b4992a00ee0701530eca86241891a254c3b2a189064e68330f4c42a807b79a045d3b2a18906da602f512ca2068582140c54bb2809a1546482f152c28a6058d0c0c4d3b02298955e283411205108c40a2098407e187) c1aZ)
 (c1aU 0xeac6880ca4e0e6ac90f24a8c66cea246241314cea86204bbc80bc354a9a0812ef103750ce8a6204bbb00db4549aa0812ee902f4d1686a204bb920cb5459a28812ee283889440a2070419007e0c6) (c1aN c1aZ
 (c1aU 0x3423ab1c23ab2a29bb90ac2a11b118892004d43b22990879b103841411220c8260850438007e028) c1aZ))
 (c1aU 0x23c2b8232982b238ab1a1aa3439b10991083c4d329a0903cd104f134ca68204f3440c53b4a192883cb0890f2d4a46280ec42143cb52918823b1083512ce6a8042f2281544b39aa0093c8a03512ce8a6042f1221544b3a298093c4883152ce6a8042f0181454b39aa0093c0603152cea86042ef121454b3aa18093bc483821441210d083c007e1a6) (c1aN (c1aN c1aZ
 (c1aU 0x380ab32ba0329a0b91c3b0a213b1218992854c3b2a190873d1038212110c0c8290850438007e028) c1aZ)
 (c1aU 0xca690e6eca4f0a86ca6d0a2884e6c242840152f0c842a618860254bc32109a862180534f0c824a61885024d3c32091a8621405530ec864a215642254c3b2190a8559085350eca46281872424d43b291a0861c905530eca642818714254c3b29920861c505241102c82a2061038007e147) (c1aN c1aZ
 (c1aU 0x3a9a8bb313a131a2b893090a219a8054c3b2291887b0a11941621082c048a05084c038007e029) c1aZ)))
 (c1aU 0x254c1818bb2a42293b2cc18a13b2c3b291098054c3b2a019099f091530eca8604267c2254c3b2a190099f085530eca8642067c20cd3c32299081f6c1134f0c8a46207db024d3c32290981f6c0534f0c8a42067db00cd3c322990826a91134f0c8a46209aa424d3c322909826a90534f0c8a42069aa40d4c3b22990822e8c1530ec8a64208b22454c3b22918822c889530ec8a42608b22154c3b229081a2c883350ec8a6420821844d43b229188208609350ec8a4260821814d43b229081a08603a215404a038007e2a5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x3a2b29a3943032a1c3b09bb2c2b13909892054c3b29a1085d5809530ec684a21ad50254c3b2a1908706a0952f0c86a4215ba424d43b2298906f0609241121090c8250438007e0a7) c1aZ)
 (c1aU 0x4022b0321bac32a2809ca3b21b9bab09911085cbb5209a905ab301512eca820656a480d4c3b2a091858ea8514f2c24a6815f2a05c4bb1810aa546a0380940509094062058207e0a7) (c1aN c1aZ
 (c1aU 0x4ceaca8ad30e868c4e62ae84ac28626401530eca84261e8e014d43b2a1098727405530ec8a6421cc98154bc322918873a5052411030a0c82a1090838007e088) c1aZ))
 (c1aU 0xea0430c02eaca48e0ca4882e70a86c866421530eca8642100cc254c3d90982a4a7301314ec846a02eb4824c53b2920983c120552f0c64a802ea44254bc31928823c510352ed064a802c74225cc3b229188438c09750ec684a031d1424bd43291a0836e309811440a2098468207e146) (c1aN (c1aN c1aZ
 (c1aU 0x2b02b09b2a3b242bba3213aa1099188533c498a102f73083811409241120b0288459007e028) c1aZ)
 (c1aU 0x200ab3cc1953b2b2a3a32c20b1a12b89199004d43b11a28869b805530ec8a4621a6d0154bc3121a8865920552f0c486a218bc80d4c3b212988659105530ec84a6218bc40d4c3b2a1908573084c82a4092061050838007e0e7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRLLL : E19B.Tree :=
  c1aN c1aTRLLLL (c1aU 0x43b2a0823c2948b1bb2a2b0d4c3921934ca192990854c33aa0190889311530cea86042224c254c33aa1900889305530cea86420224c0dcc35082a190a7301530eca80642224a454c3b2a1810889289530eca86402224a154c3b2a19080892837314c20a86429ca04c53b21a9080a5211314ec864a20294824c53b2190a80a5205314ec86420a29480d43cb21a90806f11150f2c864a201bc42543cb2190a806f10550f2c86420a1bc40d43b4a1a90806f09150ed2864a201bc22543b4a190a806f08550ed286420a1bc20cd43b22990806ae11350ec8a46201ab824d43b22909806ae05350ec8a42061ab80c33d4a821908a2e01730ec86a42022b045cc3b21928808ac09730ec8642a022b015cc3b21908288ac0352f0ca86420282d054bc322990809eb1152f0c8a462027ac254bc322909809eb0552f0c8a420627ac0c53b4a8219089cb0152ed0a86420282b054bb422990809ea9152ed08a462027aa254bb422909809ea8552ed08a420627aa0c53cb28219089ca81712ec86a42026a845c4bb21928809aa09712ec8642a026a815c4bb21908289aa0370f2c86a420262445c3cb21928809890970f2c8642a0262415c3cb21908289890370ed286a420262245c3b4a1928809888970ed28642a0262215c3b4a19082898883350ec68a420201844d43b1a1288080609350ec6842a0201814d43b1a1082880603530eca86420258c454c3b2a1188096309530eca84260258c154c3b2a1081896303530cea86420258a454c33aa1188096289530cea84260258a154c33aa10818962838214405a007e864) c1aTRLLLR

set_option maxRecDepth 100000 in
private def c1aTRLLRL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xc6404c8c6ae8a2ce904a68ca822641530ec648a03b150254c3b192082ecd40372ed046a8037ca224d3c32992085c0509811241184c20b0269007e087) c1aZ)
 (c1aU 0x83b42a2043b28433aa0ba932339ac2191199084dc3b2a1900bb7885370eca86420ede20bdd4b10a821cc5881530ec64a82130e0154c3b192a00cc380352f0c6a4820d344154bc31a9200b4d10352d0e4a2860af42154b43928a01abd083730ec86a240da2815cc3b21a881368a03730cea48260b22215cc33a92081ac8883370eca86241169814dc3b2a188145a60356f0c8a42611a14155bc3229081c68503370eca862412f9214dc3b2a18814be483411240c0892038807e266) (c1aN c1aZ
 (c1aU 0x8caf0d0cae8c042aeea870e46a42668241370ec604a83e19a0d3c4b18290a784681803411220c08a409a050407e048) c1aZ))
 (c1aU 0x10a6e8cd0e6a88e7230ca70a4eca864ae8c264220152f0c86a420a5c4454bc321928829710952f0c8642a0a5c4154bc3219082a97103730ec68a420a5a845cc3b1a1288296a09730ec6842a0a5a815cc3b1a1082a96a03370ec86a420a41844dc3b219288290609370ec8642a0a41814dc3b219082a9060356f0c68a420a414455bc31a128829050956f0c6842a0a414155bc31a1082a90503c8124092038007e205) (c1aN (c1aN c1aZ
 (c1aU 0xec628ca30e4aec030ece8a8ca68a464261403205108c408a058431007e008) c1aZ)
 (c1aU 0xa4f0c6acc08ea60a48e82ceeca88264260f134ca4820778440bcc3512a0985e1085811441220d04a8218807e047) (c1aN c1aZ
 (c1aU 0xe0c680ca824ece6aca2c6eace46a2464281403205140c08a108a078007e008) c1aZ)))
 (c1aU 0x32a0422b91b302c21b94213ab2a1b91bb448990854bb421a90820b09152ed0864a2082c2254bb42190a820b085530ec8a64206128454c3b229188184a09530ec8a42606128154bc32a190818491152f0ca846206124254bc32a1098184905530eca8642072a2454c3b2a11881ca889530eca8426072a214d43b229908184611350ec8a4620611824d43b22909818460534f0ca86420611444d3c32a118818450934f0ca84260611414d43b2a19081ca491350eca84620729224d43b2a10981ca485c0324112038007e2a5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x243a0bb2a43b28b2c0a2c11b3b294190901854c339922886fb409530ce6482a1bed0154c33992082efb403712ce84a621af2225c4b3a128986bc885712ce84a207af220cd3c3291a086e250934f0ca46281b89414d3c32918826e25038112411a0c20b0068007e127) c1aZ)
 (c1aU 0x4338a2ba4329ba9c32229332a1942298b91888054c3b1aa108501109530ec6a82414044154c3b1aa081501103730eca68421402425cc3b29a090500905730eca6820540240cdc3b2a1188508609370eca84261421814dc3b2a1081d08603c81240a2051038007e126) (c1aN c1aZ
 (c1aU 0xc8c6a06ec20c8e4ce68aea68a8624421152eca86421dc980b53c48a1a90774482cf53082a641dd0c0c3b54992a08776183805421241111088d40aa007e088) c1aZ))
 (c1aU 0x20bab03a329aa33a9b1244c18b3b0a9a4118090543cb1a290844711150f2c684a2111c42543cb1a10a844710550f2c6a420910440dc3cb1a29083fa91170f2c684a20fea425c3cb1a10a83fa90572ed068a420fda245cbb41a12883f688972ed06842a0fda214bd431aa10830c3112f50c6a4820c30c24bd431a90a030c305841421280e0258007e1a6) (c1aN (c1aN c1aZ
 (c1aU 0x2c02c4e90c4a0e8acc8aae48a846662134d0e6024a9d5b00d4bc3120a98754ac0d4f7040628bd0aa05c3b4921882f2488380544130309092060858407e088) c1aZ)
 (c1aU 0x328438a0232832a2c0938b39c3a91b118992054c3b2990a0669205530eca8426199c80cd3c31a892066910534f0c8a246199c40d4c3b2a109858308552f0ca84261972414d43b22891865c605841420c82a1050838007e0e7) (c1aN c1aZ
 (c1aU 0xcea2caa8e6c24ce2caea486468286401821241102c82a1090850438007e009) c1aZ))))
 (c1aU 0x1b2a009a4c3b2aa11cc3b24391c8b2cc12bb18c10805d343aa019087ce1174d0ea860421f3825d343aa190087ce0574d0ea864201f380c3b54aa190810ce01750cea806421f3445d433aa181087cd09750cea864021f3415d433aa190807cd030f4d2a86420433405d43b2a019087cc91750eca860421f3225d43b2a190087cc85750eca864201f320c3d4b2a190810cc81750eca8642042b045d43b2a118810ac09750eca8426042b015d43b2a108190ac03730ec68a42040a845cc3b1a1288102a09730ec6842a040a815cc3b1a1082902a0372f0c68a42040a445cbc31a128810290972f0c6842a040a415cbc31a108290290372ed068a42040a245cbb41a128810288972ed06842a040a215cbb41a1082902883370ec86a420409844dc3b219288102609370ec8642a0409814dc3b21908290260336f0c86a420409444dbc321928810250936f0c8642a0409414dbc321908290250336ed086a420409244dbb421928810248936ed08642a0409214dbb421908290248384142138007e564) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x4c80e46c06cae6ea4ac8ac28a286241530eca68421b13024d433a1a8096c6c03530ce68a4037ca224d43b2a19085fa509811441221182b0469007e087) c1aZ)
 (c1aU 0x10aece0ca860c8650e8c4a64ec90e42c84262a152f0c6a842111c4454bc31a920844710952f0c6a428111c414d33c21a9084b2c1134cf0864a212cb024d33c2190a84b2c0572ed068a421292245cbb41a12884a488972ed06842a1292214dc3b1a29084e4611370ec684a21391824dc3b1a10a84e4605841421280b0258007e186) (c1aN c1aZ
 (c1aU 0x30b9b081ababa13398b29ba29221908544bb1a00a9797203841411108c20a049826c007e028) c1aZ))
 (c1aU 0x20eca0ce4a8e0ca8650c62e86512870e46482a152f0ca86420e7c4454bc32a118839f10952f0ca84260e7c4154c3b2a190839b091530eca84620e6c2254c3b2a109839b08534f0c642a80e4a844d3c31928a0392a0934f0c64a820e4a814d43b190aa0396911350ec64a280e5a424d43b192a0839690552f0c462a80e498454bc311a8a039260952f0c46a820e498154c3b118aa0396511530ec46a280e594254c3b11aa08396505841421202c8238007e246) (c1aN (c1aN c1aZ
 (c1aU 0x10b0aec92c8a68aec0e2c4a84ce24866421530eca86421cba60bd4c309281a736981805403109090c20a4068807e048) c1aZ)
 (c1aU 0xb084e6b0ceca408e2c4e68eca62c84621350ec6428a18a5014d43b10aa18627205350ec628a0589480cd43b18aa1053108570f2c6824a18524145bcb2891a060c305841120c08aa061058207e0c7) (c1aN c1aZ
 (c1aU 0xc404ac8cece28a84e8ca82a662461803405209090a2098868254007e009) c1aZ)))
 (c1aU 0xae6c8e0ca86c82b02eac90824ec8ace424461512eca6842062c84544bb29920818b209512eca6428062c81543cb21a9081cd11150f2c864a2073442543cb2190a81cd105730ec6a842062b045cc3b1a920818ac09730ec6a428062b015bc4b1a29081cc9116f12c684a20732425bc4b1a10a81cc905883440a2078007e185) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xae8cc86a4f0f068c864b0eca2ec682642401530ec684a2172e0454c3b1a29085cb809530ec6a8421aad0454c3b1a92086ab409530ec8a6241c0a8454c3b228990702a0952f0ca862415b24454bc32a099056c909350ec8a6241b81844d43b2289906e06092211030c0c8250438007e147) c1aZ)
 (c1aU 0x8ecb0c0ae8ec13024a8a5086eaca8626464216f52c42a8615bd2054bb4192a08569403805241120c0889038207e047) (c1aN c1aZ
 (c1aU 0x2b328312a3c2a40bb23c1bc1b2a0991908544bb22881975c70550ed2428a61e89c0544bb22980978c691512ec8a2065e59a1543cb10a29879a681805409203110c40a2098207e0a8) c1aZ))
 (c1aU 0x9002caea0470ec0ca90e2c8ca82ea8e5064246172d0e68204aff6485cb4398a012bfd91172d0e62084aff6423dcc319082a491901530ec64a820e5e0854c3b1a9208397811530ec6a8420e5e0254c3b2a190848f121530eca6842123c4454c3b29920848f109530ec8a6420fcc2854c3b21a9083f3091530ec864a20fcc224d43b28a190462a21350eca8264118a844d43b2a1890462a09350eca28640d3a484d43b2a099034e911350eca86240d3a424d43b2a109848c621350eca48261231844d43b290a1848c609441202c8250438007e2c6) (c1aN (c1aN c1aZ
 (c1aU 0x3aa28c33a131ab0a1b13b2139099a28054c3b2a099074291152f0c8a6421d823054c3b2a0990762891a21541082c046084a038007e068) c1aZ)
 (c1aU 0xcea202b0e4d0c8aca8ea8d26927048466241530ec84a62185c7054c3b21298863d183752eca42609a5c604bc53228981695103314ec8a604368420d44bb28a101e92a03350ec8a42619fa644c53b2a0918682989152eca842619d260c54bb10aa01e6698172f0c62480b8d240d44bb121a80d1888334f0c620a4981940c3cd31a900a510183805411208c4068432007e1c7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRLLRR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x281b94234b1c3a2328a2bc2c23292188911805cbb42818925efa41730ce60842b7c6843d4db092a186bfa0152f0ca46281a66104d3c32899206d944134f0c8264a191c9054bc32190a861d20352f0c8642a16ac3054c3b211a88658a41104c8292060851038007e127) c1aZ)
 (c1aU 0xe0ca8c530a866e8c50a90e4aca830ae6c264201530eca864210fe0454c3b2a118843f809530eca842610fe014d43b2a190843f411350eca846210fd024d43b2a109843f40534f0c8a2641322844d3c32298904c8a0934f0c8a6421322814d43b2289904d0911350ec8a6241342424d43b2299084d090552f0c8a26413218454bc32298904c860952f0c8a64213218154c3b2289904d0511530ec8a62413414254c3b2299084d05052411030a0c8238007e246) (c1aN c1aZ
 (c1aU 0xe20c2a4c6eb04cd0e29286ae4a868620f512c2a8065e0140bc54b288219780303883409211104c20a4068407e048) c1aZ))
 (c1aU 0x10c8a4e068eace0ca86c2b0aec27302e4a264481530ec6a8420bf44254c3b1aa0902fd105350ec68a420bac224d43b1a28902eb085730eca68420bf2425cc3b29a0902fc905750ec86a420baa225d43b21a8902ea885370eca86420ce9824dc3b2a189033a605370cea84620ab9224dc33aa10982ae485c03240a2051038007e186) (c1aN (c1aN c1aZ
 (c1aU 0x2b91b12ba9c03a0b2192b298b22189054c3b229900f2d203411105088c20a4098268407e028) c1aZ)
 (c1aU 0x10ea0ca8e8c50a72ac65006aec2728e628424130ed4642a0981420d4bc32a11885e26a152f0c8a4621781a24c353a129885de681530ec8a46217897054c3b2a11885e0589314ce48a6217796044bb51900aa552483809411241120b0288407e107) (c1aN c1aZ
 (c1aU 0x8d0ae306ceca2aea82ea68c6428446012030c0c82a1090462050838007e009) c1aZ)))
 (c1aU 0x106ca8ece8b064870ecaa86f02a64d28d0e44220136d0e64a2087e5444db43990a821f950936d0e6420a87e541544b3aa1908251501350ec86a42054d044d43b219288153409350ec8642a054d0154bc31a290824f11152f0c684a2093c4254bc31a10a824f105530ec8a64208a440d4c3b1a290818f091530ec684a2063c2254c3b1a10a818f08534f0ca826407c2844d3c32a18901f0a0934f0ca864207c2814d43b2289901de911350ec8a624077a424d43b2299081de90552f0c642a809098454bc31928a024260952f0c64a8209098154c3b190aa0238511530ec64a2808e14254c3b192a08238505841220c8238007e345) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xc870108a0a4cc8a2eae4c8eca44262861530ec8a2407b0c2154c3b2289186c308352f0ca82461ae24154bc32a0901eb8903350eca82461ac1814d43b2a0901eb0603a41520c088904c038007e0c7) c1aZ)
 (c1aU 0x28bab10289bb39322813b1b28a11a209854c3b2a1900d3b803512ec486a0347180d43cb211a80d1c5034d2f048a603470a0d33cc212980d1c183485241120c10b0488807e0a7) (c1aN c1aZ
 (c1aU 0xf126ac46eacac82eca48c8462486a201350ec8a6421d8c20cd43b2a01897a6503921640c08a108c048438007e048) c1aZ))
 (c1aU 0xc20e724c290ae64c0a4c902c8ec8a6a86421350ec6a842115348544bb229890450d09512ec8a642114341344bd992882442d01530ec8a46210db0254c3b229098436c05530ec8a42070eb00cc53b29a108454b41530eca86241142c254c3b2a1908450b04d30f646a20910ac0544bb2a1188436a09512eca842610da81544bb2a1081c3aa0350f2ca84620e1242543cb2a1098384905530cea84620d122254c33aa109834488514f2ca6482108942453cb2990a04225050f52c6a4821088c243d4b1a90a042230581144122118269007e2c6) (c1aN (c1aN c1aZ
 (c1aU 0x30bb830abb1222bb2c3219c894522991908544bb2a1009f5c991530ec8a0427d7262454b390aa1875a981803409211104c20a4070207e068) c1aZ)
 (c1aU 0x43b81b2a02b9b0a329a13b1b228a119084c3b52a1900e7d083512ec6a48039e280cbc53229180e7a903152ec64a8039e180bcc53212980e7a503821411209140cc038407e0a7) (c1aN c1aZ
 (c1aU 0xe6a2cc484c6c82ac244288a66a01921641082c04a088c05104a038007e00a) c1aZ))))
 (c1aU 0xea8c80eca72510a4ec68ecaa2c85345308626421530eca862406dc6254c3b2a19081b71857530ca826406d4604c3d31922881b310930f4c6482a06cc41543cb2a18811ad10350ed2864a2069422543b4a190a81a5085350ec6a820465b484d43b1a2900994d09350ec68a042653414353ca9a10818ed01530ec86a4205fb0254c3b21a89017ec05314eca6820465ad04c53b21a900994b09314ec86a042652c14533c9aa10818eb01512ec68a4205fa82544bb1a289017ea05134cea8620458270454b3a298811609a1530cea8640255a6254c33aa1810956985152eca8642054a6054c3b2a1908146909530eca8624051a4154c3b2a188113a903530cea864204ba2254c33aa189012e885350ec68a4205d1424d43b1a2890174505314ec86a4205d0c24c53b21a890174305530eca864204906254c3b2a189012418581144122068207e485) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xeca8ca8ce1082a068eb084acb048c426642150ed242a861bc1c054c3b2a190862668530f4c42a861bb9a045d3b2a19086e8603409211104c20a4098207e087) c1aZ)
 (c1aU 0x2a303b409aa1232ba992423b0c3a0a9099804d33c29a010cf4c9134cf0a608433d3223cb5599082a4f2c81530eca82604c3b0454c3b2a188130ec09530eca862053aa8454c3b2a09814eaa09350eca86402ca22854c3b2a1180b18891530eca86402c622254bc3229900c164c1530eca846030292454c3b2a1900c0a48994162108450238007e1a6) (c1aN c1aZ
 (c1aU 0xce084ca08cae64ac910ce42af04642a826134f0ca48621dc2814d43b291a0876e90552f0c4a8621dc18154c3b129a0876e505841421209103090c8238007e088) c1aZ))
 (c1aU 0xcaec02b080702b28ceb02652b08cec48664824130f4ca8642109ba0543cb2a1180b3ee0550f2ca84620cf380c3b54aa1908424e014f12c64a82108b2853c4b11aa00c20c84f174c8264a107b205cc3b2109a841cc05730eca4260906b00d43cb11aa08422ac150f2c64a803082a13dc530a192841ea81712ec4826a1072815c4bb12898241aa03730cea82460ad22154c3b2a1188344711530eca84602d19c15c3b4992a083ec70150f2ca84620e11a4543cb2a190836268950f2ca84602e29a15c3cb192a0838c681530ec642a80d998154c3b190a8234a60330f4c6248a0f69414d33c1892282da4852f14c2648a0f68c14b53c0992282da28581144122118290807e386) (c1aN (c1aN c1aZ
 (c1aU 0xec2a602ecace8c86f02e92ca868644a241803441220c10a0868218407e008) c1aZ)
 (c1aU 0xce4a90c2a04caa8ce690e50a6c628462152f0c6482a19560154bc3192082e5380350f2c2a846193c4154bc30aa19052b085172ec8462a18f1813cc5b29209860c305409240c10a8892058207e0c7) (c1aN c1aZ
 (c1aU 0xcc0a68e0ca90e4288ace4cea46a2824618094412031110a0c8250438007e009) c1aZ)))
 (c1aU 0x12c38b19c92bc1925348232c1bbb0c2c3b28a00903b454a99082279240ed1526a42089e4883b454992882279210ed152642a089e4823b45499082a2792052f156a642088ca304bc559a90822328a12f15664a2088ca244bc55990a822328892f1566420a88ca213cc5d299082232540f31746a42088c9483cc5d192882232510f3174642a088c9423cc5d19082a2325050f572a642088a8d043d5c9a908222a3210f57264a2088a8c443d5c990a8222a3090f5726420a88a8c13c54da9908222a2c0f15366a42088a8a83c54d99288222a290f1536642a088a8a23c54d99082a22a285901480e0218207e325) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x308ee8c4ce4aace20e3046c8ca6a64268130f6ca84261c30614c3db2a1081f0c183901421290c88a4070007e047) c1aZ)
 (c1aU 0xad02e030ec8ac4e0ca8e8ac73084748646421530eca864216d620bdd4b2a19085b3881530eca864216c600d4c33aa190854f083530ec8a46216ba64544bb2a19085ae989152ce42a8616b2605cc3388192a548883409211104c20a4070207e107) (c1aN c1aZ
 (c1aU 0xca90ca8a87250e8e2c6aceac8442626401221141090c82a0490838007e008) c1aZ))
 (c1aU 0x2c21b3b21c13a832a4218bcabb439b2a1089905cc3389a8124b5a11730ce260a492d6825cc3391882a4b1a04d314e8642a12ce8054c3b219288395811530ec86a420e560254c3b2a19084a3211530eca8462128c8254c3b2a190848f203530eca86420fc42454c3b2a11883f108934f0ca826411e2844d3c32a1890478a0934f0ca826410d2444d3c32a189043490934f0ca82641279844d3c32a189049e609441120c8250438007e226) (c1aN (c1aN c1aZ
 (c1aU 0x8ca0a6c8eae4e28ae64c8c4a42626801530eca84621d8b0454c3b2a1098752911a215410828846084a038007e048) c1aZ)
 (c1aU 0x22b3b3ac192032a41389cb41a21b398909285cbb4081a926bba0972ed04260a9ae6813d34c11a8a06b7a01530eca6842175e0254c3b2a11886b5209530eca86421acc80cd3c321a890580a0934f0c86a2416e2424d3c31a28906a2609441121090c8250438007e127) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRLLR : E19B.Tree :=
  c1aN c1aTRLLRL (c1aU 0xcb290e620906a2cee846b0106ce4ca8ca8424261350eca86420395244d43b2a11880e5489350eca842603952153cdb2a19080d9480f2d7064820a315043cb5c190a028c5408f2d7064208a315014c53b2a19080e5291314eca84620394a24c53b2a10980e528552f6ca86420364a03b4dc1920828c5210ed37064280a314823b4dc1908228c52050ed566a42081ac2843b559920828690910ed5664280a1a42243b55990822869085750eca86420393245d43b2a11880e4c89750eca842603932143cdb2a19080d8c8152d7064820a3130454b5c190a028c4c0952d7064208a313015c53b2a19080e4a91714eca84620392a25c53b2a10980e4a8512f6ca86420362a0534dc1920828c4a114d37064280a31282534dc1908228c4a052ed566a42081aa284bb559920828688912ed5664280a1a2224bb55990822868884d3156a642081a93034c5591a082868490d315646280a1a12234c55918822868484d1356a642081a8b0344d591a082868290d135646280a1a0a2344d591882286828594072018207e584) c1aTRLLRR

set_option maxRecDepth 100000 in
private def c1aTRLL : E19B.Tree :=
  c1aN c1aTRLLL (c1aU 0x423b289b831a0cc22941b1b2a138141bac3b289085b4c52821908354216d314a806420d5045b4c52a18108354096d314a864020d5015b4c52a190803540372d14a086420d4885cb452a019083521172d14a860420d4825cb452a190083520572d14a864200d480dcc35282190835121730d4a806420d4445cc352a1810835109730d4a864020d4415cc352a1908035102ed314a086420d3083b4c52a0190834c10ed314a860420d3023b4c52a1900834c04ed314a864200d300bcb45282190834a20f2d14a806420d2843cb452a1810834a08f2d14a864020d2813cb452a1908034a02f30d4a086420d2483cc352a0190834910f30d4a860420d2423cc352a1900834904f30d4a864200d240d34c3a821908344a14d30ea806420d124534c3aa18108344894d30ea864020d121534c3aa190803448352d0ea086420d0a854b43aa019083429152d0ea860420d0a254b43aa190083428552d0ea864200d0a0d4c33a821908341a1530cea806420d06454c33aa1810834189530cea864020d06154c33aa19080341838c074007e5a3) c1aTRLLR

set_option maxRecDepth 100000 in
private def c1aTRLRLL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xa0ce8d08a08acca886ec3046eb02466421530eca86421b246254dc39900aa6c118134f0c64a2097dc40d4bb411a8a05f7085841421210c08b0468207e087) c1aZ)
 (c1aU 0x229bb040bc131ba2a931b0a9a43b2890a1804d43b228819417089350ec8a260505c214d43b228990417083530eca8642110b0254c3b2a1890442c05530eca8620510b00d4bc32a190848450952f0ca862412114154bc32a1881484503530ec8a64212512854c3b2a11884a8489530eca842612a12154c3b2a1081ca8483921640a108c038007e1a6) (c1aN c1aZ
 (c1aU 0xc50ee0c8a0c8ab026cca884f062684624152f0c46082bdf2a4453cb18210af82a81803411220c089405a030407e048) c1aZ))
 (c1aU 0xe8b2c2cae904eb30842cca86863052ec42a864201530eca68420a5c4454c3b299208297109530eca64280a5c4154c3b299082297103730ec6a8420a5a445cc3b1a9208296909730ec6a4280a5a415cc3b1a9082296903370ec86a420a71844dc3b21928829c609370ec8642a0a71814dc3b219082a9c603530eca86420a414454c3b2a1188290509530eca84260a414154c3b2a1081a90503c81240a2038007e205) (c1aN (c1aN c1aZ
 (c1aU 0xeca8a4f02c8b0ce4b06506ce28ce4a6428201530ec6248a1c6a4154c3b189202f1a903350ec2648a1c69414d43b099202f1a503c81211108a4062038007e087) c1aZ)
 (c1aU 0xe08acc6a90e06ca84e690c290ee4d042624a1530ec68a42177d1054c3b1a29085d5141530eca6842172c40d4c3b129a08580a41530ec4a68215825054c3b12a1885266418092110a0c8250438007e0c7) (c1aN c1aZ
 (c1aU 0xe6a8c0ec4ae8caa64c8ca2eca86240682412d0f4428a61d34215c33d09229874c885809441300d00a2068219007e048) c1aZ)))
 (c1aU 0xca20ad0462f2e84ac92c306b064ecae88642150f2c86a4206c444543cb2192881b110950f2c8642a06c44154b43aa09901a0e1152d0ea862406838254b43aa19081a0e04d0f366a4208823805cc3b21a9081fec11730ec864a207fb025cc3b2190a81fec0534ed068420a81b00d4bc32a1908204b4134d0e8a64207f2c44d343a291881fcb0934d0e8a42607f2c134c3d9a90821f6b01512eca6842057284544bb29920815ca09512eca64280572815c3cb21a9081e291170f2c864a2078a425c3cb2190a81e290570f2ca6420875240dcbb421a90816e89172ed0864a205ba225cbb42190a816e885350eca684205e9844d43b29920817a609350eca642805e98153cc321a9081c03114f30c864a20700c253cc32190a81c03058214412825a007e405) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x40e6ad0ad2e708ca884ce62eaa4c862826401530eca86421b7e0854c3b29a1086df811350eca86421be5084d43b29a1086f9411350eca82641b84284d43b28a1906e1091530eca684218728854c3b2a190861ca11530eca682419024854c3b2a1890640911241102c8260850438007e147) c1aZ)
 (c1aU 0x382c1934032a1bab0b932a1343ac33a0920909854c3b2a1900bd9885530eca86420f6620bdd4b2a1908501881530ec64a8213fe0154c3b192a00cff80352f0c2a48613f44154bc30a9201cfd10352d0e4a28613e42154b43928a01cf9083730eca284613f2815cc3b28a101cfca03730cea482613e2215cc33a92081cf8883411240c0892078007e1a6) (c1aN c1aZ
 (c1aU 0x18323b2b29b8123438aa1b2a092a1908544bb228091f8d103809411204c40a2098468207e028) c1aZ))
 (c1aU 0x8ca0ac80e8a6c8ace6a6c50ed086462442152ed086420acfc20dbcc31a100ab3e903152eca48206fa180cdbb4219082b004834f70c68402ac00c0d4c3b2a1081aee183811509240c20a8407e0c6) (c1aN (c1aN c1aZ
 (c1aU 0x48ec082ceac8c48aeca8caea2646621134ec8a4621d4480cc3d32a099074f103811405088c82a4052039007e048) c1aZ)
 (c1aU 0x43812a332923832a1bb2ba8941339a898992054bc31a90a064b80534f0c6a248192d0154c3b1a10a856f085530eca8624191a414d43b2a0990646505241120c82a1060838007e0a7) (c1aN c1aZ
 (c1aU 0xa0e4c708ecca88aca2e6c8a4282466401241102c82a1090462050838007e009) c1aZ))))
 (c1aU 0x43b0a1ab1baa140ca841b8ca1bb12242bb32a1901085d4c302a1908db0c17530ca0864236c285d4c32a01908db0917530ca8604236c225d4c32a19008db085134ec86420a3eb3044d3b1a10828faca1134ec64820a3eb2444d3b190a028fac89134ec64208a3eb215d3b42a19080f8c80ed5300a86423db103b54c2821908f6c20ed530a806423db043b54c2a18108f6c08ed530a864023db013b54c2a19080f0c02f52d00a864235a503d4b42821908d6920f52d0a8064235a443d4b42a18108d6908f52d0a8640235a4135cd382a1908de8c0d734ea0864237a2835cd3aa01908de890d734ea8604237a2235cd3aa19008de8854ed300a86423599053b4c2821908d66214ed30a806423598453b4c2a18108d66094ed30a86402359815b54b82a1908de4c16d52ea08642379285b54baa01908de4916d52ea86042379225b54baa19008de485a0150038207e4a4) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xd086aace10a84ce4686d0270e4842682a1350ec8a624176c20d4bc32a08196a6503530eca86421ae13054c3b2a18816ba483941620c08a1088438007e087) c1aZ)
 (c1aU 0xf0864c4b26e900ca868d02eed08e4ac8a22461530ec64a82131e0854c3b1a92084c7811530ec6a842131e0254c3b22990848f421530ec86a42123d0454c3b21928848f409530ec8a64213242854c3b21a9084c9091530ec864a21324224d3c328a1904c4a2134f0ca82641312844d3c32a18904c4a0952f0ca84260d824854bc329209836091152f0ca42860d824254bc328a19048862152f0ca826412218454bc32a1890488609203140c8250438007e246) (c1aN c1aZ
 (c1aU 0xc6ae8eacc70e8a4e70ac30684a4282640152f0c68a241e550454c3b1a290873d091530eca86421e428454c3b2a190878e611821241102c8290850438007e088) c1aZ))
 (c1aU 0x284c3893214323ba29b0ba28b22c3219298990054bc310a9a036d81152f0c426a80db6024d3c30929a036d41134f0c246a80db50254c3b1928a0389211530ec642a80e248254bc32190a838320352f0c6482a0b342454bc3190a282cd089350ec684a20de2444d43b1a2908378909530ec864a20de14454c3b21a908378509104c82a4062038007e1a6) (c1aN (c1aN c1aZ
 (c1aU 0xe0c820ac24ec6eac8c832b0ae86a4686421403205120c08a108c06a007e008) c1aZ)
 (c1aU 0xb03a9402433a82c0a3b29a2b31bc121991085bcd31209a860f8a134f0c8a462183620c5cd31a908260b881712ec624a8182600bdd4b2118a860f4c1530eca8642183520dc54b29890260b48116f2c26a48182500d4c3b2a109853f08372f4ca6284181a40dc3cb09a281516883374ec6a824181980c5cbb18aa01516483211108c04a4052038407e1a7) (c1aN c1aZ
 (c1aU 0xb3a1bb38b2ab39b3a98b1aa29a1091004d343982092faec03811441301088ac092060458007e029) c1aZ)))
 (c1aU 0xcea82ea8c408ce4aa8e2c08ca723447064261530ec8a64209de2154c3b229900a77882f536c468a209d62054c3b229098183805530ec8a420660e00c3cb52a01909c1088f14d28a20646fc213c534a288119bf08372ed48a6042702245d434aa00991be885750d2a802466fa20c5d3b229188276685174ec8a46029d9a0cc3db11aa08274681174ec8a24606098145d3b228901982603370d4a860427012455bb4a280991be48556ed28a02466f920bc5b52281909c02890f6d2a820646f8a143db4aa08119be28330f6ca84260968614c3db2a1081a5a183421310d08a4007e305) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xea8ccea86500ca86f042a6cb12ec66242481530ec864a2174e0454c3b21a9085d3809530ec68a421acd0454c3b1a12886b340934f0c8a4261c0a844d3c3228918702a0952f0ca862415624454bc32a099055890934f0c8a4261b81844d3c32289186e06092031210c0c8250438007e147) c1aZ)
 (c1aU 0x3b0aaba4308128c33b2a1c23b1c32219190854c3b2a1900d69803530ec8a640359480d4b43a09a8154a90352cf082a60552a20cdc3b02990a52260336f0c8a420756940cdbb4228901d5a483405111088c20a4038407e0e7) (c1aN c1aZ
 (c1aU 0xac0a6e0ac6c6a8c2a48ac24868421841421211188c08b0468207e008) c1aZ))
 (c1aU 0xae86c312ca88d304e7262acae430c8a6424601530ec64a280fb60454c3b190aa03ed80956ed06a20492158855bb411a00ac8161156ed046082b205825b54baa109847b60156cf0a620492155055b3c19200ac8151156cf064082b205425b4d3a2909847b501350ec64a280a95044d43b190aa02a5409350ec42a6811bc844d43b109aa046f209350ec4286a117c80cd3c30929a046f11134f0c246a811bc424d3c30921a845f103530eca86420b998454c3b2a11882e660952f0c8a6420b994454bc32291882e6509084c82a4092038007e2c6) (c1aN (c1aN c1aZ
 (c1aU 0x2313b2819332923b2a40ba98a9a190854bc30a11a876d2a152f7062048bd9ca054c338a1a8172f083841405110c20a0898470207e068) c1aZ)
 (c1aU 0xc0ea6ace8e8ca0a6c2684f0ca86248642134f0c8a62419e44154c3b2a1081e8f103350ce6482a17dc2154bc3299208628905350ec642a81a21814d43b091aa0684305841421210c08a8259007e0c7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRLRLR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xcaa08ed060ca86d250e30a8cf06a42684421530cea8420780c20cd43b2921885fcb21350ec64a8217dac0bcc352298096b2b0134f0ca86421a2aa854c3b2a190868ea9134f0c8a46219e2a0bcc531a100ae6ca81512ec64208b8fa80d4bc3091822e2c90352ed020648b54220cd43b10982a6d0603512ec4620a9a50c0cc533990822da4283841421209110c0458807e1c7) c1aZ)
 (c1aU 0xeca8cae6906c52b0e8e4b0904e2ca864426201350ec68a420e7d044d43b1a128839f409350ec6842a0e7d0154c3b29a10843f091530eca648210fc2254c3b2990a043f08534f0c8a264123a844d3c322989048ea0934f0c8a642123a814d43b2a09904a0911350eca86241282424d43b2a19084a090552f0c642a813198454bc31928a04c660952f0c64a8213198154c3b190aa04ce511530ec64a2813394254c3b192a084ce505821241102c8238007e246) (c1aN c1aZ
 (c1aU 0x28339b281b2b13a4398ab29a09221908544bb0a01a978d203841411108c20a0498268807e028) c1aZ))
 (c1aU 0x80a330ec60ac6eca4e828d069052a8c6a4246e172d0e08642aca6485d34381218ab1991174d0e04682ac66423cdb52990a030d90152f0c42a680bce0454bc3109aa02f380936d0e80642aca55055b4390218ab1951156d0e40682ac65424bdb51a90a030d50134f0c24a680bcd044d3c3091aa02f3409530ec64a280d0c8454c3b190aa0343209530ec8642a0d0480d4bc31928a02cd11152f0c642a80b344254bc32190a82bf103530eca68420b9a4454c3b2992082e6909350ec6a8420b99444d43b1a92082e6509084c82a4062038007e2c6) (c1aN (c1aN c1aZ
 (c1aU 0xe0c2aa60ac6e90c2a64306eeca484624c81350eca68421ca480cd3c329a0907291038114210c0c82a0890438007e048) c1aZ)
 (c1aU 0x2a300a32ba91ba418a323b13a129099b0054c3b2a11885bcc11530eca864216f3024d43b2a19085fe8c1530eca862417e22454c3b2a09905f8889530eca846216518454c3b2a1908594609a215410829044a038007e0e7) (c1aN c1aZ
 (c1aU 0xc20c86aecae42c2a6f0ec4a48a6264818114212030c0c8260850438007e009) c1aZ)))
 (c1aU 0x10ea82c08b0c24f26a8ecd230aece68926a464241314ec6a82406fca24c53b1aa1081bf2857314c246a80904a04c53b2a118823f209314eca842608fc814c53b2a1081a1f20330f4ca846205d4424c3d32a109817510550ed2684a2049422543b49a10a812508534f0c8a620447b824d3c322980911ee050cf348a26408f3805cc3b1a12881c4c09730ec6842a07130154c3b229881214aa1530eca864028eaa254c3b2a1810a3aa8514f2c462a808e2a04c53b1aa108236a09314ec6a82408da814c53b1aa081210a032f14c6a84206ea424bc531aa0901ba90570ed2486a208d2225c3b49218a8234885134eca684205018244d3b29a0901406052d6f0468a20458a24b5bc11a0a811628584142058231007e3c5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x6cae80e4aca86f08c2ea486eca42468201350ec8a24077c4214d43b2289185f1083530eca82641ac30154c3b2a09816b0c03350eca86241b99414d43b2a18816e6503921640a088c049038007e0c7) c1aZ)
 (c1aU 0x2b0b943289c13b013aa3a8b2b221a19085c3cb2a1098533805530ec8a42614c50154c3b22988152f403512eca842614c481544bb2a188152f20350d6e8462a1451415345b9218a8514305109090c40a2098268807e0e7) (c1aN c1aZ
 (c1aU 0x3b2298b82b13ab0b392990c310a1a9a04d3c322899074308352f0ca86421ea1284d3c32a1018fa6483a21540c049088c061038007e068) c1aZ))
 (c1aU 0xc2ce50920a4e6c80ce4af02a706c28a8642150f2c4a8620cf242543cb12a09833c90550ed24a8620cf222543b492a09833c88514f2ca48620cf142453cb29209833c50514ed2a48620cf122453b4a9209833c4850f52ca84620cf0c243d4b2a109833c3050f4d2a84620cf0a243d34aa109833c285841421211182e0207e186) (c1aN (c1aN c1aZ
 (c1aU 0xac608ed0ac02b0e8d1086a6aec28644421314eca80463d43243c54b092029f4ac8180340921108494062038807e048) c1aZ)
 (c1aU 0x102bb023aa9b1383b0a33aa429a0a191884c3d329188267b103841411220a8290858407e027) (c1aN c1aZ
 (c1aU 0x3a9b20bb12b91a8a3310a90aa19a0054c3b2a19087b1083921640c04a088c05104a038007e029) c1aZ))))
 (c1aU 0x302c3a132a24349aa83c209c11b3a1b93189084d33c22890199b30534cf08a246066cc0dcbc508229919930134d0e8a240666ca14d343a2891819b28372f50208a64664a054c3b1a1288165209512ec6842a056c81544bb1a108295b20352f0c68a42065c4454bc31a90a019510552f0c6a420865440d4bb41a290819709152ed06a42806542154bb41a908219508314f2ca620845b141453cb29881216c50314ed2a620845b121453b4a9881216c48352f0ca82460478c154bc32a090191e30352ed0a82460478a154bb42a090191e283841420e1098807e2e5) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x60eace0c30a40ac9068caac8f06e48824642134f0c8a2407a5440cd43b229810da9083512ec8a62419fb244c53b2a1098680c830f52c42a807bab2054c3b28a101ee8c03512ec426a098d240d4c3b121a80d5a883134eca2068584180cd4338128a1d20483805409210a4052038407e147) c1aZ)
 (c1aU 0xc2ac048ae0a6ec84ae6e8c4a6c8648221536eca80643042825cd3b229018c02a05750d26a0284c6a214d5b3aa1810c10611374ce8a04630098155c4b1a882131a505911489240c2038207e0c6) (c1aN c1aZ
 (c1aU 0x202bb042a032a23b11bb0c3b2119188992854c3b2a190879d103841411220c82a0850438007e028) c1aZ))
 (c1aU 0x282438b0843b24aa3b3aa39a152c2c31911990845d3b29a1083eb981530eca86420fa6414dc33a12980be7902f74d2a68420f96404dc33a12980be3884f536ca68420f862054c3b2a19083df805530eca86402f7600dcc3b2a11883b9191712ec8a6420ee4625d4bb11a280ba5185752ec468a20e3c6054c3b11a288373105530ec468a02d5440d4c3391a2882f1085530ec46a820ee270544bb1922883b89a1152ec8a4602e9261454bb22918838e981730ec8a4620dca415cc3b229180b54903730ce8a4620bc22145d3b121a883da505156ec84a620f68c154c3b2a19082d2185441220c10a0868207e326) (c1aN (c1aN c1aZ
 (c1aU 0xac0e8aca4030ce8e6c90ea6ac828646421805403111088c20a4038207e008) c1aZ)
 (c1aU 0x300c282ba4082b0c13b2a23b1c21b9219190854c3b1229886438831734ca264099062054c3b2a0901e3f803530cea8420759420dcc3b28a181618903530ec24a60952a20c5d3b2a099063860316f2ca248078d140cdc33a81209d5e483405209110c40a2038407e127) (c1aN c1aZ
 (c1aU 0x64c40a68ca6a2c84acac2828641805421283110c40a089a070407e009) c1aZ)))
 (c1aU 0xc328312282a3991c3b2a2bb0b28b990a03b45499288226d210ed152642a089b4823b45499082a26d2052f15620a648682244bc55881a921a08892f1562064a8682213cc5d00a9921a0510f3174026a48681423cc5d00992a1a0504d13740a6428810c83c55c81a10a9fc310f157206482a7f0c23c55c8190a29fc3050d356a06428810b043d4d98210a9fc2910f53660482a7f0a243d4d9810a29fc2859414a0e0218207e225) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xeac28a0308cec6e2908a70c8ea86ae6044421134ec8a6205c332244d3b22980970cc8552ed086a421c2b205d4c32a1908708c097530ca86241c23015d4c32a1881704c03530d646a8216122254c3591a8a058488534d1664a821611224d3459928a0584485901601090a4052038207e147) c1aZ)
 (c1aU 0xec28c4e8e048caa902cca828530a6426612d0f4648a0364420dc33d11a288590885530eca86421659a24c3db1900aa58668156cf2a4682145121435bc929a00d14283809441304d02a2019007e0c7) (c1aN c1aZ
 (c1aU 0xce30a04ce2c082eea8a8710ac86864a6421803409220c10a4050438207e008) c1aZ))
 (c1aU 0x3b2a3202b9c032a2c2498bc11bb1b22909910854c3b2a189042f105530cea862410bc2154c33a9a1083aab21530cea68420eb2c13cc352298904a2b01530eca68420eaaa854c3b29a1083aca84f314c8a624128aa0544bb0a1298498a05712ec286a0521a80d4c3b0a9a10376905530ce2a6840dda214d43b109a2849c605512ec642a811a8c1544b3990aa046a285841421210c0858207e1e6) (c1aN (c1aN c1aZ
 (c1aU 0xce40ac408aca82ce6c8e6904826a6241809441211120c0498270807e008) c1aZ)
 (c1aU 0x10ca808ac8eca0a8cac4e706c48e2466421905441220c10a0868207e007) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRLRL : E19B.Tree :=
  c1aN c1aTRLRLL (c1aU 0x1c2bb340298a3abca11c013d0cb232a0a3b290983b4549928820c5210ed152642a08314823b45499082a0c5205530eca826403ab8454c3b2a18900eae09530eca864203ab8154c3b2a19080e8e030ed52a8642039b804db5411a0828c8c1136d5046280a323024db541188228c8c05712ce68a420392a45c4b39a12880e4a89712ce6842a0392a14534ba299080dca812f57008642a302884bd5c0821928bea112f57020684a2fa824bd5c0819228bea054f13602a6481d22453c4d809a920748894f1360264a81d22145cbb21a9080e4711172ec864a20391c245cbb2190a80e470550cf2a86420371c03cd45a0190a8c0640f351602864a2f9843cd45809a128be608f351602648a2f9813d45c882992074510f5172206a481d1423d45c88192a0745050f57208642a220c843d5c8829920863110f572206a48218c243d5c88192a086304f153680642a220b03c54d80a992086290f1536026a48218a23c54d80992a0862859414a018207e524) c1aTRLRLR

set_option maxRecDepth 100000 in
private def c1aTRLRRL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x13b083099ab12bb38a29ac3a2a19208543b4a12818e0108550ed284a2077cc20dbc34922980e008896f0d248a0277ca20d4c3b2a1081d96183811441308d04a2069007e0a7) c1aZ)
 (c1aU 0x10e082ad2ce6a480ca862e4caa26f0cf0664248172d0e68204b216485cb4398a012c8591172d0e62084b21642354bc29081a4cb901530ec64a820c1e0854c3b1a9208307811530ec6a8420c1e0254c3b2a19083f3421530eca68420fcd0454c3b2992083f3409530eca864213244854c3b29a1084c9111530eca648213244254c3b2921884c0a21530eca846213028454c3b2a19084c0a09530eca84260afa4854c3b2920982be911530eca42860afa4254c3b29218845e621530eca846211798454c3b2a190845e6092030c0c8250438007e2c6) (c1aN c1aZ
 (c1aU 0xb2bc03b283298bc2b122c9c123921a19083dd4b290a18789881441205108c02a1092038207e028) c1aZ))
 (c1aU 0x2038b2c2c23ab81c30c9a4bb0cc2332a199109054c3b2a19082ef505512eca86402bb540db4bd2129882eb501512cea86420ba52153cdb1a0a902e748134d0e6a8240b95014d3439aa100ae340330d4e68a240b84414c3539a2900adf10350cf22a8640b74215b44ba8a1902da90550d2e48a620b61c2543cb291a082d670550cf2842a60b51c0454bb290a182d260512d6e82a460b094144b5ba0a9812b650312cf4a28640a792153c5b0a291829e305809240c20a8219007e266) (c1aN (c1aN c1aZ
 (c1aU 0xeac20cae2ca8ec8aa902730c6886464241712ec426a81c94625cd3b190a2871f181803441210a0888468252007e048) c1aZ)
 (c1aU 0x8ac08c6ea48aecc46aea2c8aec84262601350ec8a24616fb044d43b22989058ca1152f0c8a62417c13054c3b2a19085ee49194162108288850438007e087) (c1aN c1aZ
 (c1aU 0xecae0ca8ae2c8ceb0c84a90a2c468424261805409211102c20a4078007e008) c1aZ)))
 (c1aU 0x4023b28a0843b2b29bc2ba1b39c54a14b291991085cc3b22981096f309730ec8a64025bcc15cc3b22990816f30372d142a086488cc0544bb19228817d209512ec6482a05f481544bb19208297d203712eca86420754685c4bb2298109e3189712ec8a640278c615c4bb2299081e31837350c240a8688460543cb211a8821f10950f2c8462a087c41543cb211882a1f10350ed2846a204b422543b4a118a812d08550ed284620a4b420d44bb2a181096ed09512eca864025bb41544bb2a190816ed02ed314a2086488b405cc3b11a28817cc09730ec4682a05f3015cc3b11a08297cc03530ec8a64207527054c3b2a18109e2989530eca8640278a6154c3b2a19081e2982f530c420a86882605bc4b121a8821e9096f12c4862a087a415bc4b121882a1e9036f0d2486a204b2225bc349218a812c8856f0d248620a4b220dd3c31a92081b850974f0c6a42806e1415d3c31a90821b85032f50ca648206e0c24bd432990a01b83052f50ca642086e0c0d4c3b2a118820e189530eca842608386154c3b2a1081a0e183811440a2069007e5a5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x108ace0c8a08b02ceca86a4d0ce8642466421805409220c10a4038207e007) c1aZ)
 (c1aU 0xcae4ac26ce24a8628aec8aec654b304286420130ed4a8642143c214c3b52a1900d0f083530ec4a862140a2154c3b12a180d02883350eca48621409214d43b292180d02483314eca84621408a14c53b2a1180d0228330f4ca86421408614c3d32a1900d02183841421211108f0007e146) (c1aN c1aZ
 (c1aU 0x213ab4023432a23a8c2b9c3a1a9889193054c3b229908783103841220c82a0861050438007e028) c1aZ))
 (c1aU 0x2a303ac11b2229b39b3a930aa1bb2109188054c3b2a0981400c11530eca86205003024d43b228981318911350ec8a6204c62424d3c32a1900c4e8a1530eca8620512a2454c3b2a098144a88952f0ca826050298454bc32a188140a609a4152108448238007e126) (c1aN (c1aN c1aZ
 (c1aU 0x430ec0c830a40eac8c8eaa8ea8664261530eca86421d54c0d4c3d992a00f59301530eca80265d3c80cd3c322881974f10374ed042a807d5b00c3d4b2a1081f22303811409084a2098869054007e0c8) c1aZ)
 (c1aU 0x80acee068ca08ca4a90c30ecaca4e84622461530ec68a4219bc5054c3b29a10866b103530ec8a642177c3054c3b121a88668a41530ec26a8419325054c3b121a88660641809411220c8250438007e0c7) (c1aN c1aZ
 (c1aU 0xc90e2a8ceca24c9026eec4a646a268401841421202c82a1060850438007e009) c1aZ))))
 (c1aU 0xe8c2b10ac8e4eca708692a2c0ca8743250e64241314eca862404d4a24c53b2a1908135285314eca864204cca0dd3cb2a1908131281314eca846204bc824c53b2a109812f205314eca842064b480cc53b2a189012b189314eca864204ac6154db3aa099012918130f4ca8462049c424c3d32a109812710530ed4a84620494224c3b52a109812508530ed4a8420648c20d4bc3229881120aa1530eca8640247aa254c3b2a181091ea84d4f30462a80472a04c53b1aa10811aa09314ec6a824046a81543b4929a0811888950ed24a6280462214d3c32a18811206c1350ec8a6402479a24d43b22981091e6854cf30642a80471a044d3b29a10811a609134eca6824046981453b4a91a0811848914ed2a462804612143d34aa19081162890f4d2a86240458a143d34aa1881114282ed152648a20448623b4549920a8112185841420d0231007e485) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xa860af3024ec10a472a4d0904aec68c286421314ce862a419f3824c53b21892867ce050ed52642a819cb804c353a1a89067cd1130f4c8642a19f34143d349928a0672d0130cf486a4219f3244c3b521928867cc890f52c64a8219cb2054c3b2a1908632c0384142121110908438207e147) c1aZ)
 (c1aU 0xc0a92250e70a8eec86ac629102eca8ac462440172cf004a2693ae445cb3c010a9a4eb908ed3708642a13a64054c3b10a9a02d5811530ec426a80b56024dbb410289a4eb61136ed0402a693ad8233dcc1a10a84e960134f0c24a680b55044d3c3091aa02d5409530ec42a6813648454c3b109aa04d9209530ec4286a130480cd3c30929a04d911134f0c246a81364424d3c30921a84c110352f0c86a420b9a4454bc32192882e6909350ec68a420b99844d43b1a12882e6609084c82a4052038007e286) (c1aN c1aZ
 (c1aU 0x280b43a1cb9332a3b2a28b1a293909a118054bc310a1a8789203104c82a2090864051038007e028) c1aZ))
 (c1aU 0x104ac0b0e846ace20ce6868ce8ec4a682240f314ca86240ed4413cc532a18813b5102f52d0a86240ec4213d4b42a18813b1083350ce6a8042eab014d4339aa0093aac03314ce68a042eaa814c5339a28093aaa03350ce6a8042e99214d4339aa0093a6483314ce68a042e98a14c5339a28093a628384142121098874007e186) (c1aN (c1aN c1aZ
 (c1aU 0xe4cace4a80ca868ce5026eec84286264a152f0ca64281cde014d3c3298920737405530eca86241cca414d43b2a09907325052211030c0c82a1060838007e088) c1aZ)
 (c1aU 0x8c6e4312ea68ccae82ae68c24d0a8a24640152f0ca8246182e1054bc322891860b82134f0ca8246184d104d3c3228918613421530eca864218749054c3b22990861d22152f0ca8642150c3054bc32299085430a1530ec428a618ba5054c3b09229862e921102c82a1060850438007e147) (c1aN c1aZ
 (c1aU 0x2a380b2392a9232328b109099a9a0054c3b2a19087b0c05921641082a088c05104a038007e029) c1aZ)))
 (c1aU 0x32a03b218ac294a1bb18bb22131ac3aa0909805d43b2a1908282c91750eca84620a0b225d43b2a1098282c853750e8a6420a032054c3b2a0190a64c11530eca860429930254c3b2a1900a64c05350ec8a06429c2444d43b229810a70909350ec8a64029c2414d3c32a190819e8a134f0c8a0642662244d3c322981099888934f0c8a64026622154bc32a0190a7061152f0ca860429c18254bc32a1900a70605530ec8a64206793054c3b2a0190998491530eca860426612254c3b2a1900998485a4152108238007e2a5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xc0a470e70ea8eca6868ac8c2f04ca6282440174cf026804b636444353c928a18709901530ec6a8421606044d43b1aa09057d411530eca68421c1c4454c3b2a0990703103350eca842615724454c3b2a11885aa6112410a0c82a0850438007e107) c1aZ)
 (c1aU 0x32b90c3b0ab292013a28ba32a3a1990984d43b2a189058f405530eca8620566500d343c9a1288597305350f624806b654c04c53b22989058b2054f30ca8420764c80d3c4b22990858910572d0e4628a1643015b4539289a0514305811088a2098269054007e127) (c1aN c1aZ
 (c1aU 0x30229bc341c3a2a42b40a94a9319089a1384db4390a182f63511714ec68a421ead4054bc3229188785103841220c82a1090860438007e068) c1aZ))
 (c1aU 0xe8d0b00ce860ca8692f02ce8c4a50a72264421530eca842610a44154c3b2a1081c29103530cea842610a42154c33aa1081c29083530cea86420f1ac854c33aa1900bc8b05530cea86420f22c0bcc3522809948eb01530eca86420f1aa854c3b2a1900bc8a85530eca86420f22a0bcc5322809948ea81512ec2a486121a81544bb0a9201c86a03530ec2a4860d5a4154c3b0a9201b56903530ce2a4860d5a2154c338a9201b56883152ec6248a122981454bb189202c8a603512ec642a81168c1544bb190a8245a303512ce642a81168a1544b3990a8245a283841421210c0859007e306) (c1aN (c1aN c1aZ
 (c1aU 0xaecf0a8706caa870cc8a4e2c470284640214f30c2684a1d92814c533a8992074c285841481211108c2098070207e048) c1aZ)
 (c1aU 0x8ec0ca8ae2cc24b02ca6e4a6ce246648152f0c2a4861a7c415cc3b28a11869ea05883411240c0892078007e047) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRLRRR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xca0a8ed060a6ee84ac826d0c6ae2864421350ce648a03b12c434c3d99082a6bab01730ec86a421a22815cc3b09a281628903809411241184c2068207e087) c1aZ)
 (c1aU 0x3841a2b23b2c1821b293c328b2a4293b210891854c3b1a9208399441530eca64820e650854c3b1a92084df141530eca6482137c4854c3b2a11884cf103530ec8a4620c243054c3b2a11883090a1530ec46a8211e29054c3b192a08478a21530ec46a820db25054c3b192a0836c921530ec46a8211b19054c3b192a0846c621811208c8250438007e1a6) (c1aN c1aZ
 (c1aU 0xa02eccaec2b00a502c8ec70486e48668241370ec26a085e49a0d3c4b29900a790681803409240c10a2098850407e048) c1aZ))
 (c1aU 0xe06c268d04e06eca4af07293028ccb230a8424130f4ca86240d74414c3d32a188135d10330ed4a86240d74214c3b52a188135d0832ed502648a0aea414bb54099202aba9032ed142648a0aea214bb45099202aba882f2d506248a0ae9413cb54189202aba502f2d146248a0ae9213cb45189202aba482ed3506428a0ae8c13b4d4190a02aba302ed3146428a0ae8a13b4c5190a02aba283841421210e0818807e206) (c1aN (c1aN c1aZ
 (c1aU 0xcaa4c90ec90ea6c2ae68302f0ac28466401c03205111088a4062038007e008) c1aZ)
 (c1aU 0xace0e8c6b00ca8e4b066a8d1530c24268442152ed0a8640380c20d4bc311a2885ecaa152f0c46a8217daa23cb541aa1085d6a81530ec46a8217b26854c3b11a2885f6990f34d06a482175a6054bb4081922d54883841421211108c0470207e107) (c1aN c1aZ
 (c1aU 0xc24eca0ca9026ecae2cca6e86a426481821441203090c8290450838007e009) c1aZ)))
 (c1aU 0x3aca19343b192a402a1b4c210b43ca12b3a089185cc33a88192253a41730ce2a064894e885cc33882992253a11730ce4206a88b6813d35c190a28251a01530ec6a842090e1054c3b29a108243821530eca8642090e0455bb421900a99964156ed068402a6658855bb419200a99961112d6e642a8095d8054c3b2992081f1441530ec6a48207c50854c3b192a081f1411530eca648209349054c3b1a920824d221530ec64a8209348454c3b219288249203530eca648209143054c3b1a92082450a1530ec64a8209142454c3b1aa090240a41530eca682409028854c3b2a1890240a11530eca642806d25054c3b1a90a01b4921530ec64a2806d24454c3b1aa0901ea641530eca682407a98854c3b2a18901ea611108c8250438007e3e5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x8ac0ac80ca82c8a84acca682466421811441308c20a8458207e007) c1aZ)
 (c1aU 0xcf0a220e90aaec808ca64d270e8eac4866421530eca8064354600d4c3b2a1081d4f203530eca846214ba6454c3b2a1908530982f530c24a807532605434ba11a80d4a90352cf0a4028752220cdbc3228091d445034f30ca82407458c0d4b43a28109d10183411105088c20a4068407e147) (c1aN c1aZ
 (c1aU 0xeb086caaec484ace8c624ca84286260152f0c8a4261d9c20d4bc32a11887a6503941620c08a108844c038007e048) c1aZ))
 (c1aU 0x42c8bb32a0438b12b23ac98aba1c9c3121190854c3b192a0841b805530ec64a80306e00d4bc322918846729174f0c6a8403194a15d3c31aa10846528356f2c24a08718ca0544bb12a098461205512ec4a820718480d4c3392a0982ab085530ce4a8206aac20d4c3b2a1900af6705530eca86420bd9c0cc3b5289021c5e70152f0c8a4620d49b054bc32a1900b7068552f0ca86420dc1a0cc3d329a010c5c681174ec8a42611698145d3b229081c5a60316f2ca84260f414145bcb2a1081bd0503370eca84260b79214dc3b2a1081ade482f370ca48260d20c13cdc3292081b48303134eca62480ad8a144d3b2989022b6283409140c10a2098807e366) (c1aN (c1aN c1aZ
 (c1aU 0x3a8b422b38329a38acc3909a13a921899304db43909a02f675092f4d0482a61d954054bc32a19087371038212110c0c82a0860438007e068) c1aZ)
 (c1aU 0x3c312a312b3a882b212a1c3a1b18a1890544bb229890689805530eca86403a1e00d44bb22990864f105512ec8a640389440d44b3a299085af085174ec6842a19094144dbb21a89061e305409210c40a2098868207e0e7) c1aZ)))
 (c1aU 0x2c0b0399282923b2ba409a40b1b9c3b1219084c3b521a9081a909130ed4864a206a4224c3b52190a81a9085712ce68a20461a845c4b39a0a81186a09712ce6820a461a815c34b9a288118691170d2e682a0461a425c34b9a0829186905172ce86a2046198445cb3a18a81186609172ce8620a46198145b4ba1a88118651116d2e862a046194245b4ba18829186505314cea864204c8a44c533aa1188132289314cea842604c8a14c353aa190813219130d4ea846204c8624c353aa1098132185841421302c8207e2a5) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xcf0a6470ceeca6868ac28af0a64c88224401530eca864219a50454c3b2299086ed111530ec8a6421b7440d4c3b21a908581091530eca846218ea4454c3b2a1908698611841220c82a0850438007e0c7) c1aZ)
 (c1aU 0x6ca2e10c26eae70a28c6ca8b0ec52e846804421536eca864212428454dbb2a1188490a09536eca842612428154dbb2a1081c90a03734d068a42132a245cd341a12884ca889734d06842a132a215cd341a1082cca883356cea86421241844d5b3aa1188490609356cea84261241814d5b3aa1081c906033750c68a421329444dd431a12884ca5093750c6842a1329414dd431a1082cca503901481240c203a007e206) (c1aN c1aZ
 (c1aU 0xac08ea0ac8c8a2ee6a46ec824686421841421209110c04a9058207e008) c1aZ))
 (c1aU 0xc4aea70ad084e720e82d064a8ca68862241350eca684210e5024d43b2a1881437403712ec8a64030824254c33a9a108410721730ce86a025009c25343d891822bfe701572ec648a02e918245cbb2a18903b8605370ec846a02db94255c3b192882350503370ce846a20bd1225c53b11aa00b7a309821241184c10a8207e186) (c1aN (c1aN c1aZ
 (c1aU 0xe80c2b0c80ca690e426a28e84ae462a64c1370ce42680bd0d825bb4c1209a8741601530eca86421cd480d4bc32a118873f1038410a0c82a1090850438007e088) c1aZ)
 (c1aU 0x8c4e30b2e68caaec28ea8a2cc6ae8624640152f0ca426818de104d3c32891a063b441350eca2648191c9054bc32190a864120352f0c8642a15743054c3b122988658941104c82a2061050838007e0c7) (c1aN c1aZ
 (c1aU 0xe02d00ca8aec26e2ad0e6c4a68a244681841421202c8291060450838007e009) c1aZ)))
 (c1aU 0x3aa0c34b4092ba2a4b09b93c321c3a2b2a19190085d4c302a190a7d0c17530ca086429f4285d4c32a0190a7d0917530ca860429f4225d4c32a1900a7d084f52d00a86429f2503d4b4282190a7c920f52d0a806429f2443d4b42a1810a7c908f52d0a864029f24153b4c02a190a7c6414ed30a086429f18853b4c2a0190a7c6114ed30a860429f18253b4c2a1900a7c605a01500c8038207e1e5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x100c68e0ca868ec28aec50c84aa28eca244261530eca86403c5600d4c3b2a1900f1320352d0e842a07c4240d4b3c212881f10883405111088c20a4078007e087) c1aZ)
 (c1aU 0x3b2c080bb2baa32a13382b21cc11d221199085cc3b2091a85c71a1730ec8624a170c60dd4b3928a01db718152f0c482a076c440d4b43821289d6308352f0c2864a171ab054bc31a10a85c2a8314d2ea482076daa05cc3b212881db0a03730ce80a42758a20d4bb42a109859a483512ce64a209460a0dc34b918a82518183805441210c2090870407e1a7) (c1aN c1aZ
 (c1aU 0xa4ecca4e906cac8eb0a28e6c4882626401530eca68421e6d0454c3b29a1087a309152f0ca82461e118454c3b2a0990790511821241102c82a0890438007e088) c1aZ))
 (c1aU 0x29bb032a0123b29a28bac21942ba19098b04d3c3228901c0108534f0c8a246100420d4bc32a109844890552f0ca8420712240d4c3b2a11883fe605530eca84602ff980d4c3b2a11884b04c1530eca826412d12154c3b2a09814b4483a41520c1088838007e126) (c1aN (c1aN c1aZ
 (c1aU 0xca808acae864e6c2884caae442662c01530eca86421d9b0154c3b2a1908752605a215410829088904a038007e048) c1aZ)
 (c1aU 0x2a31bbc2882b1313ab8ab4b140990a19a054c3b2a190858708352f0c8a4621aa22854bc32a0901ea6883350eca86421aa1304d43b229081ea6483941620c04a1050838007e0a7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRLRR : E19B.Tree :=
  c1aN c1aTRLRRL (c1aU 0xe069302ad2c8650ae0ca86a862d0e2a9126f0d24241730cea6420839e905cc339a90820e7a21730ce64a20839e845cc33990a820e7a092f174a8640237e805cb43a990820e794172d0e6a420839e485cb439928820e791172d0e642a0839e424bdc52a19008df901530eca6428017e1054c3b1a90a005f821530ec64a28017e0454c3b190aa005f809350ec8642a02c4904d43b1a10a80b1221350ec6482a02c4844d43b190a280b1209350ec8642a027480cd3c32190a80b114134f0c6842a02c4484d3c31920a80b111134f0c6428a02c4424d3c32190a809d103350ec8642a019c304d43b1a10a80670a1350ec6482a019c244d43b190a2806708934f0c2a86402f2904d3c328a1900bca2134f0ca826402f2844d3c32a18900bca09350ec2a86402f2504d43b28a1900bc921350eca826402f2444d43b2a18900bc90952f0c2a86402119054bc328a19008462152f0ca826402118454bc32a1890084609530ec2a86402115054c3b28a190084521530eca826402114454c3b2a1890084509404c8238007e584) c1aTRLRRR

set_option maxRecDepth 100000 in
private def c1aTRLR : E19B.Tree :=
  c1aN c1aTRLRL (c1aU 0x9250cea6b06ce4920ea84c704106a8ed2e70cca8642210ed7486420a14c5043b5d1a10828531210ed7464820a14c4443b5d190a028531090ed7464208a14c4143b55a190828530c10ed5668420a14c2843b559920828530910ed5664280a14c2243b559908228530852ed7486420a14a504bb5d1a10828529212ed7464820a14a444bb5d190a028529092ed7464208a14a414bb55a190828528c12ed5668420a14a284bb559920828528912ed5664280a14a224bb55990822852884f2d7486420a149503cb5d1a1082852520f2d7464820a149443cb5d190a02852508f2d7464208a149413cb55a190828524c0f2d5668420a149283cb55992082852490f2d5664280a149223cb55990822852484ed37486420a148d03b4dd1a1082852320ed37464820a148c43b4dd190a02852308ed37464208a148c13b4d5a190828522c0ed35668420a148a83b4d5992082852290ed35664280a148a23b4d5990822852285e0018207e503) c1aTRLRR

set_option maxRecDepth 100000 in
private def c1aTRL : E19B.Tree :=
  c1aN c1aTRLL (c1aU 0x8406b230cf41306ea4a06c8f10ea864cce49284c70221174ce2a86400f65045d33a8a19003d921174cea826400f64445d33aa189003d908d52f6a8640211e4045d3b0aa19003d8c1174eca286400f62845d3b2a099003d891174eca862400f622354dbaa19008478810ed52a642080b61043b549a908202d8210ed5264a2080b60443b54990a8202d809714ce2a86400f5505c533a8a19003d521714cea826400f5445c533aa189003d5094d2f6a8640211d405c53b0aa19003d4c1714eca286400f5285c53b2a099003d491714eca862400f522534dbaa1900847480f0d52a642080b5103c3549a908202d420f0d5264a2080b5043c354990a8202d409750ce2a86400f4d05d433a8a19003d321750cea826400f4c45d433aa189003d30952cf6a8640211cc05d43b0aa19003d2c1750eca286400f4a85d43b2a099003d291750eca862400f4a254b5baa1900847280ed152a642080b4903b4549a908202d220ed15264a2080b4843b454990a8202d2090ed72a642081145043b5c9a90820451210ed7264a2081144443b5c990a820451090ed7464208a1044143b4da990820450c10ed366a42081142843b4d9928820450910ed36642a081142243b559908228410852ed7486420a08a504bb5d1a10828229212ed7464820a08a444bb5d190a028229092ed5686420a08a304bb559a10828228a12ed5664820a08a244bb55990a02822888f2d7486420a089503cb5d1a1082822520f2d7464820a089443cb5d190a02822508f2d5686420a089303cb559a10828224a0f2d5664820a089243cb55990a02822488ed37486420a088d03b4dd1a1082822320ed37464820a088c43b4dd190a02822308ed35686420a088b03b4d59a10828222a0ed35664820a088a43b4d5990a02822288e0418207e983) c1aTRLR

set_option maxRecDepth 100000 in
private def c1aTRRLLL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x4ac0ca6ca4cae648a2ee68c26884214f2d0a468037ec225c4bb2992086c8a09712ec8640a3b1a81545bb1a1280dc0309841505210c2099068207e087) c1aZ)
 (c1aU 0x4108209b3a939b1aa4230babb12a19084c53b2a1908455211314eca84621154824c53b2a1098455205750eca864212eb045d43b2a11884bac09750eca842612eb0154b43a19082cbcc0372cf086a42104a245cb3c21928841288972cf08642a104a214db439a290841251136d0e684a21049424db439a10a8412505821441182b406a007e1a6) (c1aN c1aZ
 (c1aU 0xca06e30ce8b040d30690c868cea862a442152f0ca82461dcad054c33aa1098774b08f30d4a06483dbac054bb42a1098772ac1530eca82461dd2a43cc532811a0f6ea81821441205111088c025a007e0c8) c1aZ))
 (c1aU 0xeca8c248eae28ac66cae848b524310ca6426420130f4ca86042834624c3d32a1900a0d18530f4ca8642083460dd4bb2a190829d18130f4ca86420a6c424c3d32a189029b10530f4ca86204a6c40cc3b521928829908930ed48642a0a64214c3b5219082a99083530ec6a8420a324254c3b1aa09028c905530ec6a8204a3240cd43b29a10828c509350eca68240a31414d43b29a08128c503314eca86420a30c24c53b2a189028c305314eca86204a30c0d4c3b2a190828a189530eca86240a286154c3b2a188128a183841421210e8007e2c5) (c1aN (c1aN c1aZ
 (c1aU 0x8f0e0ca868eac290c6a2c6e8ae68c462a24150ed2642a09c7420d4bb40190aa714c034f2d06042a9c5280d3b4c1900aa71490380944122111088478007e087) c1aZ)
 (c1aU 0xe8ad060eac806ca84f230cc8e684ce42624a156ed086420b76d9044b538929a05d9601530eca8642175d1054c3b2a19085d5241530eca8642174c80d4bc3129a0857ca4152f0c4a68216e25054bc30aa1905266418091110a0c8250438007e107) (c1aN c1aZ
 (c1aU 0xe8c2a102ae6aecae686eac2ca86640842412d0f4428a61d24214b43d10a281f4908370cf4248a61d22215c33d092281f48883809441300d00a2068819007e088) c1aZ)))
 (c1aU 0xf00a26c92d064a920ca8e272a8a82ce90e6c4264174ed082064a7e6905d3b40a01929f9a2174ed020864a7e6845d3b41081aa1f7a04d712e6428a07d6805d343a0811a99394174d0e28046a64e485d34388211a99391116f4c6428a07ce4054c3b1aa10814d841530eca684205360854c3b2a190814d811530eca6482077c9054c3b1a92081df221530ec64a82077c8454c3b2192881d1203530ec864a207c45054c3b1a12881f1121530ec648a207c44454c3b2192881ef103530eca648205ac3054c3b1a920816b0a1530ec64a8205ac2454c3b1aa0901bca41530eca682406f28854c3b2a18901bca11530ec6a82405da5054c3b29a090176921530eca862405da4454c3b2990a01ec641530ec6a42807b18854c3b1928a01ec611408c8250438007e405) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x43aa1bb0a823293a30b392190bb109a1a84d3c3229081d9508534f0c8a426165420d4c3b2a11886a8c05530eca84603aa300d4bc32a11886e44a134f0ca82461b99214d3c32a0901ee6483a215409108c060838007e0e7) c1aZ)
 (c1aU 0xa42c0ac62ca848ca628cc648642a0ed3502460a93dc815cb5410982a4f6c05891540b2068818207e046) (c1aN c1aZ
 (c1aU 0x280b980a282b2293238b3229b121909843cd32a188179f103809405210c4099068232007e028) c1aZ))
 (c1aU 0xec8a6d08af08b24e6cc28ab0e2c827052264401530ce864a210942254c33a190a842508552f0ca84620f924254bc32a10983e4905730ce846a20f5a225cc33a118a83d6885350ec648a20ce9824d43b1920a833a60534f0c648a20bf1424d3c31920a82fc505350ce468a20ba9224d43391a0a82ea485c03221140a1038007e186) (c1aN (c1aN c1aZ
 (c1aU 0x32bb3a0aa0bac2a3b328a3b2a19891019054c33892a1874140572cf08624a1d33015cb3c218902f48c03821283140a0898070049007e068) c1aZ)
 (c1aU 0x30823993430439a2b91b92b2b21a9218885bcc3209298650a056f30c846a0394a80dbc4b0a12986509056f12c486a0394a40d4c3b2a109852c885350ec6a4281909814d3c32990a0642505809483241120c1038807e0e7) (c1aN c1aZ
 (c1aU 0x8caeacd0a684e2a8eaeca46462286401821203140c82a1090850438007e009) c1aZ))))
 (c1aU 0x241ab3a4839b12c2b040b9c9b93214ac3b2a19090854c3b2a19080b7211530eca846202dc8254c3b2a10980b720552f0ca864202dc4454bc32a11880b710952f0ca842602dc4154bb42a19080b709152ed0a846202dc2254bb42a10980b7085530eca842061838454c3b2a0901860e09530eca820461838143b54aa19080f4e0152f0ca842061834454bc32a0901860d0952f0ca820461834143d34aa19080f4d0152ed0a842061832454bb42a0901860c8952ed0a820461832143d4b2a19080f4c81750ec86a4203cb045d43b2192880f2c09750ec8642a03cb0154c3b2a10818ecc03530ec6a84202ba8454c3b1a92080aea09530ec6a42802ba8154bc31aa1080ae91152f0c6a48202ba4254bc31a90a00ae90552ed06a84202ba2454bb41a92080ae88952ed06a42802ba214d43b29a1080ae611350eca648202b9824d43b2990a00ae60534f0ca684202b9444d3c32992080ae50934f0ca642802b9414d3b429a1080ae49134ed0a648202b9224d3b42990a00ae48584142038207e564) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x2b02b3a1b1a2943c29a3c0bb4ab2410a18904d43b190a2867340534f0c864a21ad2814d43b1a12886b490552f0c6a84217518154c3b29a1085d4505809241121090c8238007e0a7) c1aZ)
 (c1aU 0xe6a8d0ceb06480ca86f302a50ca66ed024248172ed026a04929e845cbb40982924a7a0972ed04620a924e813cb542a10984e5a01530ec864a20c160454c3b21a908305809570ce24860b02d8455c33891a02c0b608d0f52a6428139d8054c3b1a29083f1411530ec684a20fc50254c3b1a29084e1211530ec684a213848254c3b2a19084c920334f0c8a2641362844d3c32298904d8a0952f0c8a6240d0a4454bc322899034290952f0c8a26411b98454bc322989046e6091210c0c8250438007e286) (c1aN c1aZ
 (c1aU 0xca0ace20ec8b04ea8a68c90e4682646421803411209104c40a2038207e008) c1aZ))
 (c1aU 0x83b28328c1bcaa39022cc23b429c3993219108543cb2a1180b8518550f2ca84620e1460dd4c3218290b8318130f4c6482a0e04414c3d3192082b8110350ed28642a0df421543b4a19082b7d08372f0c8426a0dd3015cbc3210982b74c036f30c4826a0dd2815bcc3120982b74a0350f2ca82460b3a21543cb2a0901ace88330f4c462a80da1414c3d3118a823685032f14c642a80da0c14bc53190a823683032ed506428a0b20614bb54190a02ac818381144122090869007e266) (c1aN (c1aN c1aZ
 (c1aU 0x8cc0b020a90e2702c4e8eac4ec846a28641712ec426a81c91a0dbc4b109822f34681803441211188a0888452007e048) c1aZ)
 (c1aU 0x30812b8b43411a0322ba2b9b8c22299188544bb219288600ca1512ec864a037cb213455b90821add0c81730ec824a6170b015cc3b211a80dc6c03530ec684a21802b054c3b1a1280df2a84d516e24086b742a05c4bb0a12985c2a05712ec486a0371a80d43b4aa189052c88552cf0a6824164121534bc1aa09059028580944122118291070807e1a7) (c1aN c1aZ
 (c1aU 0xec8ecaca6e84a8e2eacc4a64268264018212111030c0c82a0850438007e009) c1aZ)))
 (c1aU 0xca92e8a2c40e8cac0b0e82a308e708c6442661512cea826409daa1544b3aa0981276a82f2d5020a8649c2a054dbb2a019096ea09536eca820645b28154dbb2a081196ca03714d26820a44aa215c5349a081292a883152eca862409d9c1454bb2a18812767032ed14208a649c1c04d5b3aa181096e611356cea802645b1814d5b3aa009196c6031752c6802a44a94145d4b1a009292a503530eca864209b0e854c3b2a1900a68385530eca864209a0e0d4b43882a192643810f72c864a20480c23c5cb29892011e304f172ca62408478c0bc5b4a1a9081202910f6d2a64280478a143db4a9908211e28314d2e6824a0968614534b9a0902a5a183911489240c2007e385) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x8c4af08a6cea6cf086ceea2c8e4a62624401530eca86421b760854c3b29a1086dd81134f0c8a6241bad084d3c321a8906eb411530eca82641c0c2854c3b28a190703091350eca48261902484d43b2a1098640911530eca486218718854c3b2a118861c611241102c82a0850438007e147) c1aZ)
 (c1aU 0xc02ae082f0aca4e68eacf22b0904ca8466421530eca8046358e00d4c3b2a190852a990f530c248a61582605c3cb29920854a903411105088c20a4068207e087) (c1aN c1aZ
 (c1aU 0x6c0c460a4c4ca8c6aac28a2848261821441211182c08b046a007e008) c1aZ))
 (c1aU 0xec10a28804c2f00c86b230c66e8b0ce6864a241730ec64a8211f4a84d43b1a290847f28574f2c4a82611e4a0544bb129a0846b205512ec4a680316c80d4bc31a92083d3105530ec2a4860b942154c3b11aa0847cac1750ec86a4211faa1453cb292098478a81712eca468211aa815c4bb291a00c5aa0372f0ca64820f4a415cc3b2892182e4885174ec648a20d99814c5b3990a282a2285811440c2058230807e206) (c1aN (c1aN c1aZ
 (c1aU 0x10b0b183191a39328b22a29a920854c3b192a0876d805530ec64a803dae00cdc3b2a1908754485411221188c08a9094070207e068) c1aZ)
 (c1aU 0xa0e480e8aae48c0702e84ceca8626c462130f4c8642a19e4414c3d329188268b103530ce6842a178c2154bc32918a0628c05152ec2648a1a01814bc53190aa064e305841411220a829085a007e0c7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRRLLR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x329b42a3aa3b194c0b23c2b8b28994099210054c3b18922869c905530ce2648a1a72214d43b190a2853860534f0c6248a1671414d3b409922859c485c032111410a0a0838007e0a7) c1aZ)
 (c1aU 0xe0ca8108ec6b00ca8e268ceca6850ea4626442152f0ca84260e044154bc32a1081b8110352ed0a84260e042154bb42a1081b81083530ec24a68121a8154c3b092982486a0372f0c284a6130a415cbc30a1281cc290372ed0284a6130a215cbb40a1281cc2883350ec4286a1259814d43b10a182c9660336f0c824a61331414dbc3209281ccc50336ed0824a61331214dbb4209281ccc483841421210c083a007e206) (c1aN c1aZ
 (c1aU 0xc4e6ca4ea6c0c826c4aa86e2a886241512ec8a0463e3600d4c3b2a188172d08314f2c42a609df140c3d4b091a8277a303411209104c40a2098868407e088) c1aZ))
 (c1aU 0xea8cac810e652c850e690ea32b0eca8626424130f4ca86240cd4414c3d32a188133310330ed4a86240cc4214d43b1aa100b12d21350ec68a420c43414353ca118a8308d0152d0e2648a0b93014c53b29a100b12b41314ec86a420c42c14533c9218a8308b014d30e6248a0b92814bb54190aa02ca9052ed50642a08af240cbb45190aa02ac884f2d50642a80b11413b4d4118aa02c430581144122068218807e206) (c1aN (c1aN c1aZ
 (c1aU 0xcea2a68d0eca8ec242e8b1048c48626401530eca64281ca50154bc3218928727105530eca86421c7a8154c3b2a19087209058212030c0c8261050838007e088) c1aZ)
 (c1aU 0x10c3b0328bc211aa383a32ac31a229918854c3b229900e01185530ec8a642180460cd5bc02a0995ff18150f2c8462a17f441543cb211882dfd10352ed0a6428179c2154bb42990825e708352f0c6a248171b0154bc31a89025c6c0352d0e2648a16612154b43899202d984832ed506428a14b8614bb54190a02d2e183821411240a9090872007e1a7) (c1aN c1aZ
 (c1aU 0x2ec42c0a4eac4e8acae8a866842618034410a0c10a089c068230407e009) c1aZ)))
 (c1aU 0x3832a2843b4921a014c0bb1ac3b2a19421b28990854bc31a12881ad10952f0c6842a06b44154bc31a10829ad10352ed0684a206b42254bb41a10a81ad08552ed068420a6b420cc53b21a908164e09314ec86a240593814c53b21a881164e030ed52a806428c380454bb1aa108162d21530ec86a4205834254c3b21a890160d05530ec86a20458340c3d34aa0190a28d01152ce6a842058b2854c33a1a908160c89530ce86a2405832154c33a1a881160c830f52ca806428a32054c3b29a108224c09530eca682408930154c3b29a081224c03512eca8642076282544bb2a18901d8a05512eca8620476280d4c3b1aa10821a909530ec6a824086a4154c3b1aa08121a903530ce6a842086a2254c339aa09021a885530ce6a820486a20c54bb1aa1081e6609152ec6a824079981454bb1aa0811e6603350eca86420879424d43b2a189021e505350eca8620487940cd433aa190821e489350cea86240879214d433aa188121e48384141122039007e525) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xca802ea8a90c2e8a2f10e846eac846424c61530ce648a21bfd0254c339920a86ff405712ce86a421afa225c4b3a1a8906be88534f0ca46821bc9424d3c32918a06f2505811241182c20b0068007e0c7) c1aZ)
 (c1aU 0x280c33a382329bb1328a443ab1aa3c1189a104d43b229098529405530ec6a428149c8154c3b22990852520352f0c6a248149c4154bc322918852510352f0ca8462144a8154c3b2a19085129058410a0c8261050838007e0e7) (c1aN c1aZ
 (c1aU 0x2b2c38b309b9428b1ba31a92c1b9a10a10054bc32918a07aac0552f0ca46209e9300d4b43909a28740485841411221182a8090870007e068) c1aZ))
 (c1aU 0xcaf20a4c6906ad04ce84a8aec7250e3428642130ed46428a116421543b4aa1900c57083350ec4a6802f33284d3c311aa00bccc91350ec4a8620ecb214354b9aa10839cc81530ec864a20ce3014c53b291a00bccac12f50c64a802f32a44c53b2921883b2a8514d2ea68420e72a0544bb1a1288338a0530f4ca64802f32704bc531a9200bcc9a130f4ca84620eca61454b3aa190839c98150f2c648a20ce24154c3b2a190837e885530eca86402d7220cd43b12a188330485314eca48620cc0a14c3d32a118833018580944122111070207e2c6) (c1aN (c1aN c1aZ
 (c1aU 0xcaa0d0e28608d0e6ac8ceaae8662844421314eca84063d3b223c54b091a28744c8180341120908494062038207e048) c1aZ)
 (c1aU 0xae4c900e2a8caec4a70e4c8ac66248621314ec64a8219dc814c53b192a08627105821440c84a0861038207e047) (c1aN c1aZ
 (c1aU 0x2c0b2ac3b09b2bb3a8913a1b2109990205d3c321a8097ae4838414112a1108c20a0498070007e029) c1aZ))))
 (c1aU 0xb0c82e0ca90ed2826ad2a6e6825134e924a64421714ec6a842062d6054c3b2a1900989509530eca8604262541544bb2a18811875036f4d26a842061540544b3aa1900983489512cea8604260d2153cdb1a2908181481350ec648a205fd024d43b1920a817f405350ec64a2085f500dcc3b21a90817b1a1530eca682405e46254c3b29a1081791853750c624a805dc6053c4b211a881751094f12c8462a05d44153c4b2918821731034f0d2846a2049c2253c34a118a812708570f2c486a205c2425c3cb1218a8170905530cea864205b9c454c33aa181096c709530cea864025b1c14bb4528a19016a701152eca486205a182454bb292098168605712ec6a8420579705c4bb22990815c591530eca682405516254c3b29a1081545852f50c624a80531604dbc321928814050936f0c8642a0501414dbc329908213650336ed0864a20469224dbb42190a811a4854f70c684a20598c253dc31a10a8166305530eca846204606254c3b2a1098118185811240c20a8207e545) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x8ea0b0e4c6ca4e28ac4d088ca6246862136f0c4a6821b55014dbc321a900dc0b04d30f6462a09b9ac05c53b20a990674a05734eca286059fa80dc3cb292188684905730eca4862163a2154bdb1aa09060c305821289140c0861058207e107) c1aZ)
 (c1aU 0xa8ce0a2d0048cae8e6a2a64910e82a4266c1350ec8a4602c3a444d43b229900b0e90934f0ca8640303a284d3c3229180c0089134f0c8a64030022254bc32a1180b0e61152f0ca86402c398254c3b229900c0e4c1530eca846030012454c3b2a1900c00489a41521084c0238007e146) (c1aN c1aZ
 (c1aU 0x28323b22b8232ab44bc099391ab190891a054c3b2a190878b103821441210c82a0460838007e028) c1aZ))
 (c1aU 0xe0ac46ed0ce68a08ac2eca64904ea68264214f30c864a20f3c4253c4b2990a03cd1054f12ca64208f3440d3cb42192883cf0894f0d2a64280f342153c34a990823cd083152ec86a042c9941454bb21a809326503152ce86a042c9921454b3a1a809326483134ec6a8042c58c144d3b1aa009316303134ce6a8042c58a144d339aa009316283811421240e089c007e1c6) (c1aN (c1aN c1aZ
 (c1aU 0x2cec2a9004830ceca8b06d0e6aa6846421403205111088c40a2038207e008) c1aZ)
 (c1aU 0x8e102ca04acf01086ac8caca8ace8646264211572c6248a18362845cd31a8920637881712ec6248a18d600d44db09a12860d4c17152ca642818dd2045bcb09a128635403211108c04a4052038207e0c7) (c1aN c1aZ
 (c1aU 0x26aa2ecb04e6ca8ca6a50e26c84068421805421209180c40a8091070207e009) c1aZ)))
 (c1aU 0xea8c2c8ae40e9062ad084a6ac6b02464280ed350246a089dc823b4d409182a27720572d50426a089db025cb5410982a276c05172ce648a20a11a245cb39920a828468550f2ca86420a09a0354dc192082a6c610d537064082a9a182354dc1900a2a68604f513628064a681283d44d89029a19a488f51362406a8669213454da081929a02c0d1536420a68668a23454d9081aa19a285891540b2018207e205) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xeca9008ea60ca872e70e8a4cb082e42464c21350eca68421add024d43b29a0906b7405712ec8a6421762425c4bb2298905d8905370ce846a21bc9224dc33a118a86f2485821241180c10a8070207e0c7) c1aZ)
 (c1aU 0xb0c2e20ec4908e6c130ec66c8a50a6648a241314ec8a264169480d4c3b2a091858aa8514f2c42a681602a05c4bb1a0812d40a03809405090c4058232007e087) (c1aN c1aZ
 (c1aU 0xa8ec602aec4aca64ca82e42c42866801530eca86403d642154c3b2a1908759083530eca86421ea30154c3b2a1900fa8c03921640a088c05104a038007e088) c1aZ))
 (c1aU 0xca0ce4a70d004e8aa93062e7284eca704864221350ce84a6210dac84d433992a00c38b0516ed24a286127ac04d43b212988436aa1350ec64a8030e2a145bcb128a1849ea81730ec28a461272815c4bb0a298148aa03730ec284a61072415cc338a129841c885530ce48a6210d9d054c3391aa00c3870570ed2a42861279c054c3b1229884366c1530ec46a8030e1a15c3cb290a1849e681370ec82a4612718145cbb20a98148a603370ec824a61071414dc33a0929841c485314ec6428a0d98c14c533990a28366285841421211182c0807e2c6) (c1aN (c1aN c1aZ
 (c1aU 0xc4e0ac890c4e06e2cc6aa4e826a84621841409211120b0888458207e008) c1aZ)
 (c1aU 0x23b2832a2041cab940b3ba0b0b49b9091992854c3b11a28869d085730ec8a4621a722154c3b121a885b260552f0c84a6216c94154c3b2a1908574485c03241120a1090838007e0a7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRRLL : E19B.Tree :=
  c1aN c1aTRRLLL (c1aU 0xa182cc3b02b1bcc23a1b283b29c48a1352993a110845d3b2a19080d1981530eca8620433e4454c3b2a09810cf909530eca8206433e4155c33a290818cd902f74d2a8642032e4055c33a290818c9891570ce8a24063262255c33a288118c9884f536ca8642031e2054c3b2a19080ab811530eca846202ae0254c3b2a10980ab805530eca8420626600c4dbb2298810c5311136ec8a2604314c244dbb2288190c530572d1424a86030cc04c53b2a1908065211314eca84620194824c53b2a1098065205572eca864203046855cbb2a01908bf191572eca860422fc6255cbb2a19008bf1857350c24a8602f46044bd321a9080a911112f4c864a202a44244bd32190a80a910512f4ca6420825c40c4bb521a90805909112ed4864a201642244bb52190a8059085572eca862043134455cbb2a09810c4d09572eca82064313413b4c510aa180c2d01750ec8a6420193045d43b229188064c09750ec8a42601930144dbb2299080c09c1136ec8a06422fa6444dbb2298108be989136ec8a64022fa613d4c310aa180bc9816f34c68a4202a2445bcd31a12880a89096f34c6842a02a2415bcd31a90820969036f2d468a420162245bcb51a12880588896f2d46842a01622145bd321a90807e51116f4c864a201f94245bd32190a807e5052f74c68a4201f8c44bdd31a128807e3092f74c6842a01f8c14bb5c21a9080ba1912ed70864a202e8624bb5c2190a80ba185440a2068207e7a4) c1aTRRLLR

set_option maxRecDepth 100000 in
private def c1aTRRLRL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x20ec48e2c04ea8aef0ca690ac46a866421530eca86421b3c6254c3b2a1900ecd185530eca86421b3460d4dc3aa00996cb18134f0c46a2817ac414d3c311a8825eb10352ed064a2817ac2154bb41928825eb08352ed02a684171a2154bb40a9a015c688334f0ca26841719414d3c3289a015c650352d0e6428a16486154b43990a02d92183821441210c08b406a007e1c7) c1aZ)
 (c1aU 0x2283c3138429a01322ab38ba13322989909844d3b1a92083bb209134ec6840a2e9c8144d3b1a100aba720330f4c8640a2f14414c3d321900abc510330ed4a84260c4c214c3b52a1081b13083530ec4a80631f30154c3b12a009c7cc034f12c8a6042d424153c4b229809350903134ec4a8062dc18144d3b12a009b70603821440ac058831007e1a6) (c1aN c1aZ
 (c1aU 0x3282b143983293290a33a39a89a120985cc3b202909f7c9038114412091a0c2068230407e028) c1aZ))
 (c1aU 0x30bc4aa02c3a0a104c3b2a9bb2343aa1c11990854c3b2a19082c1805530eca86402b0600dbcc32a1900aa94856f30ca86420aa520dc54b21a810abf48152ed064a820af50154bb4192a00abd40350ed264a820aec21543b4992a00abb0836f30c8a4260ae2815bcc3229081ab8a036f12ca84260ae2415bc4b2a1081ab8903730ce68a420ad9815cc339a2900ab660372d0e86a420ad9415cb43a1a900ab650334ed0a84260a81214d3b42a1081aa0483241120c0889038807e266) (c1aN (c1aN c1aZ
 (c1aU 0x2ac02c6ace4304ecca846e84868a621174ce6482a1c9180cdd33a18290f22483903405240a2088851038407e048) c1aZ)
 (c1aU 0x48f0c0a8c0c2e8b08ceca84e6b026a462130f4c68a2057a440d43b49a28815e5083811441220e0290838407e047) (c1aN c1aZ
 (c1aU 0x48e0ca8c8e2ae48d0c8a48ea426a2c4261805403111088c20a4078007e008) c1aZ)))
 (c1aU 0x328842c9933a304c392bb2c18c922c9993a4219084c3b52a190820cf0130f4ca86420833a054c3b2a18109aae09530eca864026ab8154c3b2a19081a8e030ed52a8642082b804c533aa19081b0d11314cea860426db424c533aa19009b6d050f6d4a826407b3404c53b2a19081b0c91314eca860426db224c53b2a19009b6c850f74ca826407b32054c3b2a19081e4c09530eca862407930154c3b2a18811d6c03350cea684206c2c84d433a9a0109b6b09350cea684026dac145bb528a1901ecb01350eca684206c2a84d43b29a0109b6a89350eca684026daa145bd328a1901eca81512eca6842079282544bb29a0901e4a05512eca6820475a80d4c3b1aa108170909530ec6a82405c24154c339aa108170889530ce6a82405c22154c339aa1081b0741530ce6a80426d9c254c339aa1009b670570ed42a86407b1c054c3b1aa1081b06c1530ec6a80426d9a254c3b1aa1009b668570f4c2a86407b1a0454bb1aa1081e4609152ec6a824079181454bb1aa0811d6603350eca684205c1424d43b29a090170505350cea684205c1224d433a9a090170485314eca864205c0c24c53b2a1890170305314cea864205c0a24c533aa189017028584142121118207e665) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x2a3b18328bb212b2a13289a390b109a1804d3c32288195ff08934f0c8a26057fc214d3c32289905ff083530eca86421abb0254c3b2a18906aec05530eca86205abb00d4c3b2291886e4509530ec8a4261b914154c3b229081ee4503941620a108a04c038007e127) c1aZ)
 (c1aU 0xa8ed0e08ca6a90eea6c9046c8a8d0e6426442152f0ca8426141c4154bc32a1081d0710352ed0a8426141c2154bb42a1081d07083512ec28a46142a81544bb0a2901d0aa0372f0c284a613fa415cbc30a1281cfe90372ed0284a613fa215cbb40a1281cfe883841421210c0878007e146) (c1aN c1aZ
 (c1aU 0x3283b2412c18bb2ba3232942ba0a11990844d3b229009fa0c9114f2ca80265e7b2143d4b10aa1879cc81809403211104a4052038207e068) c1aZ))
 (c1aU 0xce92aca806ea8ca8ce6068f02b08c4624421530eca8642113460dd4c39902a0c4b1814f30c6842a0f344153cc321900abb310352ed0864a20f342254bb41a1082bb3083152eca8620502180c54b3a9a00931c483134ec6a8204c70c0d4c3b2a1881310183811441220d08a8407e146) (c1aN (c1aN c1aZ
 (c1aU 0x1aa3820b2ab13238b13a1b9090b19a2854c3b2a1188742c1152f0ca82641d623054c3b2a1890752891a215410829046084a038007e068) c1aZ)
 (c1aU 0x80aec0e68caeca82530ca8ad04cea84622461530ec8a64219bc9054c3b2a190866d203530ec8a642175c304d3c30aa190668a4152f0c2a68419925054bc309a290660641809421110c8250438007e0c7) (c1aN c1aZ
 (c1aU 0xaecae8cc8eb02a4e690d0684468226401821441203110c82a0460838007e009) c1aZ))))
 (c1aU 0xca6530e930eca8648ca46864ae6e4c825082ca2201530cea806423464454c33aa18108d1909530cea864023464154c33aa19080d1902f74d2a864204464054c3b2a01908d1891530eca860423462254c3b2a19008d1885530eca8642034620bdd4b2a1908111881530eca8642043e0454c3b2a118810f809530eca8426043e0154c3b2a108190f803314eca8642040c844c53b2a1188103209314eca8426040c814c53b2a108190320312f4c86a4204044444bd321928810110912f4c8642a04044144bd321908290110312ed486a4204042444bb521928810108912ed48642a04042144bb5219082901083750ec8a642040b045d43b229188102c09750ec8a426040b015d43b229081902c036f34c68a420402445bcd31a12881009096f34c6842a0402415bcd31a10829009036f2d468a420402245bcb51a12881008896f2d46842a0402215bcb51a1082900883440a2078007e4c4) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x10a9a1838a302b13a0baa92332a1908454bb2a19086cc609152eca86241b3181454bb2a18816ce603152ce6a842180122454b39aa090600485134eca68421800c244d3b29a090600305811421241182d40aa007e0e7) c1aZ)
 (c1aU 0x1008ac6ac492e4f0c6a90aec882c50a870264201530eca864211160254c3b2a1890445805350eca86421115024d43b2a189044540534f0c8a6241382824d3c32299084e0a05350eca86241382424d43b2a19084e090552f0c8a62413818254bc32299084e0605530eca862413814254c3b2a19084e0505241121090c8238007e186) (c1aN c1aZ
 (c1aU 0xec48ca064cae48c8e2cc6a82a686421841405110c20a0898468207e008) c1aZ))
 (c1aU 0x4a02f0d0c2ad0ea802a8e8c46ea68c866421530ec8a4602eb50254c3b229081bab4034f12c8a4620ea44253c4b229081ba71034f2d0a64820c54225bcc3192280b8a909512eca84602e918253dc3192280ba2309821240c10a8258407e106) (c1aN (c1aN c1aZ
 (c1aU 0x86ee0ca8c8e40b306e2c8a6468e2a4c6421805403111088c20a405c007e008) c1aZ)
 (c1aU 0x4c2b88822bb2bb20232934c1ba32b991a190854c3b2a19086318831536ca864038be2054c3b2a1900e2d803530eca8640353c20d4c3b229188624991512eca864218926254c3b2a1908626982f530c64a80388a605c3cb10a182e18903530ec64208b52220c53cb0a2811e065030f52c820a47818c0d4c3b2a1081d3c183409211104c20a4068407e1a7) (c1aN c1aZ
 (c1aU 0x1081a891b2b1328b1ab29a210a054b43811a8a7b2c03811409303084a2098869054007e029) c1aZ)))
 (c1aU 0x4086caf12ad0e926ea86c864d0630ea4ca8e2240172d0ea2046899e505cb438a811a26792172d0e20a46899e443c4db190a2827b901530ec6a84208e61054c3b29a108239821530eca864208e60454c3b2192881df441530ec684a2077d0854c3b1922881df411530ec864a209345054c3b1a128824d121530ec648a209344454c3b219288227103530eca648208f43054c3b1a920823d0a1530ec64a8208f4244d3c312a098240a4134f0ca48260902884d3c32a1098240a1152f0ca642805225054bc31a90a014892152f0c64a2805224454bc312a0981ea64152f0ca482607a98854bc32a10981ea611208c8250438007e345) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x38b2a3b28b1c2429b932c389a9c3b192010853cb41229885cf0894f2d048a26173c2153cb4122881dcf08372ed084a62173a225cbb42128985ce88572ed084a20773a20d4c3b2a1188704189530eca84261c106154c3b2a1081f04183811441300d00a2069007e127) c1aZ)
 (c1aU 0x3a028b43a340329a0c3a9c18aa2a3999091304dbb409a9025876116cf30842a616158054c3b29a108583411530ec8a64216048454c3b2a190857f20352f0c8a64215f44454bc32a190857b103530eca846215e24454bc32a10985126118410a0c82a0850438007e127) (c1aN c1aZ
 (c1aU 0x3132b84121b2c321230b9abb2289899054c3b2a19087687054cf162a0469e99c05d3c3109a28786503805421283110c40a089a007e068) c1aZ))
 (c1aU 0x4210eca033104a8e0a8ec8eca6b068866421730eca8604304cc25cc3b2a1900c13305730eca8642104cc0d4c3d9aa108495301314ec468a20f1c824c53b11a0a83c7205314ec46820af1c80d4bc311a2883bb10952f0c4682a0eec4154bc311a082bbb10352ed0468a20c942254bb411a0a832508552ed046820ac9420dcc3b29920843ac09730eca642810eb015cc3b29908243ac03750ec846a21199425d43b2118a8466505750ec84620b19940cc53b121a88352309314ec4862a0d48c14c53b121882b52303811420a409a069007e2c6) (c1aN (c1aN c1aZ
 (c1aU 0xeaca06e4c0ca862ec70eca6ac4e842624818092411110a0c8250438007e008) c1aZ)
 (c1aU 0x428318ca3ab2023290bb4338abc19290991a054bc32918a065d841350ec8624a18dc904d43b2190a860b20334f0c8264a1a64504d3c32118a8697103350ec8642a144c3054c3b12298869a641404c82a2091050838007e0e7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRRLRR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x2b1c3a03229cab232bbc0934c392990899204db4389a9026c151136d0e42680bb0d42545b3a189286b7501530ec86a2419950454bc321a90864b11152f0ca8642188440d4c3b21a9085b9091530eca84621b624454c3b2a0918698511841220c82a0860438007e127) c1aZ)
 (c1aU 0x100e6a8ca80e6d0690cec8e6b0ea32ca8624424170ed24a6802b5cc15d33c920a984d93014d30e6a8420b94815344b8aa1904d71054d12e4a86032fc40d33c49aa1082e10854f0d2a46802b5b414353ca10a984d8d0172d0ea68420b93015c34ba8a1904d690570d2ea486032fa40dbb44a9a1082e088570f4c2a8640b09414bc5328a1902c2305809440a2068219007e1c6) (c1aN c1aZ
 (c1aU 0x4ecac0ae208ce6a8f0ca8f0ca88624624152f0c64082bdeaa43d44b28a11878ea81803411240c0892058230407e048) c1aZ))
 (c1aU 0xeac8a0c68ed0e4868cae0a86c4a8f026442130f4ca86420cfc4254c3b1aa108300c09512eca68420c02823d434929a082ee488f14d2a46820bb8a2343d4aa11882b218988544122091070207e0c6) (c1aN (c1aN c1aZ
 (c1aU 0xaeca808ace510eca26e6ca508c28466421530cea84063cb1c24c3b510a1a8726701530eca80463cb1a44c3d3109a28726681405203111088c40a2098207e088) c1aZ)
 (c1aU 0x3ab3402a39aa018c3c9339ba9332a18921908543cb211a885e4e20f0d5284a62175380544bb121a885e4d40f14d248a6217534054bb41900aa556c0380941124112088438207e0a7) (c1aN c1aZ
 (c1aU 0xe02ca8e0ca686e422c8e84ec4862c64a18412030a0c82a1090850438007e009) c1aZ)))
 (c1aU 0x1008ec6a6ce8a524f06ca8b0ec8a27052c86a2420172cf064a20880e445cb3c190a8220390972cf06420a880e413c534aa1908257901530ec8a642063e0454c3b22918818f809530ec8a426063e014db3c19288220351136cf0642a0880d424db3c19082a2035050f4d2a8642095d404d43b22990818f411350ec8a462063d024d43b22909818f40552f0c86a4209544454bc321928825510952f0c8642a09544154c3b2a190823110334f0c8a2640912844d3c3229890244a0934f0c8a6420912814d43b22899023c911350ec8a62408f2424d43b22990823c90552f0c8a26409118454bc322989024460952f0c8a64209118154c3b22899023c511530ec8a62408f14254c3b22990823c5052410a0c8238007e3c5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x42a1828b8232b3a28bab122b8b109a11854c3b2a19086c108352f0ca80427aea40cd43b229009eba603a41520c0489048838007e067) c1aZ)
 (c1aU 0x2c8b3b2a404938b01b8b2c32a12ba3219190854b43992a0853b6036ed5264a8214e58054c3b229908537403512eca864214dc80dc3b4aa109853270970ed2a864214b1c1543b490aa1852870170f2ca824614c9a45c3cb2a118852c68550f2c428a614a1a05cc3b2a190851e603805111088c40a2098207e167) (c1aN c1aZ
 (c1aU 0xce8a0508e60ca8e6c30ac6f046c642a2481441211121088c8250438007e008) c1aZ))
 (c1aU 0x4ba8131a41232b8229b38cb1a23aa9b920899405cc3382190ac4fa21730ce04a26912e845cc33810a9a44ba0914d6e8642a111e8054bc310a9a043581152f0c426a810d6024dc33a0190ac4f641370ce40a26912d844dc33900a9a44b60950d6e6842a111d804d3c30929a043541134f0c246a810d50254bc31920a838921152f0c6428a0e248254bc32190a836120352f0c6482a0d0c2454bc3190a28343089350ec684a210c2844d43b1a2908430a09530ec864a210c18454c3b21a908430609104c8294052038007e2a6) (c1aN (c1aN c1aZ
 (c1aU 0xc202ec64ce0c4aca4e8f0a284a868621883409211104c20a4070207e008) c1aZ)
 (c1aU 0x311bb023398a33ac1b293bc11aa28990854c33aa188167d082f314c4a68037a140bd44b129a00de4482f134c46a8037a0c0bc54b11aa00de4283809421211140e4098407e0a7) c1aZ)))
 (c1aU 0xc2b00a64ce8c4b0725428ad02aceac8686421314eca864206dc844c53b2a11881b7209314eca842066c480cd43b2a19009a0b21350ec8a460266ac44d43b22990099ab0912cf66420a864ac0544bb229908178a11512ec8a46205e2825c4bb2a109817aa0570d2e68a02460a445c34b9a0289182909530ec8a6402681d054c3b2a118099a711530eca86402669c24c33d91882a192701152eca864205e184454bb2a1188178609172ec8a42605e98145b4ba1a80918251116d2e860a246094243d4b2a190814a3110f52ca84620528c243d4b2a108193e303314cea864204a8a44c533aa118812a289841421184c8207e345) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x28b2920228b14311abba8c21c31a138984b43d99082a6f4701172ec8a2407a0180d5bcb2a1098680505409221182c10a8494007e067) c1aZ)
 (c1aU 0x4a32982b0a3923b2aa39228b340b9a10998054c3b2a1900ceb085530eca864213ac20dd43b2a10984f4c85750eca842073d320dd4c39922884f0c81530eca86420fe30154c3b2a1900bf8c0352f0c8a64212122854bc32a109848088552f0ca8420720220cd43b2a11884844c1350ec8a2461201214d43b228901c80483941620a1050838007e1a6) (c1aN c1aZ
 (c1aU 0xc04e60ce8028cac4ae48c8a62a846621809405210c90a4052038207e008) c1aZ))
 (c1aU 0x2032b832a33a4299483a299cb40aab943189090543cb192a084211853750c2864a10c4604c3d31920a842f10530f4c64a2090b440d4bb41a10a833108552f0ca624810730154c3b1a290831e711530ec68a420c71c14c33d29a0903f4701152ec4628a0f498154c3b1a29083c45a1530ec68a420ef16454c3b1a29083a8585314ec8462a0e616044bd3118a2836a50512f4c462a08d3140cd343918a282e04852f14c2648a0dc8c14bb54091a282c4185811441220a8290807e266) (c1aN (c1aN c1aZ
 (c1aU 0x8eca08aea0d068ce90a8cf0eca626446421c03241120a1090848438007e008) c1aZ)
 (c1aU 0xea30c20ecaaec80c90f24ac866e490846642152f0c482a0795c40d4bc3021a8956308352f0c2864a194ab054bc31a10a8650a82f512c84a207922a05c4bb212881e44a03730ce80a42759a20cd43b01a892638603530ec64a8038d0c0d44b399288255a283805441210c2090858407e147) (c1aN c1aZ
 (c1aU 0xc02ac08ec6cea8ec848ea842a66421821441211105088c02a845a007e009) c1aZ)))
 (c1aU 0x43aa1b31aa13c3832a194992c43b0a91c2b090a054c3b2a190824f811530eca8462093e0254c3b2a109824f805350eca8642093d044d43b2a118824f409350eca8426093d0154c3b2a1908255091530eca846209542254c3b2a109825508534f0c8a2640932844d3c322989024ca0934f0c8a6420932814d43b2a099024c911350eca86240932424d43b2a190824c90552f0c8a26409318454bc322989024c60952f0c8a64209318154c3b2a099024c511530eca862409314254c3b2a190824c505241120c8238007e2a5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x2b0ab1031aa411bba89ba10a9920a304dbb41aa08170e483891541208e2090438007e027) c1aZ)
 (c1aU 0xb394a31280b1aa33c2a31239c29a189054c3b109a02dc380372f0c8a6421704a254bdc0190aa5bf281530ec286a416bc8154c33929a00d31083411140c08a2098470207e0a7) (c1aN c1aZ
 (c1aU 0xa8e6c0ca28a464eaac828e2442866c01921640a0888251048438007e008) c1aZ))
 (c1aU 0x32a01420bac32a0bac0b9222bc33a192990b184c53b2a19084ab211314eca846212ac824c53b2a10984ab205750eca864212cb045d43b2a11884b2c09750eca842612cb015d43b2a1081cacc0352d0ea68420fea4454b43a992083fa90952d0ea64280fea414d33c1aa1083fa49134cf06a4820fe9224d33c1a90a03fa485821441182a8070007e1a6) (c1aN (c1aN c1aZ
 (c1aU 0x4ec10c890ac40ce266aeec8a26a846214cf12a24609ddc20d4bb409902a72ec03350ce2640a9d4180cbc3519082a72c283841409211120b0888459007e088) c1aZ)
 (c1aU 0x8acee7048ca0ca89046cf0c328c6e62424a172d0e602a49a9e423544b9a90a06bf901530eca6842177e0254c3b1a92086b5109530eca86421aac40cd43b1a289057ca09350ec68a241582424d43b21a9086a2609421241090c8250438007e107) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRRLR : E19B.Tree :=
  c1aN c1aTRRLRL (c1aU 0x10e02a86c0a870ce28a64ce0c4690eca24f0a4260d6f5068420a3350835bd41920828cd410d6f5064280a3350235bd41908228cd404cf75068420a3348833dd41920828cd210cf75064280a3348233dd41908228cd204d0f360a64281e428343cd81a90a079090d0f36064a281e422343cd8190aa07908536f5068420a333084dbd41920828ccc1136f5064280a333024dbd41908228ccc052f75068420a332884bdd41920828cca112f75064280a332824bdd41908228cca0550f360a64281e228543cd81a90a07889150f36064a281e222543cd8190aa078884f4d720a64281e1483d35c81a90a078510f4d72064a281e1423d35c8190aa078504ed5720a64281e0c83b55c81a90a078310ed572064a281e0c23b55c8190aa0783059406c018207e404) c1aTRRLRR

set_option maxRecDepth 100000 in
private def c1aTRRL : E19B.Tree :=
  c1aN c1aTRRLL (c1aU 0xa070e4c90e0ca8642ce872a862d0830aece6d0a2416d30e0a86420fd105b4c3a8219083f4216d30ea806420fd045b4c3aa181083f4096d30ea864020fd015cb4382a19083f24172d0ea086420fc885cb43aa019083f21172d0ea860420fc825cb43aa190083f205730ce0a86420fc505cc33a8219083f121730cea806420fc445cc33aa181083f109730cea864020fc41534c382a19083ec414d30ea086420fb08534c3aa019083ec114d30ea860420fb02534c3aa190083ec0552d0e0a86420fa9054b43a8219083ea2152d0ea806420fa8454b43aa181083ea0952d0ea864020fa8154c3382a19083e941530cea086420fa4854c33aa019083e911530cea860420fa4254c33aa190083e90588278007e3c3) c1aTRRLR

set_option maxRecDepth 100000 in
private def c1aTRRRLL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xace4c6ea6cac4a02a8ce4708286482150ed284a0637ec215bc34922980dfa889811441308d04a2068207e047) c1aZ)
 (c1aU 0xca4c730ea8e26caa8250ca82e48ae6286401530ec6a842109b0254c3b1aa090426c05512eca6842109a82544bb29a090426a0550f2ca8642109a42543cb2a189042690588344122111078007e0c6) (c1aN c1aZ
 (c1aU 0x329382c3918132a33b0abb2189a209905cbd31a0902f7a903483211108c04a4052038407e028) c1aZ))
 (c1aU 0xeca830924ecacf30a842a870e6ca84a9042c64201530eca86420a5a8454c3b2a1188296a09530eca84260a5a8154c3b2a1081a96a0352f0c8a6420a5a4454bc322918829690952f0c8a4260a5a4154bc3229081a96903350eca86420a59844d43b2a1188296609350eca84260a59814d43b2a1081a9660334f0c8a6420a59444d3c322918829650934f0c8a4260a59414d3c3229081a96503c8124112038007e205) (c1aN (c1aN c1aZ
 (c1aU 0x8aceeca8ac530e82e86c86eb08ac246244201530ec486a21c698154c3b121a80f1a60352f0c84a621c694154bc3212980f1a503c81241120a1090838007e087) c1aZ)
 (c1aU 0xb23c231c23b429c3b29aa3909c13229189004c53b121a885d9209314ec4862a1764814c53b121882dcf202f350c8a46216e9823cd432290985ba604d730e468a216112235cc391a0a8584485881411140d02a2038007e0e7) (c1aN c1aZ
 (c1aU 0xc2ea42ac848cee4acace28ca08664261c01301090a2098868454007e008) c1aZ)))
 (c1aU 0x40e8cb0b00c86e0ca886330ed4eca650a8522642174ed086a4207fcc84d3c31a2900a0130934f0c68a042804c15cc350aa1901f130174f0c86a4207fca84d3b41a2900a0128934ed068a042804a15cc530aa1901f1281530ec84a6207a48254c3b2128981e9205530ec84a20676480d4bc321298817f10952f0c84a2605fc4154bb421298817f08952ed084a2605fc214d3b41a29081feb4174f0c86a402802c25d3c321a810a00b04f30d4a286407c2c04d3c31a29081feac174ed086a402802a25d3b421a810a00a84f314ca286407c2a05cc3b1229881e8a09730ec48a2607a2815cc3b1228819d8a0372f0c48a6205fa425cbc312289817e90572ed048a6205fa225cbb412289817e885370eca84620791824dc3b2a10981e4605530eca86420710c254c3b2a18901c4305530cea86420710a254c33aa18901c4285811440c2058207e485) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xcb0e82caeb0c8642ca6e6290846ec642840156d0e48620babd4855b43909a02eb950956d0e42608bae5415b4c3a298816fb501350ec842a6197d024d43b2109a865f40552f0c824a61be44254bc32091a86f9105530ec864a21a842254c3b2190a86a1085530eca64281b498254c3b2992086d2605530eca642818494254c3b299208612505841202c82a2091038007e1c7) c1aZ)
 (c1aU 0x33aa2a31abb120a3ab1914c1bb22c18b9188084c3d32a1900c2718530f4ca8642109c60dd4bb2a190850918130f4c6482a141c414c3d3192082d0710350ed28642a140c21543b4a19082d0308330f4c6248a13f1414c3d3189202cfc5032f14c2648a13f0c14bc53099202cfc3032ed506428a13e0614bb54190a02cf8183811441220e8090807e1a6) (c1aN c1aZ
 (c1aU 0xc608e20ca46eca8ea8c68eaa824642152ed0a86403dcc20d4bc311882a796903350ec6402a9e5980d4c3b190822f9e303821441211108c04ac05a007e088) c1aZ))
 (c1aU 0x2ecae0ca86c9264f0b3062f06ad2a90e48624136cf064820b10d444db3c190a02c4350936cf064208b10d4153cb4299082441501350ec68a420e6d044d43b1a128839b409350ec6842a0e6d0154bc321a90843f11152f0c864a210fc4254bc32190a843f10534f0ca82640fba844d3c32a18903eea0934f0ca86420fba814d43b2a09903f2911350eca86240fca424d43b2a19083f290552f0c642a80c098454bc31928a030260952f0c64a820c098154c3b190aa0306511530ec64a280c194254c3b192a083065058212030c0c8238007e2c6) (c1aN (c1aN c1aZ
 (c1aU 0x2a38123b2a8b2b123228b8b289199a004d3c32a10987528a1a4152108290861048438007e028) c1aZ)
 (c1aU 0x3a0b42ab382329ab0a440a933439299092184d43b1a90a0661205350ec8a426197c80cd3c31a892066110534f0c8a246197c40d4c3b1a10a8529085530eca864219718154bc32a118865c505841420c82a1090838007e0e7) (c1aN c1aZ
 (c1aU 0xc8ac0c468ace2eca6a8e2a4686421805409203110c40a2098869007e009) c1aZ))))
 (c1aU 0x42a0bc312a021ba8a2c3b102bb2193a9b19085d4c32a18108e50897530ca86402394215d4c32a19080e5082f52d0a68042392423d4b429a1008e4904f52d0a6842039240d3b4c1aa0108e46094ed306a84023918153b4c1aa1080e4602ed750864a203f8e23b5d42190a80fe384ed75086420a3f8e0d4c3b2a19080fc38152ed0a806423a0c454bb42a08190ea30952ed0a826043a8c154bb42a09900ea30372f0ca086423a0a85cbc328a0190ea28972f0ca286043a8a15cbc328a1900ea283370ec0a86423a0704dc3b0aa0190ea189370ec2a86043a8614dc3b0aa1900ea183a41520c9007e324) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x3131ab039aa01923a0b3922ba0a9908454bb2a18816c8603811441221182d08a8407e027) c1aZ)
 (c1aU 0xf068aca90c4e60ca8682d0eecb08ea4c422461530ec864a2137e0454c3b21a9084df809530ec68a42128d0454c3b1a12884a3409530eca864213842454c3b2a11884e1089530eca862413728454c3b2a09904dca0952f0c8a6240e224454bc3228990388909350ec8a4261269844d43b22891849a609241120c8250438007e186) (c1aN c1aZ
 (c1aU 0xb42ba93b32a3a398c3b2a291ba2190990054bc32a1908795103821441210c8290450838007e028) c1aZ))
 (c1aU 0xc0f02a80ea68c8caee4307268c308c6504624a1530ec8a4620e649054c3b2a1188399221530eca84620e5c80d4c3b1a9208395141530eca64820e544854c3b2a1188393103530ec8a4620c2c3054c3b2a118830b0a1530ec62a840e429054c3b09aa10390a2152f0c428a60e3a5054bc309229838e921350ec628a40e31904d43b09a29038c621811408c8250438007e1c6) (c1aN (c1aN c1aZ
 (c1aU 0xe02acc8ea0ca68704e22c8e8c4e486264a1530ec86a241ce50454c3b229908737111530eca86421cd28454c3b2298907206118412030a0c8290850438007e088) c1aZ)
 (c1aU 0x402a3033a288293243b2a23b1b9c2289919084d43b20929861f882f734c206a498762054c3b2a0109e1b803530cea8402754c20d4c3b18128a618903730ce60824b52a20c5d3b2a099061060316f2c2840a782140cdc338210a9d46483409205110c20a403a007e127) (c1aN c1aZ
 (c1aU 0xca80ca88e6ce6a868c2e8ec66204244a1811441301088a8292060458007e009) c1aZ)))
 (c1aU 0x2328bbb212a8213c023b09ac0a343b291909854c3b229188187809530ec8a426061e0154c3b229081987802f14d2680a424cc223c5349a0128933084f14d268042a4cc20dd44b2182909329097512c8604a24ca415d44b21810a932903174ce8a46206198245d33a29098186605174ce8a420661980d5bcb1a029093250956f2c6804a24c94155bcb1a010a9325030f6d2860a424c8a243db4a181289322850f6d286042a4c8a0d5c3b22918825e189570ec8a42609786155c3b229081a5e183421310c90a4007e2a5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x328bb832a01abb411b22aa43142399a1090854bc31a8a0164510352d0e084a275ac20dcc3b29a081644a03730ce80a4275aa20cdc3b01a092eda60356f0c60284bb6940cdc3b2a1098700483805441210c2090838407e0e7) c1aZ)
 (c1aU 0x8e0a6d0a4d0e0ca870ec46ae2c6cea2426481530ec6a4281586014d43b1a892056140552f0c8a42615bc4154bc322990856d103350eca846215728154c3b2a190855c6052410a0c8291050838007e0c7) (c1aN c1aZ
 (c1aU 0x460a48068cc2aa48c8c6aca82264152ed0826a41da2214d3c30a1a90768505821441211182c08b406a007e048) c1aZ))
 (c1aU 0xe6ce0ca862ca902ae4cec2a8a48ce24846150f2ca8462109c42543cb2a1098427105530ec6a8420f630254c3b1aa0903d8c05512eca68420f6282544bb29a0903d8a0588344122091078007e0c6) (c1aN (c1aN c1aZ
 (c1aU 0x2ca0c86ec8eaf04832a2ce4ec8468a2461530ec8a6421dbc904d3c309aa10746a4152f0c2a6841d6a5054bc30a2990728641809421103090c8250438007e088) c1aZ)
 (c1aU 0xacca60e86ca8eca4ca708a6f0282644214f0d2a64281a44215433ca9908267d082f530c64a8037b180bd44b211a80df6502f350c64a803780a0bcc53211a80de2183809421241110cc0b0407e0c7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRRRLR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xcae06b0c20d0908d2a64ea8704eac8624421530cea8240781420cd43b11a2885eab41350ec46a8217b2c0bcc352029896aab01530eca86421a32b054c3b2a190868aa89530eca864219eaa0bcc5320190ae6aa81512ec40628b91280d4bc31009a2e5690352ed002648b58a20c54bb0811a2ed06032f50c20468ba50c0cc5339900a2da8283821441211108c045a007e1c7) c1aZ)
 (c1aU 0xd086e06ae8c8c4eb0a2c68eca4ea48422601530ec8a206513c2254c3b22898144f085530ec8a264113c20d4c3b2a19084b0c09530eca862412c30154c3b2a18814b0c0352f0ca8642124a4254bc32a189049290552f0ca8620524a40cd43b2a19084a8609350eca862412a1814d43b2a18814a8603a415208904c038007e186) (c1aN c1aZ
 (c1aU 0x3b2a8323b3aa023290cc1bc3229891a1908544bb2a1009f8c991530ec8a0427e3262454bb10aa1878a981805409211102c20a4068207e068) c1aZ))
 (c1aU 0x3a8b020c3b2c2993833a9abb1a1cd3211a110854c3b2a1180b45185530eca84620d1460dd4b3a18290b4118150f2c6482a0cdc41543cb192082b3710350ed2a84260ccc21543b4aa1081b33083512eca68420c9328544bb21a900b1ec85512ec86a420c7b20bb54c1900aa302c81530eca62480be30154c3b2989022f8c03530ec6a8420c92b054c3b1a2900b1ea85530ec68a420c7aa0bd34c1180aa302a81512ec6a2480be281544bb1a89022f8a0350ed2a82640b3a21543b4aa09812ce88352cf0462a80b792154b3c118a822de4834d2f0642a80b78a1534bc190a822de2832ed506428a0aa8614bb54190a02aaa18381144122090871007e366) (c1aN (c1aN c1aZ
 (c1aU 0x2ae0c4a0a86ecac48e486a8c846c26216f30c8a4621caa80dbc4b2a118872a903805483241120c0889038407e048) c1aZ)
 (c1aU 0x40b032a32194c38b992c01ab38a4b29aa10904c3b5190a02e0308352ed06402a94db00d4bc32192885f46a152f0ca84621799a254bc32192885e468330d4e84062b771a054c3398902a5a0603530ec684a217d17054c3b2291885e6589530ec684a2179160cc53392018addc58152d0e2640a968140c4bb51900a2d644832f0d462048b538a0cbb45098122d4e183809411241120b1088407e1e7) (c1aN c1aZ
 (c1aU 0x48c4a6ace0c82ae48eca2ac686241411205103088c40a2098468207e009) c1aZ)))
 (c1aU 0x2182c3b2c3b21cb830c9a442b1a3b291a49289108544bb11aa081d9209512ec46a28076481544bb11a8821d920352f0c486a2086c4254bc31218a821b10552f0c48620a86c40d4bb4121a8821b08952ed04862a086c2154bb4121882a1b083730cea6804257b425cc33a9a10095ed05730cea6842057b40bc4b5082a19248d01730eca6804257b225cc3b29a10095ec85730eca6842057b20bc4d3082a19248c81750ec648a2091b025d43b1920a8246c05750ec64820a91b00dbc4b211a8813a9096f12c8462a04ea415bc4b21188293a9036f0d2846a204ea225bc34a118a813a8856f0d284620a4ea20cd43b192a081ce609350ec64a280739814d43b1928821ce603750eca46820841425d43b2918a0210505750eca4620884140dd433a91a08210489750cea46280841215d433a91882210483811420a403a007e465) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x4c1083a8b032a28c123baa312139aa1b11884d343a11a886ad10934d0e8462a1ab4414d343a11882ead10374cf0486a21ab2225d33c1218a86ac88574cf048620bab220cdc3b2a11886fa609370eca84261be9814dc3b2a1081efa603811421280c40b0059007e127) c1aZ)
 (c1aU 0x8d0aca8084af0d30ca26e6ecaea8c2466421530ec8a64214d480d4c33aa109853070930ed424a681499c054c3b2a091853069130f4c246a81499a045cbb02990a520603405111088c20a4098207e0c7) (c1aN c1aZ
 (c1aU 0xc2aca8eb0ec2ace88e46c30e8a468404261730ce268a41e92215cc3389a2817a4883350ec4a2861d79414d43b128a01f5e503809411241180c20b1068007e088) c1aZ))
 (c1aU 0x32bc012b49a041b2c892313baa1c3a2b0a190854bb42190a845708552ed086420b15c20bcd43129a083cee20f152c486a20f33813c54b121a80bcce030ed5286a0430fb803cc53291a083ced40f134c846a20f33413c4d3211a80bccd030f4d268a0430fb40454bb291a083cacc114f2c4a6820f2b2843d4b2192883b0c850f52c864a02ec320c3d4b2a1810b9ec81530ec64a820e030154c3b192a00b80c03512ec86a4210a281544bb21a900c28a0350f2c68a4210a241543cb1a2900c28903530eca84620cba2154c3b2a1180b2e883152eca468210b181454bb291a00c2c60314f2c4a68210b141453cb129a00c2c503350eca86420cc9214d43b2a1900b3248381140924112038807e3a6) (c1aN (c1aN c1aZ
 (c1aU 0x2aed04ad0ca8eeca912e826c6a886426401530eca86421d6c80d4bc32a1908739103821441090c82a0460838007e048) c1aZ)
 (c1aU 0x202bb422bb23a8420abab119b3a091990854c3b292098679105841411220c08a8458207e027) (c1aN c1aZ
 (c1aU 0x2ea4aec8eca886aca6a482ec6c8244201c81209120a1094060450238007e009) c1aZ))))
 (c1aU 0xe0c2a6e4b0c0aec4886caf0d5302a530285486421530eca862406ac6254c3b2a19081ab185530eca864206a460dd4bb2a19081a718130f4ca86420694424c3d32a18901a510530f4ca8620468c40cc3b52a19081a508930ed4a86240694214c3b52a18811a3083512ec6a82045926854c3b1a2881164991530ec6a820456a6254c3b1aa00915a984d530e6a842053a6054c3b1aa108126909530ec6a824049a4154c339aa108126889530ce6a824049a21454bb29a0811645c1350ec86a204591644d43b29a08115a589350eca6802456961534c3a9a10814e581350eca68420499424d43b29a090126505350cea68420499224d433a9a090126485134eca86204590f04c53b2298811643a1314eca86204568e24c53b2a180915a38552d0ea86420538e04c53b2a1908126309314eca86240498c14c533aa1908126289314cea86240498a154c3b2a1908142189530eca862405086154c3b2a1881138183841421210e0207e505) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x10a0ce68e0c6a886ac8b0f0284a8ec44224c61530eca864219850454c3b1a28906ef111530ec8a6421b7c40d4c3b1a2908527091530eca84621a628454c3b2a1188636911841220c8260850438007e0c7) c1aZ)
 (c1aU 0xac2c0ea240c2e6aae4648ae6ce8648821536eca8064304a825c53b218829404a05714ec86204b01280dd4349a00a932a885750d268024acaa20cd5b3aa1810c12611174ce8602a50118145d33a18092c046035712c6820a4ca94155c4b1a0812b2a503911489240c203a007e146) (c1aN c1aZ
 (c1aU 0xac60cb0808ca304ce68ec4ce86468224a1530ec8a6421dc4304d3c30aa19079ca4152f0c2a6841e2a504d3c309aa1079a641809421203110c8250438007e088) c1aZ))
 (c1aU 0x48b0cf20a8c0eca88aeeca6308d046266421512eca86421035424bdc50091a2c0b501530ec64a8210250254c3b192028c07405712ec86a421014685cc3b229890403189356f002468b0046053c4b211a80b151094f12ca46208c9c40d3c34a12980b1d0894f0d284a260c8c215c3b49a128834688934f0ca46802bd142543b4a92180ad6189811240c20b0468207e1c6) (c1aN (c1aN c1aZ
 (c1aU 0xc0e2aa8f04c70a8ca2248f08ca68642640152f0ca64281cf6014d3c329892073d405530eca86241cea414d43b2a099073a5052031210c0c82a1060838007e088) c1aZ)
 (c1aU 0xf0082acd0a80ca68824f02ec8e84c646264a1530ec86a2419350454c3b22990864b111530ec8a642192440d4c3b21a908561091530eca864218ea8454c3b2a1908636611841220c8290850438007e0c7) (c1aN c1aZ
 (c1aU 0xc4c6046c8e6c4aa28c28a6a48218054412091a0c20ac091070207e009) c1aZ)))
 (c1aU 0x4381b29281c0bb02a1c33b3921c91c243392a090854c3b2a1188247209530eca8426091c8154c3b2a1081a4720352f0ca8462091c4254bc32a109824710552f0ca8420691c40d4bb42a118824708952ed0a8426091c2154bb42a1081a47083730eca48620892825cc3b292098224a05730eca4820689280dcbc329218822490972f0ca48260892415cbc3292081a2490372ed0a48620892225cbb429209822488572ed0a4820689220cdc3b12a188224609370ec4a8260891814dc3b12a081a2460336f0c4a8620891424dbc312a09822450536f0c4a820689140cdbb412a18822448936ed04a8260891214dbb412a081a24483841420c1039007e365) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xe2ae4ac6a60ace4a2f0c4c2e6482881530ec420a87c38e043dd32a1809596302f16d4a68421658a24c35d1aa090596185883509240e0492049007e087) c1aZ)
 (c1aU 0x28c013b02133aa328babb0bb2921909985343c8aa18159f08370d2ea2860567a40d4c3b290a01d7660370f4c28a40747140cbc3520a901d1c283809441304c84a2019007e0a7) (c1aN c1aZ
 (c1aU 0xc0ea80c680e6a8c42eae6c4aec64622a481821241110c82a0850438007e008) c1aZ))
 (c1aU 0x62d0ea924ae90c6cac2eb0c850eb0468428601750ce6a204910e885d43398a012c49a11750ce62084b1268235d439a90a04aba0174d0ea6204910e505d34389a012c4991174d0e26084b1264235c53a990a04ab901350ec6482a0e36044d43b190a2838d809350ec4286a127c844d43b109a2849f209350ec8642a123480cd3c30921a849f11134f0c2468a127c424d3c31a10a848d103350ec6482a0fb4244d43b190a283ed08952f0c684a2107a8454bc31a290841ea09530ec864a2107a4454c3b21a90841e909404c8264052038007e2c6) (c1aN (c1aN c1aZ
 (c1aU 0x2b3823a82b132b9a322c23898a1199084d433992280f75083809411241120c0499070207e028) c1aZ)
 (c1aU 0x28c3b232b2c3a11ba18c34193abb2190920055bb40992826a960956ed004268ba9d815b44ba921886a560156cf026a409aa54455b3c0118a2ea75056d30ea46821a954054c3b1a90a0529405530ec6a4281a8c8154c3b2299086a120352f0c6a2481a8c4154bc32291886a110352f0ca846215e18154c3b2a19085785058410a0c82a1090838007e1a7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRRRL : E19B.Tree :=
  c1aN c1aTRRRLL (c1aU 0x2b0ec7294860b30ed20c2870e6aec8eca47048a4421350cea826402fe444d433aa18900bf909350cea864202fe4145cb5092a180d5901350eca826402fe244d43b2a18900bf889350eca864202fe2145cd3092a180d5881730ec8a64202be045cc3b2291880af809730ec8a42602be015cc3b22908189b803530cea826402fd4454c33aa18900bf509530cea864202fd415c4b5092a180d5501530eca826402fd2454c3b2a18900bf489530eca864202fd215c4d3092a180d5481370ec8a64202bd044dc3b2291880af409370ec8a42602bd014dc3b22908189b4030f34c86a4201744443cd321928805d1090f34c8642a01744143cb521a90805d0910f2d4864a201742243cb52190a805d085734ec8a642020a845cd3b229188082a09734ec8a426020a815d3cb1aa1080a891174f2c6a48202a2425d3cb1a90a00a890574ed26a84202a2245d3b49a92080a888974ed26a42802a2214dd3b229908082611374ec8a4620209824dd3b22909808260556f2c6a84202a14455bcb1a92080a850956f2c6a42802a14155bb49aa1080a849156ed26a48202a12255bb49a90a00a8485240c2038207e604) c1aTRRRLR

set_option maxRecDepth 100000 in
private def c1aTRRRRL : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x4031ab283122bc3a4a8b1aa41bc1b2a0919085cbc32a11886d52a156f2c8a2461b64a054c3b129a086d1203530ec6842a1709c1543b4a128986a2701530ec6842a18a1a454c3b1a10a865068530f4c84a261981a055c3b180a92610603805441110c20a0898207e127) c1aZ)
 (c1aU 0xa8c2530eea86cd0e866a30e82ace64a862440152f0ca8642118e1054bc322990846382152f0c86a42118e0455bb429908232964156ed06a4208ca58855bb419288232961150f6c4206a932d804d3c32a189047744134f0c8a62411dd084d3c321a890477411530eca864213149054c3b2299084c5221530ec86a421314844d3c32a18904c10c134f0c8a6241304284d3c321a8904c1091350ec4a82610aa504d43b29209842a921350eca842610aa4454c3b12a188358641530eca48620d618854c3b2a1188358611102c82a0850438007e2c6) (c1aN c1aZ
 (c1aU 0xc4eb088ac6e6af06ae2ca870ca26248401530eca84621e0e084d3c32a0918785421350ec8a2641ccc2854c3b289a10788921241102c82a1060850438007e088) c1aZ))
 (c1aU 0x3a00ab431aa3c021b2c38c9930c23933a11892855c33a18902b0f641570ce68240ac3d884d343909aa030d601530ec6a4820c2d1054c3b29920830b421530ec6a4820c249054c3b299208309221530eca84620c1c80d4c3b1a9208305141530eca64820c144854c3b2a1188303103530ec46a820b529054c3b192a082d4a21530ec46a820bca5054c3b192a082f2921530ec62a840a919054c3b09aa102a4621811088c8250438007e226) (c1aN (c1aN c1aZ
 (c1aU 0x2eace40ca40a2c8ea4ceca284628661409283120d02a108c060407e008) c1aZ)
 (c1aU 0x12b4382a3313a29b283b2a20c3989a11884d5bc1810aa5ef18150f2c48a2077b440d4bb41a90a05e3085841411220a8290870407e067) (c1aN c1aZ
 (c1aU 0xd0e08ca6af08ec62b0a6c88e2c64682a241841421211109084c0278007e008) c1aZ)))
 (c1aU 0xa43b2bb29a4439922b48b122a141cbb299118804db439a10829f752136d0e64820a7dd444db43990a029f750936d0e64208a7dd41544b3a9908222b501350ec8a6420545084d43b21a908151411350ec864a20545024d43b2190a815140552f0c8a64208a44854bc321a90822911152f0c864a208a44254bc32190a8229105530ec8a64206342854c3b21a90818d091530ec864a206342254c3b2190a818d08534f0ca286407ba884d3c32a09901eea1134f0ca862407ba824d3c32a19081eea05350eca28640742484d43b2a09901d0911350eca86240742424d43b2a19081d090552f0c42a8608818854bc3128a1822061152f0c4a82608818254bc312a188220605530ec42a8608494854c3b128a18212511530ec4a82608494254c3b12a188212505841202c8238007e425) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x2b9b432bb0420a82a341a4399491a3210990854c33aa190867670550ed242a861bf1c054c3b2a190867668550f2c42a861bf1a0454bb192a086f6603805409210c20a4098207e0a7) c1aZ)
 (c1aU 0x14328bb2c0b9ac399332a24bc18b89932a1908054c3b1aa108509109530ec6a82414244154c3b1aa081509103730eca68421422425cc3b29a090508905730eca6820542240cdc3b2a1908508509370eca86241421414dc3b2a1881508503c81240a2061038007e126) (c1aN c1aZ
 (c1aU 0xea0ca8e08d0a47042c82ce2cf06286464a1c03209111084a2094038007e008) c1aZ))
 (c1aU 0x20ec486cec702a0c4a8b0ec870864ea86421530eca860431546254c3b2a1900c55185530eca8642115460dd4c3aa0190c53181530eca84620f3c4254c3b2a10983cf105530eca84206f3c40d44b3a291883cf089512ce8a4260f3c21544b3a29081bcf083152eca8642105182454bb2a1890414605152eca8620505180c54b39a2908324489152ce68a240c9121454b39a2881324483134ec86a420c90c244d3b21a890324305134ec86a204c90c0d4c3b2a1908320189530eca86240c806154c3b2a1881320183811421240d40aa007e2c6) (c1aN (c1aN c1aZ
 (c1aU 0x8a0a8ec4e0ca86c2b0ec2a306e4246c6481c03211109084a4052038007e008) c1aZ)
 (c1aU 0xcb0c8e4a08eac6ca48e4f0a32ace4642826152f0ca824619cc4154c3b2a190867110334f0ca4862175a814d43b1922885de90552f0c4a86217598154c3b11a2885de505841421209090c8238007e0c7) (c1aN c1aZ
 (c1aU 0xca08ac0ae8c48ee6c26c84e4628264a1841411221102c82a0850438007e009) c1aZ))))
 (c1aU 0x2f0ca928cb0e40a926c6b30ec02730848eca642410f34ca8624052ca243cd32a190814b28552f6ca82640524a04c53b2a1188147209314eca8426051c814c53b2a10819452030f52ca8624052c6243d4b2a190814b185536eca82640524604c3d32a118814710930f4ca8426051c414c3d32a108194510330ed4864a2050c224c3b52190a81430852f70c48a620502824bdc3122898140a052f16c48a620502424bc5b122898140904f370c84a620501823cdc3212898140604f316c84a620501423cc5b2128981405050f52ca84620458a243d4b2a10981162850f34ca846204586243cd32a1098116185841420c8231007e345) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x290ecad0ea68c91082ea84cee6ca44624601530eca4286197d0254c3b2909a065f40552f0c824a61b7c4254bc32091a86df105530ec864a214942254c3b2190a8525085530eca64281a5a8254c3b299208696a05530eca6428182a4254c3b29920860a905841202c8262051038007e147) c1aZ)
 (c1aU 0x6108ca0c86aee0ca868c63030ec90e2862444a134d0e48a620bac424d3439228982eb10552cf04a8620bac2254b3c12a0982eb085750ce84a620baa825d433a128982eaa0572ed0a48620baa225cbb42920982ea885570ec8a4620ba98255c3b2290982ea60536f0ca84620ba9424dbc32a10982ea505c0324092049038007e186) (c1aN c1aZ
 (c1aU 0x8c2b0f0a0ca84e2c2c6f0870e4642846a1350ec8a4261e6480cd3c3229098779103841420c82a1090860438007e048) c1aZ))
 (c1aU 0xca20b0c4e6e8b0c6a84ce46d086ea84622152f0c864a20e144254bc32190a8385105712ec4a6820f02825c4bb1298a03c0a05712ec4a6208efa80dc3cb1229883bc90970f2c48a260ef2415c3cb12a081bba90372ed04a6820c5a225cbb41298a0316885714eca64820ee1825c53b2990a03b860574f0c864a20ed9425d3c32190a83b6505811483240c2039007e1c6) (c1aN (c1aN c1aZ
 (c1aU 0x2a430bbb2a1bb2228b28b421ba990911804d3c322899073b1032410a0c8291060450838007e028) c1aZ)
 (c1aU 0x1b4303aa1a3b191942bab1ba4c3b08aa11084c3b5190a02e3308352ed00642a955300d3cb41810aa554a034ed306402a955240cc3b5099022d524832f0d462408b548a0cbb45190822d5218380944122111088470407e0e7) (c1aN c1aZ
 (c1aU 0x4d04a2ce8cea6ad04ce6a62886241811409203104c40a2098871007e009) c1aZ)))
 (c1aU 0x2a1b3833a0a9c123b29943a32a0cc18a31098054c3b2a0990271091530eca862409c42254c3b2a190827108572ed068a420a0b245cbb41a1288282c8972ed06842a0a0b21534bdaa190827ec8134f0c8a420664b044d3c3228901992c0934f0c8a204664b0154c3b2a1881274a11530eca826049d28254c3b2a0819274a0552f0c8a42069aa2854bc32a1081a6689152f0ca8240699a2254bc32a0811a6688534f0ca84206821304d3c322988120249134f0c8a2604809224d3c322881920248594162050238007e2a5) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x182c313bc322bb2a19aa31b0aa11bb0a0910054c3b2990a06ed80534f0c6a2481bb50154c3b2a109870708552f0c8a426191a414d43b2a0918646605241120c82a1050838007e0a7) c1aZ)
 (c1aU 0xce2b10e4a0ca8a92502e082c72ac6e8642641530eca8642167cc0dd3b4aa19085a3301152ec8a602568480d43cb2a01895a1103530eca86241620e44d3c3228990588389530ec42a861608e043d4b2a1081d3e303811409084c82a4052007e107) (c1aN c1aZ
 (c1aU 0xc8ea8eacec708ac84ae2c904a642626401530ec8a6421e750454c3b1a2908745091530eca84621e424454c3b2a1908782611821241102c82a0850438007e088) c1aZ))
 (c1aU 0x23b2c1bb0240a82a41b32a49b92c31a11099084c53b192a0849d205314ec64a8211c4414c533992a08471085530cea86420e934143d34aa190849ad01530eca86420e932143d4b2a190849ac81750ec64a821263015d43b192a00c96c03750eca48260daa415d433a9209836a885570ec4a2860da94155c33928a1836a485821440a0861038207e1a6) (c1aN (c1aN c1aZ
 (c1aU 0xe3080e6ac08cad042ea2c904eca46a82461530ec68a421dc45054c3b12a188746a41530ec26a841ce25054c3b12a1887286418094112030a0c8250438007e088) c1aZ)
 (c1aU 0x2bb0b00c2ab23bb2a218c4d14391b21199085cc3b2a1188687191712ec8a6421a1c625cc3b229188677183752ec468a0398c6054c3b11a280e57103530ce468a036c420d4c3b11aa086869c1512ec648a21a1a6854c3b11a288676983152ec8a460398a605cc3b229180e56903730ce8a46036c220d4c3b121a80e92503512ec84a603a48c0d4c3b2a1900d70183805441220c10a0868407e1e7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRRRRR : E19B.Tree :=
 (c1aN (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x2b02b13a402b12392b43389baa18a1918854c3b192a00ec6b11530ec648a21b22c134c3d9a90826b8b01712eca28461a22815cc3b10a298654905730ec428a078aa40dcc3390a2985c8885370ec482a61b514154c3b1229886143058094112411a0c2068207e127) c1aZ)
 (c1aU 0x10e068acc872a4e0ca86e4a902d0ea8ed024246172d0e46a029206445cb4391828a481908d52f08a426138e4054c3b219288309811530ec86a420c260254c3b1aa1083f5411530ec6a4820fd50254c3b1aa1084e1111530ec6a48213844254c3b2a19084d1103530ec8a46213628454c3b2299084d8a09530ec8a6240b324454c3b2289902cc909530ec8a46211b98454c3b22990846e6092210c0c8250438007e206) (c1aN c1aZ
 (c1aU 0x390118bb400ab30aa32bbab229a0a118545bb18aa10792a03805441211182c2068430807e028) c1aZ))
 (c1aU 0x102f2a86c6eca4eca86eca6ad0286925042840152f0c42a860d3e0454bc310a29834f80952f0c4286a0d3e014d3c3092a1834f41134f0c248a60d3d024d3c30921a834f405530ec86a420d848454c3b219288361209530ec8642a0d848154bc321a9082bf09152f0c864a20afc2254bc32190a82bf085350ec462a80d62444d43b11a8a0358909350ec46a820d624154c3b190aa0358511530ec64a280d614254c3b192a08358505102c82a4062038007e246) (c1aN (c1aN c1aZ
 (c1aU 0xbab43022bc03a9a3b2c2b8b241a11918903d4db10aa18731881405209102c20a4068219007e028) c1aZ)
 (c1aU 0x40b92c200bab03139aa3b11c30a21299885343caa109853a885350ec6284a16d1814d3c309a1285b45052f4d06284a1678a14bb5409a12859e185809483241120c10b0207e0a7) (c1aN c1aZ
 (c1aU 0xca8aecc8a6e4ea70c2ac5084286264018212111030c0c8290850438007e009) c1aZ)))
 (c1aU 0x3b041a8ca03aa1b2b1a40cc23920ab4133aa109184dc33a9900a265641370ce6a4028995884dc3399280a26561156d0e6428a098d8054c3b12a18814d441530eca486205350854c3b2a118814d411530ec4a86208e49054c3b292188239221530eca846208e48454c3b2a1908213203530ec4a862090c5054c3b292188243121530eca8462090c4454c3b2a1908221103530ec4a86204743054c3b29218811d0a1530eca84620474244d3c312a0981bca4134f0ca482606f2884d3c32a10981bca11350ec4a82605da504d43b292098176921350eca842605da444d43b2990a01c6641350ec6a4280719884d43b1928a01c6611808c8250438007e365) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xb9028b819323a8a132ab21b29a10854bb412a1886cf08952ed04a8261b3c2154bb412a081ecf08372f0ca48621b3a425cbc32920986ce90572f0ca48207b3a40cdc3b2a11886ce609370eca84261b39814dc3b2a1081ece603811421340c40aa059007e127) c1aZ)
 (c1aU 0x2b24383b24082143b2a2b99bab2c32091990854c3b2a1900d57803530eca8640354c80dcbc3281209d4a90372ed0a0842752a20cdc3b02190ad2060336f0c8a420750140cdbb4228901d40483405111088c20a403a007e0e7) (c1aN c1aZ
 (c1aU 0xc2a0ca882c6e630e4ce8c6ca8e4608442a16f30ca42861e92815bcc3290a01fa4a034f2d0684a21d20a153cb41a1280f48283841481209110c2098870007e088) c1aZ))
 (c1aU 0x323cc2893a1b2a3b428c399ab0c121ab1891005cb3c29810a30f94172cf06a0428c3e483dc53109aa047b901530eca26480e461054c3b0a9920391821350ec8624a11cc904d43b1a0928473221350ec8624a118c80cd3c321892847914134f0c6824a11e4484d3c321892847710334f0c8624a0b54304d3c31a09282d50a1530ec6a8420f525054c3b29a1083d492152f0c6a48210799054bc329920841e621404c82a1050838007e226) (c1aN (c1aN c1aZ
 (c1aU 0x22b828b01b11b3a8b392b930909a1aa04d43b2a18907608c1530eca86241d9a2454c3b2a1908742611a21541082c089044a038007e068) c1aZ)
 (c1aU 0xe0c6a0ca26aec80cea848ac6c8e84246214f12c8642a19ec4153c4b219082e8d103530ce6a42817842154bc32918a0650c05152ec6248a1a118143cd3118a2864e305841411220a829085c007e0c7) c1aZ)))
 (c1aU 0xac84ee08ca6a2ceca4631062e4c4e6ca26481530ec86a42062c8454c3b21928818b209530ec8642a062c8154bc321a90818b11152f0c864a2062c4254bc32190a818b105730ec68a42062a845cc3b1a128818aa09730ec6842a062a815cbc31a290818a91172f0c684a2062a425cbc31a10a818a905883440c2078007e185) (c1aN (c1aN (c1aN (c1aN c1aZ
 (c1aU 0xac104e60a8e0e4a8e2ca8e4c8a62864261512ec48a6219d48144d3b0a298168320352f0c48a621a044154c3b12298858b08572f0c62a841852414dc3b21289863c605841408c10a8858232007e0c7) c1aZ)
 (c1aU 0xc6502aeae8252c50ce68e4b0a2ed0ca86086240ed350a642093bc903b4d41a90824ef220ed35064a2093bc843b4d4190a824ef20972d50a642093bb105cb541a90824eec2172d5064a2093bb045cb54190a824eec09881500b0068418207e106) (c1aN c1aZ
 (c1aU 0xaec6e0a826086caeca864eac8c2464218054212111090c0e4098207e008) c1aZ))
 (c1aU 0x83b2832c389832a4229b1bd2a4932413a1910854c3b21298843b189530ec84a6030dc6154c3b212988437183752ec402a870cc6054bc32a109842d10552f0ca842070b440d4bb42a109833708552ed0a84206cdc20d4c3b2a1908414b41350ce8a642101ac14d433a29900c06b02f2d1480a264fbac0544bb20a9183dca05512ec82a406f7280cd43b1a29083be9c1350eca86420f1a644d43b29a100baa985350eca68420eaa60bcd431810aa39298172f0c824a60dd2415cbc3209281b7490372ed0824a60be2215cbb4209281af888334f0c286a41069414d3c30a1a8141a503530ec624a80f40c154c3b1892823d030352d0e426a80b886154b43909a822e2183821441210c086a007e3a6) (c1aN (c1aN c1aZ
 (c1aU 0xe8cb00ea80ca866c8aa306c86ac624244e1512ec46a821d354054bc32a190874b1038212110c0c8290860438007e048) c1aZ)
 (c1aU 0x30bb0421932c11b9242a2b9b192cc2a190884c3b5190a02e5b08352ed00642a959b00d3cb41810aa566a034ed306402a959a40cc3b509902a5644832f0d46240a9590a0cbb4519082a56418380944122111088470807e0e7) (c1aN c1aZ
 (c1aU 0x8ce46e0e48c4a82c6eac26aa84261841403110c20a0898269030407e009) c1aZ)))
 (c1aU 0x30ba02a1382329ba930ab98b3b299190a05d43b2a1810a83089750eca86402a0c215d43b2a1908283083350cea68042a0a424d433a9a100a82905350cea68420a0a40d4b439aa010a8260952d0e6a8402a098154b439aa108282603a41520c9038007e125) (c1aN (c1aN (c1aN c1aZ
 (c1aU 0x10ae6ce0ca86a2ce8f0b0ca48508ce28424261530eca86421a7e20bdd4b2a190871b881530eca86403c6600d4c33aa0811f1308352f0c08246bc5a40dcc33881922f10883409211104c20a4078007e0c7) c1aZ)
 (c1aU 0x3ac2033a293832a1b0ac0bb2ca9c09091992054c3b2a190859d08552f0ca284616ca4154bc322918851a885350ec2a48616c9814d43b2a190851a485c03211108a4052038007e0a7) (c1aN c1aZ
 (c1aU 0x6eb0caea6d08482cae68ce84ac84226401811221140c82a0490838007e008) c1aZ))
 (c1aU 0x13a983a3283293a9ba22b0ab920a19084d4339a8a10451209350ce6a2481144814d33c1a8a014b6c0934cf06a20852db0154b43a1810acbac0350cf26a0843012225433c9a8120c0488536d0e682a41041424db439a0928410505821441182b4069007e126) (c1aN (c1aN c1aZ
 (c1aU 0xc4104aac8e6e82c8b0cf04882a6624152ed0a42807dd420d44bb0091a2f5ca0334ed026408bcb920d44b3918822f4e283809441211120c0499070807e088) c1aZ)
 (c1aU 0x29b3a00ab82b13b0ab929b3439090a19a04d3c3229081dbd08534f0c8a42616f420d4c3b2a09906a8905530eca82605aa240cd43b2a11886ae4a1350eca84621ae1214d43b2a1180eb8483a21540c108c060838007e0e7) c1aZ))))

set_option maxRecDepth 100000 in
private def c1aTRRRR : E19B.Tree :=
  c1aN c1aTRRRRL (c1aU 0x33a19429c013b2a2430ab82a1b392c99aa3090845cbb2990a00eb541172ec6a42803ad4845cbb1928a00eb5114f6d2642a8038d403db54a9900a0bf440f6d526a40282fd083db5499280a0bf410ed172a206482cc503b45c8a81920b3120ed17220a6482cc443b45c9081aa09f104f0d5686402a21c303c3559a100a8870a0f0d5664802a21c2455cbb2990a00ead41572ec6a42803ab4855cbb1928a00ead110f6d2642a8038b4045b54a9900a0bec4116d526a40282fb0845b5499280a0bec114d172a206482ca505345c8a81920b29214d17220a6482ca445345c9081aa09e90530d5686402a21a304c3559a100a8868a130d5664802a21a243545ca88192060540d51722a0648181483545c882992060510d3174420a68189423455ca8811a068340d15722a04681a0c83455c88291a068311a0868418207e464) c1aTRRRRR

set_option maxRecDepth 100000 in
private def c1aTRRR : E19B.Tree :=
  c1aN c1aTRRRL (c1aU 0xb42ba4a3ab1484a41b11ad4c3b009a542923b299085d43b2a190807d381530eca826401ecc454c3b2a189007b309530eca864201ecc154c3b2a190807930374ed2a864201dcc054bc32a099007529152f0ca862401d4a254bc32a190807528552f6ca864201cca04c53b2a1908071211314eca846201c4824c53b2a1098071205314eca842061bc80d4c3b2a0990075191530eca862401d46254c3b2a1908075185536eca864201cc604c3d32a190807111130f4ca846201c4424c3d32a109807110530f4ca842061bc40cc3b521a90806d09130ed4864a201b4224c3b52190a806d08552ed08a42061aac854bb42a1081868b1152ed0a824061a2c254bb42a0811868b04d50f28a642019ac0544bb1aa108064a11512ec6a482019282544bb1a90a0064a0550f2c6a842019244543cb1a920806490950f2c6a4280192414d3b42a108186a74134ed08a42061a1c44d3b422890186870934ed08a20461a1c15343caa1908066701152eca6842019184454bb299208064609152eca6428019181453cb29a10806451114f2ca6482019142453cb2990a006450534ed0a84206188f054bb42290818623a152ed0a86204180e454bb42a098106038952ed0a82064180e154c3b2a190805e381530eca86420170c454c3b2a118805c309530eca84260170c154c3b2a108185a303530cea86420160a454c33aa1188058289530cea84260160a154b43aa190805819152d0ea846201606254b43aa1098058185841420c8207e7e4) c1aTRRRR

set_option maxRecDepth 100000 in
private def c1aTRR : E19B.Tree :=
  c1aN c1aTRRL (c1aU 0x12e9070c6922ea608b0ec208ca4ee6a4903450ac4217530ca806420c4245d4c32a18108310897530ca864020c4215d4c32a19080310836f4d086a420132a45bd3421928804ca896f4d08642a0132a15bd3421908284ca8314f2ca8642012aa03d34c2a0190828a10f4d30a860420a2823d34c2a1900828a04f4d30a864200a280dbb5421a90804c9916ed50864a20132625bb542190a804c9856ed5086420a13260c54bb2a190804a980f52d0a806420a2443d4b42a1810828908f52d0a864020a2413d4b42a1908028902d374e20a8640ea2834dd38902a183c890d374e24a0860f22234dd3892a0183c884d374e24a8600f220bdd3421a90804c690f74d0864a20131a23dd342190a804c684f74d086420a131a0d43cb2a190804a6814ed30a806420a18453b4c2a18108286094ed30a864020a18153b4c2a1908028602f6d5086a420131643db5421928804c588f6d508642a0131613db5421908284c583512eca864201296053cb42a01908285114f2d0a860420a14253cb42a19008285054f2d0a864200a140cb5d3882a1903a4a12d74e240a860f1244b5d389282183c4892d74e24a8060f1214b5d3892a1803c48374d2e02a8640e8b05d34b9082a183c29174d2e42a0860f0a25d34b90aa0183c28574d2e42a8600f0a0dd4b380aa1903a1c1752ce420a860f0645d4b390a82183c189752ce42a8060f0615d4b390aa1803c183c4132007e783) c1aTRRR

set_option maxRecDepth 100000 in
private def c1aTR : E19B.Tree :=
  c1aN c1aTRL (c1aU 0xb520e86430c68c10f25430a4c8ea4c6f0e8326ca862410f6d4a864200ff40544bb12a18803dc41512eca486200f708544bb2a118803dc11512eca864200f702544bb2a190803bc02ed572a864020e70045bb52a190803fb01530ec4a86200f69054c3b29218803da21530eca846200f68454c3b2a190803da09530eca864200ee80bd35caa1900839a01530eca642800de5054c3b1a90a0037921530ec64a2800de4454c3b190aa0037909530ec8642a00d6413dd34aa1900833901530cea642800c63054c339a90a00318a1530ce64a2800c62454c33990aa0031888f536ca864020be204bb5c21908282d8412ed7068420a0b6084bb5c19208282d8112ed7064280a0b6024bb5c19082282b805172eca642800a55045cbb1a90a0029521172ec64a2800a54445cbb190aa00295096d4f2a8640209d403cb54299082025440f2d506a4208095083cb54192882025410f2d50642a080950244dbb2990a0029341136ec6a42800a4c844dbb1928a0029311136ec642a800a4c25d33caa1900827300ed350a64208094903b4d41a9082025220ed35064a208094843b4d4190a820252090ed72a6420808c5043b5c9a90820231210ed7264a20808c4443b5c990a820231090ed7264208a0844143b4da9908201f0c10ed366a420807c2843b4d99288201f0910ed36642a0807c2255cbb2990a0028d41572ec6a42800a34855cbb1928a0028d11572ec642a800a3424353caa1900826d0172d50a64208093105cb541a9082024c2172d5064a208093045cb54190a82024c09536eca642800a2d054dbb1a90a0028b21536ec64a2800a2c454dbb190aa0028b0914cf2a8640209ac05b4d4299082024a416d3506a4208092885b4d4192882024a116d350642a080928253b5ca990820229414ed726a420808a4853b5c9928820229114ed72642a0808a4253b5c9908228209054ed36a6420807a3053b4d9a908201e8a14ed3664a20807a2453b4d990a8201e888f4d72a64208071503d35c9a908201c520f4d7264a208071443d35c990a8201c508ed572a64208070d03b55c9a908201c320ed57264a208070c43b55c990a8201c30868418207eb83) c1aTRR

set_option maxRecDepth 100000 in
private def c1aT : E19B.Tree :=
  c1aN c1aTL (c1aU 0xa2c3c931db4c3aa190d118452ca39bb42934a3b2a190843b5d2a1908015e010f6d4a864200574043dd32a1908015c81530eca6420804f1054c3b1a9082013c21530ec64a20804f0454c3b190a82013c09530ec6420a804f0143dd3219082811c02ed752a8642003f004b5c3a9908200da412d70e6a4208036884b5c399288200da112d70e642a08036824b5c399082a00da04f6d52a8642002e804b45ba9908200d9412d16e6a4208036484b45b99288200d9112d16e642a08036424b45b99082a00d904f74d2a8642002e404b43da9908200d8c12d0f66a4208036284b43d99288200d8912d0f6642a08036224b43d99082a00d884f752ca8642002e2035d4c02a190809840d7530a086420260835d4c2a0190809810d7530a860420260235d4c2a1900809804d7530a8642001e00b4dc3a9908200d640d370e6a42080358834dc399288200d610d370e642a080358234dc399082a00d6056ed52a8642002d8034c5ba9908200d540d316e6a42080354834c5b99288200d510d316e642a080354234c5b99082a00d5056f4d2a8642002d4034c3da9908200d4c0d30f66a42080352834c3d99288200d490d30f6642a080352234c3d99082a00d4856f52ca8642002d205b54c02a1908094416d530a08642025085b54c2a01908094116d530a86042025025b54c2a19008094056d530a8642001d00dd34c02a19080524174d30a08642014885d34c2a019080521174d30a86042014825d34c2a1900805205752d00a8642014505d4b4282190805121752d0a80642014445d4b42a1810805109752d0a86402014415d4c302a1908050c17530ca08642014285d4c32a01908050917530ca86042014225d4c32a19008050855370ea642080339054dc39a908200ce215370e64a2080338454dc3990a8200ce095370e6420a80338143b54aa190800ae015316ea642080335054c5b9a908200cd215316e64a2080334454c5b990a8200cd095316e6420a80334143d34aa190800ad01530f6a642080333054c3d9a908200cca1530f664a2080332454c3d990a8200cc89530f66420a80332143d4b2a190800ac80ed5300a8642023103b54c282190808c20ed530a80642023043b54c2a1810808c08ed530a86402023013b54c2a1908006c02f4d300a8642012903d34c282190804a20f4d30a80642012843d34c2a1810804a08f4d30a86402012813d4b402a190804940f52d0a08642012483d4b42a0190804910f52d0a86042012423d4b42a1900804904f530c0a8642012303d4c32821908048a0f530ca80642012243d4c32a1810804888f530ca864020122153b4c02a1908046414ed30a086420118853b4c2a01908046114ed30a860420118253b4c2a19008046054f2d00a86420115053cb42821908045214f2d0a806420114453cb42a18108045094f2d0a864020114153cc302a1908044c14f30ca086420112853cc32a01908044914f30ca860420112253cc32a190080448438207efe2) c1aTR

set_option maxRecDepth 100000 in
private def c1apre : List E19Cert.Row :=
  [⟨[63],[],[(449,0,205163983024656),(450,0,205163983024641),(452,0,205163983024161),(456,0,205163983012641),(464,0,205163982766881),(480,0,205163977851681),(705,0,205099558515216),(706,0,205099558515201),(708,0,205099558514721),(712,0,205099558503201),(720,0,205099558257441),(736,0,205099553342241),(833,0,205091505451536),(834,0,205091505451521),(836,0,205091505451041),(840,0,205091505439521),(848,0,205091505193761),(864,0,205091500278561),(897,0,205090750476816),(898,0,205090750476801),(900,0,205090750476321),(904,0,205090750464801),(912,0,205090750219041),(928,0,205090745303841),(960,1,205163983024656),(1217,0,203037974213136),(1218,0,203037974213121),(1220,0,203037974212641),(1224,0,203037974201121),(1232,0,203037973955361),(1248,0,203037969040161),(1345,0,203029921149456),(1346,0,203029921149441),(1348,0,203029921148961),(1352,0,203029921137441),(1360,0,203029920891681),(1376,0,203029915976481),(1409,0,203029166174736),(1410,0,203029166174721),(1412,0,203029166174241),(1416,0,203029166162721),(1424,0,203029165916961),(1440,0,203029161001761),(1472,1,204133190873616),(1601,0,202836647621136),(1602,0,202836647621121),(1604,0,202836647620641),(1608,0,202836647609121),(1616,0,202836647363361),(1632,0,202836642448161),(1665,0,202835892646416),(1666,0,202835892646401),(1668,0,202835892645921),(1672,0,202835892634401),(1680,0,202835892388641),(1696,0,202835887473441),(1728,1,204004341854736),(1793,0,202819786519056),(1794,0,202819786519041),(1796,0,202819786518561),(1800,0,202819786507041),(1808,0,202819786261281),(1824,0,202819781346081),(1856,1,203992262259216),(1920,1,203991255626256),(2241,0,153559950963216),(2242,0,153559950963201),(2244,0,153559950962721),(2248,0,153559950951201),(2256,0,153559950705441),(2272,0,153559945790241),(2369,0,153551897899536),(2370,0,153551897899521),(2372,0,153551897899041),(2376,0,153551897887521),(2384,0,153551897641761),(2400,0,153551892726561),(2433,0,153551142924816),(2434,0,153551142924801),(2436,0,153551142924321),(2440,0,153551142912801),(2448,0,153551142667041),(2464,0,153551137751841),(2496,1,171147842040336),(2625,0,153358624371216),(2626,0,153358624371201),(2628,0,153358624370721),(2632,0,153358624359201),(2640,0,153358624113441),(2656,0,153358619198241),(2689,0,153357869396496),(2690,0,153357869396481),(2692,0,153357869396001),(2696,0,153357869384481),(2704,0,153357869138721),(2720,0,153357864223521),(2752,1,171018993021456),(2817,0,153341763269136),(2818,0,153341763269121),(2820,0,153341763268641),(2824,0,153341763257121),(2832,0,153341763011361),(2848,0,153341758096161),(2880,1,171006913425936),(2944,1,171005906792976),(3137,0,149235455767056),(3138,0,149235455767041),(3140,0,149235455766561),(3144,0,149235455755041),(3152,0,149235455509281),(3168,0,149235450594081),(3201,0,149234700792336),(3202,0,149234700792321),(3204,0,149234700791841),(3208,0,149234700780321),(3216,0,149234700534561),(3232,0,149234695619361),(3264,1,167926616568336),(3329,0,149218594664976),(3330,0,149218594664961),(3332,0,149218594664481),(3336,0,149218594652961),(3344,0,149218594407201),(3360,0,149218589492001),(3392,1,167914536972816),(3456,1,167913530339856),(3585,0,148896472117776),(3586,0,148896472117761),(3588,0,148896472117281),(3592,0,148896472105761),(3600,0,148896471860001),(3616,0,148896466944801),(3648,1,167656838935056),(3712,1,167655832302096),(3840,1,167635699642896)]⟩]

set_option maxRecDepth 100000 in
private def c1astart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c1aT : c1aT.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
  have hc1aTLLLLL : c1aTLLLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLLLLR : c1aTLLLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLLLL : c1aTLLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLLLL
    exact E19B.Tree.all_node_of hc1aTLLLLL (by decide +kernel) hc1aTLLLLR
  have hc1aTLLLRL : c1aTLLLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLLLRR : c1aTLLLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLLLR : c1aTLLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLLLR
    exact E19B.Tree.all_node_of hc1aTLLLRL (by decide +kernel) hc1aTLLLRR
  have hc1aTLLL : c1aTLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLLL
    exact E19B.Tree.all_node_of hc1aTLLLL (by decide +kernel) hc1aTLLLR
  have hc1aTLLRLL : c1aTLLRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLLRLR : c1aTLLRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLLRL : c1aTLLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLLRL
    exact E19B.Tree.all_node_of hc1aTLLRLL (by decide +kernel) hc1aTLLRLR
  have hc1aTLLRRL : c1aTLLRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLLRRR : c1aTLLRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLLRR : c1aTLLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLLRR
    exact E19B.Tree.all_node_of hc1aTLLRRL (by decide +kernel) hc1aTLLRRR
  have hc1aTLLR : c1aTLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLLR
    exact E19B.Tree.all_node_of hc1aTLLRL (by decide +kernel) hc1aTLLRR
  have hc1aTLL : c1aTLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLL
    exact E19B.Tree.all_node_of hc1aTLLL (by decide +kernel) hc1aTLLR
  have hc1aTLRLLL : c1aTLRLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLRLLR : c1aTLRLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLRLL : c1aTLRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLRLL
    exact E19B.Tree.all_node_of hc1aTLRLLL (by decide +kernel) hc1aTLRLLR
  have hc1aTLRLRL : c1aTLRLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLRLRR : c1aTLRLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLRLR : c1aTLRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLRLR
    exact E19B.Tree.all_node_of hc1aTLRLRL (by decide +kernel) hc1aTLRLRR
  have hc1aTLRL : c1aTLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLRL
    exact E19B.Tree.all_node_of hc1aTLRLL (by decide +kernel) hc1aTLRLR
  have hc1aTLRRLL : c1aTLRRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLRRLR : c1aTLRRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLRRL : c1aTLRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLRRL
    exact E19B.Tree.all_node_of hc1aTLRRLL (by decide +kernel) hc1aTLRRLR
  have hc1aTLRRRL : c1aTLRRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLRRRR : c1aTLRRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTLRRR : c1aTLRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLRRR
    exact E19B.Tree.all_node_of hc1aTLRRRL (by decide +kernel) hc1aTLRRRR
  have hc1aTLRR : c1aTLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLRR
    exact E19B.Tree.all_node_of hc1aTLRRL (by decide +kernel) hc1aTLRRR
  have hc1aTLR : c1aTLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTLR
    exact E19B.Tree.all_node_of hc1aTLRL (by decide +kernel) hc1aTLRR
  have hc1aTL : c1aTL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTL
    exact E19B.Tree.all_node_of hc1aTLL (by decide +kernel) hc1aTLR
  have hc1aTRLLLL : c1aTRLLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRLLLR : c1aTRLLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRLLL : c1aTRLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRLLL
    exact E19B.Tree.all_node_of hc1aTRLLLL (by decide +kernel) hc1aTRLLLR
  have hc1aTRLLRL : c1aTRLLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRLLRR : c1aTRLLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRLLR : c1aTRLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRLLR
    exact E19B.Tree.all_node_of hc1aTRLLRL (by decide +kernel) hc1aTRLLRR
  have hc1aTRLL : c1aTRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRLL
    exact E19B.Tree.all_node_of hc1aTRLLL (by decide +kernel) hc1aTRLLR
  have hc1aTRLRLL : c1aTRLRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRLRLR : c1aTRLRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRLRL : c1aTRLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRLRL
    exact E19B.Tree.all_node_of hc1aTRLRLL (by decide +kernel) hc1aTRLRLR
  have hc1aTRLRRL : c1aTRLRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRLRRR : c1aTRLRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRLRR : c1aTRLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRLRR
    exact E19B.Tree.all_node_of hc1aTRLRRL (by decide +kernel) hc1aTRLRRR
  have hc1aTRLR : c1aTRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRLR
    exact E19B.Tree.all_node_of hc1aTRLRL (by decide +kernel) hc1aTRLRR
  have hc1aTRL : c1aTRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRL
    exact E19B.Tree.all_node_of hc1aTRLL (by decide +kernel) hc1aTRLR
  have hc1aTRRLLL : c1aTRRLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRRLLR : c1aTRRLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRRLL : c1aTRRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRRLL
    exact E19B.Tree.all_node_of hc1aTRRLLL (by decide +kernel) hc1aTRRLLR
  have hc1aTRRLRL : c1aTRRLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRRLRR : c1aTRRLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRRLR : c1aTRRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRRLR
    exact E19B.Tree.all_node_of hc1aTRRLRL (by decide +kernel) hc1aTRRLRR
  have hc1aTRRL : c1aTRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRRL
    exact E19B.Tree.all_node_of hc1aTRRLL (by decide +kernel) hc1aTRRLR
  have hc1aTRRRLL : c1aTRRRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRRRLR : c1aTRRRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRRRL : c1aTRRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRRRL
    exact E19B.Tree.all_node_of hc1aTRRRLL (by decide +kernel) hc1aTRRRLR
  have hc1aTRRRRL : c1aTRRRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRRRRR : c1aTRRRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by decide +kernel
  have hc1aTRRRR : c1aTRRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRRRR
    exact E19B.Tree.all_node_of hc1aTRRRRL (by decide +kernel) hc1aTRRRRR
  have hc1aTRRR : c1aTRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRRR
    exact E19B.Tree.all_node_of hc1aTRRRL (by decide +kernel) hc1aTRRRR
  have hc1aTRR : c1aTRR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTRR
    exact E19B.Tree.all_node_of hc1aTRRL (by decide +kernel) hc1aTRRR
  have hc1aTR : c1aTR.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aTR
    exact E19B.Tree.all_node_of hc1aTRL (by decide +kernel) hc1aTRR
  have hc1aT : c1aT.all (E19C.rowD 12 6 4 1 4096 4096 2 c1aT) = true := by
    unfold c1aT
    exact E19B.Tree.all_node_of hc1aTL (by decide +kernel) hc1aTR
  exact hc1aT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c1apre : c1apre.all (E19C.preQ 12 4 1 [4] c1apre c1aT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c1astart : E19C.startP 12 6 c1apre c1astart = true := by
  decide +kernel


private theorem inter_single {n : ℕ} {L : Finset (Finset (Fin n))} {b l : Finset (Fin n)}
    {x : Fin n} (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) (hl : l ∈ L) (hb : b ∈ L)
    (ne : l ≠ b) (xl : x ∈ l) (xb : x ∈ b) : l ∩ b = {x} :=
  (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl, xb⟩))
    (by rw [Finset.card_singleton]; exact hlin l hl b hb ne)).symm

private theorem ne_of_point {n : ℕ} {b l l' : Finset (Fin n)} {y y' : Fin n}
    (h : l ∩ b = {y}) (h' : l' ∩ b = {y'}) (hy : y ≠ y') : l ≠ l' := by
  rintro rfl
  exact hy (Finset.singleton_injective (h.symm.trans h'))

private theorem not_on {n : ℕ} {b l : Finset (Fin n)} {y y' : Fin n}
    (h : l ∩ b = {y}) (hy : y' ≠ y) (hb : y' ∈ b) : y' ∉ l := by
  intro hl
  have : y' ∈ l ∩ b := Finset.mem_inter.mpr ⟨hl, hb⟩
  rw [h, Finset.mem_singleton] at this
  exact hy this

private theorem free_ne {n : ℕ} {b g l : Finset (Fin n)} {y : Fin n}
    (dg : Disjoint g b) (h : l ∩ b = {y}) : g ≠ l := by
  rintro rfl
  have : y ∈ g ∩ b := by rw [h]; exact Finset.mem_singleton_self y
  exact Finset.disjoint_left.mp dg (Finset.mem_inter.mp this).1 (Finset.mem_inter.mp this).2

private theorem free_not {n : ℕ} {b g : Finset (Fin n)} {y : Fin n}
    (dg : Disjoint g b) (hy : y ∈ b) : y ∉ g := fun h => Finset.disjoint_left.mp dg h hy

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hs
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 1 4096 4096 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S _ => E19C.card_le_big (by norm_num) S)
      (fun T _ => E19C.card_le_n (by norm_num) T)
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  have wsnd : [b, q].Nodup := by
    simp [List.nodup_cons, qb, Ne.symm qb]
  refine E19C.solveW (by norm_num) (by norm_num) chk_c1apre chk_c1astart chk_c1aT L hsize hlin
    b hb hcard (by norm_num) rest hD [q] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show q.card = 4
      exact cq
