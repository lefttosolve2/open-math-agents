import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-!
Step H1 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1: a complete linear space on 12 points with a 6-point line `b`, all other lines of at most 4 points and one of exactly 4 points, s = 2, no 3-point line missing `b`, t ≤ 1, has a proper colouring of its intersecting lines with 12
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
Here: bounds s ≤ 2, f = 0, t ≤ 1; witness lines: the 4-point line, two 3-point lines through one point of `b`. Each catalog row is checked by the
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

private abbrev c3aN := E19B.Tree.node

private abbrev c3aZ := E19B.Tree.leaf

private abbrev c3aU := E19B.unpack 12 11

set_option maxRecDepth 100000 in
private def c3aTLLLLL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x607516506851312872747456243341250a9786534120b9f289841405120c08a1098448234007e029) c3aZ)
 (c3aU 0x70456605470718344676524836412332510b987653421091ec0380942121094088464038207e028) (c3aN c3aZ
 (c3aU 0x6ea448c2ca4cacea8c82a624681803405210c40a0898468252034007e00a) c3aZ))
 (c3aU 0x4ad0e0e8aeca46a8e0eca90682c2864621530eca86240cd23129e259508c05984424bc5329900a332881a97685432105d108952ed0a86240bb210aa5e19508c4172b024d33c291a08287244976a853241042e189821441210a8294070407e107) (c3aN (c3aN c3aZ
 (c3aU 0x675655017602768353477645241334120a9876543210bc6683803405241088c40a2098451007e029) c3aZ)
 (c3aU 0x1d459d45c1a149519e08da194d08d10c482a259d4810c6aac80dc4b3a909a049238889b67523041a98603811421140c08a049822c007e068) c3aZ))
 (c3aU 0x417665467024180391857846275465323210a98765432103a9805530eca8642074e40aa61d950c804e9480d4c33aa19081d1384a98675432013a0705530eca84620744d22a61d9508c04e81a145cbb2990a01cc3028b97654210339460314d2ea286406d0a0a299e544d080da1214c53b2989201b318298a67532140366285441111088c20a4098207e1a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x11b3b0b1282ba3b2a42ba8a2119884d43b2918a05e9a01a9786524130bab1038092410a0c10a8294060458807e049) c3aZ)
 (c3aU 0x33c20a030b8232abb20cc39aa1b2991189053c4b281920d09881a78695032419050836f12ca60825379206e619d500c8607220cd3c3289920462281a897652413080c303811421208c04a406901c007e0c8) c3aZ)
 (c3aU 0x4aed0602eca0c90d2a688b0e8f0a68624241530eca82640f2620aa61d9504c09e4c40cc53b2a189030e84298a7654310261d083530eca84602ec550aa61d9508c41d8aa0dc4bb2a09903e2502b89765413027c4a03530eca42860d7d20aa61d948500dafa40dcc33a98920242442b9867531204484883152eca86240d14c0a2a5d950c409a2980cc533a899201f714298a675132043ee283811441208c2059034007e207) (c3aN (c3aN c3aZ
 (c3aU 0xca8f00ea2046ed08ca8ed086264846a21411209120c02a0494064038207e009) c3aZ)
 (c3aU 0xe0ac20a4ec0ca906c8aca9086e4846264216f30ca46281612912de6194490c2cfd20cd3c3292180daea01a97865243019c308370f2ca862056b5206e1e594d04820ea20cd43b2a1809565301a9876541230822483805241120c40a0851038407e108) c3aZ)))
 (c3aU 0x430982143b0ac23192c00c1baab21ba9218854c33a9821090a844a9867530241215085530cea6042842a106e25d9508c40b5ac25c4bb2a109816b582b89765421032d6b03712eca684205a9422e299d508c40b3a825c533aa1098167502b8a675421032cea03530eca864205a5312a61d950c480b4a6154c3b2a18811694c1b97865403211d090972f0ca804623a120ae5e1950084c74240dc3b4aa19080f0448b87695403211d688970ed2a804623ad10ae1da550084c75a20dc53b2a01908bf184b8a7654023117e305714eca804262fc606de1a5500c845a0625bc34aa01188b40c2b7869540213168183821511240c406a007e346) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x5d885d8941c8d95d10d8d151484c2a61d944900ef0500d4c3b281a095dd881b8a76510324b9e303805221090c08a409a068454007e069) c3aZ)
 (c3aU 0x40329b282b1c23ba0ab41a32a1ba0911890544b3a90a184e6901a9b675103249c6603841421110c08a049822c007e048) c3aZ)
 (c3aU 0x38311b3a081329a2bb2b1a243a92a099084d3c32a189032f8829a78654310265f103530cea84260ebe10aa619d50840dd7c20d4bb4292018b93442a9768524013726883350cea48062eacc0a6a19d49004dd5980cc533a91820ba714298a6752301474e283811421240c40b2058807e147) (c3aN (c3aN c3aZ
 (c3aU 0xc66e0ac8c4a2aca86ca28442861809421241184c40a8291070807e009) c3aZ)
 (c3aU 0xc264aece480ac2b02e46e8ca4828661530eca864215fb00aa61d950c806bf600bd45b2899205732827a8b6513204ae65033156ca624815cc60a62ad94c4812b98c0bd4db2992084350c27a9b653240186a183441291120ca0a4091060807e108) c3aZ))
 (c3aU 0x3210bc30a8311baa2bc2140bb1a9a118854bc3291a082dac04a97865231405b580552f0ca46208b67006a61d950c4816c46254c3b2a19082d88c2a87965342105af10950f2ca68240b5e20aa5a1d4d084101c2254b43a9a090203842a968753410241508336d0ea46820a209126da1d48c5014412144b5ba921881bc0c4896b7524130378185421240c40aa091070207e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc0250cacb02e030a46e8c6e868a482641809421140c10a4098460428207e009) c3aZ)
 (c3aU 0x311b83a2bb20b2923922a9b0aa1198844d3b2a118853490289a76543201a6720330f4ca864214c620a61e99508c0699440dcb43a8921842b4828a9765143209266058114090c0c82a2054038807e0c8) c3aZ)
 (c3aU 0xc28e064cf0c4c2a0c6a2ea48a6428860f34d0a8264102210aa2d9d50c84216a8155bcb2918a04032828b7a65321407fc185811441302c8294062028807e088) (c3aN (c3aN c3aZ
 (c3aU 0x4c02c608aeae44caac86a26848621811405209120ca0a4054038207e009) c3aZ)
 (c3aU 0x39a8883a132bc32232c49c1a933211a89055c3b29a0905b38c4ab876534210b6918352f0ca2680564e206a61d948d0060fc20cdc3b289a105884d09b876513420b4298372f0ca8620566d206e61d950c80630220c5d3b291882563181ab876514320802183805441220c08a4068451007e148) c3aZ))))
 (c3aU 0x21d90559145e15c260905cd90d6191948c88c429da6150c8406960253b4c2a18900d2c02a76985431021a58034f2d0a846203464129e5a15084c068c8153cb42a10818d1901a78695423101810894f0d2a8426030210a9e1a550840c60420d343ca9a010886684a687953420110cd054d0f2a68420219a06e5e194d0840683025cbc329a0900d0602b97865341021a0c0370f2ca6842033d212e1e594d048067a415c3cb29a0810cf481a987654321019c609530eca86240338c0aa61d950c40867180c5b4ba91a080832848b69752314010650516d2ea4620820ca062d9e548d0406692245b3ca918a00cd2428b67952310419a483411140a208c039007e366) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x176407166505843985767654543232120a9876543120bac989803441209084c20a4068251007e029) c3aZ)
 (c3aU 0x21859421d84911854e5dd58e1149148cc842a61d950480e5a480d4c33aa19084ac384a986754231095a703530eca84621280d22a61d950c8424a9a254c3b2a11884963419a87653210491a60334f0ca642092a4a0669da14c481240120d3cc3299082471181a79685321048ba2838094051110c0c20a4098407e168) c3aZ)
 (c3aU 0xc68ca2e0c464b30e86ea8c86ec4a2862152f0ca68420dd2212e25d9490c41bca825c4bb29a0813765018ba765423016cc609174eca86240d9cc0a25e994c9005ae8c24c3d3299020b3e182b8a6752431038a289885441220c1094058207e107) (c3aN (c3aN c3aZ
 (c3aU 0x47606536740362716554712534213087a96523014bef103805421211088a4099068254007e029) c3aZ)
 (c3aU 0x9008d50d5d8d198549d59854c5082a61d948d006acb0254bc3291820d5a6029a678523410a36489821411241184a8294072007e068) c3aZ))
 (c3aU 0x1d9155851e11d941194de4e18a150884cc842a61d95048c13b60154c3b2a1900a75c01a98765413204e5205530eca84620851322a61d950c8410aa615cb43aa099024f482b968754130246490352cf0a624809bd10a29a5d4850c13494153cc32a09181b3182a9687542130362185411141088c20a4068207e167) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x999499d44158c9d158d104d4d0482a61d950c04af7600cd3c32a1081dd728197a86542103bce3034092111050c0c20a4098868407e069) c3aZ)
 (c3aU 0x20393018b4322a93391baab2289921884c53b299200d21901897a6523401a43103811421088c8294064038407e048) c3aZ)
 (c3aU 0x100c64e0ca870a2e8ec4b084ac48ec282a4261530eca82640fc700aa61d9504c09f8e00d44bb2a19083f0902a89765432017e120350f2ca68420fb520aa1e594d0805f6a40d43b4a909a03ec442a87695213047d88834091110c0c40a2078007e107) (c3aN (c3aN c3aZ
 (c3aU 0x67236102566257467543541342130a7986501342c13203811421140c40a0498269030807e029) c3aZ)
 (c3aU 0x50763657536024676153635412443210a9876543201b73203809411140c20a4098268407e028) c3aZ)))
 (c3aU 0x201458ddd4190600e0595d4910e191a1c890c842a61d9508c40c3c8254c3b2a1098187902a987654210330f20334f0ca6482062221269e194c8500c44414d3c3299082188881a9876542310323089530eca8426064610aa61d950840cc8c20dcc3b2a1810940644b9876543201280c85730eca86420501906ea1d950c840ca3025d43b2a1890194602ba876543102328c0374f0ca68420445212e9e194d048088a415d3c329a081111481ba6875243101a088974d0ea4826034110ae9a1d49040c68220d5c3b2a118811a304ab876542130234605570eca84206468c06ae1d9508c406b12255c3b2a10980d6242ab8765421031ac483821410a4054039007e366) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x1060ec82ca86cb0e8ecb0a86a28464421803209141084c4091062058207e009) c3aZ)
 (c3aU 0x3b289842baa3c1b3243c32b2a1a190910854c33a898214fda01a97685140329c308372f0ca860433f1206e619d50c0860a220cd43b2a18814be301a9876540321822503809241120c40a0449038807e0c8) c3aZ)
 (c3aU 0x1d94595d4186119464d2261ca1188d08cc842a5e194d0841ebca85cbc329a1083d5942b97865342017ab283530eca82640f4e40aa61d9504c09e9c80d4c33aa091821f842a986754120343f083530eca84620c8ce12a61d9508c05921c154c3b2a1188324381a9876542310742689530eca84602e88d0aa61d9508c41d11a0d5c3b2909a0368302ab8765213046d060336f0ca42680f18a0a6de19484c11e3140d4c3b2a18902ab242a98765431025564834f30ca86240d0060a9e61950c409a00c0d4c3b2a099028d142a987654130251a283809411140c20a4099007e2e7) (c3aN (c3aN c3aZ
 (c3aU 0x19218595d18d419d495d0d490c4c842a1a5d408c52f5a40c533ca8811a5ef241876a9523014bf4183811409241121084c40aa071007e069) c3aZ)
 (c3aU 0xa0594185c118d91e0595121cd514c8c4829e259490c06cf440d3c4b292180c7d841a9786512430b3aa836f50ca86205671406de61950840e73a20dc53b28a190570301b89765142308f8283805441220c0891058434007e0e8) c3aZ))
 (c3aU 0x342ba183ab243a3284c20aa29b232989910904c53b2a118830f90298a7654230161b20330f4ca84620a6220aa61d9508c41432a154c33a9a0902fc502a98675341025e0a0352d0ea682407d520ae1da5484d01402214d433a91a0823f30287a695312403c4285809441090c2058234007e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc20c8e2c8f02aca8ea70ae6a68464421809241105082c1094062038807e009) c3aZ)
 (c3aU 0x3ab02a382b12a39b24c0b931ab8a19190854c3b2a099049a4c8a87965312409b49038094111050c0c40a2068207e048) c3aZ)
 (c3aU 0xc6aa8c08ac0c6a8c6aeaec6284624415052410a0c40a8291060807e008) (c3aN (c3aN c3aZ
 (c3aU 0xe44cc2ac6ee84cc86682aa82461803405211088c20a4098468254007e00a) c3aZ)
 (c3aU 0xeca500e8acc0e2a8aed08668b0428664421841405210c08a2054038207e008) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLLLLR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe02c8e60ac28af02cacece68a64842641809221140c40a109a050448207e009) c3aZ)
 (c3aU 0x2e4ccf082ce8aca80e6a4b2906a6846241512cea408632a64069e5a1440d0a54420dc4b3a909a049c4d0b89675213409249836f30ca86025209206de1a55040ca48a20dcbb429009a470241b97865104327f8183811421140c08a047102c007e108) c3aZ)
 (c3aU 0xa090e0d12820a690ecca88ec50e84a2464621350eca46802d3710a6a1d948d041a6e20d4c3b2a091834cc02a9876541203699803530cea842608e210aa619d50840d1c420dcc3b298a1034b482b9876531402696903730cea628408cd10ae619d4c500919a20c5d3b2a19083443028ba76543201688603350eca26840ce4a0a6a1d944d0099c940cdc33a98a102282429b867531402450483441209110c20a403a007e207) (c3aN (c3aN c3aZ
 (c3aU 0x176017506326547654356352442130879a6543012be5103805411241088c4099068232007e029) c3aZ)
 (c3aU 0x65406831780735665434262573213452109a876540123a96c0380541124108894062038207e028) c3aZ))
 (c3aU 0x137665764518290362479853465384523120a9876543210445505512cea68402886a06a5a1d4508c10f50154b43a9a100a1ba01a869751423044110550d2ea6840287e206a5a1d508c41061c854b43aa1188205384a968754231040c705530eca86420780c0aa5a1d508c410c16254b43aa11882192c2b86975432103f450570d2ea864027d8a06e19e54d0840f39215344baa19081ef182a76985432104261858092410a0c40a8291007e227) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2e08caee0a4cca8c486e6ac68a424621809403141084c10a2064038207e009) c3aZ)
 (c3aU 0x8eea0850c4c88ce30e4caca82a46662156d0ea6842144580aa5da14d0842892c2544b3a9098241a501b879652314083290584140928512089064058207e088) c3aZ)
 (c3aU 0xe0ca88610eca0b0ce2ca86a90ee86c2644421152eca84260a6640a2a5d950840d4cc80d4bc32a189029b882a9786543102537103530eca86402a2590aa61d950c84144b20d5c33a909a03e6602ab8675213047ccc0352d0ea246808a120aa5a1d448c1114240dc3b4a990a0226442b876953210444c883152cea28460994c0a2a59d45080d32980c5b3ca921882672428b6795243014ce483841409090a2054038807e207) (c3aN (c3aN c3aZ
 (c3aU 0xc2aec80d04e6eacc8b0486e8a4626421803411241108c40a2090439007e009) c3aZ)
 (c3aU 0x5467650653574261764634712343210a8976523401b6d203811421140c40a0898268407e028) c3aZ)))
 (c3aU 0x428b213200942a2c29c48b3b3922143b3999085d43b2a18108ed984ba8765432011db305750eca864203b6606a61d950c08497ca254c3b2a190092f942a987654321025f283314eca6482061e412629d94c8500c3c814c53b299082187901a87965324102a310950f2ca6428054620aa1e594c8410a8c40d4c3b2992080af844a987653214015f085530eca642082be106ea1d950c840afb025d43b2a189015f602ba8765431022bec0352f0ca6842061954269e194d0840c1aa24d3c329a0901835429a786534102306a83750eca846205f5412ea1d95084c0bea815d43b2a108197d501ba876542310116889750eca8426022d10aea1d950840c45a20dd4c32a190810c184ba9865431202183057530ca86204430606a61d950c840668a254c3b2a18900cd142a987654310219a28381142094064059007e446) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc4ad02e026cec8a10e8c4ae68a2646841821441285110c04a4048230807e009) c3aZ)
 (c3aU 0x10756685782566073155384547242334210a98765431029e58034212090c0c04a4091058207e028) c3aZ)
 (c3aU 0x80eac0ca8af06c40ae66d0e330ca846242481152eca46820e2e30a61e9950c841e5c414c3d32a1900bc9881a987654123052d085350eca62840f0580aa25d950c841dc962544bb2a1180ba82c29b8765312406b8505370eca62408cf4a066e19d4c8500ee9214c5bb2990a0362182987a6542130388185841411208a8292064007e187) (c3aN (c3aN c3aZ
 (c3aU 0xce0ca880b0ec24cec68a4e6c26a4846218094032111050c0c20a403a007e009) c3aZ)
 (c3aU 0xce48ac4a8ec0270c48ee8a62a668241530eca8246164b00aa61d950480ec9600d4c3b2a109844b842a987654210389708314f2ca462815a8a0a29e5948c412b5140cbd4329a09057918297a86534102af2303441211108c20a4099068807e108) c3aZ))
 (c3aU 0x382b0b02c0a2b933b4c0a1a4a921baa19190854c3b2a09902f5c02a98765413025eb803512eca86240bd240aa25d950c4097a480d43cb29a108235482a879653420146a90370ed2a246808c510ae1da5448c1118a20c5cbb28a1181f63028b9765142033ec603512eca624808b860aa25d94c4811170c0d44b3a990a0225142a896753210444a2834091110c0c40a205a007e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe280c2a8eaca8e64ec72d02e4ca664821409241105082c20a1094070207e009) c3aZ)
 (c3aU 0x1d95c15199cd51d58a159160e864508c8c42a619d50c4826bc20d4c3b2a109853b4c4b98675403219a2883811441209104c20a4070207e068) c3aZ)
 (c3aU 0x2bb830a822c31bb29242132c1baa11899085d433aa1890448601b8a67534120890a0380942121118294088464007e048) (c3aN (c3aN c3aZ
 (c3aU 0x284c40ec26ea6c2c8a6ac482a681841409211184c04a8892048234007e00a) c3aZ)
 (c3aU 0x4cecaf00268c090c4ac8a4e70ac8a264621530eca864214e4e22a61d950c842d51a454c3b2a19085913428a976541023b0c603811441209104c20a4098207e088) c3aZ))))
 (c3aU 0x132831c28baa0c3b3c321ac98c233c9421891044bd329218810e884897a652413021d10512f4ca4820643a206ade1950c0848a32255bc32a1900914642ab786543210228c83750eca8642044d812ea1d950c48089b015d43b2a1881113601a9876543021224989530eca8640244930aa61d950c84089260dd3cb292188111484ba79652413022290574f2ca48206445206e9a1d490c4067a225d343a920980cf442ba68752410319e883570eca84620440c12ae1d95084c08818155c3b2a1081910301ab876542310124489570eca8426024890aae1d950840c49120cdd3b291a0810c1849ba76523140218305374eca46208430606ade194d08404886255bc329a0900910c2ab786534102122183821441290a4051007e3c6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x8aa0e4206ec908acca84ceac24668421803409241104a208c051038207e009) c3aZ)
 (c3aU 0x1c19501d949161d85916194c8dd84c8d08426299d5048c265480d44b3aa0099437841b9876534120882d03750eca48621335806e61d9450c8265a40d4bc3281209c26281ba86754102396e483805411108a208c064039007e0e8) c3aZ)
 (c3aU 0x1c94091c5a18559611c4d1da14cd054c82a1e594c9041d1c42543cb2990a03a3882ba876542310744c09750eca84260e8980aea1d950840dd0b00dd43b2a118838c504ba876542130718a05750eca84620851112ea1d95084c10a2215c54b29920833c184b8a9653214067830581142128294064059007e167) (c3aN (c3aN c3aZ
 (c3aU 0xc4046c2acca6ea84e8caa826824618054092110c0a4098268452007e009) c3aZ)
 (c3aU 0xc404acce82ae86c8aef084a8a626241350eca8420751a106a1e594c84129ca40cd33c2899024b1241a8697512304a1a183821411209140c40a8472007e088) c3aZ))
 (c3aU 0x1c5959c1608521d1a5604e19491ce10c8c842a619d50c8055b4c154c33aa19082b6981a8976523140565205512eca46208aca40669e19484d0157c414d3c32909822af881ba876524310556c05750eca48602aad806a5e1948d041542a44d3c3291a082a35429a786523401546a83712eca4628091140ae25d948c41122280dc33ca909a020f442b867952130441e8830f52ca6428070460a1ea594c8410e08c0bc534a990a027d14278a695321044fa2838094110a094064058807e267) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x13610635574267533167526443210a9867543120be32038094111050c0c20a4098270807e029) c3aZ)
 (c3aU 0x1675844086215762619387475335421230897a6520413a55103350eca204691098066a1d94c5082901684d43b298a1051e2c29a876531420a4258314f2ca2064939ca066a19d48c05241120c3d4b288192436181876a9520134902183805411221088a9094064007e128) c3aZ)
 (c3aU 0xe0c2a0b0c28cae86aec8ca308f248664241512eca68421023106a61d950c84207600d4c33aa190840d841b9678521304818883409241104c20a107021c007e088) (c3aN (c3aN c3aZ
 (c3aU 0xca0c84e062ceca8c8b0ae842846a6421805403241108c40a2051038207e009) c3aZ)
 (c3aU 0xc6028c0c4aa8c6ece68a690a824642152ed0a8640351a106a1e5944c812dca40c54bb2989025aa30187a96531204b80303809421241110c40aa058407e088) c3aZ)))
 (c3aU 0xb2e62c0ce84050a6e8ace2ca830eca842661512eca8642067310aa25d950c804ce620d44bb2a10980bac02a897654210317580330ed6a608422a611261dad4c0508544214c3b5a980920a8841a786b5340211528914f0d6a620842a110a9e1ad4c409054220c55bb2a190819c3428ab76543201338683156eca842602e8c0a2add950840c5d180bd4b5a9a0108a92487a96b531042150484f52d6a620482a0906269ad4c1084548a244d35a980a10a814289a6b530124150283441310d08a401a007e286) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2b932ba93830a93b23228a1a119884d43b2989205e8a01a9786531240bcf1038092110c0c40a8292060459007e049) c3aZ)
 (c3aU 0x3832a030a933aaa433239cc29ba190a190854c3b2a1908506c01b87965214309a8903405209140c10a208c068207e048) c3aZ)
 (c3aU 0x65056743805364562786317437514322109a8675342017b2b21530eca68402f61612e25d94c9041d62825c4bb2a10983bd502b98765342016f6909730eca86204d51206e619d4d080572a224d43b2921883d0284a9876543210716309811421241184c4068207e127) (c3aN (c3aN c3aZ
 (c3aU 0x57365606546251564367124342130a7986503142c03203841421108c10a0498268834007e029) c3aZ)
 (c3aU 0x3282b394200bb3119323b9a289219a88544bb2a18905a1502b7896524310ad2905841485221110c0864038207e048) c3aZ))
 (c3aU 0x5062705485274683546827837161342310a987654302164f189530eca86402c9e30a5e2994d0805934424bc5329a010b26882a976854231063108952ed0a84260c6210aa5da150840d92c20d4bc3299208324604a9786532140648c0534cf0a64820af4912699e14c85015e9214bb5429920820b0c4976a8532140416185821411240a9094070207e1a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xcac02e4090ca48eea86e6ac82646a4218034052090c0c20a4051038207e009) c3aZ)
 (c3aU 0x1921d542191421d0519d1cd9a14c4c8c8842e25d950c84237d20cd433a8992054ba01a986750324197b083714eca62481459406e25d94c090639240d5bc32a0190cdd281ab7685031428f8483809241120c108c060439007e0e8) c3aZ)
 (c3aU 0x50167670187649465674353724843231520a98765432108eb483350cea26481202806a619d40c9063d420d4c33aa190847f2c4ab7685031428fc483809241120c10b028c060407e0a8) (c3aN (c3aN c3aZ
 (c3aU 0xccaae8c046cce268ea24a86684218094112031050c0c20a4098268407e00a) c3aZ)
 (c3aU 0x19dc19515e05c991615189451d8d04884c2a61d950c842e5c80dc34ba881925ca481b8679513024b94883805441111088c20a4078007e068) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLLLL : E19B.Tree :=
  c3aN c3aTLLLLL (c3aU 0x641d8d521142099e5d60d991c965204d950c8c482a61d950c40838e4454c3b2a0981071c84a98765410320e3905570cea842061c3206ae19d50840c37e2455c33aa090186fc44ab8675410230df885530eca8642019b022a61d9508c403360254c3b2a1098066c02a98765421030bb803136eca862041ba62226dd9504c08374c244dbb2a081906e98298a76543210039211314eca84620072412629d95084c00e4814b45baa1908065888968b75423100cb1092d16ea8426019620a5a2dd50840c2e440cb43daa19080248489687b5423100490892d0f6a8426009210aae5d950c4083734455cbb2a098106e684ab9765410320dcd05750eca86420071822ea1d9508c400e3025d43b2a109801c602a86b75432100ca91150d6ea84620195212a1add5084c032a415435baa108185c481a867b54321004889150cf6a84620091112a19ed5084c0122214d45baa190801b2889a8b75423100365093516ea8426006ca09a2add50c8400d8c43455baa118801b18468ab7542130036305440a406821a007e565) c3aTLLLLR

set_option maxRecDepth 100000 in
private def c3aTLLLRL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x30b0ab900c3ab23b9322b12299a1883dcc32900a1dd13018b7a6542301ba4503883405241108a209104c038407e049) c3aZ)
 (c3aU 0x30b982938c038ab1232a393192a219885c4b3a90a1849ec02a8b6754213093aa05516cea86403271406de9a150c842112215c533a9a100c234419b7685231408dc4855032210c0c0894061038807e0c8) (c3aN c3aZ
 (c3aU 0x422ec406a48c2ac8668caa84261809411203104c20a4099068854007e00a) c3aZ))
 (c3aU 0x2b401ab23abb1a39ab3c2a143490d0a1190854bb42918a0337842a976853420166b083350eca48602cc9522a61d948d041982a1544bb2891a02e15029a78654230164c9a134f0ca48602c79322a5e194d08418e261543cb2891a02cf482a976851324060a88552ed0a26408bd510669da1448d010f1214c533a891a02c5142986a753214052c185809411221140c4070207e1c7) (c3aN (c3aN c3aZ
 (c3aU 0x303ab0b21b82a32ba311c49222918918854c33aa0091df14c8a9876543210be09838094032111050c0c20a4070807e049) c3aZ)
 (c3aU 0x10587076507581366254563267424343210a9876543210ab18034052110c0c08a2094038207e028) c3aZ))
 (c3aU 0x3a8420b3290843b242b2312c9baa1b9918a1054c3b2a1890213c02a9876543210425505512cea68402846a062a59d5048c108501454b3aa0901a0fa019a78651432041d10534f0ca48602836206e259d490c41039685c4b3a92180a002c27b9865412303fa504f730ca846027e0a05ee5a1504c80f812154dc328a1901ec182a76985431203561852210c0c10a8294060807e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc8e04caecaa0f08306ece6c8264a864218054031090c0c40a1062059007e009) c3aZ)
 (c3aU 0x12bc303a292b03b2a318b9ab09a190a054c3b2a189050c9028a796542103a1f103841409090a2098468254007e048) c3aZ)
 (c3aU 0x615774018650586415266538438722343210a9876534120799105530eca68204f322066a1d950c481594214d43b2a18812b28418a97652431076ac91314eca46820ed990a629d948d005db320d4c3b2920983e1602a98765241037c2c036f30ca24680ced20ade619448c119da40dc4b3a899202f0442b89675132045e0883134eca84260da0c0a269d950840db4180cd43b2a19081fe2429a8765432013fc483821409210a4054038807e227) (c3aN (c3aN c3aZ
 (c3aU 0x655036775061572466543142324310b9876543012c04903841421283110c08a0464058407e029) c3aZ)
 (c3aU 0x23831b93038aabc1a4a433922c1a990a09055c3b29a1085b4342ab976531240b62603805441221182c08a4051007e048) c3aZ)))
 (c3aU 0x10ae406aea06d288530c4af0c68ce6a82642152ed0a6208442610aa5da14c409084c20dbcc32980a1109482b7986530124212903730cea62480560c0ae619d4c4810ac180cd433aa08190c72429a86754102318e483714eca8026431c60ae29d950048c638c0d4c3b2990a00bc0c2a9876532104178183821511240c40a8807e186) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc20c8ae608ecca8aec4e4a84a8626421809403141084c40a2061038207e009) c3aZ)
 (c3aU 0x20195194159ca0dc515a09915d0c84d0c482a259d48d00675c80d44b3a9a10843d3829ab6750241398c603805411120c40a089822c007e068) c3aZ)
 (c3aU 0x9d8c051c14998d1d518e1e0d51504c84269e194d084198c424d3c329a0903318829a786534102663103530cea86420ede112a619d50c481dbc2154c33aa18813b7841a976852431072488952ed0a48260e4910aa5da149040dc9220cd433a91a083bc3049a867523140778605350cea46208ef0c066299d4c9041dc0a24c533a990a03b814298a67532104770283811421240c40b2059007e1e7) (c3aN (c3aN c3aZ
 (c3aU 0x18190415c95d11cd959d4d50c48c842a19e5404c92f8a20c534ba8811a5e12817869a523104be6183811421205141088c40b2069007e069) c3aZ)
 (c3aU 0xc30a0ec24046ec4a2e8c8ea66a848261516eca2846163140aa2dd945080ec6280dcc3b289218572482b9876512403ae4903712eca842610fd10ae25d950840e1fa20bd4c3298a1056d2827a986531402ada5038094412111a0c2068834007e108) c3aZ))
 (c3aU 0x635065405266537434765527481423210a87965342105c7109730eca86420b454126e1d950c805499225c533a921881df1449b786534201380189885421240c4091070207e0a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xeac04ecaa02cece88a6ccae6264886421803411205088c20a405403a007e009) c3aZ)
 (c3aU 0x8cec904a0e8700ca8d2f02468aea2642640f530ca826414d62066a1d95048c2971624d43b2a09185342c28a7965320149965038054112090c0a8294062007e088) c3aZ)
 (c3aU 0xec2a0b02e0ec4ac86e4acd092246886241512cea4280710a4069e5a14c500a1cc20d44b3a9a10843f4c8a896753421087a98370f2ca86205039206e1da54d040a1e220dd3b4281209bff241a87965423017f6183805411120c40a087042c007e108) (c3aN (c3aN c3aZ
 (c3aU 0xe860ca8aec6ae64ec42e2a6c2ca442681409241103084c20a1094078007e009) c3aZ)
 (c3aU 0x70625072566556724186398352613443120ab876531420b7719152f0ca286415d22066e1d9450c82c5a684dc3b2920985a54c4b9786531420b04903805409220c10a4068254007e0a8) c3aZ))))
 (c3aU 0x141e041c4e558a0d159c189165a1d1d15908c48261e9950c840814424c3d32a1890102882987a654310220510330ed4a8642040611261da950c48080c214c3b52a18811018419a876534210192d09350eca68240325a0a6a1d94d040864b40d4b43a992080f3604a96875321401e6c0552d0ea642083cd806629d950c840772c84c53b29a1080e658498a765341201ccb05314eca682043996069a61d4c90406f282534c3a990a00de502a69875321041bca032cf50a6482035921259ea14c85006b2414b3d42990820d64819678a5324101168892cf14a6428022d10a59e294c841045a20bcb542992080d1284796a85321401a2504f2d50a64208344a05da6a14c9040490c23b4d42990a0092182769a85321041243038114212406901c007e3e6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x503271766520564254563164423310a9786543021bb58032051090c0c20a8894061058207e029) c3aZ)
 (c3aU 0x1961c5955021c58205d0d95e118d0c88c482a259d4050ca62480d3cb42809a141b841a9867543210832703536cea206492fcc066de1950c40a03140dd433a881a1450241a7b865210438c6303841421110c08a049a02c007e0e8) c3aZ)
 (c3aU 0x5681710876496450457765238853423242310a987654321072d885530eca84260e5700aa61d950c409ca600d4c3b2a1098272842a9876543210722991530eca86420e31312a61d950c841c6a615bc4b2918a036c482b7896524103696903530cea24860935109ea2594d0481bf1414bd43298a10381182a98765412304bc185409211140c20a4068207e1a7) (c3aN (c3aN c3aZ
 (c3aU 0x101b3bb3132c23b29b8a28aa21909854bc329a1085f89509a768530421bdb083805411140c20a4099070248807e049) c3aZ)
 (c3aU 0x9818d5498dcd18995905c514c9042a5e1948d006adb0254c3b292081d616019a678532410a46489821411241182a9094070407e068) c3aZ))
 (c3aU 0x11d5a0c19ca1615881e4559950dcd504c90482269d9508c414d48144d3b2a1180a99901897a6542310529105530eca84602a2951269e19508c05432a154c33a91a0823e502a986752340144ca0352d0ea468206d120aa1da5450c813ba214d433a9a09026930287a69532140362285841409090c2058234007e167) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x25706546540548317547362163432210a9786543201bb2a858092031050c0c2091064058207e029) c3aZ)
 (c3aU 0x4e2c06c2c6ea2ca68c84e86a4a821530cea8460348a812a5da149040e93500dcbc32a1188523604b9786542130a48c05811285120b028c064059007e088) c3aZ)
 (c3aU 0x8ecae0ca8a8eca906f0ac850cea462466421530eca82640fda40aa61d9504c09fb480d4c33aa19083f3842a98675432017e708372f0ca28640fd920ae5e19450c09fb240dcb43a9a1083f3442b96875342017e6883809411140c20a4078007e107) (c3aN (c3aN c3aZ
 (c3aU 0xe880ce4c4026c4aecac862a466a821811421289140c08a0464058207e009) c3aZ)
 (c3aU 0x804ec08ae0c2aec4a4ecc8a626a4682150f2ca8462170220a629d95084c286c215c4bb2989205a15027a986534120b0a505841411208c8892064038207e088) c3aZ)))
 (c3aU 0x19160e5020595d420dd991ca0d51d4c9884c8426a1d94d0840bc4824d43b29a090178902897a65243102e710912f4ca482605ce20a69e19490c40cbc224d3c32920981978429b786534120272c8936f0ca684204e590aea1d950c840cd3025d43b2a189019a602ba87654310232ac0374f0ca684204b5212e9e194d048096a415d343a9218809c444ba687524130138885570eca86420460c12ae1d950c4808c18155c33aa1188098244ab867542130130485821440a4051038207e266) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x8cc02e406ea90a8cca84ecaa24668421803405209140a208c051038207e009) c3aZ)
 (c3aU 0x38b2a80b3baa332428c1ba32a1a1911890544b3aa0190d03901a7968530412a01083712eca206853f1206e259d480d060b220d4c3b299020cc1301a8976532041820303811405140c20a4059028807e0c8) c3aZ)
 (c3aU 0x6723084547625365836172387415432109a8675341027b3185350cea68240f663066a1d94c9041944424d43b2a189031b8829a876543102637103350cea86240c7a10a6a19d50c4098f420d4bb4292018ada442a97685240135b488334f0ca68042b54a0a69e194d00496a940d4b43a990a02ba0c2a9687532104574183811421240c40b2068807e1a7) (c3aN (c3aN c3aZ
 (c3aU 0x13b2032bab0309c3b22c2b9a0a299910854c3b2a1900e01544a9876543021c04a85841409203104c2091064058207e049) c3aZ)
 (c3aU 0x62046825706435162576487335411230a8b76514230b4ea05516eca48603699406e61d9504c82caa415c4bb2a109843d4427b986531420ad8505809441211182c2068834007e0a8) c3aZ))
 (c3aU 0x1c0995519d58c195c51895209d0c50c8c4261e9950c8418e4424c3d329900a31b881a786953421062d0894f0d2a86204c6210699e614d08410322243cd32992082d318496a78523401572289821441210e0294058407e0e7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2cc08e4ac68f08eb0c48ea6a68426421803209105090c2094064038207e009) c3aZ)
 (c3aU 0x65765106543745546737624423123109786a514320a910854d0f2a2640951e106a5da1448d0257b014d343a918a05102828769a532140892185811409221140b028c069007e0a8) c3aZ)
 (c3aU 0x43c0bb2032a28230bb3a41cc29a2899191054c3b2a1908475581b8a765321408e8a03712eca642811c5206e25d950c842378e45c4bb2a190846a1c4b89765034128c6303809483241120c108c060407e0c8) (c3aN (c3aN c3aZ
 (c3aU 0xc4acc4a0e4ac288ac28a68642618092031050c0c40a1098268452007e00a) c3aZ)
 (c3aU 0x283a3032b8b832a32a11339ba1a9099a10854b43a8a1814cd8819a678503412a9b083730cea826053b9406e9da14c104aa9a20cdc3b280921ce9301ab7865302419d0503805421240c1094048839007e0c8) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLLLRR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x602577156520564625546143423310a9786534021ba9803241109084c40a8892061058207e029) c3aZ)
 (c3aU 0x2b39b0ab2b983a1321ab9ba90a2190854c33aa18814b2c01a9876543210957205411141088c40a2098468207e048) c3aZ)
 (c3aU 0xcb0a72c8ee0c704a08a2c6e8cb084e4862241350eca68402da950ae25d9504c81b4a815c4bb2a1180b68501a98765214306ae905730cea6248091d10aa61d9508c41b39a454c3b2a1900b663428b9765432106ca605172eca86402d90c066e1d950c481aa9414dc33aa109823f24298a675132403f4285811441209182c2034007e187) (c3aN (c3aN c3aZ
 (c3aU 0x36460765156738447365843541232120a9876543210bca6838034052090c0c40a2098451007e029) c3aZ)
 (c3aU 0x2664170254745763375726553142310a6789514230ab90854cf12a46209576106a5da1448d024c3014d433a918a05343028796a52314092e285811409221140b028c059007e0a8) c3aZ))
 (c3aU 0x6581730547806547439862856276353422110a98765432104b7805530eca8640296b006a25d950c8412cc81544bb2a1900a58901b869752134049a90570cf2a4628093510a2e5d94c8500e59814bd432990a023d18297a6853124047a285441111088c20a4058207e127) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x16615564707327613475254334210a9876540321bd98034092111050c0c20a4099068207e029) c3aZ)
 (c3aU 0xc30e8620eac8ae6cc7308e68eaa6842440f530ca8024746a2066a1d950048e40300cd43b2a09905152c29a876541320a1c58314f2ca60249380a05ea1a54c085207120c3d4b29809241b181876a95320148a8183805411241088a9094062007e108) c3aZ)
 (c3aU 0x70645470851605736865433465843731222108a97654213053520552f0ca86240a7220aa61d950c84142b214dbb42892183e96029b7685124037ccc0352d0ea2486090120ae1da54c85011f221454b3a8a1182663028b6795243104d0485841409090a2054038207e127) (c3aN (c3aN c3aZ
 (c3aU 0xca0cea40ae2cac68ca506e8284668421805403209140c20a4051038207e009) c3aZ)
 (c3aU 0xca0aec900ca28d2ae4ae6ce850648626241750eca608436b5206e61d9504c0a81220d5c3b298a105bc342ab876531420b76683374eca802656e8c06ae19d4c050a24120c55bb29810a566181ab876512430982283805409221190c10a4054007e108) c3aZ)))
 (c3aU 0xc9040d0ea60e8caea64ca86f06a28264821512cea620845be40aa259d4c4090b7c80dcc33aa0918165642b98675412032cac83750eca68420519822ea1d94c49009f3015d43b29890213e601b79865401321fe9056f30ca802463fd206de5a1500c84a42225bcb42a009913b442b7968540123276883730cea8026449490ae619d50048c92920dc4b3aa0099175142b89675401232ea283821441190a4070807e206) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe02ac0ac4e0c8ac4aae68e6c684286421811221140c0490864048239007e009) c3aZ)
 (c3aU 0x75606158406527486545732843713423210a98765432109f3803441205111088c20a4038207e028) c3aZ)
 (c3aU 0x23b082933124038aa98c3a4131b9a90a1844d33aa1018ad084289a675420135a1083752eca84062b4120aea5d950804d68240d5c3b292018ad0282ab8765240135a0503316cea48062b4050a62d9d49004d680a0d4c3b2a189027b0c2a98765431024f6183811441308c88a4062007e147) (c3aN (c3aN c3aZ
 (c3aU 0xc0ec280ac850ea6cc8e64a90a284664218094032111050c0c20a4038807e009) c3aZ)
 (c3aU 0xc50ec48a06e4d00e82cca908ac4a8622641714eca84261659406e61d94490c2bc1a45cc3b289218595342b9a76514320afe603805441221182c0891034007e088) c3aZ))
 (c3aU 0xea2ceca69060b0c4e90ca8ca6e8508462421530eca82640c2700aa61d950c80584600d4c3b2a1908303902a978652314060e90572cf0a8624095110a6e19d5048c0ff9814534ba8a1902fe2828a6795241305f84854091110c0c20a4038207e107) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x646578358665740219787425142532310a9876543201bc4985811441205103088c20a4068207e029) c3aZ)
 (c3aU 0x13a3312b3a2809b323c2b9a0a99a09054c3b2a0990541c02a9876541302a81803530cea8642125e10aa259d508c0650c20c5cbb29a10842b24298a675123408d4285409211140c20a4099070207e0c8) c3aZ)
 (c3aU 0x2830bb038c202b12c3909b2a1bb219190a0544bb2a1900c58c01a87695431208a9083314eca0486315d40661e994090c62b240bdcc328091a45130167b895123047f6283409205140c408a058431007e0c8) (c3aN (c3aN c3aZ
 (c3aU 0x642ec4a0c4aca8e86c82a8642618052031090c0c20a1098268454007e00a) c3aZ)
 (c3aU 0x5989c21588558a0d851d8d514d0904c2a61d950c842b01c254c3b2a1900d61382a9876543210ac2703750eca62841698c0aea1d94c500ad3180cd3c3289a105a62829a786513402b4c503530eca8624149490aa61d950c40a92920d3cc32a189057e182a7986543102afc303809421241190c10aa094007e168) c3aZ))))
 (c3aU 0x32a10343a182318bba32a1bb42b99091a8854bb4298821137842a976853102426f083712eca684204fd422e25d95084c09f2815c4bb2a108193e501b97865401321f890572f0ca802463f1206e1da550c0849ea245c3b4aa009913c442b8769540123278883370cea620844e8c0a6e19d4c40909d180d5bb4298821139242ab768531024272483821511240c4038807e1c6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x65502675640613872653745143234210a9786542031bbca89811203109084c2094064058207e029) c3aZ)
 (c3aU 0x1d81d591c995914dd16604a158c50c8c842a61d950c8066bc80d4c3b2a190844d4c1b86975123049b490370cf2a2406936510669e194c841262140d3cc329890245e181a869754210385c183811441105088c20a4068407e0e8) c3aZ)
 (c3aU 0x194099521dc194519095d94d51cc48d0c42de619508c05cfa825bcc32a18903a2502b789652340171e9096f12ca68240e4d20ada25d48d0050ca2254c3b29a10839d304a9786524310714509811485221140c4038207e0e7) (c3aN (c3aN c3aZ
 (c3aU 0x2c2ecec8ac4ae6ecab29054a46868421803441211104c20a4090870207e009) c3aZ)
 (c3aU 0xcac0e690d06a0902f2686e4b04c284a642152f0ca68241521622699e14904c2ae2a44d33c290a1855e544a8976503124a9ea038054112211090c0c4058207e088) c3aZ))
 (c3aU 0xeac90e610ca8ac40ca86d30e2468ae264428152d0ea84620a7660a6a1d9504c8163c81543cb2a10982ca882a879654310259310334d0ea42860ab180aa61d9508c4161a6454c3b2a11882be4c2b879652314049490570f2ca482068bd206e1da55084c0e422143cd32989201b7182796a85321404741858094110c0a2068254007e187) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xca50e0e82e0ca86cac4886ce28664a421409221140c04a4091048238407e009) c3aZ)
 (c3aU 0x2c0c4270ec4a08e2ae8aca6ca8468621750cea684214a580a69da150c806912c2544b3a8918242b501a978652341093a9058114092851208c064058207e088) c3aZ)
 (c3aU 0x1009d821585d950d5d1a191dd90854cc8842a61d94d084214600d4c3b2a189042754298b7653410284ca032091050c0c2094061058207e068) (c3aN (c3aN c3aZ
 (c3aU 0xc8c48cea02ace6ac6ae8a26468241805411209140c20a4098268407e009) c3aZ)
 (c3aU 0xc60e820c4a68aeccea8a86ea824642152ed0a8642151e10aa5da150c806a3c20d43cb2891a05b8482a8796512304b70903152eca426816acc0a2a5d9484c12d5980c3d4b2990a05c218287a96532104b84303811421241108c40aa059007e108) c3aZ)))
 (c3aU 0x228b030c23aba2b1c21429cb1a09ac3b11901085d43b2a1810953644ba8765432012a6c85750eca8642054d906ea1d950c840d3b025d43b2a18901a7602ba87654310234ec03750eca8462068d412ea1d95084c0d1a815d43b2a10819a3501ba867542310340889750cea8426068110aea19d50840cd0220d5bc32921881a3284ab78652413034650556f0ca4820668ca06ada1d490c40d012255b43a920981a0242ab68752410334048381142138094064007e246) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2c102aace40c4ec4ae82c46a886261883421211104c40a087021c007e009) c3aZ)
 (c3aU 0x2bc0b0832ba3b282ba4c3b1aa31a1199090543cb2891a04b6881b879653412096c903841421210c08a046821c007e048) c3aZ)
 (c3aU 0x3057660547380718524656547836241422310a879654213078110550f2ca84206f02206a61d95084c14dc2154c3b2a1081a9b841a9876543210770c91530eca86402ee590aa61d950c841dcb20cd43b29a0903dd6029a8765341027bac03314eca62840d1140a629d94c5009a2280d4c33a8a1901ca442a9867514302394883370eca64280dfca0a6e1d94c8411bf940cdc33a9892025f2429b8675312044be48384140921092064038807e227) (c3aN (c3aN c3aZ
 (c3aU 0xce40902ce0ca8ca6e8d0a6e4a28664421803405209140c10a4052039007e009) c3aZ)
 (c3aU 0x31023b083b294229b2312c11aba8a1990854c33aa1900d57841a7896523014b50903530cea024873e11066a1d94c8052d1180cd3c329900a598281a98675420139de483809405211140c20a4038807e0c8) c3aZ))
 (c3aU 0x8c802ec5100ce2aad068c4e8b306e8a624641530eca86402ad590aa61d950c8415a320dd43b2a190832e602ba87654320165ac0334d0ea46820ad954269a1d4c90055baa15cc33a990a01b8502b86795132405fe88570cf2a26408bc9106a619d4c90415b16454c33a91a00ab72c29b68752314037050516ed2a62480bfc90a2dda54c481179120bc534a909a01ec142876a95123403d818581142130308894064007e207) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xce0ca0acf042ac486ec8e6a2684864218094212050c0c02a409103a007e009) c3aZ)
 (c3aU 0x32b832a302c2389aa3aa313993091a190854c3b2a0109d4f901b9786512034aa090372cf0a804633dd106a61d94c409245180cd3c329809254d2819a768530214a964838094111050c0c20a403a007e0c8) c3aZ)
 (c3aU 0x33c2a8233c038a3329ab1a2ba109a1190854bc32a0099465881a97685401328b1083730eca46083229806e25d948c50243a80d5bc32811a0c892819b8675031248f84838094112409208c060439007e0c8) (c3aN (c3aN c3aZ
 (c3aU 0xc0e62ac40c6aca8ac8a842684261811421205109082a409a069054007e00a) c3aZ)
 (c3aU 0x18d9261d588dd92049cc950995c49144c402a25d9404c92e6280d43cb2881925cc481a8769532014b968838054092211110c0c4078007e068) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLLLR : E19B.Tree :=
  c3aN c3aTLLLRL (c3aU 0x30eca890e468530ecaac28f0e6a4ceca86264201350cea80642122a226a19d50c084245424d433aa1900848a829a867543210091503350eca806421229226a1d950c084245224d43b2a1900848a429a876543210091483350eca864201ee8226a1d9508c403dd024d43b2a109807ba029a8765421030f74034f12ca684201e22229e2594c90403c44253c4b2990a0078882a78965321040f11034f0d2a684201e21229e1a54c90403c42253c34a990a0078842a78695321040f1083172eca684201e8c222e5d94c90403d18245cbb2990a007a3028b9765321040f4603730eca864201d4a22e61d9508c403a9425cc3b2a1098075282b98765421030ea503730cea864201d4922e619d508c403a9225cc33aa1098075242b98675421030ea483821240c40b8007e405) c3aTLLLRR

set_option maxRecDepth 100000 in
private def c3aTLLL : E19B.Tree :=
  c3aN c3aTLLLL (c3aU 0x21d50981950c9921d65158625d65cda6108cc4842a25d950c408214c4544bb2a0981042984a8976541032085305512cea8620410a522a259d504c08214a2544b3aa081904294298a765432100b7211314eca8462016e412629d95084c02dc814c53b2a108185a901a879653421007b11150f2ca648200f6212a1e594c85001ec41543b4a9a10803d848a876953241007b08950ed2a642800f610aea1d94d08402cb045d43b299208059604ba8765321400b2c05712eca84206160e42e25d950840c2b9c45c4bb2a0901857384b89765410230ae705712cea84206160d42e259d50840c2b9a45c4b3aa0901857344b89675410230ae685134eca86420158c22269d9508c402b18244d3b2a109805630289a765421030aa603530eca86420124a22a61d9508c402494254c3b2a1098049282a9867543210092491530cea84620124912a619d5084c0249215c4bb2a1908032188b8976542310064309712eca842600c860ae259d50c840190a45c4b3aa1188032144b8967542130064285821440a4098207e565) c3aTLLLR

set_option maxRecDepth 100000 in
private def c3aTLLRLL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2e10c20e4a84ecca42eca46a886261883421241108c40a1070218407e009) c3aZ)
 (c3aU 0x6274615673202754543764551343210a9876541230935805530eca82605267006a25d950c4824bc8145bcb2909a0469282a798654213084e3054111090c0c40a2099068207e0a8) (c3aN c3aZ
 (c3aU 0x2ec2c4028c6caac6868a4a48621803409211104c20a8894064059007e00a) c3aZ))
 (c3aU 0x32bb29a834c1923c1b223b12a9c0ca0918904c3b52a11883378429876a54230166d08352ed0a6248088180aa61d9490c41739a254c3b2921882e6342a986753214058e605530eca48620c68b22a61d9490c418b96254c3b2921883162c2a968753214053050512ed4a46280c0c90a25da948c4117a120c3cb52891a02dd1428769a5132404a2185809421211140b028c007e1c7) (c3aN (c3aN c3aZ
 (c3aU 0xcace2b0a0e8ce8c8ae686ca8264644218034052090c0c40a2051038207e009) c3aZ)
 (c3aU 0x6575631876083523564583274614234210a9876541032aaf8034092051110c0c20a4038207e028) c3aZ))
 (c3aU 0x3c328a2034390c3218abb3229239a99289904c53b2a18901f990298a765431023f32030f52ca428607c620a1ea5948500cf8c40c3d34a90a181f884287a695214033f1083714cea268407dd40ae299d44d008fba80dbd4b298a101d7482b7a965314023ae9036f4d2a6284078510ade9a54c5008f0a20c5d33a98a101f63028ba675314023ec603811420c4059034028807e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xeaca08cec108e2ae68ae8ca62684644218114032051089408a064038207e009) c3aZ)
 (c3aU 0xce8a08ac08ec8acec6ae6e8a62442641809505220c10a826401c007e008) c3aZ)
 (c3aU 0x1502876056185207645762354373424310ba876543201627305750eca86420c4e606269d9508c41d9c824c53b2a10983a590298a7654210374b20350f2ca86240eda20aa1e5950c409db440d4c3b2a18902a3842a9876543102547083750eca86240f5580aea1d950c409eab00dd4c32a189033e182ba98654310267c303811420aa094064058807e1a7) (c3aN (c3aN c3aZ
 (c3aU 0x6263506247871665285735341124308b976534021bfa603805409241182c40a8892031007e029) c3aZ)
 (c3aU 0x2b393822b0309c2b2a432b94218a19910853cc32891a057a650b9786542310b5cc03805441120a4091060838207e048) c3aZ)))
 (c3aU 0x1d88410c61d9d60e15d0958a8c666099150c842a61d950c084b846254c3b2a19009708c2a98765432102e118352f0ca648205b6212a5e194c8500b6c4154bc329908216d881a976853241020d08952ed0a6428041a10aa5da14c841083420d4c3b2a190816a5909a8675342102ceb09350cea6824059d60a6a19d4d0408b3ac0dc4bb299208154504b89765321402a8a05712eca642085514066a19d4d0840a3a684d433a9a10813f4c49a86753412027e985350cea682044fd306a61d9508c408ea4254c3b2a109811d482a987654210323a903530cea84620311112a619d5084c06222154c33aa10818c44419a8765243102b6509350eca4826056ca0a6a1d949040cad940cc53b29920814e18498a7653214029c305314eca64208538606a5a1d4c90405c06254b43a990a00b80c2a9687532104170183811421240c4069007e466) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xacee0a6cca0d08e2ca48e64a246884621841403109084c20a1064059007e009) c3aZ)
 (c3aU 0x60183056270842574384376463745231120a89675234019d3203805411120c40a085822c007e028) c3aZ)
 (c3aU 0x108ec0c2e0cf04a8c4ae4a86ca864266821350eca84620d362126a1d95084c1a6c415d43b2a1188386484ba87654213070c905374eca86420ef4c126e9d950c481de9814dd3b2a18813bc3018ba765423106e2509174eca84260dc4a0a2e9d950c409a7940c5d33aa11882cd2448ba6754213059a485883441220c10a4039007e187) (c3aN (c3aN c3aZ
 (c3aU 0x6eca0ca64c8ca62a8c28a446821809421241184c40aa091070207e009) c3aZ)
 (c3aU 0x72567810654148637084767238541533220b8976543210b069836f14ca86025609206e1e594d04823d220c54bb29a009563301b7986523140b083856f30ca462816147069e6d949004ebf8c0d44bb2990a044f141b7896512340874183805489241120c40a0851007e128) c3aZ))
 (c3aU 0x4133212c3b39a83a8a32a4193aa1889905cc3b299200ae5c04b98765431025c9803530eca86420b61542a61d950c4816a2a25cc3b2a19082cc504b987654312059aa05730cea86420741112e619d50c408e8a20d5c33a91a00a8f2449ab675324013b2289421241184c4091070207e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x58578567430172574566247216334120a9876543210bac683803441205088c20a4098451007e029) c3aZ)
 (c3aU 0x2813403a2b91a33c1318ba328a1990a854c3b2a190851b982a9876541320a6920534f0ca842614be20a69e1950840e99440cd343a9a090529602879a653124084e3058114090c0a2098868254007e0c8) c3aZ)
 (c3aU 0x38a30abb4233a2841b9133b229929990a0544bb2a188143bc01a876953410281b0832f50ca408630e14065e2994810c61d240bdd432a0091c0130169b875241037fa283441205108c2089058434007e0c8) (c3aN (c3aN c3aZ
 (c3aU 0x194161019c9d454d9518c50c8c850269e19508c42f9420d3c4b29908260248189a76532104c12603841411209104c20a9058834007e069) c3aZ)
 (c3aU 0x10b3883b232b3a41c22bcc233aaa19909055c3b28921858a8d0ab876523140b4718952f0ca6284159e2066e1d9484d02c52644dc3b2992085a34c2b9786513240ace903841405210c08a2068254007e0c8) c3aZ))))
 (c3aU 0x19c14608d5815d9052145d9094a1d8d0c84c269e195040c8794a24d3c32a09810f29429a7865413201e5283314eca608423c6412629d94c090478c814c53b29810a0f1901897a65342101e111112f4ca608423be21225e994c090477c4144bd329810a0ef881a97685342101dd09152ed0a8462039a112a5da15084c07342154bb42a10818e6841798a65304211da508f314ca604823b4a09e62994c085076940b53cc2a01908ec2446a7985402311d8484d4f30a804263b0905daa61500c84430a23b54c2a011888614276a9854021310c283841420e109a034007e2e6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x9c4d9455d81d885518d55910c84c2a61d94d004aece00cd3c329a0815d8a0187a96524103ba43032091050c0c10a2098868454007e069) c3aZ)
 (c3aU 0x14218411c619d5218dd605515d8c90cc8482a1e594c904201620d3c4b2a18814b8c01a89765432018150836f12ca806252dd206a61d94c104a04a20c53cb29820940028187a965304127fe303409241104c40a2068419007e0e8) c3aZ)
 (c3aU 0xe0c2a0cb08606b0e4cca8a8cf0e8648642421350eca86402e1b10a6a1d950c841c3620d44bb2a1890385c02a897654310270b803530cea8426096210aa619d50840d2c420d4c3b2a118834b482a9876542301696903530eca846208cd10aa61d9508c0519a20c55bb2a19083843028ab76543201708603370eca46280e08a0a6e1d948c411c1140cdc33a899202622429b8675132044c4483409241110c40a2038807e207) (c3aN (c3aN c3aZ
 (c3aU 0x6203623641572465365134412509a678521403bf0c038094113030c0a2098468854007e029) c3aZ)
 (c3aU 0x1c18498589d54a119d4e05cd14d10c842a5e194c9042b04a85cbc329920855a942b9786532401ab5283530eca842614f240aa61d950840e9e480d4c33aa1098495842a986754210392b083530eca624814a090aa61d94c481294120dcc33aa099046c142b98675413028d8283811409140c20a4098871007e168) c3aZ))
 (c3aU 0x6478154851670465576418739653732231209a876524310507905152eca48602a0b2062a59d490c4140e2154c3b2a1098280c02a98765421034ff803530eca648209fa20aa61d94c90053ec40d4c33a992081f0842b9876543210476905730eca86402891206e619d50c840d7a2145d3b29a1081ec2828ab7654231035a305421210c08a406821c007e1a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x637653756074256157673124543210a9876543210bdf2038094111050c0c20a4098268407e029) c3aZ)
 (c3aU 0x32c3902b1932823a8b9932b20a1921884d3c3291a085229819a876512430a41205350eca24807486406a5e1950480e8ec40dd43b2a1900d1c60187a96531204868303811421088aa094064058407e0c8) c3aZ)
 (c3aU 0x42b9b3832a1b3aa2c0bc2a31421338920891854c3b2a1900bc8c42a9876543210791883530eca84260fdb00aa61d950840dfb600d4c33aa10983f0842a98675421037e10834f12ca46280fd120a9e25948c411fa240d4c33a892183ed442a98675124037da883409211140c20a4078007e147) (c3aN (c3aN c3aZ
 (c3aU 0x134036765045627533654542621310ba786543021c02903805421283140c40a0861058407e029) c3aZ)
 (c3aU 0x27063182701566155274745653414230a8b76534120b7aa05516eca684036f1406e61d9508c42cea41544bb29a0904854429b876513240aea505809421211182c4068834007e0a8) c3aZ)))
 (c3aU 0x4548881c3b2a3044ab9ab139c24ba12b211908543cb2a118816d884a87965421302db10550f2ca842065b6206a5da1508c408242254bb42a1098104842a9768542103209083512eca680423a1c12a25d94d080474381544bb29a1080e8701a8976543021282c89512eca8640250590aa25d950c840a0b20d4bc3299208196604a978653214032cc0552f0ca64208659806de6194c90408ea825bcc32990a011d502b798653210423aa034f30ca846203651129e6195084c06ca2153cc32a10818d94418a9765324102f8609152eca642805f0c0a2a5d94c8410be180cc3d329920817b284987a65321402f650530f4ca642085eca06699e148d040c91224d33c2918a01922429a67852310432448381142124094039007e3c6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x20ecaca0eaceac4d0a28904e4868266418212110c0c40a8890260450807e009) c3aZ)
 (c3aU 0x4637604754017386546375735615232210ba8765312409fac03809441120a4089060438207e028) c3aZ)
 (c3aU 0x656058713065473459824536864274312210a98675231405db085530cea46208bb610669e194c904198ac854bc3299208332582a9786532401664b03530eca84620edd542a61d9490c41df2a44d3c3291a083ad5429a78652340175aa83512eca46280db540aa25d948c411b6a80d43cb298920394482a879653120472890352ed0a642809cd10aa5da14c841139a20c54bb2918a03ce3028a97652310479c6030f52ca46280f0060a1ea5948c411e00c0cc533a918a029b14298a67523104536283809421241110c4058807e2a7) (c3aN (c3aN c3aZ
 (c3aU 0x312a2b0c389c3a043b24ba290a299b110455bb29a1085fd2c29ba76543120bfa389883441205110c08a4092060207e049) c3aZ)
 (c3aU 0x3a2b3ac32a3a838b13b21c21929099a0904dc3b289a105a13428b976531240b40603805441220c08a4098251007e048) c3aZ))
 (c3aU 0x6507283056452747624841566531432130a987653420157d409530eca68204b0e806e5e194d0049514c253cc329a100b11904a79865240136212034f12ca68402ae62129e2594d04815fc415cbc329a100ab7604968b75234014003098210c0a1098268454007e127) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xea26ca60b02cae30ea88ca68c4462841809421140c10a409a060428207e009) c3aZ)
 (c3aU 0xca108c8eca08ac6eac4cae5026484621885409211140c20a4070207e008) c3aZ)
 (c3aU 0x18541851d049a1895499d15c90d4cc422e5d9450c0a35500cd5bb2a11884693028b9765341208d0505885241110c08a204c038207e068) (c3aN (c3aN c3aZ
 (c3aU 0x4ece42c086cc8aee6a6a288a2461803405241088c40a2098468251007e00a) c3aZ)
 (c3aU 0xa2cee4cb0c08ea8ea6a8c90ec686426421805409220c10a4054038207e008) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLLRLR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2cf08e062c0eca8ca8aee8a6a46846421841221110c0490864048238407e009) c3aZ)
 (c3aU 0x280b3940843b24232b2391caa1ba1918a90544b3a9a1084aaa819a876523140953403530eca4628129a206a61d9508c424f16854c3b2a11884932c49b87650231490c5038092210c0c10a8294060407e0c8) c3aZ)
 (c3aU 0xeac70e0ca8a4ec06c8a9230c6ce7042846421730eca84602d5230ae61d9508c41aa460d43cb292188352882a87965243016a510352d0ea68420bd610aa5a1d4d08057ac20dcc3b2a0990350502b98765413026a0a03730eca826408dd10ae61d9504c091ba20dd3c32918a0345282ba78652310468a503712eca48260cf460ae25d949040d9e8c0d43cb28a1902300c2a8796514302460183809421240c4091069007e207) (c3aN (c3aN c3aZ
 (c3aU 0x40ea228c4d0a8e8e2aa8cc86a64261530eca864217d2606a61d9404d0af2c80cd3c32882195e5881a9876543210ba23038214110c0c40a049906a050807e089) c3aZ)
 (c3aU 0x99188c190d5858d091584d550482e5e194d0482ade0154c3b2a188155ac01ab786523140a444854112a1140c20a4098870207e068) c3aZ))
 (c3aU 0x2b42383243882143b2aa41ba9b43aa091990854c3b2a1908239c02a9876543201473803530eca864208e240aa61d950c8051c480dc34ba909a0232482b869752130446490370cf2a462808c910ae19e548c41119220cdc3b2990a01ca3029b87653210439460314d2ea28640898a0a29a5d450c0913140c533ca89a102262428a67951340244c483441111088c20a403a007e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x11bb30b1282a322b39baa8a2119884d43b2909a05eaa01a9786521430bb51038112210c0c08a8294060459007e049) c3aZ)
 (c3aU 0x10a6ce40a8c84ec608caec6ae86242a41821441305088c82a4051007e008) c3aZ)
 (c3aU 0x382b202b41a830c13a39b31a2c1a390992108543cb292188398882a879652430173110352d0ea284609ae10aa5a1d45080d35c20dcc3b2a099034c502b9876541302698a03730cea842608e510ae619d50840d1ca20cdc3b2899203dd3029b8765132047ba60356f0ca26480f70a0aade1944c811ee140d4b43a992083e6242a96875324017cc483809421240c409103a007e1c7) (c3aN (c3aN c3aZ
 (c3aU 0x2767014665053846475864375413322109a786543012c02a85803441209104c2094061058207e029) c3aZ)
 (c3aU 0xc0e48ca0c46b04e88c2ec68a2a686421512eca482616e640aa61d94d048258c215cbc32920985b4282a9876542130b0a305821409140c40a1098868207e088) c3aZ)))
 (c3aU 0xc1855e21c14518149965905d0d950e1c890c482a61d950c480bcca254c3b2a1908179942a8976543210313209512eca8624062640aa25d950c408c3c80d4bc329a108152884a97865341202a5105530eca648202b2112a61d94c85005642154c3b29a081181548a9876543201304a89530eca8604260950ae61d94d0840c02825cc3b29a090180502b98765341022f8a0372f0ca68420535212e5e194d0480a6a415cc3b2921880df444b98765241301be885370eca8642045cc126e1d950c4808b98154c3b2a1908084144a9876543120108285821410c4058234007e2e6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc2ae2eca8eaaec60f0c8a6c864648241241121088c40a028846a051007e009) c3aZ)
 (c3aU 0x380ac02b202a3413ab1239b32b99a10990854c3b2a18814f7c01a97865042319eb103730cea648213411062699d50084e71980cdbc32898124212819a8675304128ae4834212090c0c04a409103a007e0c8) c3aZ)
 (c3aU 0xe860ca8e2cac26ae264ec6aec424a6481530eca84620f22412a61d95084c1e44815cbc32921883c8484b9786524130790905883411140c20a4078007e087) (c3aN (c3aN c3aZ
 (c3aU 0x2ae10a40ac6e8caa8c6e48cc846264218034052090c0c10a2054038207e009) c3aZ)
 (c3aU 0x2382bc132030a91b2313a9c209299a08544bb29a09058b502a8976534102b18a036f12ca624815e120ade259508c06b9a40d4c33a91a084414427a986524130b1c505821483211140c0864038807e0c8) c3aZ))
 (c3aU 0x2a0438b00b2a3c32a043b23ab1b9a299118904c5b3aa11881e398289b675324105f9205136cea64802bee406269d948d040f94413c534a90a1827e842ba87654123051cc05516cea26840be940aa2d9d44d0097ca80dcd33a992081e644298b7654321047830581142094064058228807e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xce202ae60502ceeacca8b0c8a84684621403241105088c10a2094038207e009) c3aZ)
 (c3aU 0x1a13b12b8a2829b31bc12a330a9a09054c3b2a1180d3ec01a9867543201945083409211140c20a4098470207e048) c3aZ)
 (c3aU 0x1d595141c4e18819d21d195950d04c88c42a619d50c482261c254c3b2a099044c34889a76542103888603441205111088c20a4098207e068) (c3aN (c3aN c3aZ
 (c3aU 0xc4acc4a0a4c2e8ca828a6864261841203105088c20a1098268454007e00a) c3aZ)
 (c3aU 0x31b2833a1c0aa39431c3a42b192289118854c33aa1180cb4841a9876542310a78711530eca864214f4e06a61d9508c42da9a454c3b2a19085b63418a976542103b48603350eca82407678a06a619d50084e75120cc53b29890257c181a8967540213a2c283811405209140c20a4098407e148) c3aZ))))
 (c3aU 0x2551841161da191d65418491dd18dd48e08c4c822a5d94c904099c82454bb2990a0133902ba876543120264c89750eca864204c990aea1d950c84098b025d43b2a1890131602ba876543102260c0374f0ca4862049d212e9e194904c093a415d3c329a10809f444ba78653412013e88552f0ca684204bcd42a5e1950c084971a254bc32a190092e342ab97654231025a609572eca842604b4c0aae5d950c40896180d5c33aa118809d244ab86754213013a4857530ca86420488612ea61950c480910c14d43b2a190809a1449a876543120134285821411182a4054007e2e6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x20ce60ca2e0ecae4a4c88e6a48a866421811221140c04a4050848238407e009) c3aZ)
 (c3aU 0x3ab0ab24290439b33a4323b229a118990854c3b2a19084d6c01a97685301429a508372f0ca26841339206a61d94850c25f180cd3c3289201c10281ba867541032826483411241108c40a2088439007e0c8) c3aZ)
 (c3aU 0x568149675701546067852654375328324123089a76542310746c91134eca86402e8190a6a1d94508c1cd3014d43b28a101b976018a976524310746aa1152eca68402e8150a629d95048c1cd2814c53b2a0901b97501a987654321039e884f730ca24680df8a0a2e59d44c901349213cdc32909a037e18289b675312404d228580942121118294064007e1a7) (c3aN (c3aN c3aZ
 (c3aU 0x1881c9451959cc99d14dcd451048c2a25d9504c82fd440d4c3b2a1081dea60187a96532104bb23038054092110c0a2098868454007e069) c3aZ)
 (c3aU 0x9808d98d5d0d958549d51450c5082e5e1948d0069fb025cbc32918a05426029a678523410a24489821441211184a8294072007e068) c3aZ))
 (c3aU 0x6172847165254602537467765435421309a76852431057d40934ed0a68204af68069a61d4d08055e4a253cb429a100abb904a796852401357520330ed4a48602ae611261da94d04815c4215cbb42a1180aa96049786b523401376289821140a4098270449007e127) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xd95019e14d421c4918dd09cd058948c42a619d50048ef89c254c3b2a0091dec344a9876540213bde6858094032111050c0c20a4099007e069) c3aZ)
 (c3aU 0xb28318bc38340a21331a2a2b9212991884c53b298a105216489a87650123498ec0380542121108894064038207e048) c3aZ)
 (c3aU 0x1c145102055995015cc61591d0d98c8c8842a61d94d08420f600d4c3b2a1890417542b8a76542013822a03241105088c4092061058207e068) (c3aN (c3aN c3aZ
 (c3aU 0x185409d988158d89d1d0d5148cc5042e61d950c84304240dd43b29a0095e3441ba876542013bfa303805441289120c08a4061058407e069) c3aZ)
 (c3aU 0xc0e4806e204ae8caea84a86ca6284261530eca8642171220aa61d950c806e2440c54bb2899205208428a976513204a4108352f0ca286415c920aa5e19450c0ab9240c4dbb2909a058c30289b76521304b18603811421208c40aa059034007e108) c3aZ)))
 (c3aU 0x6145620637514723603547718253254108b96752134033a685172cea42608674d062e9d94c9040b598245d3b2990a01683028ba765321042d0603370d4a082643c89226e1a940850c749214dc3528109a0e924178b6a5401321e42a0f16d4a402863a4509e2da94804d0748a0d4c3b2990a019c0c2a9876532104338183889521240c40b1007e1a6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x65701686540643585745437413232210a9786543201bc8a858032091050c0c4091062058207e029) c3aZ)
 (c3aU 0xcae0ac20a8cca8e6a70528e8c484266421512cea8624141e406a61d9504c825826454c33aa18904b24c1b87965231049e690350ed2a628413c110669e194c08527f940d3cc329881241d181a8697542103828183805411141088c40a2068407e108) c3aZ)
 (c3aU 0x3822b04323020c13a9a3c32a1b941b118a8904d43b2a18903c288298a76543120535085712eca82640e6940a6a1d9508c41d49a44d43b2a11883aa3428a9765431207be605172eca86402f70c05ee6194c8501ab1414dc33aa109823e24298a6751324039c285811441208c2098234007e147) (c3aN (c3aN c3aZ
 (c3aU 0x15c91cc099d9491450dd84d95084c2a25d94490c302480d44bb290a01dde8419a786531402bfc503821405110c40a0898469034007e069) c3aZ)
 (c3aU 0x3b2a83a301b2a2bb34b90c2c2190a11918854c3b2a10985ac4c4a8976530421b1a903811441209104c20a4068207e048) c3aZ))
 (c3aU 0x607511708526046554897354382647423312098a76543210655205314eca86402caa40661e9950c841634414c3d32a1900ac6881a9876543210642a9134f0ca84620c4150a69e19508c05882a0d4c33a921882fd502a98675243015faa0352d0ea4862083d20aa5a1d490c0507a40dcbb42a099027f442b97685413024fe883350cea46820bc8c0a6a19d48d00579180c3d34a990a01b914287a695321043722838094110c0c2058834007e227) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc20ca0cae87084cea49068c84a626421803421241108c40a1088438207e009) c3aZ)
 (c3aU 0x108d9021958214c595121c9d94c5d4c88426299d4c4902a7480d44b3a98120c25841a896752431093cd03750eca46281535806e61d944c90266240d5c3b28118a4892819b8675403129ba483809411140a208c060439007e0e8) c3aZ)
 (c3aU 0x184d909d60191495d950dc989144cc42e259d4d040a3fe00d45b3aa1188485502b89675413208308855052210c0c4091060838207e068) (c3aN (c3aN c3aZ
 (c3aU 0xc08ca0ac8e82a4cc8a24a8664261805441209111082c20a9058834007e00a) c3aZ)
 (c3aU 0x1d9c195195c515d8a189154591cd04884c2a61d950084ee6480d434ba898215cd481b9678540231b948838094111050c0c20a4078007e068) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLLRL : E19B.Tree :=
  c3aN c3aTLLRLL (c3aU 0x722ea8a512070e4c830ce0eca310eca484261512eca6842011b022a25d94c904023602544bb2990a0046c02a897653210408d802f14d2a086420b6121e29a540d08416c223c534a8192082d84278a6950321405b0837512ca086420b5222ea25940d08416a425d44b28192082d482ba89650321405a903156eca68420118c222add94c904023182455bb2990a00463028ab7653210408c60356f2ca086420b4a22ade5940d0841694255bcb28192082d282ab79650321405a5030f6d2a086420b45221eda540d084168a243db4a8192082d14287b6950321405a283530eca684201c0322a61d94c90403806254c3b2990a00700c2a98765321040e0183441320ca0a4007e385) c3aTLLRLR

set_option maxRecDepth 100000 in
private def c3aTLLRRL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2e08ce2ca870acaec830cf2a68446241803409241104a109407024a007e009) c3aZ)
 (c3aU 0x5267652675307416257365414343120a987654312094b805512eca8624128a40aa25d950c40a4fc80c5bcb28992046d28298a765412308443054111090c0c40a2098268807e0a8) c3aZ)
 (c3aU 0x1581d18a159519c8d4095914dc60490cc429e25950c80593aa453c4b2a1809320544b79865324015aca096f30ca86240b6940a9e61950c0499a2625bc4b292180b15484b78965341206489056d30ea64802819112da61d4c841106220d3cb42a1908284144a6798543210552189821485241110c4070207e167) (c3aN (c3aN c3aZ
 (c3aU 0x1601646256745471565454233213098a76540123be7103841405209090a2098468254007e029) c3aZ)
 (c3aU 0x2b03b22bb12aa3b1b489c212a40a11990854c3b2a09904964c8b8796543021aa09038094111050c0c20a4068207e048) c3aZ))
 (c3aU 0x159c595021d849518624ddd589610d0c8c842a619d50c4810fe0154c33aa188121fc01a8976542130439205512eca84206872406a619d508c41041c454c33aa1180a01382a9867542310402703530eca86402850d0aa61d950c8410a1a0c5cbb2989201fe3028b9765312043fc60314d2ea482607d0a0a29a5d49040cfa140c533ca8a19020f2428a67951430241e483314eca6428076860a629d94c8410ed0c0cc533a990a01e514298a675321043ca283409141090c20a4098807e267) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xec80cea0d0e62a6c8caea482a86464218114052091029208c064038407e009) c3aZ)
 (c3aU 0x2813382a3293b23c13a0ab228a19909854c3b2a1908512982a9876543120a1720534f0ca8624143620a69e1950c40a8a440cdc33a9a090511602879a6531240830305841409090a2098868254007e0c8) c3aZ)
 (c3aU 0x22bb3831a81abc30b2a342a143391891a108544bb2a0918385882a897654120370b103512cea82460e1610aa259d50480dc2c20dcc3b29218834c482b9876524301698903730cea48620d3110ae619d490c05a6220d4c3b298a103e4302a98765314027c8603730eca84260f6ca0ae61d950840ded940dcc33aa10983db242b98675421037b6483809411240c40a2039007e1c7) (c3aN (c3aN c3aZ
 (c3aU 0x746074536016525475346152323410ba876540132c08903811421283140c08a0464058407e029) c3aZ)
 (c3aU 0x3282313c18312312b0abba1a89a12898545bb2992085b2502b8976513204af6903811421241184c4068230807e048) c3aZ)))
 (c3aU 0x608519206385176545748348973196275432120ba87654302117f309750eca864022fe60aea1d950c8405fcc0cd43b29218814e9049a87652413029d205350eca4820653a406e61d950c084934625cc3b2a19009268c2b987654321024d18312f4ca486205f221225e994904c0be44144bd329208197c8819a7865243101b908934f0ca4826037210a69e1949040c6e420dd43b2a190815b604ba8765431202b6c05750eca8620456d806a61d950c084bb26254c3b2a19009764c2a98765432102ec98374f0ca486205ed212e9e194904c0bda415d3c329208197b481ba78652431011288974f0ca4826022510ae9e1949040c44a20cdd3b291a0810d1849ba7652314021a305374eca46208434606ade194d08404806255bc329a0900900c2ab786534102120183821440a406a051007e426) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x9994995d0184cdc9551c550cd0482a61d950804ef1600cd3c32a1081dd328197a86542103ba8303441209105090c20a4098868407e069) c3aZ)
 (c3aU 0x23b4098339301c2b93aa2b432a1a990a10854c33aa0190cefa01a97685304129d9083730eca40683371206e619d480d0617a20d44bb291820cc6301a9876513042870503811205140c20a4048839007e0c8) c3aZ)
 (c3aU 0x19419520565d9141185d9ce0a5e108c4c908c29e25948c501e2a4154c3b2a19083c83c0a98765432015c6705530eca86420b88e06a61d950c805cb1a145d3b2a19083c73028ba7654320178c603314eca64820e64b22629d9490c05ce9613d44b29a0903572827a896534102674503172eca8642072490a6a1d948d041a98e854c3b29a1083761c4a98765243016f23852f50ca62840d8860a5ea194c5009a18c0c4db3a891a01ef142a98765412303aa185883409211140c20a4007e267) (c3aN (c3aN c3aZ
 (c3aU 0xe4a0d0208ceaa8c8ec6e6c4826a64421803409241084c10a2054039007e009) c3aZ)
 (c3aU 0x1a145c1d51411e0d99c9915d894c90c4c842a61d950c842c8620d4c3b2a190858fc01a97865302419a508372f0ca26805339106a61d94850c2b2980dc3cb2a0118d66281b987654123096a483411241108c40a2090439007e0e8) c3aZ))
 (c3aU 0xca0a90e2cb064e0c6e90ed264ca8668424214ed12a86240bb610a9da2550c40976c20d3cc32a11882eb688a89765423015ced05512eca84620b9da06a59e14c85013ab0154b3c299082275601a97865243105d6b21530eca48602b9d60aa61d9490c4173ac0d34bc2918a0275502a69785231044eaa034ed30a6428097120a9da614c84112e240d4b43a990a0299282a96875321045325034d30ea46280a6460a9a61d48c4114c8c0c3b4d2990a01d20c28769a5321043a41838094212111408c068807e287) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc4a08caea108e2c6a8ec6a4c286e644218092051030c0c209106403a007e009) c3aZ)
 (c3aU 0xe8c300c2a48ceea6cce8b5230a6a4668421530eca864214e3106a61d950c8429be00d43cb298a104cf841b789651324099e883441211104c20a4090870207e088) c3aZ)
 (c3aU 0x343830a822c31932a3c3a32c1baa11899085d43b2a1908445601b8a7653421088aa0384142121118290888464007e048) (c3aN (c3aN c3aZ
 (c3aU 0xc0a8ce4ecb0c8a2f085082ec682a42461805441203111088c20a4078007e009) c3aZ)
 (c3aU 0x2b202b39c032a3409bb1941a13899210a854c3b2a11885be54497a86540213aeea03805441211108c2058234007e048) c3aZ))))
 (c3aU 0x328b980c3b283b2a424932b239cbd1a121190853c4b2a181090a8c4a78965432012151854f12ca8642042a306a1e59508c4083442543cb2a1098106882a879654210320d10350ed2a64820412112a1da54c850082421543b4a99082104841a8976543021200c89512eca8640240190aa25d950c84080320d4bc32992080f8604a97865321401f0c0552f0ca642083e1806a61d94d0840782a854c3b29a0108eb544a98765342011d6a85530eca684203ad506de6194c9040622825bcc32990a00c4502b7986532104188a036d12ea64820365112da25d4c85006ca215b44ba990820d94419a6785234101ea48934cf0a462803d490a699e148c4107a920cb53c2992080dc14496a785321401b82852d4f0a6420837050659ea14c9040448624b3d42990a00890c2967a853210411218381142124094071007e446) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x32a8193aba093b31ab9320921b21885c533a8a1185dc501b7968514230bb2883809503211084c209406403a007e049) c3aZ)
 (c3aU 0x1c995815d141e0c591d91c9914c50cc88426299d5048c264480d44b3aa0118ca7841b9876534210856d03750eca2864131d806e61d9490c0662a40cdbc3291882438281b9768503124972483809411140a2088464039007e0e8) c3aZ)
 (c3aU 0x645108764739816067328643584527325124089a76534210720c89134eca48602e2d90a6a1d94c5081c3b014d43b298a013846018a976532410720a91152eca46802e2d50a629d94d0481c3a814c53b29a081384501a9867514320396885370eca62480e04a0a6e19d4c8501309214c5bb2990a038118298b675312404c228584141120918292064007e1a7) (c3aN (c3aN c3aZ
 (c3aU 0x18808d994595cd49d1195504d048c229e595008c6fd440d4c3b2990825db60187a96532104bb03038054092110c0a4098868452007e069) c3aZ)
 (c3aU 0xcaa0d0e42810e6cca8b0c4e8a682646421152eca826054d6206629d950c48299b224c53b2a10985346419a876540213aa8c03314eca84027555406a5da14c841217a20c53cb2990824a72819a8675412039744838054112090c094062038407e108) c3aZ))
 (c3aU 0x601371406872052638794575634658542312098a76524310561205314eca48602ac240661e99490c4157c414c3d3292180aaf881a987652431054ca9134f0ca46820a8150a69e1948d005502a0d4c33aa1890242502a9867543102484a0352d0ea8624071d20aa5a1d50c408e3a40d43b4aa118827f442a87695423014fe883350cea826408b4c0a6a19d504c0916980c3d34a990a01f814287a695321043f02838094110a0c4058834007e227) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x63615653706424357375251443210a8967543102be1803411205141088c40a2098468207e029) c3aZ)
 (c3aU 0x3b09b2a8338b194b8c3a1942b21229a09054bc329a108525950b9786534210a39283530cea826053aa40669da14c104a54c20d4c3b299208528382a9876543210a4e703570eca024873acc066de194c090621140d4c3b290821c001819b76852143080a283805411140c20a4099048807e148) c3aZ)
 (c3aU 0xe0b082ca4c2ec4b008af0ec8c8a46826641512cea68420ffaa066a19d4c8501fed00bb45ca899203fc8818a7b95123407f65032410a0c40a8291060818407e088) (c3aN (c3aN c3aZ
 (c3aU 0x19185915c0958d1d595cd48c4d0842a61d950840ef0c20cd43b2a0109e0128198a76530214c10303809441205110c20a4098468807e069) c3aZ)
 (c3aU 0x40c8ec402cacea8e8b066a8ea6286241512eca486216aa20aa259d490c429cc214dc3b2918a05b428298b76514230b42305809421240c40a1098268807e088) c3aZ)))
 (c3aU 0x403a18b1a00b43ba4c3339aa418acb2a1a910905c33ca9a0108db984b86795342011b73054d30ea6842029e4129a61d4d048053c815344ba9a108197884a689753412032f1054d12ea6820463e2069a1e54d0840534225343ca9a0900a6842a68795430211b6d094d0f2a8640236da0ae5a1d50c84053b025cb43aa18900a7602b869754321032e90970d2ea8624065d20ae1a5d50c408c7a40dc33caa19080a6444b867954312014c88516d4ea84620268a122da9d5084c04d1414b5d3a9218809a18496ba7524130134305841420a106821c007e2c6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x409cdd959480959d0515d1590c84c2a61d950c04af3e00cd3c329a0815e7a0187ba6521430bcc3032091050c0c40a1098868452007e069) c3aZ)
 (c3aU 0x3b2039b281b0c13b2a1aa3b42290a91a108544bb2a0918504901a87965342109aa90352cf0a24069359106a619d50480e23980cd3c32990825032819a7685312049fa4838094051110c0c40a2038407e0c8) c3aZ)
 (c3aU 0x48e202a6c4a86ea2ec870e8cc6a84214f0d2a80642ca61129e1a55040c98fc2153c34aa0811b1f841b876954302165289170ed2a80264c7d10ae1da550048d8fa20d4c3b2990a02c10c2a9876532104582183821511240c40b086a007e107) (c3aN (c3aN c3aZ
 (c3aU 0x260547665847631475873261453322109a786543012c04a85809441203104c2094061058207e029) c3aZ)
 (c3aU 0x58317081635670458518722763442623410a9876543210b51803441211104c20a4090868207e028) c3aZ))
 (c3aU 0x362746280536857357146268475141320a987654312063f189530eca86420c7e30a9e259508c058dc4253c4b2a1018b1b882a789653210463b10352ed0a64820c5e112a5da14c85018bc2154bc3291a08314604a9786523140628c0534cf0a46820b0c912699e148c501619214bb542992082030c4976a8532140406185821411240a8294072007e1a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x65650657145628737657823231443120a9876543210bbe683803405211088c20a4098454007e029) c3aZ)
 (c3aU 0xc40c2a8c46ecf0a6a8cae488a2646214cf12a2684152a10a99e2544d00aa5420d4bb42990a04ac602a9768532104958c03350cea64281454c0a6a19d4c84128a980c3cb52990a044b1428796a532104896283811409241120b088c059007e108) c3aZ)
 (c3aU 0xea8c08aeaec8ca808c6e8a6c64224641821411304c8294064028807e008) (c3aN (c3aN c3aZ
 (c3aU 0xc2ca4ce0a6ce86cea8a8426684218094032111050c0c20a4098268807e00a) c3aZ)
 (c3aU 0x42a2c6c8468a2c864c86ca42a1885511240c40b086821a007e008) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLLRRR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x618650475186754384175867435231220a9786543120ba6589841209103084c20a8291064007e029) c3aZ)
 (c3aU 0x245d9454121c811d5a0e18d1cc991894c842a25d95048c259c80d4c33aa19084b0384a9867542310962703530eca84621290d22a61d950c8424c9a254c3b2a118849a3419a87653210491860334f0ca642091d0a0669da14c481230120d3cc32990824a6181a79685302148f42838094051110c0c40a2098407e168) c3aZ)
 (c3aU 0x6527850871480296576537624487361433210a98765234106f3885530eca82460de300aa61d9504c09bbe00d4c33aa1098303842a78965213406d6905530cea2846095110a2e9d9508c41b49813d44b298a103592829b867541320494485411209140c20a4038207e127) (c3aN (c3aN c3aZ
 (c3aU 0x5203656322651463541436421509a687523140beac058114093050c0a2098868254007e029) c3aZ)
 (c3aU 0xc404c8ce8a6aea28ed08e46a2866241530cea86403572106a1e59448c129f240cd33c28990249a241a8697513204a5e183821411241108c40a8472007e088) c3aZ))
 (c3aU 0x38b42341ba812b1c3b2a1cbab3c1a219090854c33aa189026bc02a98675431024d7803530cea862409aa40aa619d50c40935480d4b43a891a0233482a968751230446690350ed2a684208c910aa1da54d080519220c5cb3a8a1181cd3028b96751420339a60334d0ea6842097ca0a69a1d4d08052f940c533ca909a02672428a6795213044ce483409141090c40a2038807e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x61710536576246137456524343210a8976543210bd72038094111050c0c40a2098268807e029) c3aZ)
 (c3aU 0xecaca06f0806af028ceca868eac2864442150f2ca82407462206629d950c4828a32244d3b2a109850f6419a8765312049c8c03314eca6402930d406a5da14c841209220c53cb2a0091c1d2819a7685312049f848384140520909092064038407e108) c3aZ)
 (c3aU 0x15c99815d2008559d58d10a151a1cc50cc842a61d9504c81bc48154c33aa1908309842b97865143206f090572d0ea68420c2510aae1d9448d01f19814dbc32909a03e3282a98765431207d4485809411140c20a4038207e0e7) (c3aN (c3aN c3aZ
 (c3aU 0x730574165367458867834726415322109a786534012c10a85803405209140c4092061058207e029) c3aZ)
 (c3aU 0x32b2c38bb2a022c1323a9b9b412189118854c33aa1900d05841a7986514023b52903530cea024873c9106629d94c8052dd180cbd432988125af181a8967541023a06283809405211140c20a4058807e0c8) c3aZ)))
 (c3aU 0x1c0959c1158e01950da4a056195094a0dc4d0842a61d9508c40b244254c3b2a1098164882a98675423102c9089530cea8426059210aa61d950c4089fac854c3b29a10093e584a987653402127cb05530cea862044fd542a619d4d08049f2a254c33a9a01093e542b897653241031ca09712eca6428063940ae25d950840cc5a80d4c3b2a1188129484a9876542130252905530cea846204a5112a619d5084c094a214d43b29218818c3049a876524130318605314eca468205e0612629d948c500bc0c14c533a91a0817814498a675231402f0285811421240c4058207e2e6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x62472661505465427756513431230a9876523401bc74038052410a0c40a0898268451007e029) c3aZ)
 (c3aU 0x56760538065436981728572743513422410a98765432109f5203805441111088c20a4058207e028) c3aZ)
 (c3aU 0x1838b32c03b09232ba1a4c2b8b1c29229189054c3b2a1900bd18c2a98765432107a318350f2ca48620f4a20aa1e59490c05e9440d4b43a8a11821b842a968751420343708352f0ca46820b64e12a5e1948d0056d1c154bc3291a082da3819b87651324077e605370eca26408efcc06a5e1948d041c916254bc3291a00b932c2a978652341072658356f0ca26480d90a0aade1944c811b2140cd343a98a102902429a687531402520483712eca48260d0c60ae25d949040da18c0d43cb28a19022c0c2a8796514302458183809421240c40aa091007e2c7) (c3aN (c3aN c3aZ
 (c3aU 0x6cea0ec6ac684c2ca8284a48621809411285140c20a4099070207e009) c3aZ)
 (c3aU 0x8d9d811c59500d5915e0e1d8d5504c8482a5e1948d006cdd00d4bc3292180c5f841a9876542130b3498370f4ca68403661206e1e594d04826fa20d3c5b29a08157f181b7896512430870183805241120c40a0868451007e0e8) c3aZ))
 (c3aU 0x615287561742760724576545464332130a987653420150f409530eca68204a2e8069a1e550c805864c24c53b292188286904a79865240135152034f12ca68402a162129e2594d048144c415cbc329a100a8f604968b75324013e63098410a0a1098268454007e127) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xca02ce80d0e6ad0ae4c88e468246a4621805441203111088c20a403a007e009) c3aZ)
 (c3aU 0x6115786447560465369827867232542310a9876543012a89803512eca84621285322a61d950c8424fa6254c3b2a19084a24c1a87965421039ea90352ed0a8240733d1066a1d950840e12140cc53b2a0901c71181a98765410238a81834092111050c0c20a4068407e128) c3aZ)
 (c3aU 0x301baaba0c4b2a303c21a9baa318a11910854c3b29a09045fc01b7a865420138aea03205141088c4092061058207e048) (c3aN (c3aN c3aZ
 (c3aU 0xc4c42cc68e4a8eea66a288a24618034052090c0c20a4098468251007e00a) c3aZ)
 (c3aU 0x233c28238b3832a3211ab3c12b99099a90854c3b292180d6e881a9876523401981083730eca860256bd206e61d950c40a7f220cdc3b2a08195a03019b86754103288c483805441220c08a4051038807e0c8) c3aZ))))
 (c3aU 0x1e01854d2258555d18194d85ce4a8914dc90c8422e9d950c840ace604dc33a9a081158c849b8675340122b1905370cea6820455f2066e19d4d0408ab6224dc33a9a009156c42a98765432102ab809530eca8624055700aa61d950c408aa600cdd3b2a19081438c89ba76543021275189374eca864024ea30aa25d9490c408cc42544bb292098119882a8976534102221103512cea486202f6112a259d4904c05ec21455bb29a1081434d08ab76534021274989156eca684024e930ae61d9508c408ca425cc3b2a1098119482b9876543102220903730cea846202f5112e619d5084c05ea214dd3b29218814a2849ba76524130294505156eca846205286122add95084c0a50c154c3b2a19080a20c4a9876543120144185421240c40a1068207e3e6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xeacc08ae810e42aec46cc8a6264864a21809403241104a2089054038207e009) c3aZ)
 (c3aU 0x38322aa48b40232c2a3a1bb3ab19189909053c4b29a0904dec01b87a65124309ba903409241104c20a106821c007e048) c3aZ)
 (c3aU 0x1033a83a331a9383a0abb2a32a18a1918853c4b2a1900bae884a789652301475b103530cea84620ba2112a5e19508c41bdb0244d3b291a00ba4304879a653241071a309821441210a8294058407e0c7) (c3aN (c3aN c3aZ
 (c3aU 0x647654567062365451873125334210a9867542301bc5083809441205110c20a4098470207e029) c3aZ)
 (c3aU 0xa50ce0b0c8cae68ca10e82e906c28646241730eca462815ce312e61d94490c2bc460cbc53291a08577881a78965143029790836f30ca802475d1406de6195008c61ba20cc3d32a1098576281a78965412308b2183805441220c0891069034007e108) c3aZ))
 (c3aU 0xb1ba1332c38a0291bb228bb2129218984bb452a1018aad8429768a54201355b0836cf50a84062ab520ad9ea150804d56a40dcc33a918a027b302b98675231044f660372ed0a460826fc90ae5da148c050df920d3cc32918209bf182a798652301437e303811509240c40a881a007e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xeca08ecac10a28c6ee8aa6ec286464421841205103088c209106403a007e009) c3aZ)
 (c3aU 0x133a03b1ba930aa33b2a21b89aa1098454bb2a1081d2c901a8796541230a591058114090c0c40a8458232007e048) c3aZ)
 (c3aU 0x185588c61c0519c95d59194c90d50c42a619d504c0a15600dcd3b299208430502b8976543120844905485221110c088c064038207e068) (c3aN (c3aN c3aZ
 (c3aU 0x710364765475625767564542321310b9876543012c0c903805421283140c08a4061058407e029) c3aZ)
 (c3aU 0x65377356067365124565374124421309a786541320b7d105530eca8240770a2062a5d9504c828842154bc329a10856f48289b76532140b76605841411208c20a8258834007e0a8) c3aZ)))
 (c3aU 0x15ca21c0d9518dd55d18a0914d9da090c50c842a5e194c9040d444254bc32990a01a8882a978653210435110352ed0a648206a2112a5da14c8500d442154bb42990821a8841b8976532410352a09712eca642806a540ae25d94c8410d4a80d4c3b2a11881a4484a9876542130348905530eca84206691206a619d508c40d222254c33aa10981a4442a9867542103348883811421240c4078007e1e6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xaec0a8eca80a902ec6ace86268464421805203141088c2091064058207e009) c3aZ)
 (c3aU 0xe8c20a4e90e402ac2eca4ca86a428661314cea6820500e106ea1d94d040a01a40d5cbb2a188140328189b67543102806283811441304c84a4062018807e088) c3aZ)
 (c3aU 0x1ab3b2a3828943402b21b21ab24392091908544bb2a09183d2c02a89765412037a5803512eca8624086a10aa25d950c4090d420d44bb2a1180ad7382a89765423105ae703512eca84602e44d0aa25d9508c41c89a0c55bb2a11883e03028ab765423017c060334f0ca68240d6ca0a69e194d0409ad940c5cb3a899202f92428b9675132045f2482f152ca62840d04609e2a594c5009a08c0c4d3b2a118822b14289a76542301456283409211140c40a2098807e247) (c3aN (c3aN c3aZ
 (c3aU 0x571661625046351667433244521309a876520431c0b403811241120c40a049826a050807e029) c3aZ)
 (c3aU 0x5647650753745264516763412343210a9876524301b59203821441108c10a4098268407e028) c3aZ))
 (c3aU 0x7546065446750453656427723681233210a98765423105c720972f0ca48620b8d2126e1d950c8055a9224dc3b29a1009eb144ab7865432013d6189885411140c20a4070207e0a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x20ca6eae8c60c8f0ae48e846864ca4221803441205111088c20a4058207e009) c3aZ)
 (c3aU 0x83b2bb428ab3a04233a1ab3aa1a1911890544b3a8a181552901a79685134029c1083712eca84261425206de5a1508c0642220cd5b3a81a094bf301b7a865341208c8303805441120c10a085842c007e0c8) c3aZ)
 (c3aU 0x13a2a81b8c03239b2a2a1b1b2bb099210854bc32a0819467881a97685410328b5083750cea2608523d806e25d94900c646280d5bc32811a0c8e2819b8675031248f24838094112409208c060438807e0c8) (c3aN (c3aN c3aZ
 (c3aU 0xc028c04caa868a6ea8a8246642c18094112051030c0c20a9058834007e00a) c3aZ)
 (c3aU 0xae2802ae6ca80c6a8ad0ec8c64842461803421208a409107024841c007e009) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLLRR : E19B.Tree :=
  c3aN c3aTLLRRL (c3aU 0x16004d9c1588dd1862559d0d9255e60851084c82a61d950c4805952254c3b2a19080b2a42a987654321016348334ed0a846202c281269da15084c0585014d3b42a18810afa01a987654312015d289530eca864202ba50aa259d48d04056c82544b3a918a00ad9029876a54231015908930ed4a842602b210a61da950c40855c20dcbc32a11880aa604b9786542130154c0552ed0a684202a4b22a5da14d04805416254bb429a1080a82c2ab68752341010e50956d0ea4628021ca0ae9da5490c404a1225d3b4a92098094242ba7695241031204836f4d2a486201f4512de9a54904c03e8a143b4d2a19080a30c48769a543120146185811120b028c064007e366) c3aTLLRRR

set_option maxRecDepth 100000 in
private def c3aTLLR : E19B.Tree :=
  c3aN c3aTLLRL (c3aU 0x3a80b4248428a1b3b212b9c28a4bb21a34391189053cc32a099004d948a798654312009b2894f30ca8642013650a629d950c840354844c53b2a118806a90498a765421300d5205314eca8420618e40661e9950c84020c444c3d32a1188041884987a654213008310550ed2a684200a2122a1da54c904014422543b4a990a00288429a786542103044e1134f0ca82406089c1269e1950408c113815cc3b2a1908053608b98765423100a6c09730eca8426014d80aa61d950c40834aa454c3b2a0981069544a98765410320d2a856f30ca684201a1422de6194c9040342825bcc32990a0068502b89765421030bea036f12ca86420141222de259508c40282425bc4b2a1098050482b69875342100ca8916d30ea64820195112da61d4c850032a213dd4329a1080303087ba86532410060608f750ca642800c0c0a5e9a150c840100a44bd342a118802014497a6854213004028582144058234007e4c5) c3aTLLRR

set_option maxRecDepth 100000 in
private def c3aTLL : E19B.Tree :=
  c3aN c3aTLLL (c3aU 0xec290ae08ca728a4ce6c82b10926c2eb25446241314eca826400ba522629d950c480174a24c53b2a190802e94298a7654321005b283314eca864200b2422629d9508c40164824c53b2a109802c90298a76542103057203314eca826400aa322629d950c480154624c53b2a190802a8c2987a654321005311130f4ca846200a621261e995084c014c414c3b52a19080288489876a54231005108930ed4a842600a210a61da950840c13c20d4c3b2a1881026548a987654130204ca89530eca8206409950ade6194d084012a845bcc3299208025504b798653214004aa056d30ea68420091122da61d4c9040122225b4c3a990a00244429a7865421030466a1350eca86204088d226a1d9504c08111a24d43b2a08190223427ba8653421003a610f750ca64820074c11eea194c85000e981453b4aa19080212488a76954231004248914ed2a8426008490a1ade54d0840100a4435bca9920802014486b795321400402850d6f2a8420607c50619ea550c8400c864433d4aa11880190c4867a9542130032185821440d0234007e585) c3aTLLR

set_option maxRecDepth 100000 in
private def c3aTLRLLL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x8e0eac220e6cace88d0ec8a64a2686441811441289120c08a4060418207e009) c3aZ)
 (c3aU 0x6273615762305742534663551443210a987654123092d805530eca82605257006a61d95084c24a4814dbc32a0918492282a79865421308d03054111090c0c20a4099068207e0a8) (c3aN c3aZ
 (c3aU 0xc8ac4602a8ea886ca2a64846c21841409205102c20a8891064058407e00a) c3aZ))
 (c3aU 0x6105373761982458746486527931845231209876a53142066b08530ed4a62804cd6106a5da14c49010fb0154bb429890221f601a97865423105d668952f0ca64802ba8d0aa5e194c9041751a0d4c33a990a02c6302a986753210458c603530eca64820c94b42a61d9508c418c96254c3b299200b182c2a987653241063058352d0ea46280a5ca0aa5a1d48c4114b940c4bb52989203022428976a5312046044830f2d4a42680b6c50a1e5a9484c116d8a0c3b4d2989202340c28769a531204468183809411221140b108c007e2a7) (c3aN (c3aN c3aZ
 (c3aU 0xb020ae84e0ca8c8ae8c6ec64c648264218034052090c0c40a2051038407e009) c3aZ)
 (c3aU 0x5267704566081546542573673413432210ba876532140aa6c03809421140a108c060438207e028) c3aZ))
 (c3aU 0x322c03389282328bb2a2993b0c39c990a1903c534a90a181ec842a98765342013d6c85530eca684207a9906ea1d95048c0f4b015d43b2a09019e8601a8b675134203cea05752d0a8264079910aea5a1508c04f2a20cc5b3aa11881e42c898b675423013c658556f0ca48620758a0aadda1450c80f112155bb42921809e1241ba98753412035418581142130294064028807e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2ccea8306cea08ca28f0b0c84a646241405211103088c20a406821c007e009) c3aZ)
 (c3aU 0xae2cca4e4eca0c2a8ca28f3086426860f14d2a846031ba106ea1a5490c423722155c34a9218840724278b6954230180e283809421304d02a106401c007e088) c3aZ)
 (c3aU 0x1c2099514dd8149d20551d89590c4d084c2269d9508c41dac82544bb2a18903a5902a897654310274b20352f0ca86240ed220aa5e1950c409da440d4c3b2a18902a0842a987654310254108372f0ca86042d1920ae5e1950c049a3240cdc3b292018b673029b8765240136ce603811420c40aa058834007e167) (c3aN (c3aN c3aZ
 (c3aU 0x3267750426625165645715434213098a76530421c0d203811441104c20a0898268434007e029) c3aZ)
 (c3aU 0x4762465864170674386547953251332120b8976543210b07489350eca286416c2806a61d95084c2bd9a854c3b2a109859a3428b976534021aca603805241120c40a0898251007e0a8) c3aZ)))
 (c3aU 0x83b28329bb18c22c8231444a9a3a2bb121189054bc32a189015d8c4a97865432102bb18530f4ca864205ba21261e9950c480b74414c3d32a188116d881a976854231020708952ed0a8426040e10aa5e19508c40b030254bc32a1098160602a98765342101d6711530eca682403a8e12a61d94d0840751c1454bb29920814d3048a97653214029a605530eca68420510b22a61d94d04809e16254c3b29a10813c2c2897a653241023650912f4ca6428046ca0a25e994c841088940cd33c291a080b72449a67852314016e4850f34ca648204646121e6994c85008c8c14bb54291a080c10c4976a8523140182185811421240a8294007e346) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x1b38312b3a8b122b2192b892a219885c533a8a1905e0501b7968514230bbc8838095032110c0c209046403a007e049) c3aZ)
 (c3aU 0x3830aa840b1b2938c133baa3b21a192118854c3b2a09184e7c019a7865421309cf403209111084c2094064038207e048) c3aZ)
 (c3aU 0x18d5c14598dd211e14dd895611d0848c4261e994d0805d7c424c3d329a010baf882987a652410376f103530cea64820ba6112a619d4c850174c2154bc329920837a604a97865321406f4c05134eca64820ec8c12269d94c8501d918143cd3291a08391184879a6523140722305811441220a8294059007e167) (c3aN (c3aN c3aZ
 (c3aU 0x467656547023654787153125334210a9867543201bdf083809411205140c20a4098470207e029) c3aZ)
 (c3aU 0x14a19019d4158da15c595211cc850c8c4829e259410c86c1440d3c4b28218947b841a9786512430b02a83714eca82047601406de6195084c262a20dc53b282118d7f301b89765142308f2283805441220c089105a034007e0e8) c3aZ))
 (c3aU 0x141c58421d90195195d0ca551e20d948d0c842a61d950c4816fe0154c3b2a1900adec01a89765431205bb205530eca8642080d322a61d950c84102261543cb299208254482a879653240146c90352cf0a2846093910a29a5d48c5014714153cc32a09181b7182a96875412303b01854111090c0c40a2068207e167) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe2cac064e8ca8cee508ca68846a26241809421140c10a4060458828207e009) c3aZ)
 (c3aU 0xa42e06c2ce8a862ac6ec486ca42812ed14a8604349210a5da2950840e8dc20db3c52a1900d24444b678a542013a36883811509240c40b046901a007e088) c3aZ)
 (c3aU 0xc106220af06ca80d048ec6aea64a4848621530eca824070df00669e1950c8061b500cd43b2a09184355449a786542130868a83714eca804270cd4069e1a540850e06220c3dd329810a40018168a795243017f8283205109090c2094064058407e108) (c3aN (c3aN c3aZ
 (c3aU 0xae0e8c0c4a2cac6aa8c6286464281841411209104c20a9058234007e009) c3aZ)
 (c3aU 0xe06ac048ceca68ceb228d0c70e82846a241570eca682416ca312a5e1944d082b5c40cdc3b289a105874d0b9786543120af8903805441220c08a4068251007e088) c3aZ))))
 (c3aU 0x3240bac2a33ac8b1a4023299a38cb9b299109054c3b2a19008e2a84a98765430211c5505512eca86204386a06a259d50c80470522544b3aa18108e0a429a6875342101bf40934d0ea6824037e80a69a1d4d04086f500d434ba9a1080dd884a86975341201bb10550d2ea68204372206a19e54d084052c225433ca9a0900a5842b68975432101489096d12ea8624029120aa1a5d50c4806d9c25434baa19080db3828b976523410146609172eca4628028cc0a6da9d490c40699424db53a920980d32829b6a752410319a50336cf4a486202089126d9e94904c041121435d3aa118808118486ba7542130102305841220c10a821c007e346) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x4e8cc02e608eaca8ac8eac6a264846218054092209028c061054038407e009) c3aZ)
 (c3aU 0x2cc40eca48ca62e0a4e6c28aa6482861530eca86403184c06a19e54d08063a920db44baa1900c75181a7698543201954183809441285110d04a408a007e088) c3aZ)
 (c3aU 0xcae804c704cb08d0e6a6aec508e322648a2130ed4a42680df610aa1da550c805be420d4bb4298920271602a79685132404e2a054ed30a6428096d20a61da944c901361214bc3529892026c1429768a5321404b21858094212111408c070207e107) (c3aN (c3aN c3aZ
 (c3aU 0xce40e462ca0ca68a4ea8ca826824618054092110a0a4098268454007e009) c3aZ)
 (c3aU 0x4ec20c26ce4a2ea8ae8cc6ea6884261152eca826414b640a2a5d9504c0a96c80d43cb2a189052d882a8796543102a5b10370f2ca6428127120ae1e594c84124e240c5cbb29892049c3028b9765312049386038094110c0c20a9058834007e108) c3aZ))
 (c3aU 0x7053650467076382196452536478351423210a79685243104e92054f0d2a486209da10a9a5e1508c050cb415cb43aa091826e602b96875432014d6c0370d2ea824609c520aa61d950c841319815434ba9a1081ce282a86795432104cc485809441120a4089038207e127) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x9994818c595d1d48dd15450d0c482a25d950c04af7e00cd3c32a1081de428197a86542103bb23034092111050c0c40a2098868407e069) c3aZ)
 (c3aU 0x28323b1ba81ab238b12a3ab2091a1098454bb29890251d901a8796513240a3b105821411088c40a8458234007e048) c3aZ)
 (c3aU 0xe8cae0ca8b0c870c8e28b02f08a6c42662414d2f0a28460fc640a9a5e145080df8c80d343ca8a1183f3842a68795142037e708372d0ea82460fc580ae5a1d50480df8b00dc34baa09183f3482b86975412037e6903809441120a4089078007e107) (c3aN (c3aN c3aZ
 (c3aU 0xcaa0e48e40c2ec4e8e68a2846c6a21841421289110c08a0464058207e009) c3aZ)
 (c3aU 0xc042ec2ea4c0ae842c6ac6a8a6886421530eca842616d640aa61d950840edac80d4c3b2a10984ac842a987654210395908372f0ca824616f0a0ae5e1950480ede140d44bb292098579182a8976524103af2303811409140c20a4098869007e108) c3aZ)))
 (c3aU 0x304c2022bc1b4c18b2a3933aba29a43b1091908543cb291a0816c884a87965231402d910550f2ca462085b2206a5da14c90408142254bb42990a0102842a9768532104205083512eca680423c5c12a25d94d080478b81544bb29a1080f1701a8976534021290c89512eca6840252190aa25d94d0840a4320dcbc3299208194604b9786532140328c0572f0ca64208651806de6194c904089a825bcc32990a0113502b7986532104226a034f30ca648203491129e6194c85006922153cc32990820d24418a9765324102fe609152eca642805fcc0a2a5d94c8410bf980c4bd3291a0817d284897a65231402fa50512f4ca462085f4a06699e148d040c81224d33c2918a01902429a6785231043204838114212409403a007e3c6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc3040e4802ea6c4eaec286a4828a61809441283110d02a408a060407e009) c3aZ)
 (c3aU 0x1405d918421d92189ce59149d50c90cd4482a619d48c1067fd00d4c33aa189045b3848b96753420197c603809241120c40a0498249007e068) c3aZ)
 (c3aU 0xa8312a028b3ac093c9b9232b21a1319885c4bb291a00bd0504b89765231407a2a054f30ca86420ccce429e61950c8419a1c244d3b2a190836f30489a7654310269a60314f2ca64820e58a121ea59490c41b50c243d4b29209834918298a7652431051e289821485241110c4098207e147) (c3aN (c3aN c3aZ
 (c3aU 0x623603626346256415145352410a9876543120bf0485809421241190c10aa094070207e029) c3aZ)
 (c3aU 0x2830c3a030bb29b9330a9aa399210a184bd43290a1859f902798a6542103b3b103809440a4098468252031007e048) c3aZ))
 (c3aU 0xbc0142822b9323ab0b28bbb2921909984b3c5291820a928429678a5230145250836ed50a64082a4920addaa14c805149240c5d33aa18902823028ba6754310250460316d4ea640827a8a0a2da9d4c8050f5140cb5bd2918209ea14296b7a5230143d4283841421308c88a101c007e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2c08ec6ac68f0ca90ece70aa68424421803209141084c4091062038207e009) c3aZ)
 (c3aU 0xce80ac8e8d0a08ca6c48f52f024264a4621530cea84603512106a61d95084c2a0a6254c3b2a190853d4c2a98675021439b2883811405209140c20a4070207e088) c3aZ)
 (c3aU 0x83b282ba4142a323ab0b1b92b991a1b090544bb2a1900c65c01a97685430218a9083516eca08643191406e1e994c049231a40c55bb281218c6230169b875241037f0283409205140c208c058431007e0c8) (c3aN (c3aN c3aZ
 (c3aU 0xc2cca8e04caa86eca6a462868421805441203109090c20a4098268407e00a) c3aZ)
 (c3aU 0x30baa02bb02bb232932b9a411b91a0990854c3b29a100d9c881a98765340129d308374f0ca802655dd206e61d95080c6a5a20cdc3b2a09815a4301ab876532401920483809405220c10a4054038407e0c8) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLRLLR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xf0a2a0ec6a8ecce88ecca68864246421811241120c40a0850448239007e009) c3aZ)
 (c3aU 0xc26ca40e480c2aa6e4ce8c2a4828661530eca862052ab006ae1a5484c123b920bc5cb289182477181a76985431027fc183411285140d04a208c060807e088) c3aZ)
 (c3aU 0x10c6aa902ec0eb06c8ea4d086c652e2844621350eca48602d4f10a6a1d9490c41a9e20d4c3b2a0918352c02a98765412036a5803530cea84260bd210aa619d50840d7a420d3cc328921834a482a7986512403694903530cea284608d910aa619d45080d1b220c5d3b2a11883483028ba76542301690602f512ca62840ceca09ea2594c50099d940cdc33a98a1022f2429b86753140245e483411209140c20a403a007e207) (c3aN (c3aN c3aZ
 (c3aU 0x13123b43283a2b2a3ba8b2a098999054bc32891a05f4544b9768523401bac8838054093030c0c4092061058407e049) c3aZ)
 (c3aU 0x133a82b9b392aa0bbb2a1ab09a21098454bb2a1081d34901a8796541230a691058114090c0c20a8458234007e048) c3aZ))
 (c3aU 0xa090e2c210ce40b06f0ac8c84ac6ae4686241714cea4860271b10ae299d490c40e3620dc4bb2a0918230c02b897654120346180350f2ca2864088e20aa1e59450c0911c40d4c33a8a1901b9842a9867514302373083516cea684208bd40aa2d9d4d080517a80dc4b3a9920822e442b896753240145c883156cea648208b4c0a2ad9d4c900516980d4dbb28a1901c1182a9b76514302382303441220c109405a028807e207) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xec802ec0ce70a6ce8caae84a286464218054092111029208c064038407e009) c3aZ)
 (c3aU 0x101d8a5d4d99582144dcdd14c9904d5088426a1d9480d068b480d4c3b29a10850a548ba867523140988a038214110c0c4090860458207e068) c3aZ)
 (c3aU 0xe28c80cf02ac1026eea488ca68ae44a66421350eca84260aca40a6a1d950840d59480d4bc32891a02b0882a978651230456110334f0ca46820a7990a69e1948d0054f320dd43b2a11883e7602ba8765423017cec0352d0ea246808bd20aa5a1d448c1117a40dc3b4a990a02f1442b87695321045e2883350cea84260924c0a6a19d50840d24980c5b3ca891a02fd2428b6795123045fa483821409090a4054038807e207) (c3aN (c3aN c3aZ
 (c3aU 0xc6ca028cce6a6ae4c8a64a2868241811441209104c20a4098268407e009) c3aZ)
 (c3aU 0x6147615764506325164745325334210a9876541320b73805530eca826056e3006a61d9504c8257421453cb2909a058128297a86523410b34305409211140c20a4099068207e0a8) c3aZ)))
 (c3aU 0x715610547850928673724665245463243310987a65342102c311130f4ca64820586211e6a19504c087f3843cd432a18810fe7049a876543210272c11350eca846204e58126a1d950840ca1300d44bb2a1908132508a8976542310264a08f570ca684025e4c21eae194c9004bc9823d5c32a109817a3028b7a65342102ea51116f4ca648205d4a122de994c8500bb1413dc4b29a1008db2487b8965324011b648988544122094038207e226) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xca0c2aea0ce2ea6c90c28ea6842664841809421291140c10a4060418207e009) c3aZ)
 (c3aU 0x15d1c561995cc19155cca261189084c8c42a61d950c8427a600d4c3b2a19084494c4a87965420139a0903441209105090c20a4068207e068) c3aZ)
 (c3aU 0xa2c8c802a50c90ee8a72f0a2904ece466241530eca86402e8e30aa61d950c841d1c60cbc532920983cc882978a6524103799103314eca82640abe10a629d9504c0957c20d44bb2a10983c6502a897654210378ca03350eca64820ecd342629d948d041daa64454bb2992083a54c28a97653240174a98372f0ca46280d7d20ae5e1948c411afa40dcc33a990a01f4442b98675321043e888336f0ca26480ce8a0a6de1944c8119d140c3cd32918a01f10c2879a65231043e2183809421210c4068834007e287) (c3aN (c3aN c3aZ
 (c3aU 0xcaa0ec40ce2a4ac6ce90a86286468421803405241088c10a2054038407e009) c3aZ)
 (c3aU 0x3080b29233b392ac8b9c1a33929a1a085cc3b2a189058e4828b976521430ad8505152eca428075b4a0626dd94850c2be8c144d3b290a01d7e181a7896534120804185883441211108c20a4068807e0c8) c3aZ))
 (c3aU 0x761447186557460465369782184322353210a98765431205f1805530eca86204be3006a61d95084c16dc8154c3b2a1081adb901a9876543210410991530eca8640282530aa61d950c84104a60d434ba9a0902f6482a86975341025ec90372cf0a826408d510ae59e1504c091aa20c534ba89a102f22828a6975134025e45034f30ca8426079460a9e61950840cf28c0d4b43aa10981e10c2a96875421033c21834111090c0c20a4068807e227) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xce0cad06a48ceb0e326c6e824a886421803421241104c40a1088868407e009) c3aZ)
 (c3aU 0x10c0c8a6aec0a8e8eca4ae4d028464621885441209110c20a4070207e008) c3aZ)
 (c3aU 0x5267652657306714572365414343120a987654213089b805530eca8624113240aa61d950c40a25c80c53cb289a1041928298a7653124082e305441109090c20a4098268807e0a8) (c3aN (c3aN c3aZ
 (c3aU 0x40e622ac4ecaca26acca868428618214110c0c40a049906a050830207e00a) c3aZ)
 (c3aU 0x1899501c98e161c59d89190d514c448c2a61d950c842a11c254c3b2a1900d43382ba876523410b42605750eca46803620c0669e1944d082d19414d343a89920511242a9876524130b06305809421241182c40aa091007e0e8) c3aZ))))
 (c3aU 0x3830aab3a4121c32b83ab11cc1b112a449920884c3d32a1908121884987a654312024310530f4ca8620448220661da950c84090c224c3b52a18901218429876a5431022410832ed50a468202752125daa148c5004ea414bb45291a0809d4449768a52314013a884f2d50a64820274a11e5aa14c85004e9413cb4529920809d2447968a53214013a484ed350a6482025c611da6a14c85004b8c13b4c52992080971447698a53214012e285821411240e021c007e246) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x5c8d840915949d590d59590d084c2a25d9450c0aee480d44bb2821895da881a9876531042ba25038054210c0c40a109a068430807e069) c3aZ)
 (c3aU 0x3830a0328b4299233a4c0ba9abb129a190854c3b2a19084d1c01a786951340299f08370f2ca8046334120669e1948410e07940cc53b2a0819456181a9876543210812183421241104c40a1088868407e0c8) c3aZ)
 (c3aU 0x22b3b82a302a3ab48c123239c391a891990854bc328a190395882a97865143204ed08552f0ca48620e89542a5e194d0805cfaa15cc3b2a099039c502b9876541302730a03730cea864209c510a6e1d9448d01cd18153cc32a1890383182b98765413204d0285809421240c1094058207e147) (c3aN (c3aN c3aZ
 (c3aU 0x147015656406327654547325642130798a6541302bf51038054112090c0a4098868252007e029) c3aZ)
 (c3aU 0xc40c48ae2c8aece86af0486a8626241350eca6824151e10a6a1d94d040aa3c20d43cb2891a053a482a8796512304a7490334cf0a426812c090a699e1484c1258120d434ba909a05140c2a8697521304a28183811421209140c40aa071007e108) c3aZ))
 (c3aU 0x2b8b3c29030a2813b22b139bb189920a18544b3a91a082b4904a896752314056920572f0ca86420ab5812e5e1950c48156b015d343a91a00a11284ba6875230414225052f4d6a486206fc5125e9ad4904c0df8a1433dca91a00a820c4867b9523041504185811483120b028c064007e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x4cca0c46ac84eec28ea62a6886421811405141088c40a2098468207e009) c3aZ)
 (c3aU 0xc2e070cec308aac4e1068328ae4a4862460f512ca628414aa2066a1d944c9028f9644d43b28992051d2c28a79653102498a503805421211088a8294064007e088) c3aZ)
 (c3aU 0x3022ba838c102a31b3a432a13429099a090544bb2a1908416c01b8a7653012482aa03409241104c208c058231007e048) (c3aN (c3aN c3aZ
 (c3aU 0xca8d0e408ec2aceac7046ea2684a6421809403241104c40a2061038207e009) c3aZ)
 (c3aU 0x51377615046545165248734426321309a786541320b8310534f0ca8260570e2062a5d95048c28642154bc32a099059d48289b76524130b14605809441210c20a8258834007e0a8) c3aZ)))
 (c3aU 0xeca6880ac4e06eac90ce4e6caca86246241314eca842602f240a629d950840c5e480c34bdaa00990b28428697b540123165083750eca842602f180aea1d950840c5e300d4b3daa00990b2442a967b5401231648833516ea820642c8a0a6a2dd50408c59140b455baa08190b218268ab7541023164303911440a406881a007e186) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2b8b10843b20232bc231a9a1219318a9054bc32a18905e72c4a9786543210bc85858052091030c0c40a8291062007e049) c3aZ)
 (c3aU 0x65706475065447198525763852313242310a9876540213a092038094111050c0c20a4058207e028) c3aZ)
 (c3aU 0x70654046770485266451856438273521331209a876543120781105350eca86204f02206629d950c4814cc214c53b2a1881299841b897654132072ea05712eca82604e5d4066a1d950c841dd1a44d43b2a1900bbb3429a876543210776683152eca68240f70c0a2a5d94d0409ee180bdcc32990a03392827b986532104672503370cea8426089890a6e19d50840d13120cc533a899201cd14298a6751320439a283811441208c2098834007e227) (c3aN (c3aN c3aZ
 (c3aU 0xae64c60864c4aa2c86ec2c8a84261821405110c40a0898468234007e009) c3aZ)
 (c3aU 0x5647615046557267436683723134210a9876543120b59805530eca862056af006a61d95048c224c21453cb28a11856f28297a86524310b32305441209110c20a4098868207e0a8) c3aZ))
 (c3aU 0xe0c4aea8ca6e0ca8e2c4a904a86286462150f2ca48602c9a212a1e594900c5934414c3d3292081b28881a78695342106350894f0d2a68240c6a10a9e1a550c40992c20d33cc29a10820c444a67985341204188850f34ca64820b486121e6994c8501690c14b53c2992082b814496a78532140570285821441210e0294059007e187) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x10cc2e4eca0ca8b3086ee8c6a64286421803421241108c40a1088468207e009) c3aZ)
 (c3aU 0x282392342bb3aa04238941aa3a989b11890544b3a90218d4d901a79685023419970836f30ca86025421206de5a150c04a45a20cc5b3a9900a54c301b8a76532410842303811421140c08a045842c007e0c8) c3aZ)
 (c3aU 0x33c28883a42aa33841bb32a23299219909053cc32a1081c83c01a87695432019030832f50ca084631f14065e299410c863f240bdd4328209945130167a895234017f0283411205108c408a058434007e0c8) (c3aN (c3aN c3aZ
 (c3aU 0xc2eaec804ca8e6cca6a462868421805411203141088c20a4098268407e00a) c3aZ)
 (c3aU 0xddc1951d58515cda18d15059cc9054c482a25d950c842e6480d43cb2989205ca481a8769523014b908838094111050c0c40a2078007e068) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLRLL : E19B.Tree :=
  c3aN c3aTLRLLL (c3aU 0x49c0aba433022b9183cc12a0c32b943b190a185c4b3a91a08073544b89675231400e6a85712cea462081cd506e29d94d08401fa845c53b29920803e504b8a7653214007ca05714eca642080f9406e29a54410c8152225c534a881a102a442b8a69510324054883172eca648201cce122e5d94c8500399c145cbb2990820733818ba6754321007e621174cea468200f8c122e99d48c5001f18145d33a9188203e3018ba965014320545091752ca026840a8a0a2ea59404c9015140d4c3b2a18108721c4a98765432010e4385530eca864201c87061ee594d0840118c43c5cb291a0802218478b96523140044304f172ca46208088605e2da550c840118a843db4a9920802214487b695321400442850f6d2a64208088506a61d94c90403706254c3b2990a006e0c2a98765321040dc183921491240c4007e445) c3aTLRLLR

set_option maxRecDepth 100000 in
private def c3aTLRLRL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xa0ec202ec6af0d08a2f0aca8468846241421241104c40a1088868418207e009) c3aZ)
 (c3aU 0x5267652657307416752465313443120a9876543120947805530eca8426128a40aa25d950c40a50c80cdbc32a189049d28298a765312408d03054111090c0c20a4098268807e0a8) (c3aN c3aZ
 (c3aU 0x4c2cc40c8a64cea866a2884a621805409241102c20a8894061058407e00a) c3aZ))
 (c3aU 0x5606357045636534845276837254123210a9687542310444889152eca46820b8cc1229e594c9041689424bd342992082ae144a8697524310526189811485221140c40b0207e0a7) (c3aN (c3aN c3aZ
 (c3aU 0xce8c0e8280b06f0ca8cae870a24664421811405209102a409204c039007e009) c3aZ)
 (c3aU 0x10ae062c804ec7070ea8ca6eca88246a4218094111050c0c20a4038207e008) c3aZ))
 (c3aU 0xc59d95101a05c94261c599c8dd0d5508c842a619d50c4810de0154c33aa188121bc01a8976542130435205512eca8420686a406a619d508c41051c454c33aa1180a03382a9867542310406703530eca86402858d0aa61d950c8410b1a0c5cb3a8a1181fb3028b9675142033f660334d0ea68420770a0a69a1d4d0804ee140c533ca909a01e82428a6795213043d0483314eca842607b460a629d950840cf68c0cc533aa109820d14298a6754210341a283409141090c40a2098807e267) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xec62a8ce406ceeacf0cca68a84264821409205120c10a028c054038807e009) c3aZ)
 (c3aU 0x13b2822bbb0ab2922b23aa40a19198844d3b2a118851090289a76543201a2b20312f4ca8462143e20a61e9950c8068a440dcb43a90a1841a4828a9765142308fe605841409090c82a2054038807e0c8) c3aZ)
 (c3aU 0x28b3bb10cc2a02b0c33a9c2a243b1a1919084d43b298a103cd8829a876543120567085530eca68402e95922269d94c9005d332154c3b28a1183e3602a98765142037c0c036f30ca24680d6520ae259d44c9017e22144d3b2a09183693029a8765432103fe485821409210a4054038207e147) (c3aN (c3aN c3aZ
 (c3aU 0xacec0e2a04aeccaea86c690e826464821803405209140c10a2064039007e009) c3aZ)
 (c3aU 0xca0ce260ca8c8e4708ae706a4e86244a21811441209104c20a4058207e008) c3aZ)))
 (c3aU 0x20329bc0232b2c21bb828944b1aa421b91098905d43b2a18108c3984ba876543201187305530eca8642044a522a61d950c4808e4a254c3b2a190811c9428a9765243102f1209152eca482605e240a2a5d94d0408bbc80c4bd3292188149884897a652413029310534f0ca4862029a11269e194904c0534215d43b2a190815a604ba8765431202b4c05530eca864205d8d42a61d950c480ba9a254c3b2a1908175342ab8765432102e8609570eca862405d0c0aae1d950c408b9180d5c33aa118807f244ab8675421300fe485174eca486204886122e9d94904c0910c145d3b2921880991448ba76524130132285821440a4098251007e346) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x16615647506237513546254334210a9876543021bc3803441209105090c20a4098868207e029) c3aZ)
 (c3aU 0x1c195019605159e0991561cc8d9cc4890c426299d4d084275c80d44b3a92180c39841b987653412087cd03750eca846213b9806e61d9508c0676a40d4bc3290209c21281ab76852301496e483805421108a108c064038407e0e8) c3aZ)
 (c3aU 0x4338acc3280ab93432a02a39b3c1a112198904d43b29a1083498d09a8765342106d518534f0ca86420f0a20a69e1950c805e0440cc53b2a1890294842a98765214306fc905152eca86240f0cc0aa61d9508c41d896454c3b2a19083b22c4a9876543201748584f512ca46820d58a09ea25948d0059c940cdc33aa10981b4242789a6531240360185811441208c20a8234007e1c7) (c3aN (c3aN c3aZ
 (c3aU 0xc0ca80ca8ca86ec2ae84c2468a64218094112051410a0c40b2068207e009) c3aZ)
 (c3aU 0x67067231802656525174645353424130a8b76521340b14a05730eca824615a520ae61d950480eb5240dcc3b2920984194429a786512430aea505841421209190c1068234007e0a8) c3aZ))
 (c3aU 0x5c999518091cd460ddd909d194d5048c1e269948c105764413c4d329180a2ec8817986a5243105d7088f30d4a46082baa109e61a948c05175420b4d3c2990a028a30269a78532104514602d2f14a46082850909a5e2948c0510a120b3cd42918209d1182679a85230143a2303811421240d08aa01c007e167) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe024ccb0e2ca0c2ae486e86c68a486241821411140c40a0460858428207e009) c3aZ)
 (c3aU 0xec8608af0c0ce304a4eca8670ea2a64482150f2ca840274d6206629d9504c82993244c53b2a09185316419a8765320149dec03314eca60249321406a5da14c40921da20c53cb2a0811c282819a7685310249b84838054092110c092064038807e108) c3aZ)
 (c3aU 0x3830a9308231c342a2cb942231ba192899054c33aa189042da819a876514320885403530eca482610da206e259d50c842209685c4b3a9a10843e2c4ab786524103874503809221084c10a8294064007e0c8) (c3aN (c3aN c3aZ
 (c3aU 0xec80ca8cae2a6ecec244a6ce64a2426814052091030c0c10a2094078007e009) c3aZ)
 (c3aU 0xca0ceb0830ca6a8e4cae9068c468244261530eca8640346a10669e195048c2e1aa24d3c32a09185c154197a86531204b2ea034f12ca64209679206a25d950840e1e220c4d3b29908256b30197a865312048b0283805441211108c2058434007e108) c3aZ))))
 (c3aU 0x70615963594735606574258614313287a423120a879654312021318950f2ca8642042630aa1e5950c84084460cc3d32a1908107884987a654312020f10530f4ca8620441a206a1da54c904081c22543b4a990a0103842a87695421032030834d12ea8462023d1129a25d5084c047a21544bb29a1080fd2c8a89765341201f8589512eca684203f0b0a25e9948d0406114244bd32918a00c22829a67852341016a48934cf0a462802d490aa25d94d0840788e8544bb29a1080e81c8a89765341201ce389512eca6842039c70a1e6994c90405e8c243cd32990a00bd18296a7853241014a2892d4f0a6428029450a5daa14c90406a8624bb542990a00d50c2976a853210419e183811421240e0294007e3a6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xcae2b060ca20af0c84a8ec644862c84618054092211909028c061054007e009) c3aZ)
 (c3aU 0x38ab4400b298243b2b39143ba9b2191218854c3b2a0901cc5c019a78654210398b403714eca642090e94069e1a540508e3c220c5bd329890243a2817a6895041238f0483209111084c209406403a007e0c8) c3aZ)
 (c3aU 0x381ab33ac22b3901bca0c2329c12b20a11908543cb292188395882a97865143204e908552f0ca46820e4d542a5e19508c05c7aa15cc3b2a0990389502b987654320170aa03730cea8426096d10a6e1d944c901c39815c4bb292098380182b89765142304c0285809421240c4091058207e147) (c3aN (c3aN c3aZ
 (c3aU 0x131bb132a2b8b1ababb428a21891854c3b2992085f5944a9867523401bb9203805421140c08a4098270449007e049) c3aZ)
 (c3aU 0x21053156327746765741664532410b9876524301ab4c09730eca4806356980aa61d949040eb0300cd33c2992085242449a678532140a48485821411241182a9094072007e0a8) c3aZ))
 (c3aU 0x203c10b030992b3b3992c0a2ab229a10984d43b2a1180aa3a049a876542031547405530eca84206aa2806a5a1d4d048153cc254b43a9a1082a798298a76542301541209314eca84062a8240a9e6194c841153480d3c4b2a1900a9e884a789654302153d10572f0ca48620a95812e5e194904c152b014b45ba91a081c6184968b752314038c305821090a409826a054007e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x9283a0b2a32bb4389c9a39321a9909054c3b2a18905ed4c4a9876543210bd49858034052090c0c10a2068254007e049) c3aZ)
 (c3aU 0x10a0c46b0ec4a0ae28aec86ae2846862172d0ea2846149d80a6a19d4c900691ac45cc3b29908249e501b87965321408649058214112851408c060858207e088) c3aZ)
 (c3aU 0xca6ee0ca8e8caa6ed06ca84a90e462486421512eca48620fd620aa25d9490c05fac40d44b3a921883f5842a89675243017eb083730eca84620fd520ae61d9508c05faa40dcc33aa11883f5442b98675423017ea883809421240c40a1078007e107) (c3aN (c3aN c3aZ
 (c3aU 0xce20ca0ea8c7084c8ad0648e84a626421803421241108c40a1090438207e009) c3aZ)
 (c3aU 0xc0e500e6c04acc2aa4e886ca26884261530eca8462170620a2a5d95084c28742154bc32a189056948289b76532140b7a605841409210c20a8858234007e088) c3aZ)))
 (c3aU 0x31043a8a8320b833918aba3a32aa1b1a109844d3b2a019094190489a76530142277205134eca602484ee40661e994d0084a24444c3d329882113c882987a653102427910330ed4a8426032210a61da950840c64420dcc3b2a0819179602b98765410232f2c036f12ca820644b920ade25950408c97240bdd432980a111c3027ba86530124238603821440a9058834007e1c6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x620671201566157254476534143230b8976542301bcaa03805421241182c108c068430807e029) c3aZ)
 (c3aU 0x1d94d950c1d961461da11d9950d0488c482a259d490c0681480dc4b3a91a084853829ab67503412982603805441120c10a089822c007e068) c3aZ)
 (c3aU 0x109c098dc555d8d1d908d1594c504829e5a15040c999c2153cb42a0811b33841b89765340217b4a11712eca62084f6540ae25d94c4091eca80dc53b2a00992d8182b8a765401235b0303821511240c409886a007e0e7) (c3aN (c3aN c3aZ
 (c3aU 0xc46eea0ac4c4a2c8e86a28a684261841405110c20a0898468234007e009) c3aZ)
 (c3aU 0x3aa3432b828b034122a1b2bc121918a18904dc3b28a1905a73428b976532140b44603805409220c10a4098254007e048) c3aZ))
 (c3aU 0x26460743536423576152456153214098a76534021641211314eca64082c7e40a629d94d0805892844bd43298902313501b6987534120544891821441182d0468834007e0a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2ca04ce0d0ea48ee86c8ae686a426421803405211088c20a4054038407e009) c3aZ)
 (c3aU 0x56065135467564875747624421323109768a513420a8d0852ed14a2480751e106a5da14c8502253014d433a990a050b3028796a52314095c285809441211120b028c058807e0a8) c3aZ)
 (c3aU 0x15d89c1159219595194e09ce0644d08c4829e5a14c904239420dcc33aa189046d4c2b87695213408ca883811405140c20a4070228807e068) (c3aN (c3aN c3aZ
 (c3aU 0xc4c42e8c6e4aceae66a288a2461803405241088c10a2098468254007e00a) c3aZ)
 (c3aU 0x8eac0ec28c086f0e686aecca86624a44218214110c0c40a0850438207e008) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLRLRR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x51721307235624617475643542130a8976502341ba7103841421090c08a049a068234007e029) c3aZ)
 (c3aU 0x2b1432b9a9303123a9b8b2a0a1a190854c33a91a00cb1a01a896752340195b2038111210c0c40a0898270407e048) c3aZ)
 (c3aU 0xec30ac028b00a6c8acea30e524e9068464621530eca86420dd310aa61d95048c1b9e0154c3b2a1900b72c01a98765412304a3085530eca86420dc5312a61d950c841b826154c3b2a099036b482a8976532401694903512eca6482093910a29e594508c1aa9414c53b29209835e182a8976541230474185441209110c20a4068207e187) (c3aN (c3aN c3aZ
 (c3aU 0x640583670654687133569437135422120a9876540312be6a89805441203109090c2058234007e029) c3aZ)
 (c3aU 0xc40c28ae48c8d0e6a6eec4aa62846214ed12a2684157e10a9da2544d00aafc20d4bb42990a0495602a976853210492ac03350cea642814ccc0a6a19d4c841299980cbc352990a04a11429786a532104942283811409221140b088c059007e108) c3aZ))
 (c3aU 0x284318b8843b2302b9c22bb9a2b1aa211910854c3b2a1890263c02a98765431024c5803314eca8624098640aa259d490c40d9c215d433a921881d9682ba8675341204c0c05750cea6820497d806e5e19504c811ea4155cbb29a1081b0282ab8695341204bc485441120a4089060838207e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x1098408d5149d995cd951584d0c842a25d950840ef6480cd3c32990825e5281a8976542103bb43038094051110c0c40a2098468807e069) c3aZ)
 (c3aU 0xca0cae502ca8a0e90690c4e68c86246421134eca862054622066a1d950084e81300cd43b2a09905155489a876541230a20a83314eca842073954069e5a14c48120b220c3d4b29890241c18198a6753120496c28380541124108894062058407e108) c3aZ)
 (c3aU 0x5017610675286054876384427545734323210a987654123056720534f0ca28460ace20aa61d950c8054fb215d43b2a19083ea602ba8765432017d0c03530cea8246092940ae19e544c9017f2214d343a8a11824a2828b7695312405fc48581142108894064038207e127) (c3aN (c3aN c3aZ
 (c3aU 0x64731662505744657354521432130a9786501342c11403811221140c40a0498269050807e029) c3aZ)
 (c3aU 0x388139a3402b2312bb2a2329a9218988544bb2a18905bb502a8976543102b78a036f12ca2468167d20ade25948d006c2240dc4bb29892047f4429a786521340b20505809483221140c4061038807e0c8) c3aZ)))
 (c3aU 0x32c92b39d2833a14383418a1c22b41b922190884d433aa19081705889a8675430212deb09350cea864025bd60a6a1d950c840b82a44d43b2a181096f5449a8765432012dea85712eca46820631412e25d948c500c62815c4bb29208198a501a98765243102b4909530eca4826056920aa619d490c40ad22254c33a9209815a442a98675342102e0721530cea680425bce12a619d4d0804b79c154c3b29a108170350a98765340212de689530eca684025bcd0a2e5d94c9040c618245cbb2990a018c3028b976542103314603350eca84620568a126a1d95084c0ad1414d433aa118815a2449a8675421302b4485314eca648204ac612629d94c8500958c14c533a9920812b14498a67532140256285821411241182c4007e3c6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x20ce60ae2c0ecaa5048ec6e848a866421811221140c0490864048238407e009) c3aZ)
 (c3aU 0x67530147807432866548562763513425210a89765432109f7803405241111088c40a2038207e028) c3aZ)
 (c3aU 0xcea68ecaa28c26cb0a642ea6c842486401512eca48620f12212a25d94904c1e24415cc3b2a11883c4484b9876542130788905883421240c40a1078007e087) (c3aN (c3aN c3aZ
 (c3aU 0x686a0ca884c2ac6c8ac2a442861809411241182c20a8494070807e009) c3aZ)
 (c3aU 0x2c3b102bb23429b2a020bc1b9230a1918905cc3b2918a05718c4a8796523410b31103805441220c0891068234007e048) c3aZ))
 (c3aU 0xe0ca202ecaed0680a84cd0b284a8e684664214d2f0a48260b7a40a9a5e149040d6f480d343ca9209830a842a68795241036150834d2f0a84602815a0a9a5e1508c4102b40dcb43aa1890304602b9687543102608c0370d2ea86240c2120ae1a5d50c40984240d434ba9a1081fb282a86975342013f65036d12ea68420be460ada25d4d08057c8c0d3b4c2a19083000c2a7698543201600183809441120a4089068807e207) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x6ec0ca04aca6ced308e24e68284a684218094212050c0c02a4091069007e009) c3aZ)
 (c3aU 0xa390b0129ab213ba2bc31a2b1a190854bc3291a00d42942a9786523410a85283512eca4826150240aa25d949040ea0480d4c33a92098499842a9867524103933083530cea8264144c90aa619d504c0a89920d4c33a89a10431142a9867513402862283821409140c40a1098872007e148) c3aZ)
 (c3aU 0x1a05d19d5c10960958959d95090c4cc422e5d948500e2e500c5d3b29920845b3028b97654312082e505885241120c40a1048838207e068) (c3aN (c3aN c3aZ
 (c3aU 0x64cac4a04ac2a8c8628ca8642618092031050c0c20a1098268454007e00a) c3aZ)
 (c3aU 0x1b01a3032a3129a32b28a28a1109854c33aa1180d3f4449a876524301a86509811421241182c40b0469007e048) c3aZ))))
 (c3aU 0x15811c6018d4195058de609e610d550e088c5082ade194d0840a84e05d43b2a18108c7984ba87654320118f305750eca8642031a606ade1950c8408a4a455bc329a01091f944ab78653420123f285152eca4862053e4122a5d94904c0a7c81454bb29a08114e901ab876534021255189570eca684024aa30a25e99490c40a6c4244bd329209814d882897a652410329910334f0ca4862029611269e194904c052c215d3cb29a10814b484ba796534120296905570eca86420528c12ae1d950c480a51814dbc329a1081421d09b78653402127238936f0ca684024e470a2add948d0408a8c2455bb2918a01151828ab76524103218303156eca468202005122add948c500400a155bc329a10807d0c4ab7865341200fa185821440c82a4051007e3e6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x65071655466573482758632213434210a9786543201bbaa85803209105090c2094064058207e029) c3aZ)
 (c3aU 0x32a83b0a032943c29b4231ba292091990854c3b2a19084db901b86975103249aa90370cf2a26049355106a61d94c841222180cd3c32980924c22819a768531024984483805441111088c20a403a007e0c8) c3aZ)
 (c3aU 0x115d1409e181855d895c98d914c48cd042a5e194c9041b7c425c4bb2a19083aa504b8976543120752a0572f0ca86420ea1212e5e1950c481d3a415cc3b2a1188285444ab87652431073a609841485220c1054038207e0e7) (c3aN (c3aN c3aZ
 (c3aU 0xc4ee4eca80a2c6caa9046a26868241811441209104c20a4098271007e009) c3aZ)
 (c3aU 0xecb040ace8802d0aa6eead048e6286644216f12ca482615aa912de25944d082b7d20cd43b290a1856ea01a9876510342977083712eca8620559d406e25d950c40a0e220c53cb2a1881566281a9876543210826483841221110c0490864038407e108) c3aZ))
 (c3aU 0x1d91580dc961d58965204d950d21d84c90482629d9508c41654814c53b2a1180ac8901987a654231058b105530eca86402ae9522a61d9508c415daa1544b3a909a024c502a8967521304460a0350d2ea426806f920ae1da548c5013ca21454b3a918a024630287a695312403882858094110c0c4058232007e167) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xea90c08ec6028cca8aecc86e264a44621805209102c108c062054039007e009) c3aZ)
 (c3aU 0x12a3c02a300babb2a39932a389b11a0844d3b2a1908530902987a6542310a5f1058114090c0c84a2054038207e048) c3aZ)
 (c3aU 0x28338830943c32a1ba8b422bab11219a090544bb2a188142ec01a97685431028150834f70ca086430994069e2d94108c614a40bcdc32811a0c0630168b975241037f8283441205108c208c058431007e0c8) (c3aN (c3aN c3aZ
 (c3aU 0x8cca8aec046cc2aeca8624a668421809411205140c20a4098468207e009) c3aZ)
 (c3aU 0x40726046506712755267645315323410978a6542310b7d10550f2ca8240770e206269d9504c8287c215c4bb2990a05875027a986524310b3e505841409210c8292064038807e0a8) c3aZ)))
 (c3aU 0x1c1950c191e55521d99509e1950d15ce0848c842a1e59508c40d4442543cb2a10981a8882a879654210335110350ed2a6482069a112a1da54c8500d3421543b4a990821a6841a978653241034ec0952f0ca6428069d80aa5e194c8410d3b00dbcc32992081a4504b7986532140348a056f30ca64208691406da25d4c9040d0a225b44ba990a01a1442b689753210434288381142124094078007e1e6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x20c4e0a2ec0ecaca6508e68c68a846421811209120c04a4054048238407e009) c3aZ)
 (c3aU 0x2bb0c08233a41b81bacc3b1b29a1922909053c4b28a1904b8881b8796541320970903805421240c40a1068218807e048) c3aZ)
 (c3aU 0x1d951418a1cc09951c599491d50c4c904c2a5e194d0841d04425cc3b29a1083a4504b9876534102764a0374f0ca48602ea9212e9e194d0481dda415cc3b29a108286444ab8765342016d4609821411284c4058234007e0e7) (c3aN (c3aN c3aZ
 (c3aU 0x1d88dc59481895950d5195050c84c2a5e1944d08302d00d4c3b28a1815d484187a96514203c00303821205140c40a089846a051007e069) c3aZ)
 (c3aU 0x3980a303211c3b12139aab9b10aa2988454bb2a18905a73027b896524310ae2505885411221140c08a4038207e048) c3aZ))
 (c3aU 0x765480475654860465326547a987131233210b97865243106492a172f0ca68402c5650aa61d9504c8170c8154c33aa190830b842a98675432015f1083530eca84620c91322a61d950c8058aa615cbc328a1902e1482b968753421061688572d0ea68402be1106a61d950c4819712154c3b2a09901e9142b97865143203d2185809411140c20a4070207e1a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc0ac2eac0e850e8c64e8e86c826a46421803441205111088c20a4038207e009) c3aZ)
 (c3aU 0x1405d81459c19d2059519d0dd0d50c8c8842e25d950c84235520cd433a918a0551a01a98675032419bf083714eca6428145d406e25d94c810639a40d5bc32a09814b9281ab7685031428f2483809241120c108c060438807e0e8) c3aZ)
 (c3aU 0x3832a2823b034138bb1b2a139a28991920854c3b2881a1483881a9867521340917083750cea86241229806e259d50c48244280cdbc3291882457281a97685421038c848380941122094088464039007e0c8) (c3aN (c3aN c3aZ
 (c3aU 0x2e6246ec88a42ca8ca6a4c281805421241190c10aa094070448807e00a) c3aZ)
 (c3aU 0xae82026e890ac8a086d0ec8c644a2641803241120c4091070248428807e009) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLRLR : E19B.Tree :=
  c3aN c3aTLRLRL (c3aU 0xd945e195015d92065d518c061248d8949084c29da6150c84047e0253b4c2a189008fc02a987654320111d509530eca8604223aa0aa259d4d040846d40d4bc329a10808ca04a978653412011940552d0ea6820422e806a1e594d084045442543cb29a09008a882a869753410211310350d2ea86240220e12a1a5d50c840441c154c3b2a1908087304a987654312010e60550d2ea86420218b42a1a5d50c480429625434baa19080852c29b6a752341010850936d4ea46280210a0a6da9d49040c41940d5b3ca91a08082244ab6795231401044850d72ea648202046121ae5d4c8500408c153b4c2a19080800c4a76985431201001852210c0c10a8294007e366) c3aTLRLRR

set_option maxRecDepth 100000 in
private def c3aTLRL : E19B.Tree :=
  c3aN c3aTLRLL (c3aU 0x4aec300270ecaec8a4c6b08134b087084ec86421512eca864200fe622a25d9508c401fcc2544bb2a109803f982a897654210307f303512eca6842010e422a25d94c904021c82544bb2990a0043902a8976532104087203530cea86420162322a619d508c402c46254c33aa10980588c2a98675421030b118350f2ca6842018e222a1e594c904031c42543cb2990a0063882a87965321040c710350ed2a684200ae122a1da54c904015c22543b4a990a002b842a8769532104057083730eca864200fda22e61d9508c401fb425cc3b2a109803f682b987654210307ed03730eca6842010d822e61d94c904021b025cc3b2990a0043602b9876532104086c03712cea86420161322e259d508c402c2625c4b3aa10980584c2b89675421030b09836f12ca6842018d222de2594c904031a425bc4b2990a0063482b78965321040c69036f0d2a684200ad122de1a54c904015a225bc34a990a002b442b7869532104056883530eca8642012ca22a61d9508c402594254c3b2a109804b282a9876542103096503712eca8642012c622e25d9508c40258c25c4bb2a109804b182b8976542103096303530eca68420174322a61d94c90402e86254c3b2990a005d0c2a98765321040ba183821440a406a007e685) c3aTLRLR

set_option maxRecDepth 100000 in
private def c3aTLRRLL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x864170176365654046575734523421320b9876520314ba5191805409220c108c068454030207e029) c3aZ)
 (c3aU 0x3123b09ab930392a2ba322ba89a190854c3b28921849ba02a9876532401933403512eca2486126240aa25d94c90064ac80d4bc329920846a282a79865432109263058111210c0c40a0898269007e0c8) (c3aN c3aZ
 (c3aU 0x2e2cca08e2e4a6ea8a4c8846621805403241108c40a8892061058407e00a) c3aZ))
 (c3aU 0x1d55c0d9201ce46099194e10955d18508c842a1da55084c19bc21543cb291a00ae8702a8976532410630d11512eca84602c59a0aa5da14c490184b0154bb42989022f7601a7968513240616a054ed30a2468095920aa619d4c85019618154b43a990a030f2828976a51324043a4858094212111408c038207e167) (c3aN (c3aN c3aZ
 (c3aU 0xca0ce30c8a0cae84f068846e8624a46218094032111050c0c20a4058807e009) c3aZ)
 (c3aU 0x6507356635735782196574268414232410a8976543210aad2038094111050c0c40a2058207e028) c3aZ))
 (c3aU 0x48af0cc2ac6f0a0c4ae90ca86e6286421530cea8462081b012a619d5084c102e0154c33a92180a04a04a9867524103407403512cea4860280a412a259d49040d00c80dc3b5291a009e3244b68795243014002891410a0c40a1098270407e107) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x620621761501565247564543143230b9876534201bd2c03805421211182a4088868454007e029) c3aZ)
 (c3aU 0x100baba8b028a3b2a3122aa3a319198844d3b2a190850e902987a6543210a1b105841409090c84a2054038207e048) c3aZ)
 (c3aU 0xa05d9020c589d5145dd159590d4d084c2a61d950c841d9c8254c3b2a18903b3902a987654310276720334f0ca68420ece21269e194d0481d9c414d3c329a0813b3881a987654321054d089530eca86240a9a10aa61d950c40953420dcbc32a1188347484b978654213068e90572f0ca84206d1d2066e1d9490c41a39824dc3b2920983473029b87652410368e603811420c40aa059034007e1e7) (c3aN (c3aN c3aZ
 (c3aU 0xc46e2c0ca4c4a8cae68aa82684261821405140c40a0898468231007e009) c3aZ)
 (c3aU 0x32839b4032a1b38c13aa34229189a1128854c33aa1081cfa841a8976542031b1e903512eca84063359106a25d950480ed8980d44bb2a1081daf181a89675420139fc283809441205110c20a4058407e0c8) c3aZ)))
 (c3aU 0x19c4c118814591dc8e1515cda8e6085490c42a1da5500c84af422543b4a9882115d842a87695310242bb0836f0d2a86042579122de1a54c0508aea215bc34a9809215d441a98765432102d66a1530eca864205a0d0aa61d950c804b41a0dcc3b298920156302b98765312042ac60336ed0a806424509126dda14c41088f9214dbb429881211f241a7b685430212282914f6d0a6028447c50a9eda14c04908f8a0d4c3b2990a00ba0c2a9876532104174183821511240c40b0807e266) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc2c084ecaa708cf04e8e8caa86462421803441109084c20a4061058207e009) c3aZ)
 (c3aU 0x7654605475017387566724654312332410ba8765413209d0c03809421140a1088464038207e028) c3aZ)
 (c3aU 0x81d940661149d8194ddd951a10d0c48c429e2594d0841df44253c4b29a0903be882a789653410277d103530cea64820bae112a619d4c850175c2154c33a990822eb841a9786532410742c0952f0ca64280e8580aa5e194c8411d0b00c4d3b291a083ba30489a76523140774605134eca46208ee8c061e6994c9041a78c243cd32990a034f182879a653210469e303821411240a909405a007e1e7) (c3aN (c3aN c3aZ
 (c3aU 0x3300abcaa30239239942ab9b21a89118854c3b2a0091dec4c8a9876543210bd69838094032111050c0c20a4068807e049) c3aZ)
 (c3aU 0x1c14999595e1011e145950e0d9c904cc84826a1d94c1086b5c40d4c3b2a0190cc48419b876521340b14683174eca86421624c066e19d50c04a43920c55bb29900a5701819b876521340992283841405210c08a2099054007e0e8) c3aZ))
 (c3aU 0x6eac0ca8e0ac486caea8e6d530e242846421730eca64802b9630aa1e59490c4170c4154b43a9a1082df842a96875342015b908352f0ca46820b69542a5e19508c056b2a15cc3b2a09902cf502b98675423104ac885730cea846028dd106a59e14c9041489215c4bb28a1181dd142a879651432037c185809421240c4091070207e187) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2cec030e090ecaa706c4eca448a668421811209105082c209406403a007e009) c3aZ)
 (c3aU 0x10c80ca8acf084e8c40862d2a86e62a4246130f4ca824614da2066a1d95048c2989624d43b2a091852c2c28a7965420139985038054112090c0a8292064007e088) c3aZ)
 (c3aU 0x145d9810a1dcd91c8d951895090c4d442a61d9504c0a1f600dc533a91a0843d502b89675421308688855052210c0c0891064038207e068) (c3aN (c3aN c3aZ
 (c3aU 0x980d85c941949951590d50c5084c2a61d950c842fbc20d4c3b29908260760187a96523014c08303811421205108a409a069054007e069) c3aZ)
 (c3aU 0x46650648172536718087146275815233420a9876543210b8c781530eca864214e0e06a25d94d0482c71a25cc3b2a190858e342a9876521430ac6603512eca86241640b22a1e594108c6b2140dcc3b29a1085901d0b7896540321ac8303883441211104c20a4090807e128) c3aZ))))
 (c3aU 0x8ca0ea30c908ca2eca6904cae83306f4462641530eca864203de112a61d950c4807bc215d43b2a18900fb644ba8765432101f6c85750eca864203e9906ea1d950c8407cb025d43b2a18900f9602ba8765431021f0c0356f0ca684203b5542ade1950c480722a255bc32a19080e4542ba876542310184a09750eca8426030940aea19d50c8406c2225d433aa18900d8442ba8675431021a2883750eca864203b4b22ea1d94d0480721625d43b29a1080e42c2ab78652431018450956f0ca48260308a0aada1d4d08406c12255b43a9a0900d8242ab6875341021a2483530eca86420204512a61d950c480408a14d3c329a1080810c49a78653412010218581142130294064007e386) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x62074566544681375763582153432210a9786534201bb0a858092031050c0c1094062058207e029) c3aZ)
 (c3aU 0xb2c382c3b238420aa2c329b9a31a11910854bc32a18094bdc019a87653421097940370f4ca6802503d206de2594d040a29a20c5d3b2a1009c7e3018b769514302818483205141088c10a4052039007e0c8) c3aZ)
 (c3aU 0x15d18e0de158941d951d0598d5049084c269e19508c05c7d024d3c32a1081b8ea018a79653421071b10914f2ca68240e3220a69e194d08410bc225c4bb299200b8b504a89765234016c2309821240c4098268451007e0e7) (c3aN (c3aN c3aZ
 (c3aU 0x812701762376258746654354241530a9876543210bf2705530eca864217e0e066e1d940490eef980d5bc3288121ddf281a9876521043ba0303805421241190c10aa094048807e0a9) c3aZ)
 (c3aU 0xc4ce8a0e4688ac2eea6ae4c2a6846214cf12a4682158a10a99e2548d006b1420d4bb42990a04a0602a9768532104940c03350cea462814b4c0a6a19d48c41296980c3cb52990a049f1428796a53210493e283821409211140b088c059007e108) c3aZ))
 (c3aU 0x2b38c032a03191bca0c324093cc29b1a109284d3c32992082939829a786532410525303152eca84260a6240a2a5d950840d4bc80d43cb2a1908296882a879654320152b10350f2ca248606d520a2a59d4508c0f798154c3b2a19082891c4a987654320150a3850f52ca842608f0609e269950840d128c0c3d34a990a01af142786a95321403ac185841409090c82a2054007e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x657655673074256713475124343210a8976543210bdd2038094111050c0c40a2098268407e029) c3aZ)
 (c3aU 0x2e0a50ec246c0c6e2ac8ec8a8a46682136f0ca4286147180a69e1948500e92b00d4bb42a1908524588a9768543210a46b05512cea284610f940ae5e194c85021ea415cbc329908243f48198a765241308043058094112831408a064058807e108) c3aZ)
 (c3aU 0xcaca84ca64e2ec4a6886c2aeb3046682402130ed4a86420fde10a61da950c805fbc20c4bb52899203f02428976a5132047e04830f2d4a62480fc050a1e5a94c4811f80a0c3b4d2990a03ee0c28769a5321047dc183809421211140f008c007e107) (c3aN (c3aN c3aZ
 (c3aU 0x615061773061574265436452323410ba786540123c06903805421283140c10a0864058407e029) c3aZ)
 (c3aU 0xe4cacea60ae250ce8a4ac682864862134f0ca826056fe206269d944c81290c20d3cc328a1815714818b976521304b4e603811409220ca0a4054038407e088) c3aZ)))
 (c3aU 0x2b80c3220338ac034c18bab21a2b9122b9199085bcc329a0108e3a44b79865342011c7485530cea46820666812a619d48c500ccd0154bb429a081191a01a8967543210161209512cea862402c240aa1da550c84056422543b4aa18900ac842a7968534021150d094f2d0a684022a1a0ae5e19508c40cc3025cbc32a1098198602b9786542103324c036f30ca846202dd412de6195084c05ba815c3cb2a11880f4484b87965421301e890574d0ea48620350a12e9a1d4904c06a1415d3b4a92188095244ba76952413012a4858111208c064038207e2c6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xca0ace4c8a30ee6a6d04eac264886421805403209140a208c051038207e009) c3aZ)
 (c3aU 0x1585c1c59595191d606114e1cd90c8c88426a19d48c50281500d4c33a81920c1d841a98675432108feb03714eca64281405406e25d94c810680240dc4bb281a09415181a7b6850213496a283809241120c108c060458807e0e8) c3aZ)
 (c3aU 0x4906aceca404ec828acc68a26a84214f2d0a82406cd2106e299d50c409eca845c4bb2a1081bd8501b8a765401235a8303821511240c4098468807e087) (c3aN (c3aN c3aZ
 (c3aU 0x218746750347656654985765431322108ba76543210bfb883405241120c40a0891060238407e029) c3aZ)
 (c3aU 0x857266550748068147564334872413321208ba76534210b48603841405220c08a1098254007e028) c3aZ))
 (c3aU 0xa184d59805d0d611c985d1d91514c84c1e26995080c58bc413c4d32a1009b168817986a52430162f088f30d4a48206c5a105aa61d4c841188980b4bc529900a202241679a8523104404303841421210d08a841c007e0e7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2c60eac0ae8cc6eaec8ec8686a424421841403209084c10a2054038207e009) c3aZ)
 (c3aU 0x115d9d41d154c99d95219c4c48cd0842e61d9490c06a1ca454c3b292180d3b901a986753421089b085821441108c10a4098270407e068) c3aZ)
 (c3aU 0xe102c0b08c2ca88f02c6cea6d04a6864421530eca682051cb00669e1950c80638d00cd43b2a189046b5449a7865341208d0a832f70ca68025199406a5da144c90229a20c3dcb2a1900c7018167b985231047f02832051090c0c4092061058407e108) (c3aN (c3aN c3aZ
 (c3aU 0x84a42caec8c48ec8aca268624618034052090c0c40a2098468251007e00a) c3aZ)
 (c3aU 0xac6f0e082c068cecac47090ae84428a6421811421240c40a0460838207e008) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLRRLR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc062e04c8e0e8aea8ca86eaca482664218212110c0c409026045083a007e009) c3aZ)
 (c3aU 0x289bb0abb1a83a1330a9b9a9232190854c33aa18814afc01a987654321095d205411141088c20a4098468207e048) c3aZ)
 (c3aU 0x2c70eaac4a10c8e0ca662ed04f08a8462841530eca86420d7b00aa61d94d08059f524544bb29a100b5da429a8765432106b9405350eca86402d6e80669e1944d080edc214dc3b29218835a2c29b8a65324106b25053714ca64802d60a062de994d04811e1213c5d3291a083571827a9b6532410384185241120c40a8291060807e187) (c3aN (c3aN c3aZ
 (c3aU 0x18818915c515d899d551d504cc48c29e619500c86f9440d4c3b2a1081de960187a96532104ba6303805409241090a2098868454007e069) c3aZ)
 (c3aU 0x1a0dd1955cd81d0959d184dd04950c842e5e194d0806adca854c3b2a1900d41901a9867543210947085809411140c20a4098270407e068) c3aZ))
 (c3aU 0x183b2a4303c0901a31c3aa4133b2a190aa0905c533a921881c5c42b8976541230499805712eca8240692f006a1e59450c811d44154c33a921881ba842a8b67543210494a05516cea86402925406de9a14c508124221455b3a99208247302a9b76534120384305441220c1094058228807e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x189841c954919d8dd14d94c510c842a61d950480ef5c80cd3c32990825ea281a8976532104bc83038094051110c0c20a4098468807e069) c3aZ)
 (c3aU 0xc2e0ca8690ec2eca610832aea6c6a84244130f4ca864034662066a1d94c48120fb00cd43b2a19085142c49a876543210a1a58314f2ca8024737ca0629da54c84122a920c3d4b2a0109c7a181876a953210481a183841405209090a8492064007e108) c3aZ)
 (c3aU 0x2c0bb832a02b3c219b129bc3421b91920908543cb29a10839b882a879653420173710352d0ea482609b610aa5a1d49040d36c20dcc3b2a189036d502b98765431026daa03730cea8426097110ae619d50840d2e220cdc3b2899203db3029b8765132047b660374f0ca48260f70a0ae9e1949040dee140cd33c2a09903e62429a6785413027cc483809421240c4091038807e1c7) (c3aN (c3aN c3aZ
 (c3aU 0x57161607346255674736324542130a8976502143c0f203811421108c40a0498269034007e029) c3aZ)
 (c3aU 0x1d954191d9d141194e5e04a149184c908c42a61d95084c2dca6254c3b2a19085b64c2b7896520413b1e903811405209140c20a4068207e068) c3aZ)))
 (c3aU 0x2041bb2a830c383b42a1b2a421933aa1909118854c33aa1810943c84a9867543201287905530cea8642050f206a61d950c084a1e2254c3b2a1900943c42a9876543210287883730eca8642062f012e61d950c480c5e015cc3b2a188118bc01a987652431021f109530eca4826043e20aa61d949040c87c40d4c33a9218810f844a986752413021f085530cea4820643e106e61d9508c4091a425cc3b2a1098123482b9876542103246903730cea8462048d112e619d5084c091a215cc33aa10819234419ba76543210314609374eca86240628c0a6e9d950c408c5180c5d3b2a11881722848ba765421302e4505174eca842065c8a062e99d508c40b912245d33aa10981722428ba675421032e4483441220c10a4039007e3c6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2c062ececa6ca8cae7082b2a86448241803409241104c2094070229007e009) c3aZ)
 (c3aU 0x1d981d041589d58d1148e61d94d5048c842a61d950c40a7a480d4c3b2a190844a4c1b86975130249f090370cf2a206493d910669e194c481273140d3cc329890245f181a869754120385e183805441109090c20a4068407e0e8) c3aZ)
 (c3aU 0x653760745496553863a87219548721243210b897654321077b191712eca68420eb230aa25d9490c41b9c41544bb292180b50881a896752431059f085530eca68420ef5342a61d950c841d62615cc3b2a1188373482b98765423016a0903730cea84620b3d10ae61d94904c1e0941544bb2a10983c1182a98765431204f2185809421240c40a1068207e1a7) (c3aN (c3aN c3aZ
 (c3aU 0x56560675175628364352874241334120a9876543210bd46838034052090c0c10a2098454007e029) c3aZ)
 (c3aU 0xc0e4aca0870caee8a30acea508c826462414f30ca684215b2522629d948c502c9c80d4c3b2a190856f34489a76531402aec603841421108c10a0498234007e088) c3aZ))
 (c3aU 0x7061580654357366748239743554624232110a987654132060b805530eca86402c13006a25d950c48181c81544bb2a1900b02901a87965342104a490570ed2a4268093910a2e5d94508c0fd1814bd432990a024818297a685321404782854091110c0c40a2058207e127) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xcad0b0ca4a0e6c2ec68a8e42846684218094212050c0c02a4091058407e009) c3aZ)
 (c3aU 0x323913029b2bb0a23291c3a289a189054bc32a118853f942a8976521430a7d205512eca648034f2406a619d4c90424dc214d433a9a09050a242a9867541320860285811421140c40a0898271007e0c8) c3aZ)
 (c3aU 0xea0c8a0a90e2c2ec6b10ec8ca7024866441530eca82641148e06269d944108e28980bd44b2901a0c5028187a9652034189e303883409205140c20a4019007e088) (c3aN (c3aN c3aZ
 (c3aU 0xe42cc4a04caa8cac8a826864261805203141088c20a4098268451007e00a) c3aZ)
 (c3aU 0xdd880960dd9d0596158d8dd144910c42a61d950c842ad1c25cbc329a10855b3819a876523410b18605350eca4680369cc06e9e1944d00ad2940d4c3b2a188151c241a7986543102afa3038094112a1140c20a4098407e0e8) c3aZ))))
 (c3aU 0x11a1d58114e1cdd65152588061da60dc9448c842a1e5950c4809bc62543cb2a19081378c2987a652341026d10930f4ca462804da20aa1e5950c4089a440d43b4a99208121844a876953214024308572f0ca648204c5812e5e194c850098b015bcc3299208129504b7986532140252a056d12ea64820285112da25d4c850050a214c3d3291a0812d284987a652314025a5052f14ca468204906125e29948c500920c14bb5429920809c0c4976a853214013818581142124094068207e266) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x181c85c5158810985ccd94d50d48502a61d95004caef600cd3c32a08195dea0187ba6532104ba0303211109084c20a4099068854007e069) c3aZ)
 (c3aU 0xc2b983b283a939ab29ca3091c22131a10854c3b2a18814d9c01a87965031429b1103730cea8064333d1066de1944c09214940cc53b299208463181b68795140238a61834212090c0c04a4091069007e0c8) c3aZ)
 (c3aU 0xc2806e4d00cae86ea4c46eaace8a4682216f30ca84620e79412de6195084c1cf2815bcc32a18813a1501b789652341071c9096f12ca46280e3920ade2594d0409c9240db44ba91a08218444b6897523140430885530eca84620e64c12a61d95084c1cc98154bc3299208386284a978653214070c505811483221140c4039007e187) (c3aN (c3aN c3aZ
 (c3aU 0x32303a9c032a343892939a3a89aa110984d43b2a1009dfa548a9876540312bf8a898054112031090c0c2058234007e049) c3aZ)
 (c3aU 0x18c161d90158d9e4a1051cd592085148c84269a1d4c4902a52c84d343a909a05495819a768531240abeaa152ed0a28461589522a5da14c8502af2a0d44bb298902556501a8796530214a8890350ed2a2460935d1062a5d9484c125a180c3d4b29188253618187a69521304a342838094212051110c0c4058407e168) c3aZ))
 (c3aU 0x1c5a14195195c942450e120a5d9cd94d0848c2a61d9508c41574c154c3b2a11882ad9818a97654123058f205152eca82604b1a406a1e595084c162c41543cb2a18812c4881a8796514230370905152eca2486084cc0aa61d9508c415f8e454c3b2a19082b81c4a98765423015723850f52ca82460920609e269950840d170c0cbd342a09181af142796a853214035c1858094110c0c82a2054007e1e7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xacf080ec20ace8ac6c8ee68a246684421441221110c04a4090848238407e009) c3aZ)
 (c3aU 0x2a08ac0c8a6c2f04ea2c8af0468c2641811421305088c8294064007e008) c3aZ)
 (c3aU 0x10657654028767246691835745343231250a8967534120841503350eca4826107e806a61d94904c20dc40dc4b3aa189041a2d0ab78651203481e503841221088c10a8290464007e0a8) (c3aN (c3aN c3aZ
 (c3aU 0x18d84194994dd0dd4dd195084d0842a619d50c806f8420d4bc32a0091e09281a7986540123c0a303809405211140c20a4098468807e069) c3aZ)
 (c3aU 0xe4ca0e2d04ecea6ea84ac6886246821350eca6824171620a6a1d94d040ae2c40cd43b2891a051e8429a876512304a3d083730eca6248169980ae61d94c4812d3300bcd43289a1057318279a86513402ae6303811421208aa094064059007e108) c3aZ)))
 (c3aU 0x2c0bb82c11b4032a193b2a24392c39230a1188855bc329a010950644ab7865342012a0c8556f0ca68420541906ea1d950c840d23025d43b2a18901a4602ba876543102348c0374f2ca6842068d212e9e594d0480d1a415d3cb29a0811a3481ba68752431033e88974d0ea4826067d10ae9a1d49040ccfa20d5c3b2a19081a2304ab876543120344605570eca86204688c06ae19d508c40cf12255c33aa109819e242ab86754210333c483821441380a4051007e246) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe24e0a2c0ca4ae48cec28a48682661809483241120c10b028c060407e009) c3aZ)
 (c3aU 0xcac0ae20a8c68ed0850b2eeac484266421530cea8024741e406a61d9504c825626454c33aa18904af4c1b96875403219e490352cf0a6240941910669e194c085281140d3cc329890241e181a869754210382c183805411141088c20a4068407e108) c3aZ)
 (c3aU 0xa80c30e02ea8ac0ce46a2ceca866484261750eca86024b526122a5d9490c41d4482454bb29a0813b9901897a652430174910912f4ca68240ec620a69e19490c4143c225d43b2a1900bd0604a98765243016c2309821440a4098268451007e107) (c3aN (c3aN c3aZ
 (c3aU 0x675208473526152577356312464130ab876542031c00603805441289120c08a1098234007e029) c3aZ)
 (c3aU 0x3282b2402b0a43ab1a13b3941a0921990854c33aa1180d56841b7896520314b1a903530cea042873dd1066a1d94c4812d2180d4c3b2a0901d97281a98675402139dc483811405209140c20a4038407e0c8) c3aZ))
 (c3aU 0x18145c195055a1c9c22550d0995d0d8d0884c26a1d94c9005554c14d43b2992082aa9818a976541230657205152eca82406cae406a5e195084c16244154bc32a1081ac48819a68752134065ac0534d0ea42608cb5806a61d950c841611a254c3b2a1180ac3342a9876542310586683172eca24680c00c0a2e5d9448c1180180cdb3c291a081bd2429b67852340137a482f152ca62480834609e2a594c4811068c0cbd342a091822414297a685412034482838094110c0a2099054007e267) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2aac8ee070a84c8a8cb04ecc648246214032051090c0c10a2094038207e009) c3aZ)
 (c3aU 0x41b3832a29340320c9bb1a293a18a129908544bb2a190854f901a87965312409b290370ed2a26049345106a61d94c049243980d3cc329810a4cc181a796853120497a2838094111050c0c40a205a007e0c8) c3aZ)
 (c3aU 0x1b2b833a281b2b2a2b2398c23c8a11189053cb4291a0847b841b7869542130906883805441120c10a087022c007e048) (c3aN (c3aN c3aZ
 (c3aU 0x4846c6a2c86c4cac26aa824818054112a1140c20a4098270448807e00a) c3aZ)
 (c3aU 0x19415d90d95d51d991d461d904c904c4c82a619d50408ee5c20d4c3b2a01895ce481a9867540312b90883811441209104c20a4078007e068) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLRRL : E19B.Tree :=
  c3aN c3aTLRRLL (c3aU 0x90eca4870eca502ca2a6f0ea842c864f026401512eca86420122442a25d94d084024484544bb299208048904a897653214009120550f2ca86420152242a1e594d08402a444543cb299208054884a87965321400a9105730eca86420121842e61d94d0840243045cc3b299208048604b9876532140090c056f12ca86420151242de2594d08402a2445bc4b299208054484b78965321400a8905883440a4078007e205) c3aTLRRLR

set_option maxRecDepth 100000 in
private def c3aTLRRRL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xec220ca904eac08cb0ce6ae686a464281409241103084c20a106821c007e009) c3aZ)
 (c3aU 0xc42e8aed02ea80630ecc8aed04a6864421530eca8620529f00669e194d080653500d4bc329a1084235449a78654312084ea836f30ca82065239406e1e59508c063c220c3cdb28209947618169a785243017fa2832051090c0c2091064058407e108) c3aZ)
 (c3aU 0x32948243280c3a09c3b2b3ca44212b8a199104d43b29a108343a029a876534201687403714eca86420d0d40ae29d950c805a1a80c55bb29a100b422c28ab765342106845833714ca46820d04a0a6e29948d005a0940bdc5329a0901ed2427b8a65341023da483374eca86402d0870a6e9d950c841a10e0bc5d329920834118278ba65324016823033174ca862407b450a62e9950c408f68a0bd4db2992082290c27a9b6532401452183889241110c4092060807e247) (c3aN (c3aN c3aZ
 (c3aU 0x4c0e482ca8caeac4ec8aa82662461805441209090a4098268452007e009) c3aZ)
 (c3aU 0x19581e08c5021d4d951cd890d5904c948422a5d9504c0a8cc40cc53b2a118850b6419a876540213aa2c03314eca84207399406a5da14c481233a20c53cb29890247b2819a76853120497448380541124108894062038407e0e8) c3aZ))
 (c3aU 0xc293c01bab122b8b03293bb28a1189a053b4c2a1890221c02a7698543102443803530eca86240844c0aa61d950c40908980c5b3ca920189ea2428b6795240133d44834d72ea840627a860a9ae5d50804cf50c0d3b4c2a18901de0c2a76985431023bc183411289140d08a208c007e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc204c8eace8c6b108a70eaca846624218034051090c0c10a2064058207e009) c3aZ)
 (c3aU 0xca2eacec1028aa8d0270e88ea686446241512cea8062545a4069e5a14c500a38c20dcc33aa091846c388b98675431208da703530eca6408338cc06e5e195080c628940cdbb429180a405241a897653204181e303811405140c20a4098428807e108) c3aZ)
 (c3aU 0x283b0839c28232c39b2a4399312a1c2118908544bb292098388882a8976524103711103512cea48260e2210aa259d49040dc4420dcc3b2a109836d482b98765421036da903730cea84260db510ae619d50840db6a20cd43b2a10983e43029a8765421037c8603730eca48260f74a0ae61d949040dee940dcc33a920983dd242b98675241037ba483809421240c40a1038807e1c7) (c3aN (c3aN c3aZ
 (c3aU 0xd080ca0ac6c8e4a308f06e4824a686421803421241108c40a1090468407e009) c3aZ)
 (c3aU 0x5627625715605372456743641334120a9876542301b6f803409211140c20a4098468207e028) c3aZ)))
 (c3aU 0x1655460127980741627565327546332431098a765432102bb211314eca846205764129e259504c0874b4453c4b2a18810e9684b9876534210270c11730eca648204e1812a5e1950840ca0300dbcc329a009184508b7986530412308a09712eca6208460d40ae1e5950c084c12445c3cb2a0190982484b87965310423029056f30ca864022a1122de619508c0454222453cb2a190811f2888a79654231023e50982148514064038207e226) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x657653756025485761764124343210a9876543210bc5203811441105088c20a4098268407e029) c3aZ)
 (c3aU 0x380b2030aa32c12b3b39aa41b8c91a9a10854c3b2a18814f0c01b87695413209a48834212090c0c04a4091070207e048) c3aZ)
 (c3aU 0x6057204657380865654573819347281432120a987654321068d1a1530eca86420d9a30aa5e195048c1e5c4154bc32a1180bca88198a76543120531085712eca82640f1d40a6a1d950c841dda624d43b2a1180baa4c2a98765214306b2905530eca42806ced206e619d4c4900e42214d3c329a108355282879a65321403b0185811441208c2068234007e1a7) (c3aN (c3aN c3aZ
 (c3aU 0xc4e0c2a0c8ea8ecac86e864826a644218034052090c0c10a2054039007e009) c3aZ)
 (c3aU 0x3282b39240328b12b931aa39891a1a08544bb2a1890587502a8976543102b10a036f12ca264815bd20ade259490c06b5240d4c33a9920841a4429b876541320b20505841483221110c0864038807e0c8) c3aZ))
 (c3aU 0xaf026cea106c2c8ac902e70e88ca68446241316cea8460279260a62d9d508c40f24c0c4db3a992082f090289b675324015e1203134eca628407c620a269d94c5008f8c40bc534a90a1827d84278a695214034fb083750eca82460a3580aea1d950480d46b00d45b3a89a102ef502a8b675134025dea03734cea6284079510ae699d4c5008f2a20d3dc32a1908225182a7b8654320144a30381142094064059028807e207) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x4c8d02ee0ca8ac6b06c8ea4a286644218034052090c0c20a405103a007e009) c3aZ)
 (c3aU 0x3123b12a2bb0309aa3c39298a99a09054c3b2a189053bc02a9876543102a75803530cea8642112610aa619d50c80625c20c5cbb298a1041a24298a675143208b8285441209110c20a4098870207e0c8) c3aZ)
 (c3aU 0x13ab02bb0b2a402339ba1ab2a3a189190853cc32a0819416881a7968541032829083730eca48063121806e299d44c10a23a80dbcc3298210c1518197b685021348262838094112409208c060458807e0c8) (c3aN (c3aN c3aZ
 (c3aU 0x10c0caace2c6aea4e2ce6ca4842664281803421211140c08a048c078007e009) c3aZ)
 (c3aU 0x59016185c1945e194d189209cc8d14c8426a1d944d082dfb2254bc32989205bf642a9876532104b00c0382141120510894064038207e068) c3aZ))))
 (c3aU 0xc2a02c0b0293c1c3b123293c3b2891a1884c3d32a1908108888987a654231021110930f4ca8426042220aa5e194d08407d30454bc32992080fa604a97865321401f4c056f30ca68420319422de6194c9040632825bcc32990a00c65028b69753421016249116d2ea648202c49122da5d4c850058921345bca9a0810e114868b795314021c2288d16f2a62084384509a5ea14d04084686434bd4298a0108d0c4697a853104211a18588342124094070207e246) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc2640a280ea4ae48ce6c2a486c2861805483221108c10b028c064007e009) c3aZ)
 (c3aU 0x80c30ca04630ceb0ce30e8ceca84a686241512cea4280732a4069e5a14c104a1b420d44b3a9a10843f382a8967523140880703356cea02649324c0669e1949004e03140d5c33a809923ff24197a8651432090c303805411120c40a089902c007e108) c3aZ)
 (c3aU 0x40657068713047326865476538534213252109a87652431073b885512eca84260e7300aa25d950c409cde00d4c33aa109826c842a97865142306d8905512cea2486093d10a2add950c841cd1814d3c3298a103802828b9675123404cc485411209140c40a2038207e127) (c3aN (c3aN c3aZ
 (c3aU 0x188188d5915d8491d8dd544d1048c29e61950c086fdc40d4c3b2a0901ded60187a96531204bae3038054092110c0a2099068454007e069) c3aZ)
 (c3aU 0xbb1233c0b29ab4a012bb2a44baa1990905cbc3291a08528950b9786542310a53283530cea826050b240669da14c104aaac20d4c3b2992085284c8a9876524310a5298372d0ea286050b1206e99e140d04aaaa20cdbb4290a18476141ab6785124308ec183805411140c20a4070448807e148) c3aZ))
 (c3aU 0x1d8560194a15914d260580851e515d90c84c82a61d950c8415acc154c3b2a19082b4981a8976531240563205512eca82406abe40629e5944c90158c41453cb28a101aaf881a8976542130392a0514f2ca48260724a0a6a1d9508c054f0e854bc3292180a9e1c8a987654321053e3850f52ca6428090460a1ea594c8411148c0bc534a909a01f0142876a95123403e0185811421088c8294064007e1e7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x4cca0c64ca48e6a2eac82a8686421811405141088c20a4098468207e009) c3aZ)
 (c3aU 0x2eec4a04c6ae2c80ca62e48c8a46268172f0ca426810b520a6a19d44c9025518143d34a990a0408142796a85124308061858114093030c0c82a2054007e088) c3aZ)
 (c3aU 0x65864557086140317684156576412433220a89765342108107034f12ca6842101cd0a2e9d948c41203180c5bd32a0118c0528178ab6520143808303883409241104c20a101c007e0a8) (c3aN (c3aN c3aZ
 (c3aU 0x13020bb32b2c1a3a3ac39b12a099910854c3b2a1900e09544a9876543021c0ca85803409241104c2094061058207e049) c3aZ)
 (c3aU 0xca0ca80ae4aec82e86cae862864642152ed0a86403522106a1e5944c812d6240c54bb2899025b730187a96531204b7c303809421211140c40aa058407e088) c3aZ)))
 (c3aU 0xe70af004a8c0a4ec30ca86e864c86d0a28462152f0ca864204da212a5e1950c4809b44154bb42a1908136844a976854312026d085530eca48620639412a61d94904c0c728154c3b29218819a484a9876524130334905530cea48620669112a619d4904c0cd2214d43b2a118818e3049a87654213031c605350eca84620668a126a1d95084c0cd1414d433aa118819a2449a867542130334485821411240c4038207e206) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x750526706526257164745134243130b8976532041bce903811421241188c088c068230407e029) c3aZ)
 (c3aU 0x38b832a28131c3a3b1b21a9a3b1a128908544bb2a0990505901a87965341209e490352cf0a248073cd1066a19d4c481223980cd3c329900a5012819a7685320149fc4838054091110c0c40a2038407e0c8) c3aZ)
 (c3aU 0xc4108e62cac6ecf05286ae4924d0aa826421530cea86240cda10aa619d50c4099b420cd3c3291a0831d588a978652341063cb0552f0ca46802c7960669e1948d041dbaa44d3c32992083af5429a78653240175ea83512eca26480ddd40aa25d944c811bba80d43cb2990a0372482a87965321046e490352ed0a46280b7910aa5da148c4116f220c54bb2899203d23028a9765132047a46030f52ca46280f2860a1ea5948c411e50c0cc533a899202c914298a67513204592283809411221140c4058807e287) (c3aN (c3aN c3aZ
 (c3aU 0x4c995c901945a1c490dd5589050cc261ed940508eff940d3c5b288121dff181a8796521430b9e183841405291120ca0a0891064007e069) c3aZ)
 (c3aU 0x32818bb02b3a41a311bb242a13a099128854c33aa1081cf9841b9876541302b52903730cea826053cd1066a1d94c4812d0180cd3c3299082594281a98675412039c8483805441209110c20a4038407e0c8) c3aZ))
 (c3aU 0x98c5e1855d88c19d514da0514d510c842a61d9508c419260254c3b2a1098324c02a987654210364780352f0ca68420c8a542e5e194d084189ca25cbc329a090313942a98765423105a5209530eca84260b4a40aa619d50c84100c2254c33aa1890201842a9867543102411083370cea64820ad89126e19d4c85015b121455b3aa11881e41448ab675421303c8285411140c20a4099070207e1e7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc20c84eae86d06cae8c50a8a846264218032091050c0c2091064038207e009) c3aZ)
 (c3aU 0xcc0a6f020ca8e90652a6c850ec6862a442152f0ca28461529622a5e194490c2a3ac24d343a89920548581a9768541230a94aa152ed0a4286151d512699e14c4902a42a0d44bb2990824f9501a8697501324a0e90350cf2a2064941d1062a5d94c841227180c3d4b29890251818187a69513204a30283805409241121090c4058407e188) c3aZ)
 (c3aU 0x1c5919d52061480c861d19615194c8c9042a61d950c8063de00cd3c329a00947aa019a786543120830a83714eca480271e5406e1da5504c0a3c220bc55b29180a44f18169a875124037f2283205141088c2091064058407e0e8) (c3aN (c3aN c3aZ
 (c3aU 0x464ecace2aa48e8c6c28a8624618034092050c0c10a2098468254007e00a) c3aZ)
 (c3aU 0x1c11941951d5849a1d9c94d5cc58c488c502a61d950c40ae5600d4bc328a0195c9881b9867541320b8e8834212090c0c04a4091078007e068) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLRRRR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x61074616546358177458564543232210a9786534102baaa85809241105082c1094062058807e029) c3aZ)
 (c3aU 0x2b32a043b0a2a132bc2b9b41b29892118854c3b2a09904a234889a765420139146034052091110c0c20a4098207e048) c3aZ)
 (c3aU 0x20ec80ce620a4c8d0eaecb307086a4a648421730eca86402dea30ae61d950c841bd460d43cb29a108377882a87965342016ef10352d0ea48260c1210aa5a1d49040d82420dcc3b2a1890372502b98765431026e4a03730eca8426095510ae61d950840d2aa20dd3c3292098364282ba7865241036c8503712eca48260d6c60ae25d949040dad8c0d43cb28a19024b0c2a8796514302496183809421240c4091068807e207) (c3aN (c3aN c3aZ
 (c3aU 0x576037556206531467564142342130897a6541023bed103805421211088a409a068254007e029) c3aZ)
 (c3aU 0x64048a8ce2ea66aec8f0a4cca826241530cea8624157610aa619d50c40aaec20d43cb2891a0540482a8796512304a8090334cf0a4268126490a699e1484c124c920d434ba989205320c2a8697531204a64183811421241108c40aa071007e108) c3aZ))
 (c3aU 0x8761570965306546234589584353763242110a98765413204e3805530eca864029c3006a25d950c48136481544bb2a1900a6a901b97865143204de90572cf0a8624093510a2e59d4c4900e79814bd432990a0264182a896754123047a2854091110c0c20a4058207e127) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x530526742506524716365164234130b9876542301bb2903811421209184a048c068254007e029) c3aZ)
 (c3aU 0xc6c80a50ee48f0c2a46caca82a486621350eca4628147180aa5da150c8428dac2544b3a89182441501b97865241308809058114092851408a064058207e088) c3aZ)
 (c3aU 0x5211364624350156425634365210a98765321047d6183889521240c40b1068407e027) (c3aN (c3aN c3aZ
 (c3aU 0x3176610654625561745652434213098a76532401c13203811441104c20a0898269034007e029) c3aZ)
 (c3aU 0x2b011ab43830ab12ab3a2c3a0921a188544bb2921885bd502b7896542310b0a905821485211140c4060838207e048) c3aZ)))
 (c3aU 0x40398b2a8834393421ba2b933c9ac32a1a118905c3b4a9a0108b4984b876953420116930570ed2a684202d26069a61d508c405c482534c3aa10980b8902a69875421031712032cf50a8642064a21259ea150c480c94414b3d42a18811928819678a5432101eb0892cf14a862403d610a59e2950c4087ac20d3c34a9a0108b4684a7869534201168d054f0d2a684202d1a06e5a1d508c405c3025cb43aa10980b8602b9687542103170c036ed50a86420649212ddaa150c480c92415bb542a1881192481b768a5432101ea8896ed14a862403d510adda2950c4087aa20d5bc3291a08090284ab78652314012050556f0ca46208240a065ee1948d040480c24bdc32918a009018297b86523104120303811440a406901a007e3c6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x16651674580367283767854245331420a9786543210ba8585805241103088c40a8291062007e029) c3aZ)
 (c3aU 0xeaca02c608d064aca8704ece68a8264e421805441111088c20a4038207e008) c3aZ)
 (c3aU 0x3183122bb11a448238b131aa9a3a89218854bc3299200bd6604a98765320417aac0552f0ca68420c7ce22a5e194d0841901c244d3b29a1083793048a9765431026a660314f2ca64820d98a1229e594c8501a31414d43b29920829d24487a965324106e8309811421285140a4098207e147) (c3aN (c3aN c3aZ
 (c3aU 0xc1d4411894d8d9d155d9195048c842a19e54048d2f6220c534ba881925ec281876a9532104bf8183811421241109084c40b2069007e069) c3aZ)
 (c3aU 0xb1a93313a030aac0939a33a920a1983d45b292081d9528198ab6542130b2a305441283110c84a4092060807e048) c3aZ))
 (c3aU 0x18115c19515a1c8cc251c61d499d50cc4885026a1d948d041424c1454bb2a109830f9028a97654210361d20352f0ca86240a5a20a6e19d4490c148b0154c3b2a1900a873428a9675142305f4605152cea28406bbcc062d9e5490c40f49213c54b2990a01ee18287a69532140476285841409090a2098254007e167) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xa0e2c0ae6c8d0eca908ec6ea864244621803205108c108c062054038207e009) c3aZ)
 (c3aU 0xa2e210ec92a6e0ca890ec4b0a64846c4621530eca86025517006a61d950c8424ba6454c3b2a19084944c4a87965410239b09034092111050c0c20a4068207e088) c3aZ)
 (c3aU 0x1bac3822b32a3ac1ac3218cc320a11909054bb429209845e841b78695431208b0883809241120c40a0470249007e048) (c3aN (c3aN c3aZ
 (c3aU 0xc42c4ac0c64a8ce68682a8a4261805203109090c20a4098268454007e00a) c3aZ)
 (c3aU 0x1bacc0130bb0239a3aaba3429b2209299084d3c328a181594881a98765234019c908374f0ca682056b9206e61d950c8067ea20cdc3b2a1018d86301ab867541032888483805441220c08a4051038407e0c8) c3aZ))))
 (c3aU 0x12195c19521591cdd508e582a604dcd908c844829e2594d0480b0c6253c4b29a1081618c2978a65342102c91092f14ca6824059220a5e2994d0408b1c40d43b4a992080ca844a87695321401950856f30ca64820569412de6194c8500ad281544bb2a1908100388a89765341201fe709512eca684203fce0a2a5d94c9040a4982454bb2990a0149302897a652341024e50912f4ca4628049ca0aa25d94d0840a40e8544bb2a19081411c8a8976534120276389512eca684204ec70a1e6994c90408c0c243cd32990a0118182879a653210421e3032d4f0a648202985125a9e14c8500530a14b3d4291a0809e0c4967a852314013c185811421240c8294007e366) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x62572661503644527653314451230a9876532401bbf403805221090c08a4098268454007e029) c3aZ)
 (c3aU 0x300ac02410bb3a0c193ab2a42b1a192990854bc329a0904e2c019a8765432109c3403209141084c40a2051038207e048) c3aZ)
 (c3aU 0x28393030ab392a03a29b213a29b218918853c4b292180bb0884a7896524031761105530cea84620baa112a619d5084c17542154bc32992083a2604a9786532140744c05134eca64820ea4c12269d94c8501d498143cd329920834e184879a653214069c305821411240a9094058207e147) (c3aN (c3aN c3aZ
 (c3aU 0x567656725053645717438142334210a9867542301bdd083811405209140c20a4098470207e029) c3aZ)
 (c3aU 0x15a1c115d9951d58da0515e4e0850cc8482a5e1940d086be500d4bc328218945e841a9876542130af69836f12ca684035dd206e1e594d04825ea20d3c5b292009d70181b7896512430866183805241120c40a086a051007e0e8) c3aZ))
 (c3aU 0x4338a82a0b382b1a432bb2a150c9c1211918854c3b2a19082d1c42a98765432105a1883530eca82460b3f00aa61d950c80567600d4c33aa1908251842a9867543201469083530eca86420b35312a61d950c8416626154c3b2a09902cb482b986754132049c885730cea846028c51066a19d4c9040da9214c533a8a1181e0142a897654123035c185441209110c20a4070207e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xcae0e8caa108e26acec8c6a8286464421809241105082c1094062039007e009) c3aZ)
 (c3aU 0x28313829329b3438a11baa2ba099892054c3b2a1900d23982a9876542130a61205530eca842074b640669e19504c82964414d343a909a052760278a965312408443058094110c0a2098268854007e0c8) c3aZ)
 (c3aU 0x2ec48d02eca8ea6c04ecaa9306a8664241530cea806430b2806a5da14c104a14420d44b3a989204314c2a8967531240860983730eca4086302d206de1a5440d0a17a20d3cb4281920c04141b78965304127fa183811205140c20a4071048807e108) (c3aN (c3aN c3aZ
 (c3aU 0x2c40caec408ea6cae6e8c6a4882621809421285140c04a4061058207e009) c3aZ)
 (c3aU 0x60437653682065485714374515243210a8976541230b59105512eca8260564a206a259d5048c29dc214dc3b2989205b228298b76541230b0e305809411240c40a2099068207e0a8) c3aZ)))
 (c3aU 0x323ab3a900bab242c38a04c1b932298919a10543cb28a1901ac882a9b76543120392a05570eca86420700e0aae1d950c840df9c0c55b3a992081c83028ab6753240138e603714cea48620718b42e299d490c04e29613dd432a09901c42827ba86542301386502f74d2a628406bc90a6ae194904c0e10c14d5c32921809c1181897b6532140356185883441220c1094028807e1c7) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2e0ec2aca88cb02ece670a886a464421803209141084c2091064058207e009) c3aZ)
 (c3aU 0x19e144415e101195519e1cd9914cc908c4829e25948d04237620d3c4b2a0109d08c01a987654130290308330f4ca82407375206a5a1d4c850206220c4bd32a0981470281789a650421380a303411209104c20a406841c007e0e8) c3aZ)
 (c3aU 0x2433b2a383420ac02b21229b2bc11989118854c3b2a10983d3c02a98765421037a7803512eca8624087210aa25d950c4090e420d4c3b2a1900ad2382a98765432105a4703530eca86402e30d0aa61d950c841c61a0c5d3b2a18903e13028ba765431027c2602f512ca68240d7ca09ea2594d0409af940c54bb29a0902442428a9765341024884832f50ca62840cf460a5ea194c50099e8c0c4db3a891a02ef14289b675123045de283409211140c20a4098807e247) (c3aN (c3aN c3aZ
 (c3aU 0x742606157642682433547325141530a97b6503421bfe5038054a1241110c40a8292060807e029) c3aZ)
 (c3aU 0xaa80f026c0e68b0f048ce6aac46c26484218214112091050c0c4038207e008) c3aZ))
 (c3aU 0xe0c4aae2c0ce8a6a8ec4a8e469082646214f12ca84602cca2129e2595080c5994414bc532a1081b31881a78695342105cf0894f0d2a68240b9e10aa1da54d040975c20d33cc29a108218444a679853412043088512f4ca46820b34a1225e9948c501669414d33c291a082892449a678523140512485821441210e029403a007e187) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xca602f0086ce90ac8aeea6c8264a4421803409241084c40a2051038207e009) c3aZ)
 (c3aU 0x303a0833c10232abc21b13a229ba9198890544b3a90218d53901a79685103429db0836f30ca86025425206de5a150408e48a20cc53b2a0811d4c301b8a7653241084c303811421140c08a045902c007e0c8) c3aZ)
 (c3aU 0x3b29b2bc0a2ba303a14413232990a1909853cc32a1018c91c01a897650214391ca03409211104c208c058234007e048) (c3aN (c3aN c3aZ
 (c3aU 0xc64e4ec2c8c4aea868a26a24861803405240c40a0898468252031007e00a) c3aZ)
 (c3aU 0xa2e802e4aca40a8cc8b0ec8c46862641803241110c40a047024881a007e009) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTLRRR : E19B.Tree :=
  c3aN c3aTLRRRL (c3aU 0x25d516018c5c061d91d4d895d90d928a0c8c508269e19490c40524224d3c32920980a4842ba87654312018ec89750eca8642031d90aea1d950c84063320dd43b2a19080c5604ba87654312018ac05750eca86204311806ea1d950c48061a625d43b2a19080c34c2ba79653421018490974f2ca6824030920ae9a1d4d084060a225d343a9a0900c1442ba687534102180883750eca864202fcd42ea1d950c4805f1a25d43b2a19080be342ab87654321017a609570eca862402f4c0aae19d50c8404b12255c33aa1890096242ab867543102124483374cea486202005126e99d4904c0400a155bc329a10807c0c4ab7865341200f8185821441302a4051007e366) c3aTLRRRR

set_option maxRecDepth 100000 in
private def c3aTLRR : E19B.Tree :=
  c3aN c3aTLRRL (c3aU 0x802654758093649482767543315472a4876513210a897654310207d311512eca826040fa612a25d95040c81f4c1544bb29a108044908a8976532410089209512eca6428011240aa619d50c4082bc6454c33aa09810578c4a98675410320af18550f2ca684201aa222a1e594c904035442543cb2990a006a882a87965321040c310350ed2a684200b2122a1da54c904016422543b4a990a002c842b987654310207cd11730eca826040f9a12e61d95040c81f3415cc3b29a108044608b9876532410088c09730eca6428011180ae259d50c4082ba645c4b3aa09810574c4b89675410320ae9856f12ca684201a9222de2594c9040352425bc4b2990a006a482b78965321040c29036f0d2a684200b1122de1a54c9040162225bc34a990a002c442a9876543210098511530eca84620130a12a61d95084c0261415c4bb2a190804c188b8976542310098309712eca8426013060aa61d94d08403306454c3b2992080660c4a98765321400cc185821440a4068207e525) c3aTLRRR

set_option maxRecDepth 100000 in
private def c3aTLR : E19B.Tree :=
  c3aN c3aTLRL (c3aU 0x26591853699431658762745013987a4587243210b8a76543210091581530eca8620411ea22a61d9504c0823d4254c3b2a0819047a82a987654210308d503530cea86204116922a619d504c0822d2254c33aa0819045a429a876543210089411350eca846201128126a1d95084c0225014d43b2a1081843a01b8967542103085191712cea8240610a312e259d50408c2146153c4b29a108041888a78965324100831094f12ca6428010620a9e2594c841020440d3c34a9a108029848a78695324100530894f0d2a642800a610ae1e594d08401e2445c3cb29920803c484b8796532140078905712cea842060fce42e259d50840c1f1c45c4b3aa090183e384b896754102307c705172eca684200ecc222e5d94c90401d98245cbb2990a003b302b89675421030705a1712cea842060dcb22e259d50480c1b9625c4b3aa08118372c2b9876543210060511730eca846200c0a12e61d95084c0181415cc3b2a108182f281b986754321003a491730cea84620074912e619d5084c00e921544bb2a1908039188a8976542310072309512eca842600e460aa61d94d08400e06454c3b29920801c0c4a9876532140038185821240c40a8207e625) c3aTLRR

set_option maxRecDepth 100000 in
private def c3aTL : E19B.Tree :=
  c3aN c3aTLL (c3aU 0x2a348bc1bcc2a193031a143cb2a1c3992c93aa10884d433a8a190010c909a867541320021911350cea862400432126a19d50c840086414d43b28a190010c509a876541320021891350eca862400431126a1d950c840086215cc3b2a190800ec10b987653421001d811730eca6482003b012e61d94c8500076015cc3b29908200ac01a9867514320021521530cea82640042a22a619d50c4800854254c33aa1908010a82a98765143200214a1530eca82640042922a61d950c4800852254c3b2a1908010a429b87654321001d421370eca6842003a8226e1d94c9040075024dc3b2990a000ea029b8765321040154030f34ca864200122421e6994d08400244443cd3299208004884879a65321400091050f2d4a864200121421e5a94d08400242443cb52992080048448796a532140009085734eca8642001d442e69d94d084003a845cd3b299208007504b9a7653214000ea0574f2ca86420031242e9e594d0840062445d3cb29920800c484ba79653214001890574ed2a86420031142e9da54d0840062245d3b4a9920800c444ba769532140018885374eca8642001cc426e9d94d0840039844dd3b2992080073049ba7653214000e60556f2ca86420030a42ade594d08400614455bcb29920800c284ab79653214001850556ed2a86420030942adda54d08400612455bb4a9920800c244ab769532140018485240c4038207e744) c3aTLR

set_option maxRecDepth 100000 in
private def c3aTRLLLL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x73616570631581645738643254431220a9786543120ba1289821405140c08a4098448231007e029) c3aZ)
 (c3aU 0x1459c19ca0c159189558c9d5090c50c42e259d48500e49e00d45b3aa1908492502b896754312084e8855052210c0c0894061038207e068) (c3aN c3aZ
 (c3aU 0x8e42c4ce26c4aeca66ac8a24681803441204c10a0898468252034007e00a) c3aZ))
 (c3aU 0x652765270473854647615728354131320a9876534120667189530eca68420cce30a9e259490c0597c4253c4b292018b2f882a789652310466310352ed0a84620ba6112a5da15084c174c2154bc32992082e4604a97865321405c8c0534cf0a64820a2c912699e14c8501459214bb542992082160c4976a853214042c185811441220a8294071007e1a7) (c3aN (c3aN c3aZ
 (c3aU 0xe20a6ce68ead0ca8ec90ce686a4244218032091050c0c4091062038207e009) c3aZ)
 (c3aU 0x1a14995e040d161d95109da1d1504cc88426299d48c502aac80d44b3a91820c28841a8967542310926d03750eca64281551806e61d94c810676240d5c3b29018a48e2819b867514320972483809421140a108c060438807e0e8) c3aZ))
 (c3aU 0x513876654607418036589543757364231220a98765431203c1805530eca8642077ea0aa259d4d0804ef540cd433aa18901dda029a8675431023b940334f0ca4682076e20a69e1948d004ed440dc53b2921809d92c27b9865431203b0504f730ca8640275ca05ee1a550c480eb121545cb29a0901d5182a98765432103561852410a0c40a8291060807e1a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x16607146545675918376743543232120a9876543120bd2989803409241084c10a2068254007e029) c3aZ)
 (c3aU 0x23c2b283238232b22bcbc09aa1b0991189053c4b281920d08881b8796541320974903811421208c04a406821c007e048) c3aZ)
 (c3aU 0x4056708617356527783497635438522314120a9876541320797105314eca86240c3e10aa61d950c841d22a15c4bb2a09903e3502b89765423017c2a03530eca42860d8120ae619d4c490121a21454bb29a09036530298a675132403f8285811441208c2058234007e127) (c3aN (c3aN c3aZ
 (c3aU 0xa60cae206eca690a4f08ea442c886421811409203104c209406403a007e009) c3aZ)
 (c3aU 0x2bb240293b300c39a42b2a1c213091a19085bcc32918a0585a44a9876523410b5f403805241120c40a0851038207e048) c3aZ)))
 (c3aU 0x41d94194e1965cd04151c9e614d10e09908c482a5e194d0084af46254bc329a10095e8c2a97865342102bd18330f4ca486205b221261e994904c0b64414c3d329208196c881a976853241020308952ed0a6428040610aa5da14c841080c20d4bc329920815f604a97865321402bec0552f0ca6420857d806a61d94d0840781c454c3b29a0108ef384a98765342011de705530eca684203bce062a5d94c9040a6182454bb2990a014c3028a976532104298603530eca68420514b22a61d94d00849e96254c3b29a10093d2c2a987653421027a58312f4ca46820468a1225e9948c5008d14144bd329188211a2819a67852341016c48934cf0a462802d890a699e148c4105b120c3cd3291a08110184879a65231402203050f34ca462084406065daa148d040600624bb542918a00c00c2976a8523104180183811421240aa094007e466) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x57246365202434716456163452130a9876520341bbd103821211088c04a4099068254007e029) c3aZ)
 (c3aU 0x7536604755071836257326654312432410ba8765423109c8c03841421108a1088464038207e028) c3aZ)
 (c3aU 0xa30a402ed010a2ec46c8aea86e648862152f0ca84620d4e212a5e195084c1a9c415c53b292180bb6504b8a7652403176ca05752eca46208ed5406e5e99490c05da2425cbd3292018bb4482ba79652310476690374f0ca48602a79112e9e194900c54f2214dc3b2992083763049b8765321406ec605821483240c1054039007e187) (c3aN (c3aN c3aZ
 (c3aU 0x10899195cdd455d1c9a15458cd0482a619d50c40af6420d4c33aa1009ddc241a8967542013bca283809411205140c20a4098470807e069) c3aZ)
 (c3aU 0x2b438b2883c2302b1bb2c1411aa12198a10544bb29a10857ea50b8976534210afb48334f0ca608255f2806a61d94c104a2ec20d4bc32909a05792c2a9786521340af458316f2ca248075d8a06a5e194d048207920d3dcb290a01d64181a8796521340800183805241110c40a9092060807e148) c3aZ))
 (c3aU 0x7061860184505625473649827136574323210a98765431205b9805530eca86204b73006a25d950c4816dc81544bb2a18812db901a9876543210414991530eca8640282d30aa61d950c84105a60d43cb299208253482a87965324014a690352cf0a482608c510aa59e149040d18a20c534ba918a028d2828a69752310451a5034f30ca842606d860a9e61950840cdb0c0d4b43aa10981d70c2a96875421033ae1834111090c0c40a2068807e227) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xeca0e8acc0e2aea90c86a68c286464421803441209084c20a405103a007e009) c3aZ)
 (c3aU 0x204e8ae620c46e8acce848caca684261152eca826414ca40a2a5d9504c0a99480d43cb2a1890532882a8796543102a6510352f0ca482610c520aa5e1949040e18a40cd43b290a184313029a8765214038626038094110c0c40a9058832007e108) c3aZ)
 (c3aU 0xea6c0ca4cae8ac804e8ac86a84226641811441304c8294062028807e008) (c3aN (c3aN c3aZ
 (c3aU 0xe60c2a0ac8ac8c48c8a6842a64261841405209110c20a9058234007e009) c3aZ)
 (c3aU 0x6570654830654582615468473213422130a9876543201a31083530eca8624170d522a61d9504c82e12a24d3c32a09185be541a8976542103b28a034f12ca6240959d206a25d950840e09220c4d3b2990825ad30197a86531204828283841411205108c2058434007e128) c3aZ))))
 (c3aU 0x10ea68c8b02f26e12c4b0ea8c86d0c8a42446214ed30a8642036b0129da6150c4806d60153b4c2a18810d9c01a79685243101b12094f2d0a4826036240a9e1a5490c4060c2253c34a920980c1842a687954302110ad094d0f2a86402215a0ae5e1950c8406bb025cbc32a18900d7602b96875431021acc0370f2ca86420355212e1e5950c4806aa4154c3b2a19080d4304a98765431201a860516d2ea84620210a122da5d5084c04214145b3ca992080d32448b6795321401a6485421140a108c038207e286) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2ec40e4a0ac28ec4aca2ea84628661841411283104d02a2088864007e009) c3aZ)
 (c3aU 0x6365502674874139868453876341253210a9876540213967203530eca864212bce12a61d950c8424c1a254c3b2a19084a33429a8765410239106038094111050c0c20a4098207e0a8) c3aZ)
 (c3aU 0x30c03a18b33aa121bac2b411c8c1ba9921084c3b52a189037c8429876a5431026f908352ed0a462809c180aa5da148c41138300d3cb42990a0270502a79685321044e0a034ed30a6428096920a9da614c84112d240cc3b52918a026a2429876a5231044d44832f0d4a642809a850a5e1a94c8411350a0cbb452990a02580c29768a5321044b01838094212111408c070807e1c7) (c3aN (c3aN c3aZ
 (c3aU 0x90148d9159cc515c9519854d048c29e6194104cafb440d4c3b2909825e060187a96531204bba3038054092110a0a4099068454007e069) c3aZ)
 (c3aU 0x27036567325467526175414532410b9876524031ab6c05821411241184a8294070807e028) c3aZ))
 (c3aU 0xca2e20ecb2a08f06c4ca8c8e4ea8684664214f2d0a482609ce40a9e5a149040d39c80d3c34a92098275842a78695241034eb0834d2f0a84602861a0a9a5e1508c410c340dcb43aa189026d602b96875431024dac0370d2ea862409c120ae1a5d50c40938240d4c3b2a1908262302a98765432014c460350d2ea68420734a0aa1a5d4d0804e6940d433caa1908265242a86795432014ca483809441120a4089038807e207) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x18958188d895d1d504d9454d10c842a61d950840ef7480cd3c32990825ed281a8976532104bce3038114051090c0c20a4098468807e069) c3aZ)
 (c3aU 0x407626573032667517245574153421308a976513420a3d205152eca26805486406a1e594c48128fc40d43cb29a100c404818a97651430287a603811421088c40aa058434007e0a8) c3aZ)
 (c3aU 0x1006c4e0ca86cae2e8c4b0c4a884e2c82a4261530eca82640fcf00aa61d9504c09f9e00d4c3b2a18903f0902a98765431027e120350d2ea28640fc920aa1a5d450c09f9240dcb3c2a18903ed442b96785431027da8834091110c0c20a4078007e107) (c3aN (c3aN c3aZ
 (c3aU 0xcaeca70062ecce8a6d0e84a286448a21841403209104c10a2064038207e009) c3aZ)
 (c3aU 0x3a824133982133128b2bb22989a12898545bb2992085bb502b9876543201b02903811421209184c4068234007e048) c3aZ)))
 (c3aU 0x18420d4941a08c0d85d49d11d9550d9d048c2269d94c1084a448244d3b29812094890289a7653021429120330f4ca6842051622261e994c10849ec424c3d329812093d882987a653021427b10330ed4a8462032611261da95084c064c214c3b52a10818c9841b98765304212f4c09730eca604825e980ae61d94c0850bd300dbc4b29821092f484b789653024125e9056f12ca604284bd205eea194c1084891823dd432981209123027ba86530214224603821440a905a034007e266) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x731074516537646451898453645232120a9876543120bc6989803409241084c40a2068251007e029) c3aZ)
 (c3aU 0x7465603586385174785874654313242210a98675230419fd403809241120c40a0449038207e028) c3aZ)
 (c3aU 0x1e14999541a1d090218c655c99d094d04cc842a61d94d0805eaca454bc329a100bd6942a98765143207a9205530eca28604f4a406a619d4d08411042154c3b29a108314384a987653421062a705530eca68420e78d12a61d94d0841cf9a155c3b2909a0369302ab87652130469060336f0ca24680f1ca0aa61d950c4815612153cc32a189035e182a987651432051c285809421140c10a4098207e1e7) (c3aN (c3aN c3aZ
 (c3aU 0x9188311ba33b28baa3229a920854c3b2a18905f9242a9876543102bf2483809421241190c10aa094070807e049) c3aZ)
 (c3aU 0x5267507460568614786548247314323120b8976541320b38a03805441220c0891058234007e028) c3aZ))
 (c3aU 0x2bb08329039322a30abbaa410cb21909984bc352a1810a888429687a53210450908370ed4a68402a21112e19e948c05142220d4c3b2a190830c3418ba7654301250260374ed2a86402790912e9da550c048f1920c3d34a9a0109e414287a695341023c6283841421308d04a101c007e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc2086ecca68f08caea706eca68424421803209141084c2091064038207e009) c3aZ)
 (c3aU 0x617701657548472658643938a1243522310a9867543201a8b083530eca82461501322a61d950c8429e26154c3b2a109853e4c1a7896523014a6e903530cea024873d9106a619d50804e16120d44b3aa0811c74141a97865410238aa183809405211140c20a4070807e128) c3aZ)
 (c3aU 0x86517655047160536291738564724331420a89675342108c3503350eca26481182806a61d948c5022ec40d4c3b2a118845c2c4ab8765021438ac5038092410a0c40a8291060407e0a8) (c3aN (c3aN c3aZ
 (c3aU 0xce4c4c80c6284aec6a62a8a82461803411205088c20a4098468254007e00a) c3aZ)
 (c3aU 0x302b9013b28342893b1aa3baa4189a219084d43b282190d80881a987651430298f083730eca80625661206e61d9504c0aa8a20cdc3b2a00995a23019b87654023191e483805409220c10a4054039007e0c8) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRLLLR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xec2aa0ec6c8ae8aece8ca68864246421809221140c40a1050448238807e009) c3aZ)
 (c3aU 0x194a1a1d16559195008e1c50d5c4d08c4829e5a1448d0253c20dc4b3a8992049d4d0b7869543021916883811421140c08a047022c007e068) c3aZ)
 (c3aU 0x1d459d5a10415cd1d95a46148a50e108c8c42a61d950c805a8e2154c3b2a1908351c41a98765421306a1805530eca84206d43006a61d95084c11a42154c3b2a1081a34841a987654321069e991530eca86402d3930aa61d950c841a7260dcc3b2a189034a482b9876543102694903512eca682408c510aa25d94d040918a20c53cb2918a03382828a796523104670503314eca42680d0060a629d9484c11a00c0d44bb2a10982230c2a8976542103446183441211108c20a4068807e267) (c3aN (c3aN c3aZ
 (c3aU 0x56045726556477164564142332130a7986543012be7103805411241088a2099068254007e029) c3aZ)
 (c3aU 0x67520563572664712754365134421308a976541320a67205152eca826054c2406a1e5950840e97440dc3cb29098249d4818b9765312049246038094110c0c20a9058434007e0a8) c3aZ))
 (c3aU 0xa4c8e30caca102e40b02ece68c8a68626441712eca824608b300ae25d950480d16600dcd3b2a189022b502b9a76543102456a03714cea8264083510ae299d504c0906a20d4db3aa11809bc382a9b67542310378703156cea648208a8c0a2ad9d4c900515180c5d3b2a09901c32828ba76541302386502f74d2a62840890909ee9a54c500912120d4dbb292098229182a9b76524103452303441221190c1094028807e207) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe208caee0a6cca8a684e4ac48c626421809403141084c20a4061038207e009) c3aZ)
 (c3aU 0x40817071636536879515476835453242210a9876521430a23303350eca0268545e406a5e194410ca3a440d4bc329a0905135509a786534120a14a83750cea60285399406e5da15004ca0fa20d4c3b2a18094041819b76854103289e2838114210c0c4090860459007e128) c3aZ)
 (c3aU 0xa0d080cb08e2c8b04ee69090a50e6c6244621350eca82460caa40a6a1d950480d95480d4bc32a18902c8882a9786543102591103530eca86402ae190aa61d950c8415c320cdb43a909a03e76029b6875213047cec0352d0ea4826091120aa5a1d49040d22240dc3b4aa1098242442b8769542103484883350cea24680bccc0a6a19d448c1179980cdb3c291a082302429b6785234014604838094110c0a2054038807e207) (c3aN (c3aN c3aZ
 (c3aU 0x30ab032412b993392c1ab11aa0a18845d3b290a185fd3019b7a6541230c00503883411241108c40a2090439007e049) c3aZ)
 (c3aU 0x27047263807466156572345653411230a8b76534120b68a05516eca684036cd406e25d9448d02cd2415c4bb2918a045b4429a876513240b06505809421241182c4068831007e0a8) c3aZ)))
 (c3aU 0x85146775068144656374189572446872233210ba8765430211c9309750eca8640239260aa61d950c480974a254c3b2a190812e94298a76523410313209314eca4628062640a629d94d0408c4480d43cb299208152884a87965321402a5105530eca648202c2112a61d94c8500584215d43b2a1908160604ba8765431202c0c05530eca6820460d522a5e194d0408c22a254bc329a009184542ba8765243102fca09750eca482605f940aea5d94d0408bda80dd433a9218808c444ba8675241301188857530ca86420454612ea61950c4808a8c154c3b29a1080d3144a98765341201a628582141094064058207e326) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xca0e32cc0ae2904e246ed0a64862684a1811441221184c0490848234007e009) c3aZ)
 (c3aU 0x7536561763072584578726654312443210a98765432109e7803421241108c40a1088438207e028) c3aZ)
 (c3aU 0xca80c8ee2caea62c62c4ecae462644a8152f0ca68420f12212a5e194d0481e24415c4bb2a19083c8504b8976543120790a05883441220c1094078007e087) (c3aN (c3aN c3aZ
 (c3aU 0xe2608ec60f048a8eaec4c8a6ca4826421803405221140c08a108c038407e009) c3aZ)
 (c3aU 0xcacaf08eca608ac92a502d0e6428464621530eca8620535e106a61d950c482c926254c3b2a19085914c1b9876540312b1a903512eca60825345106a5e1950840eb5940d3cc32a1081d7c181a8796542103970183811441209104c20a4068407e108) c3aZ))
 (c3aU 0x4032a283a0b382c321241aa3b1c313891990854c3b2a09902f7c02a98765413025ef803530eca86420bd240aa61d950c8057a480dcbc32899202f6482b97865132045ec90372cf0a8624094d10ae59e150c40929a20cdc33a989201f93029b8675312043f260314d2ea28640bc4a0a29a5d450c0978940c533ca920982f02428a6795241035e04834091110c0c20a403a007e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xeac02ca0eb0c48a8c6cace46264864821405241103088c10a2094039007e009) c3aZ)
 (c3aU 0x2c0ea204c8aec4c4ae70862e4a686821530eca826414e120a2a5d9504c821012144d3b289920461142a8976532410806185883441209110c20a4070207e088) c3aZ)
 (c3aU 0x10bb30a8131b3a2c3a89a33aa1a190854c3b2a1900c4ac01a9876543120893205441109090c20a4098468207e048) (c3aN (c3aN c3aZ
 (c3aU 0x2ee4402ec8ec2caca868a4a28661821409241184c04a8894048231007e00a) c3aZ)
 (c3aU 0x19594159ce11c95921059cd1504c884c2a61d950c8429f9c25d43b291a085873029a786542301b14503809421241184c40a8291007e068) c3aZ))))
 (c3aU 0x392b2a3c8c330093c022b9b0942c9ac211a091844bd3292188117884897a652413022f10556f0ca6824047d912ade194d08408fb215d43b2a190811e604ba87654312023cc05750eca86204475806a61d950c0848e26254c3b2a190091c4c2ba79652431023690974f2ca4826046d20ae9e594d04088d240dd343a921880d5444ba6875241301aa885570eca86420464c12ae1d950c4808c98155c3b2a1188096244ab87654213012c485374eca486204546126e9d94904c08a8c155bc329a1080950c4ab78653412012a185821441282a4051007e2c6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x23172501466155467356654341230a8976524301bb72038054210c0c40a1098268430807e029) c3aZ)
 (c3aU 0x283b13b22c304238aba3192aba189a1910854c33aa0190ccda01a9768532401999083730eca046832e1206e619d408d0617220d44bb28a0194c9301a9876513042866503811205140c20a404883a007e0c8) c3aZ)
 (c3aU 0x571610765065476859424683834274233210a978651423072910552f0ca28406e52206a5e194d04813ac2154bc329a081275841a9786524310742aa152f0ca68402e7950aa5e194d0841cf2a0dcc3b2a091839b502b9876541203736a03730cea842609c110ae619d50840d38220cdc3b2891a03973029b87651230472e6034f30ca86240e0860a9e61950c409c10c0dcc3b2a0990267142b98765413024ce283809421240c1094058807e227) (c3aN (c3aN c3aZ
 (c3aU 0xce40c46a8e02ac4a8e6cea268824618054092110c0a2098268454007e009) c3aZ)
 (c3aU 0x576046506546573751684627213431209a876532104a93083821411209140c40a8470207e028) c3aZ))
 (c3aU 0xe02ca08ce2b0ae6a12d026904e8ae44866421530cea86420ade60aa25d9484d0159c81544bb290a01ab09019a786524130563105750eca48620ab180aa61d948d00551aa254bc3291a00aa4542b897651234048aa05712eca248068ad406e19e548c5010822143d4b2899201c218278a695312404fc2858114090a094064058207e187) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x1885c09d5589d119ccd594c510c842a25d950840ef8c80cd3c32990825e3281a8976542103baa303809405141090c40a2098468807e069) c3aZ)
 (c3aU 0x2c80c2f0ac0430eac4a6e88ea66a84462152f0ca408634aa206629d944d082903284c53b28992051f6419a8765102349d0c03314eca02469329406a619d4840d245a20c53cb2881924392819a867523014a1248380541122108894064039007e108) c3aZ)
 (c3aU 0x2830b8843b2022bb39ac32a39aa12199090544bb2a1908414c0198a76502431826a03409241104c408a058231007e048) (c3aN (c3aN c3aZ
 (c3aU 0xb820bb32b9a8a4422abc312a319910854c3b2a1900e08544a9876543021c0aa85803409241104c4092061058207e049) c3aZ)
 (c3aU 0x6e0ca208acca6e8e84686ca842a642152ed0a86403526106a1e59448c12db240c54bb28990259130187a96531204b82303809411241120c40aa058407e088) c3aZ)))
 (c3aU 0x2b09bba312a813b183a0b42a0b13a210998544bb2a11880bbc04a8976542130177805512eca842062ef0065a1ed500c8458c224b43daa01188b18429687b54021316308350d6ea806422c5212a1add5008c458a415435baa01098b14818ab76542310176609156eca842602ecc0a2add950840c5d980c54dbaa01908b12848a9b75402311625051536ea804262c4a05a69ed500c84588a234d3daa01188b114269a7b540213162283441310c90a401a007e246) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x267140176566851746554785432331209a786521304bcd289803405110c088c062058234007e029) c3aZ)
 (c3aU 0x30b8329b3aa192c24ba4329a3b2192908854c3b2a0811d05901b9786514302a0c90372cf0a860433c1106a61d950840e24180d3cc3299082500181a79685321049c42838054091110c0c20a4058407e0c8) c3aZ)
 (c3aU 0x31230193c39c2828b3c11a2a329aa1889054c3b2a19083da590a98765431207b2b09530eca86420f6560ae25d94c9041d5a825c4bb2990a03ab502b8976542103778a03730eca84620de9212e61d95084c1bd2415cc33aa11882e4444b98675421305c8885350eca48620f44a126a1d94904c1e894154c3b2a1188390184a9876542130720305811421241182c4069007e1c7) (c3aN (c3aN c3aZ
 (c3aU 0xb02ec0c8e070aea8ca8e84ca864246c21409211120c04a0294064038807e009) c3aZ)
 (c3aU 0x7486625647505165743863513234120a9876541203b55803441209110c20a4098468207e028) c3aZ))
 (c3aU 0x103b0830a2293b1c2b42a3bc0a9a9a118854c3b2a1810b298c4a9876543201653185530eca86420ca63069e2594d08419444253c4b29a090328882a789653410265110352ed0a64820c66112a5da14c85018cc2154bb4299082319841a9786532410646c0952f0ca64280c8d80aa5e194c841191b00cd33c2992082c22449a67853214058448534cf0a64208b089065daa14c9041050624bb542990a020a0c2976a8532104414183821411240a9094072007e247) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe80c2d0a84ace8e6ace730aa462684218094212050c0c02a4091070807e009) c3aZ)
 (c3aU 0x2823b343aa322b843a0a1babab189911890544b3a8a18154b901a7968523401979083712eca84261421206de5a15080c641a20cd5b3a81a094e3301b7a865341208cc303805441120c10a085882c007e0c8) c3aZ)
 (c3aU 0xd0a2e0f082a08ca8eacac6c2a7264846241512eca468211df1069e25950084e41600d4c33aa0990481841a96875321408f0883411209104c20a407021c007e088) (c3aN (c3aN c3aZ
 (c3aU 0xcc2cea40ac6ae886eaa8462684218094032111050c0c20a4098270807e00a) c3aZ)
 (c3aU 0x20d9c1950d21d595c611949c8590905448c2a61d9504c0ae6600d4bc329900a5c9481a9768541023b8e8834052091110c0c20a4078007e068) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRLLL : E19B.Tree :=
  c3aN c3aTRLLLL (c3aU 0x1d50589519e0e418d51dd952508e160d88c442a61d95084c03964854c3b292098072c88a98765214300e5909530cea820640df042a619d4500c81be0454c33a88219037c04a986752103407180352f0ca864200da242a5e194d08401b44454bc3299208036884a8b675410230aea21516cea2804615d422a2d9d44108c2ba82545b3a90821858502b98a65410230d29217314ca280461a5222e629944108c34a425cc53290821860482b986a54102304c8a1730d4a28046099122e61a944108c1322245d33aa08190423108ba67514032084611174cea20864108c126de1950c840289484dbc329a1080512889b7865324100a2509485240c4038207e365) c3aTRLLLR

set_option maxRecDepth 100000 in
private def c3aTRLLRL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc20c2a048ccea44ca8ae24a6868261883441209104c20a107021c007e009) c3aZ)
 (c3aU 0x4e2cac2c46e0ace8e28aca6a6886421530eca8246128300aa61d950480e50600d4c3b2a109849f902a987654210393f20336f0ca82461270a0a6de1950480e4e140d44bb2990a046b182a89765321048d63034111090c0c20a4099068807e108) (c3aN c3aZ
 (c3aU 0xc8e24c08ca6c8c6a86a2484a621805409241102c40a8892061058407e00a) c3aZ))
 (c3aU 0x30bc133038aa03922b2b992a409a91a188543cb299200a21444a8796532041442885152eca46820b88c122a5d948c50171181453cb2992082d02848a7965321405a05052f4d0a64820ab45125e9a14c8501568a15434ba921882920c4a8697524130524185811483221140c40b0207e147) (c3aN (c3aN c3aZ
 (c3aU 0xaeca08ecc10e628ae8cae6c8284664421811405209102a409204c038407e009) c3aZ)
 (c3aU 0x3282c30a303ac12b9b4229933a2091990854c3b2a0811d57901a9786523104ab090372cf0a860433e11066a19d4c481247980cd3c329900a5542819a768532014aa24838054091110c0c20a4038407e0c8) c3aZ))
 (c3aU 0xac4f08c2a04c6e90e4aaec6ca82686421530cea84620867012a619d5084c10c60154c3b292180a17a04a987653410242d403512eca48602856412a25d94d04090a480dc3d32921809d9284b68975342013e63091410a0c40a1098268407e107) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xcae06caecaa10e8304e8e4ca2468846218054031090c0c20a1064059007e009) c3aZ)
 (c3aU 0x5818851e1894151c5d951d51508ccc42e9e194490c2853015cbc3289201d136019a867534201a24b05730eca824611a940aa1e595084c234a41543cb2a1081c6c48198a7652413080e3058094412831208c061058807e0e8) c3aZ)
 (c3aU 0x5147482791570685146895344867363232109a78652314079910534f0ca46208f322066a1d9504c81584214d43b2a09812b0841a8976542310766ca1314eca64820ed190a629d94c9005da320d4c3b2a10983e2602a98765421037c4c036f30ca46280d6120ade61948c411ac240dc4b3a990a02fb442b89675321045f6883134eca24860d20c0a269d944900da4180cd43b2a11881f92429a8765423013f2483809411220a4054038807e227) (c3aN (c3aN c3aZ
 (c3aU 0x15901d488c190589d5cd90508d8d442e61d950c84300a40dd43b2a18095d6441ba976523014bfa303841421289110c08a0464058407e069) c3aZ)
 (c3aU 0x30829bb03229b2a4393b2423992192908854c33aa1081cfb841a8976532401b52903512eca648033cd106629d94c4812d8980cbd432990825ae181a89675412039fa283805441209110c20a4058407e0c8) c3aZ)))
 (c3aU 0x765243876517352516785421656234143200a98765432102c5111530eca8462058a212a61d95084c0b14415c4bb29a108159508b89765324102b2a09712eca6428056540ae5e194d0840a82445cbc3299208150484b97865321402a0905883421240c4078007e126) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe280ec4caec86b0ad064a8ea846624218034051090c0c20a4061058207e009) c3aZ)
 (c3aU 0x30a3c38428982b43932a4133b219a92118854bc329a0904edc019a8765432109d94032091050c0c10a2054038207e048) c3aZ)
 (c3aU 0x814dc1521d498c14c51d95190dc5188c4261e994d0805d84424c3d329a010bb0882987a652410377d103530cea84620bb2112a619d5084c17642154bc3299208354604a97865321406a8c05134eca64820ec4c12269d94c8501d898143cd329920838c184879a6532140718305821441210a8294059007e167) (c3aN (c3aN c3aZ
 (c3aU 0xcc8eaeac48c60ca28ae8628a6464218094212051110c0c40b2068207e009) c3aZ)
 (c3aU 0xe0a6ccaaf0c60d04e2c6a90a86442886241350eca084635d2206a61d9450c0a65420cdc3b28a19058c3429b876514320b16683172eca64083624c066e19d4c050a44120c55bb29810a568181ab87651243097e283805409220c10a409a054007e108) c3aZ))
 (c3aU 0x1c9619951815d0c0d5c99145d914c5084c1e26994d008574c413c4d329180a2e88818976a5243015cf08912ed4a48206b9a105aa61d4c841143180b4bc529900a215241679a85231043a0303811421240d08a841c007e0e7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x54568567430172554762647216334120a9876543210bb86838034092050c0c20a4098451007e029) c3aZ)
 (c3aU 0xca0c8f0a26e850c64f0ac8ad0662844a2150f2ca824074da206629d950c48295b224c53b2a109852c6419a8765302149dcc03314eca640293a9406a5da14c84121e220c53cb2a1081c252819a7685321049704838054112090c092064038407e108) c3aZ)
 (c3aU 0x106181849c149d9514d1da1c4e54c90c4829e5a14490c21bc20d44b3a918a04404c8b8769534120876883805411120c40a087022c007e068) (c3aN (c3aN c3aZ
 (c3aU 0xe40ca8ce2ce4a48acee24ac6a2848261803441211084c20a4090878007e009) c3aZ)
 (c3aU 0x46065465187156612377536213252340a7896523140b8c905883409211140c20a4078007e028) c3aZ))))
 (c3aU 0x21d915c8c1521a41194da1d155065d94e048c48261e994d084082c424c3d329a090105882987a653410220910330ed4a6842040e11261da94d048081c214d43b29a1008c86849a876534021190d0552d0ea648203d1812a5a1d4c85007a30144d33aa18810e659098a765342011cab09314eca6804239560a9a61d4c90406fa82534c3a990a00df502976a85324101ae9092ed50a6428035d20a5daa14c841068240cbb4529920808c4449768a532140118884f2d50a64820360a11e5aa14c85006c1413b4d4299208096184769a853214012c3058114212406821c007e2e6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x72075616543574684676842415332210a9786534201bb4a858032091050c0c1094062058207e029) c3aZ)
 (c3aU 0x1d59141d190219c611dd8d5914c4c8c88426299d5048c261c80d44b3aa0118c1c841b9876534120834d03750eca48621301806e61d9450c825da40cdbc3289182410281ba86754103296a483841411108a2088464039007e0e8) c3aZ)
 (c3aU 0x6035705761847574569325843837264213210a879653421072910550f2ca68402e52206a5e194d048139c2154bc329a081273841a9786523410724aa152f0ca84602e3950aa5e19508c41c72a0dcc3b2a1890388502b9876543102710a03730cea8426096910ae619d50840d2d220cdc3b2899203843029b876513204708603712eca48260dfc60ae25d949040dbf8c0dc4bb28a11825f142b89765142034be283809421240c4091058807e227) (c3aN (c3aN c3aZ
 (c3aU 0x207611762467838351576354452130a9786523410bf329172f0ca468217d6506a619d4d040aedc80cd3b42a18095ea8419a768523104ba4283805409140c10a409887044a007e0a9) c3aZ)
 (c3aU 0xc40c4eae8cea6ce82b0e468a2866241530eca8642157e10aa61d950c806afc20d43cb2891a053c482a8796512304a7890334cf0a4268129090a699e1484c1252120d434ba909a052b0c2a8697521304a56183811409241120c40aa071007e108) c3aZ))
 (c3aU 0x4506287063527566728345175641342130a987653241054940952f0ca64028a8e806a5a1d4d0841514c253cc32a1180aa1904a798653201454120350f2ca64820a7e21261e9948c1054f4415cbc329a100a9d604968b752340138a309821090a4098268454007e127) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x25507616540347685647425413632210a9786543201baea858032091050c0c2091064058207e029) c3aZ)
 (c3aU 0x30389031893aac391b8a32b22a1a109854c3b2a1900d26982a9876543210a4d303530eca2486147a40aa61d944900e8f480cd3c3290a1851e8829a786521403a3d103750eca8642149580aea1d950c80692b00c3d4b2990a043518287a9653210486a303821411088a409906a054007e148) c3aZ)
 (c3aU 0xca0aed068eca68a6ec8d04ed06a84284642152ed0a64280fde10aa5da14c8411fbc20d44bb2891a03f6502a89765123047eca0350f2ca24680fd520aa1e59448c11faa40d4bb42899203f1442a97685132047e2883809411221140c4078007e107) (c3aN (c3aN c3aZ
 (c3aU 0x2c8ec06eacea8a490ef0c64a84646221803441211104c20a4090868207e009) c3aZ)
 (c3aU 0x40657047501565635267645313223410a8796542130b83105841411208c8492064038207e028) c3aZ)))
 (c3aU 0x2014499d80a05d5c0516158d115891a1cd0cc8426a1d9508c40c4c824d43b2a1098189902a978652431031310952f0ca4826062620aa61d950c840ccc2254c3b2a1890199842a9876543120270c89530eca864204e190aea1d950c840cdb025d43b2a189019b602ba87654310232cc03750eca8642046d412ea1d950c4808da815d433aa11880d7444ba8675421301ae88556f0ca6842046ca12ade194d04808d94155b43a921880d7244ab6875241301ae48581142094064038207e266) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x502631676520546625543147423310a9786534021bc98032051090c0c40a8892061058207e029) c3aZ)
 (c3aU 0x7356403673756647188375654314225120a8967540321a03203811405140c20a4058228807e028) c3aZ)
 (c3aU 0x6742056325736441576872351354210a786954031264f0894f0d2a82046c82106e1da550c04993a245c3b4aa0091b20441a9876532104578183821511240c40b0868407e0a7) (c3aN (c3aN c3aZ
 (c3aU 0x371645760627465457792855421233108ba76541302bff885411241120c08a0294060439007e029) c3aZ)
 (c3aU 0xecb08cae0ac20ac90506ad0846e46286241350eca2860565a206a61d94d004a75c20cdc3b2921885a63449b876524310b4a683172eca64803690c066e19d504c0a46920c55bb298092576181ab8765123409c6283809405220c10a4098454007e108) c3aZ))
 (c3aU 0x6e4c082cca6c8b06f048a4ecb0a82462150f2ca84602c7a212a1e595080c58f4414c3d32a1081b1d881a786953421062f0894f0d2a68240c5e10a9e1a54d04098cc20d33cc29a108205444a679853412040a8850f34ca64820b5c6121e6994c85016b8c14b53c291a082bf14496a7852314057e285821441210e029405a007e187) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2cc0f040a8cf04a68ea8ec6a68426421803411205088c20a4054038207e009) c3aZ)
 (c3aU 0x27604686532707415634765414352310a6789521304a91083821441209110b028c058407e028) c3aZ)
 (c3aU 0x30ecc12830c8aca8a70e528ec6a6846241512cea806431d24069e5a14c104a39c20dcc33aa091846c4c2b98675412308d2983730eca40683155206e1da5480d0633a20cdbb429180a476241a79865301427f2183811405140c20a4071028807e108) (c3aN (c3aN c3aZ
 (c3aU 0x4c4ccace2a4a8e8aea2868624618034092050c0c40a2098468251007e00a) c3aZ)
 (c3aU 0x3932a8338b02ba229bb3a132a1a099910854c33aa09814ef9019a768530412aa908372d0ea286053bd206e99e140d04aaa220d5c3b281920cc73019b78653024198e503805411140c20a4048838407e0c8) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRLLRR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x506277166520574256574143423310a9786543021bab803241109084c20a8894061058207e029) c3aZ)
 (c3aU 0x3123b09bb128392a2a3a3ab298a190854c3b2892184b2a02a9867532401961403512eca248612be40aa259d4c900656480d4bb42a190845c242a79685423108fe2858111210c0c40a0898271007e0c8) c3aZ)
 (c3aU 0x85674705146604752848565438732613232109a8765234106df885530eca82460dbb00aa61d950c805b6e00d4c33aa1098257842b98765413206d8905730cea8264094110a2e9d950c841b19814d43b289a103562829b867541320480485441209110c20a4038207e127) (c3aN (c3aN c3aZ
 (c3aU 0x323831ac032a1bc0b429baa309aa110904d3c32a1081df25489a786541203be6a89841411203109084c2058234007e049) c3aZ)
 (c3aU 0x4ccf0a04e86aec286ac4ce82a6846212ed14a6482157a10aa5da14c85024b3014d433a918a05303028796a532140944285821409211140b088c058207e088) c3aZ))
 (c3aU 0x8f0cac10e260ec4690ca8708a4e68a264a421530eca8642097700aa61d950c8052e600d4c3b2a1908257902b869752134049e90570cf2a4628093d10a6e1d95084c0e61814534ba8a19023e2828a67951342047c485441111088c20a4038207e107) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x16610653524677614537523443210a9876543120bd92038094111050c0c20a4098268807e029) c3aZ)
 (c3aU 0x119dd20d8150e01951e4e0550d5944c84881ea619504c828cc40cd43b2a09185102c28a796530214978503805411241088a8294062007e068) c3aZ)
 (c3aU 0x70546360547805861765433752482612324109a87654132065920552f0ca86240b2a20aa61d9508c415cb214d343a909a03ea6029a6785214037cec0352d0ea2846091520ae1da55084c121a214d433a892183013029b6785234104984858094110c0a2054038207e127) (c3aN (c3aN c3aZ
 (c3aU 0xca0ac8e0ce24ca868d0846e286464a21805403241108c10a2054038207e009) c3aZ)
 (c3aU 0x23b38322832a230943c329c29b909a9118854c33aa1180d04841a7986510324b1e903530cea04287355106a25d950804edd180d44bb2a0811dae181a8967540123a02283811405209140c20a4058807e0c8) c3aZ)))
 (c3aU 0x29304339a922bb0bb421ab3a4491aa18890544b3a98210970904a89675302412e1205512cea604285c2406e619d508c40b4b225cc33aa1098169642b98675421032d2c83750eca8642051d822ea1d9508c409fb025d43b2a109813f602ba87654210327ec036f30ca60842401212de6194c0904802415bcc329810a100481b79685304212828896f2d0a6048250510ade5a14c0850a0a20dcc33aa0190926244b986754023124c485730cea80426498906e259d500c84bb0a25c4b3aa0118976142b89675402132ec283821441190a4072007e2c6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xcac08ae0b0e288ce6cace86264864421805403209140a408a051038207e009) c3aZ)
 (c3aU 0x30bb82a4181a413b32a42b13b1aa9a10908544bb2a1900cfac01a97865321049a490352ed0a624093491062a5d94c841222980cd43b2a0901ce22819a8675421039c4483405241111088c40a2038407e0c8) c3aZ)
 (c3aU 0x867345870365075435768224576241132089a675421035a3083752eca84026b45206ae1d949004d68940cc5b3a92081ad1141a98765431024f8183811441308c84a4062007e0a7) (c3aN (c3aN c3aZ
 (c3aU 0x2c0ca0c4ea90ca88a6ee68c864a264218034052110c0c08a2094038207e009) c3aZ)
 (c3aU 0xa0ce208cea104d0a86c90f0aec448662241730eca462815ca312e61d94490c2cac60cbc53292180d97881a78965243019c10836f30ca82407659406de61950840e1ca20cc3d32a1098568281a78965412308ae183805441220c0891068434007e108) c3aZ))
 (c3aU 0x1c5599461d115a01194ca5605e0dd88d0c842a61d950c48185e0154c3b2a1900b0ac01a98765421305bb205530eca86420805322a61d950c84101261543cb2a1890307482b87965432015ec90372cf0a8264094910a29a5d44d0817f94153cc32a09181e6182a96875412303c41854111090c0c20a4068207e167) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x28e0eca80ecb02e6aca46c484c6a648214092031050c0c10a2094039007e009) c3aZ)
 (c3aU 0x98c9d40d5985194c95191444d082a61d950c842a1e0254c3b2a1881542c01ab786524301a24489421241184c40aa091070207e068) c3aZ)
 (c3aU 0x2838b0843b202b23c3229abaa3191a19090544bb2a189045ac0198a765023418b2a03405209140c408a058231007e048) (c3aN (c3aN c3aZ
 (c3aU 0x64acc4a048a2c8ac62ca88642618092031050c0c20a4098268451007e00a) c3aZ)
 (c3aU 0xca0c68068cc6a28acc48a2486a421821411241182c40b0868407e008) c3aZ))))
 (c3aU 0x30c1046eca8ad06eeca4ca870c6e884622152ed0a608424d6112a5da14c09049ac2154bb429810a135841b897653421028ea11712eca84620519412e25d95084c0a32815c4bb2a1081946501b97865403211fa90972f0ca804623f520ae5e1950084c7ea40dc3b4aa1908145448b876954032128888970ed2a8046251110ae1da550084ca2220cdc33a982109433049b867530241286605370cea6042850cc06adda14c1084a112255bb4298120942242ab768530214284483821511240c403a007e286) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xec82c0e46aec8e4c8eaca86a64286421811221140c04a4050848239007e009) c3aZ)
 (c3aU 0x3b2a8448b0329a43b2a4139b3a10921918854c3b2a1900cdbc01a978653021499c90352ed0a640293391062a5d94c841221980cd43b2a0109cbb2819a867542013976483441205111088c20a403a007e0c8) c3aZ)
 (c3aU 0x11809e1414581591c958dc95590cc490c42629d94d0805d34824d43b299020ba5902897a654320174d10952f0ca46082e9620aa61d950c8054fc225d43b291a08379504ab7865324106f2509811420c8494064038207e0e7) (c3aN (c3aN c3aZ
 (c3aU 0x2c2cace4c64e08c42f086468a8a621883441211104c20a4090870207e009) c3aZ)
 (c3aU 0x83393284398b22c233a2cc19232299189053c4b29892056d950b7896531240ad9283314eca628055ae4069e6194c90060dc20d4c3b2a190856a348a9876543210ad2683134eca280655a0c06e5e994c104ab2140d4c3b2921883ff241a79865241308ac283841405110c20a0898434007e148) c3aZ))
 (c3aU 0x76141037286657247893565438657532412098a76543210593205314eca86402b2640661e9950c841624414c3d32a1900ac4881a9876543210580a9134f0ca84620ae950a69e19508c055d2a0d44b3a909a024b502a8967521304496a0350d2ea426806f520aa1a5d484c10dea40dc3b4a918a0278442b87695231044f0883152cea462808b0c0a2a59d48c41116180c3d34a990a01c314287a695321043862838094110c0c4058832007e227) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xca0a8cecf0a826ea8cace68268446421809403241104a2094049038207e009) c3aZ)
 (c3aU 0x2b138328bab1922b13b1bb220991a0844d3b2a190852e90289a76542301a5b20330f4ca846214b220a61e9950c80695c40dcb43a8992042a4828a97651342093c6058094110c0c82a2054038807e0c8) c3aZ)
 (c3aU 0x92bb2b28ba44a1b839c2a2393231989105c4bb29a09042da819a876524130859403530eca48261092206e259d50c842159685c4b3a9a10842a2c4b97865021438525038092210c0c10a8290464007e0c8) (c3aN (c3aN c3aZ
 (c3aU 0x1d185d51819490d95950d48c4d0842a61d950c40af8c20d4bc32a0091e06281a7986540123c10303809411205140c20a4098468807e069) c3aZ)
 (c3aU 0xc0e640e8c0c2e4caae48c8a62a84662150f2ca8642170a20aa1e5950c806e1440cc53b2a091851484298a76541203a29083712eca6428162140ae25d94c8412c4280bd4c3298a105842827a986531402b08503841409210c9092064038807e108) c3aZ)))
 (c3aU 0x23b2a2b94aa193c2b0a193aa1b1c3b289890084bc5329a0109628c4978a65342012c51852f14ca6842058a30661e9950c840d44424c3d32a18901a8882987a654310235110350ed2a64820696112a1da54c8500d2c21543b4a990821a5841897a652341034650912f4ca4628068ca0a25e9948c410d1940c3cd32992081a2184879a65321403443050f34ca642086886065daa14c9040cf8624bb542990a019f0c2976a853210433e183811421240e8094007e246) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xca2eae2c8eca6ce0b0e26ca684468241409221084c109028c068234007e009) c3aZ)
 (c3aU 0x38b21838b329c232b8c3cab2a1a91a109053c4b28a1814dc881a786951340281708370f2ca82605371206e1da54c500a05a20cdc3b298812401281a8b76513024802303805421240c40a1068418807e0c8) c3aZ)
 (c3aU 0x3028a2028c31810b3c231c21ab1c3a3991288543cb2a09183c2882a9876541230539085530eca86420e9d912a61d950c841d43214d43b298a103de6029a8765314027b6c03314eca68240d8d40aa619d450c80e62214dc3b2989203802829b8675321404c048584141120892064038207e147) (c3aN (c3aN c3aZ
 (c3aU 0x57161604376255174376324542130a7986510342c07203811421108c40a0498268834007e029) c3aZ)
 (c3aU 0xacaf0c6c0b062e6aece48850c624868421811405209140c20a4038207e008) c3aZ))
 (c3aU 0xcea202eca0a8e8ace6e904d12b464846642172f0ca48620c8e542e5e194d08058a4a15cbc329a108314941a98765412305c1205530eca82406b82406a619d50c4818542154c33aa188130a841a9876542310646991530eca86402c5130aa61d950c8418a260dcbc328a1182e0482b97865142035c090372d0ea68240c2910ae5a1d4d040985220d4c3b2a189032d242a987654310265a483530eca826407a050aa61d9504c08f40a0dcbc328a1901e80c2b97865143023d0183809411140c20a4070807e287) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2c0ca0c4eb08ac88e6a8ec6864a264218094212050c0c02a4091038807e009) c3aZ)
 (c3aU 0xea8a08ecca8e08ca6930e4246ea246c6421530eca80427512406a61d9504c825026454c3b2a19084a34c1a8697534012aa090372cf0a8046336510669e194c0852a7140d3cc3298902472181a86975421038ca1838094111050c0c20a4068407e108) c3aZ)
 (c3aU 0x3b288bab4233a2841b91232329921990a853cc32a0109c8bc01a9768541203903083512eca02847225406a1e5940490e43240c54bb28091a46230169a875142037f6283411205108c208c058434007e0c8) (c3aN (c3aN c3aZ
 (c3aU 0x48e646c68ac42ac2ca6a48281805421241190c10aa094070248807e00a) c3aZ)
 (c3aU 0xa8e20246b0ac08c4c8b0ec8c648e2461803221110c04a407024881c007e009) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRLLR : E19B.Tree :=
  c3aN c3aTRLLRL (c3aU 0xf00ca480870ecaa490d2b086ac64f290eca426421512eca684201ee422a25d94c90403dc82544bb2990a007b902a89765321040f720350f2ca684201e6222a1e594c90403cc42543cb2990a0079882a87965321040f310350ed2a684201e6122a1da54c90403cc22543b4a990a0079842a87695321040f3083730eca684201ed822e61d94c90403db025cc3b2990a007b602b98765321040f6c036f12ca684201e5222de2594c90403ca425bc4b2990a0079482b78965321040f29036f0d2a684201e5122de1a54c90403ca225bc34a990a0079442b78695321040f2883821440a4078007e305) c3aTRLLRR

set_option maxRecDepth 100000 in
private def c3aTRLL : E19B.Tree :=
  c3aN c3aTRLLL (c3aU 0xea0830d210a2c86e84af06d30a2ec8690ec4462414f30ca8064213a5229e61950c084274a253cc32a190084e942a798654321009d283314eca86420186422629d9508c4030c824c53b2a109806190298a765421030c320330f4ca8642010222261e99508c40204424c3d32a1098040882987a654210308110350ed2a6842009e122a1da54c904013c22543b4a990a0027842a876953210404f083350eca8642008dc226a1d9508c4011b824d43b2a10980237029a876542103046e03730eca68420149822e61d94c9040293025cc3b2990a0052602b98765321040a4c03530eca86420181522a61d9508c40302a254c3b2a1098060542a98765421030c0a836f50ca6842017d422dea194c90402fa825bd432990a005f502b7a865321040bea036f12ca6842013d222de2594c904027a425bc4b2990a004f482b789653210409e9036d30ea68420171122da61d4c90402e2225b4c3a990a005c442b69875321040b8882f750ca684200bcc21eea194c9040179823dd432990a002f3027ba8653210405e6032f4d0a6842007c5225e9a14c90400f8a24bd342990a001f14297a6853210403e2838214405a034007e605) c3aTRLLR

set_option maxRecDepth 100000 in
private def c3aTRLRLL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x401680267156651876544875523433120a9786534021ba2aa18114210c0c4090260459030807e029) c3aZ)
 (c3aU 0x28bb30ab2b983a132b89a2b121a190854c3b2a188149bc01a89765431209292054111090c0c40a2098468207e048) (c3aN c3aZ
 (c3aU 0xc66e8c0c46ea2a86c24a8a84261805403211108c20a4099068854007e00a) c3aZ))
 (c3aU 0x194d421c5819e5214990dc95d1590d048c842a1da55084c19b421543b4aa1081b36841a87965342015d2e0550f2ca68420ba5c06a25d9508c418cb44544bb2a1180b17682a897654231062ed0352ed0a46280c2180aa5da148c41184300d3cb42918a030a502a7968523104614a034ed30a4628095520a9da6148c4112aa40d4c33a990a032b302a986753210465660352d0ea64280c34a0aa5a1d4c841186940c4b3d2990a021a2428967a5321044344838094212111408c038807e267) (c3aN (c3aN c3aZ
 (c3aU 0xcc0ea80ca8850ce2a6f0a6ce26a4846218094032111050c0c20a4059007e009) c3aZ)
 (c3aU 0x30b8231a9bb324194baa1c42b92a119088544bb2a0990557901a87965341209ec90370ed2a426093c5106a61d950840e46180d3cc32990824ec181a79685301249be2838054091110c0c40a2058407e0c8) c3aZ))
 (c3aU 0x73654850638726573481765428745124132098a765431203ff205314eca862047fa4061ea594c5080f944143d34a98a101fd842b8a675314203f8a05714cea628047ed406dea5948d040ec2415bd34a91a081e24428ba675134203f4605821410c4058234028807e127) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xca0cae2ec8650e48c8ae6a8826464a218034112051089408a064038207e009) c3aZ)
 (c3aU 0x20c1591e098941d0595d89d0c5094cc42e619d4c8502853015cc33a92081c6f501a87695341208da88582144130509094060858207e068) c3aZ)
 (c3aU 0xac10e280ac2a8c06ec4e28aac866484261750eca86420c4a606a25d948c501da48154c3b2a1009ba69018a79653241076910934f0ca48206e9a206a61d950c40952420dd43b2a18813d6601ba9865431026ba303811420a4098468854007e107) (c3aN (c3aN c3aZ
 (c3aU 0x19c8d840959949d91d0d5504d084c29e61944d08303480d44bb289a015d58419a786513402bfa503821405140c40a089846a031007e069) c3aZ)
 (c3aU 0xca80eac0ace2ce90a4eb07046c848626241750eca680436c1206e61d950c40a7fa20d5c3b29a0905b3342ab876534120b64683374eca820656c4c06ae19d4c410a22920cdd3b292081d651819ba7652410397c283805441221188c08a4051007e108) c3aZ)))
 (c3aU 0x38142c039aa349baa2bb12b4109d4121b0a190854c3b2a189016f8c4a98765432102df18552f0ca648205ba212a5e194c8500b744154bc32a188116c881a976853241020f08952ed0a6428041e10aa61d950c408b3ac854c3b29a100966584a98765340212ccb05712eca64820555412e25d94c8500aaa814d433aa18811464d09a86754310227c989350cea860244f930aa61d9508c408f24254c3b2a109811e482a9876542103226903530cea84620315112a619d5084c062a214d43b29218815c2849a8765241302b8505314eca4682053c612629d948c500a78c154b43a992080b90c4a9687532140172185811421240c4068207e346) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xaca0ec20cae68aee84c46ea426886421803441109084c10a4062039007e009) c3aZ)
 (c3aU 0x19d4441d95418e1d58909d95d0d08cc90426299d490c4275480d44b3a92180ca8841b9876534120854d03750eca864213a5806e61d9508c0673a40cdbc329900a433281b97685321049ba483805421140a1088864038407e0e8) c3aZ)
 (c3aU 0x180d5c1944d59d01d519c91591cd0848c4261e9950c805d6c424c3d32a1810bad882a789653210476f10352ed0a64820b9e112a5da14c850173c2154bc3291a0839e604a978652314073cc05134eca46820eecc12269d948c501dd98143cd3291a08371184879a65231406e2305821411240a829405a007e167) (c3aN (c3aN c3aZ
 (c3aU 0x3a833a323a82329bc8c1321389922918854c3b2a0109def4c8a9876543210bdc9838094032111050c0c20a4068407e049) c3aZ)
 (c3aU 0xe0ca8ad0ce8a0a2ec4c8a70846e42668241350eca0684359e206a61d944d00a61c20cdc3b289a105883429b876513420b0e683172eca64281618c066e19d4c410a21920c55bb2899025651818ab6751320497c283805441220c08a409a051007e108) c3aZ))
 (c3aU 0xda05c0595909d5a10d15cda2469c9148c842e61d950c805724615cc3b2a19082e48c1a87965342105c110550f2ca68402b82206a5a1d4d04816f42154b43a9a0812de841a97865234105b2aa152f0ca84602b5550aa5e19508c416aaa0dcc3b2a18902ce502b987654310259ca03730cea8624095510ae619d50c4092aa20d4b3c2a1188290242a9678542301520483712eca2846077050ae25d945080cee0a0d43cb28a1901bd0c2a879651430237a183809421240c4091070807e267) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xd0ecae0a8c08d062ea86e6ca82a464241841409203084c10a2098254007e009) c3aZ)
 (c3aU 0x61706541468728526093745765335421230987a6542031a6b103350eca640290b18066a1d950c482991644d43b2a189052b2c29a876543120a5e58314f2ca820473b0a0669da150408e05920c3d4b2a0811ca6181976a854102381a1838054092110c0a8892064007e128) c3aZ)
 (c3aU 0x3a9b32c38a22b38142bbb1322990a19098544bb2a190843cc0197a86520341866a03441209104c2089058234007e048) (c3aN (c3aN c3aZ
 (c3aU 0x1900dc41d49195519590d4c49084c2a61d950c842fb420cc3d329908260348189a76523014c06603811421209104c40aa059034007e069) c3aZ)
 (c3aU 0x65576453171465741266524314232300a9876541320b8c905883441209110c20a4078007e028) c3aZ))))
 (c3aU 0x1195c06119591604e550e1c25c921d94884cc82a619d48d0407bd0254c33a918a00f7a02a8976543021164d09512eca864022c9a0aa25d950c84058b40dcbc32a11880f6604b97865421301ecc0572f0ca842063d5806a61d950c084572c254c3b2a19008ae582b798654231016aa096f30ca842602d540ae1e9950c8407a2425c3d32a18900f4482b87a65431021e690372f0ca684203b0b22e5e194d0480719625cbc329a1080e32c2ab7965234101a850956f2ca46280350a0aade5949040c67140dd3b4a9218807c244ba7695241300f84856f52ca4862021c612dea594904c0438c153b5c2a11880a30c4a76b85421301461858112831208c064007e366) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x10b28a2b4382329c2a3b3c121b29891054bc32a18905d92c4a9786543210bae5858052091030c0c20a8291064007e049) c3aZ)
 (c3aU 0x215c598145d11d9414de15c51d8c90cc84829e2594d084203e20d43cb2a1900cbac01a987654320181b08370f4ca408632e5206e59e1484c123c220c5bd32a0118c76281879b6521034808303409241104c20a106841c007e0e8) c3aZ)
 (c3aU 0x68754703815053876265464837654213242109a876534210715885512eca84260e2700aa25d9508c05c4600d4c33aa0918259842a98765342106d8905530eca6842094110a2add9508c41c39814dc3b2909a03832829b8675123404c6485411241108c40a2038207e127) (c3aN (c3aN c3aZ
 (c3aU 0x1083189a13a90a332bab1a210a84db3c290a185f56029a678521403bf2c038094113030c0a2099068854007e049) c3aZ)
 (c3aU 0x1c14999589d56099194dcd0604d10c842a5e194c9042b0ca854c3b2a118855b942a9876543120a7b205530cea8624125a10aa619d50c40a50420d4c3b2a0990527242b98675432108da285811409140c20a4098870207e0e8) c3aZ))
 (c3aU 0x1954061d9181cc625d4d1d498e0d498c85090269e194c900549b214d3c3299208292641ab768521340522c0556ed0a42806a418066a19d4d0841442624d43b291a00a844c2b968752134036a90570ed2a642808fd10ae1da54c841113a20d4b43a9a100a8f3428a9675142303ce60516cf2a48620a3890a2d9e5490c0546920c3d34a990a01ad142786a95321403aa185841409303090a2054007e1e7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x109581c95895d1d5059cc58d50c842a25d950840ef7c80cd3c32990825e8281a8976542103bb03038114051090c0c40a2098468807e069) c3aZ)
 (c3aU 0x32bc202b1aa301b92bb0a2b2091a109854c3b2a0901d1f9019a786514230a3f105811421088a4098268454007e048) c3aZ)
 (c3aU 0xa6ece0ca8b30270c8aca86f028ec6482624150f2ca48620fda20aa1e59490c05fb440d4b43a9a1083f1842a96875342017e3083730eca82640fd540ae61d9504c09faa80dcc33aa10983ef442b98675421037de883809421240c4091078007e107) (c3aN (c3aN c3aZ
 (c3aU 0x260a8e6ed0a8ca846d06e48c48a24621803405209140c10a2064038207e009) c3aZ)
 (c3aU 0x20674016502365467654635435142130a9876541230b7d105811441208c20a8458234007e028) c3aZ)))
 (c3aU 0xa0ec2084f0aca0f0c6468f10c64ed0a8668422134f0ca648204d221269e194c85009a4414d3c32990821348819a76853241026908934ed0a642804d210a69da14c84109a420d4c3b2a118818d504a987654213031aa05530eca84206635406a61d9508c40caa4254c3b2a1098195482a987654210332a903530cea84620655112a619d5084c0caa2154c33aa10819954419a876523410316609350eca4628062cc0a6a1d948c410c5980cd43b2921881932849a876524130326505350eca4820664ca066a19d490c40c99224d433a920981932429a867524103326483811421240c4039007e306) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x8acec08ae02eaca86d06eac264644821805409120a028c061054038807e009) c3aZ)
 (c3aU 0x320bc03c10a3830c1a3132a229b2992990854bc329a090500c019a876543210a014032091050c0c40a2051038207e048) c3aZ)
 (c3aU 0x565086437065436872195476753421342210a98675231405dd08534f0ca84602cbd64269e19508c05982c154c3b2a1900baf550a9876534201760a9134f0ca86402eb950aa25d9484d01b7281544bb29098234c501a879652134072a90552ed0a246809d110a2a5d94c4901e798143d4b2918a03c218298a67523140538285809421241110c4058207e1a7) (c3aN (c3aN c3aZ
 (c3aU 0x18d5809c59c185552185a1cd0550908cc22add950c80700160c5d3b2a09815ff1c88ba76543102bfc389885411241120c08a0294060407e069) c3aZ)
 (c3aU 0x8dd991815c5ce1256118d9215d504c84826a1d948d006c9c40d4c3b292180ce68419b876523410b46683174eca68403688c066e19d50c40a46120c55bb29908257f1819b87652143098c283841405220c08a1098454007e0e8) c3aZ))
 (c3aU 0x2b11bc312bab18238b1abc11aa0a2189054c3b29a100b15c04a9876534102629803530eca68240c4e522a5e194d0481894a254c3b2921882d3904a98765241305af205530cea6842080a112a619d4d040904c20cdc33a99200ab72448ab675243013c6289421140c10a4098470207e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xcaa02ec0ea8ce8ae8c6ca68826464421803441209084c20a4051038207e009) c3aZ)
 (c3aU 0x1c0959c990dd6185151a0c9d104d4c482e61d950c842a14a85cc3b2a1900d3f942a9876541320a73205530eca864034ea406a619d50c482254215cb3c292098511242a89675241308b6285809441110c20a4098270807e0e8) c3aZ)
 (c3aU 0x32880b2b1389c392baa3243121a1a8845cbb28a19046fa02b98765421308dc905356eca824611b4c0a6add9508c0636180bdd432a19084682828ba765342018d6503883241110c08a204c038807e0c8) (c3aN (c3aN c3aZ
 (c3aU 0xc42cc4a0c4aa8cea8a8268642618052031090c0c40a1098268452007e00a) c3aZ)
 (c3aU 0x294338323930238b29c13a43a2989a2990854c3b292180db1881a9867524301b63083750eca02865619206ea19d4050cac3220d5c3b29a100da0281ab867534201b40483821405240c40a1060838407e0c8) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRLRLR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x8c802ec0e6cb0c8eca8b068a24664421803441209104a408a051038207e009) c3aZ)
 (c3aU 0x4726615062362587345775451343210a987654213095b805530eca862052b3006a25d95084c255c814dbc32a1098485282a798654123082e305409141090c20a4098868207e0a8) c3aZ)
 (c3aU 0x2cac82e046c4f28a30e8caac68486a62152f0ca84620d46212a5e195084c1a8c415c53b299208353504b8a765321406a6a05174eca48620d18c122e9d94904c1a318145d3b29a081347301897b652430167c30912f6ca48062cf860a25e9949040d9f8c0dc533aa11881c6144b8a6754213038c285883441210c2094059007e187) (c3aN (c3aN c3aZ
 (c3aU 0x9c14999d119c5d589915054cc48c225e99500c86f9c40d4c3b2990825d660187a96532104baa303805441209090a4098868452007e069) c3aZ)
 (c3aU 0x98dd881d4d451d94d98de114510c482a61d950c806ad4a854bc32a1900d59942a9876543120a7d205530eca86403502406a619d50c8424c42154c3b292098529242b98675431208d2285809411140c20a4098270807e0e8) c3aZ))
 (c3aU 0x33c103a9a439812c32430ab43ab229a1889105c4bb2a0918246c02b9a7653412048aa05734eca68402911406e299d508c410722154db3aa11881bb3828ab67532410486605156cea64802908c062e9d9508c40e21413dd34a98a1023b242a9b76524130482305441221182c1094028807e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x16615675205631437746425334210a9876543012bd78034092111050c0c20a4098868207e029) c3aZ)
 (c3aU 0x8cf06c80ca8a086ecd30e26e8a6a6242440f350ca86241462206629d9508c42860e44c53b2a118850b1c287a96530214976303805411241088c8294062007e088) c3aZ)
 (c3aU 0x2c3b3832a03b42a09b12a431bc219092190854bc328a190352882a97865143026a510352d0ea68420bde10aa5a1d4d08057bc20dcc3b2a0990375502b98765413026eaa03730cea82460c1910ae619d50480d83220cdc3b2909a03e13029b8765213047c260356f0ca42680f88a0aade19484c11f1140d4c3b2a18903e7242a98765431027ce483809421240c1094039007e1c7) (c3aN (c3aN c3aZ
 (c3aU 0x2c0ca6e048ecca8a8cf068a8a6424621841403209104c10a2054038207e009) c3aZ)
 (c3aU 0x6505681567465482489738346743212310a9867543201a0f083530eca824616e1322a61d950c842daa6154c3b2a10985b74c1b7896523014b52903530cea024873c1106a5e1950408ed6940d3cc32a1009db0181a87965420139f8183809405211140c20a4068807e128) c3aZ)))
 (c3aU 0x654734876574165165275134846273123200a78965342102c51114f12ca6482058a2129e2594c8500b144154bc329a108153608a97865324102a6c0952f0ca6428054d80aa25d950c840a8284544bb2a1188150504a89765421302a0a0588342124094078007e126) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc2ee0b0280c688aceb0c2ca6a468462414032051090c0c20a4068819007e009) c3aZ)
 (c3aU 0x70635051605367286524376746514243210a98765431029f18034212090c0c04a4091038207e028) c3aZ)
 (c3aU 0x6ec280e2cca8ee70ab3034470c8e4a486421712eca86420ef2322e25d94d0805d5c615c4bb29a1083ab8c1a89765241306e5105512eca48206dca206a259d4904c167421544b3a92081ace841a98765342107789a1530eca86402ead30aa61d950c841d5a60dcc3b2a1098372482b98765421036e4903730cea84260b3910ae619d50840d67220dcc3b2920983bf282b987652410377e503512eca84260efc60aa25d950840ddf8c0d4c3b2a18902780c2a98765431024f0183809421240c40a1068807e287) (c3aN (c3aN c3aZ
 (c3aU 0xcaa0d040c2b0ac668cea4e82846684218034052090c0c10a2054038407e009) c3aZ)
 (c3aU 0x50647466734074267451436512353210a9876543120b23205530eca8640364a406a61d950c48226c215cbc329a09058a282a8976513420af6305811441108c20a4098268807e0a8) c3aZ))
 (c3aU 0x2833a1403a40b22c31bb2a412b3a1c099910854c3b2a1890301c02a9876543102601803134eca82460bfe40aa259d490c40dbc215cc3b292188200682ba9675142305fcc05752cea28406bf5806ea1d94c90412424155cbb29a1081fd282ab9685143204fc485421140a108c060838207e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2cae8ce07048ca8cc8ad04ea468264214032051090c0c40a1092038207e009) c3aZ)
 (c3aU 0x3613560164257615346554221430a9876543102a7f803421241188c40a8491070207e028) c3aZ)
 (c3aU 0x30bb2bb0120c01a0c2ca4393aa32299190854c3b2a190844e901a986754213089a709530cea86421128e0aa61d95048c2269a454c3b2a118844a3429a876542103886603805441111088c20a4098207e0c8) (c3aN (c3aN c3aZ
 (c3aU 0xc42cc4a0c4aa8cea8a826864261805203141088c40a1098268452007e00a) c3aZ)
 (c3aU 0x15d9959c205141d14a18d510e0990c488c42a61d95048c29f1c454c3b2a09185b73488a976542103b12603811405209140c20a4098207e068) c3aZ))))
 (c3aU 0x41d9600dd944150d9921c9e2550d94a1108c842a1e5950c0849ac62543cb2a19009358c2a879654321026b18330f4ca846204d221261e995084c09a4414c3d32a1081934881a876953241024108950ed2a6428048210aa1da54c841090420dcbc3299208130604b9786532140260c0572f0ca642084c1806de6194c9040942825bcc32990a0128502b7986532104250a036d12ea64820281112da25d4c8500502215b44ba990820a0441987a653241025850930f4ca642804b0a0a61e994c841096140cbc53299208123184978a65321402463052f14ca6420848c60659ea14c90404d8624b3d42990a009b0c2967a853210413618381142124094069007e366) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x57126147260516432365364325410a9786540321bbb803205111088c20a9094064058207e029) c3aZ)
 (c3aU 0xc22ad0e8ca6e8aec1304e6e8c484a64621530eca8420735f006a61d950c84225a6254c3b2a190844c4c1a87965421039a690350ed2a6420933d1066a1d950480e0d940cc53b2a1081c5d181a9876541203814183441209105090c20a4068407e108) c3aZ)
 (c3aU 0x3282b1c23c01bb28a29b323942b920a1190854bb42990a037c842a97685321046f9083512eca26480e6140aa25d944c811cc280d43cb2990a0385482a879653210470a90352ed0a642809ad10aa5da14c841135a20c54bb28992039b3028a97651320473660314f2ca64280e20a0a29e594c8411c4140cd3b42990a026d2429a7685321044da483811409221140c4038807e1c7) (c3aN (c3aN c3aZ
 (c3aU 0x16016564267355147356352442130a7986543012bf91038054112090c0a2099068254007e029) c3aZ)
 (c3aU 0x67637503574356625641512432410b9786523041a86c05821441211184a8294070807e028) c3aZ))
 (c3aU 0x10b39c3a0b329203b22c1aab23aa190984d3b42921882c3a049a76852413058740534ed0a68204b0a8069a61d4d080560ca2534c3a9a010ac194298a67534201575209314cea68042aea40a9e5a149040d60480cc3b52921882bf8449876a52413057f08572cf0a46820aa9812e59e148c501553014bc35a91a081bc1449786b523140378285821140a4098272049007e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x199411a5605895d21e0d51ce10c4948c42a61d950c842f81c254c3b2a19085eb344a9876543210bdc6858094032111050c0c20a4098207e069) c3aZ)
 (c3aU 0xc2064cc4aea2ce80ae26ec84a8462861512cea824610b540a29a5d4508c2169413cd342a0990477142976a85143208ee185811421303088c8294064007e088) c3aZ)
 (c3aU 0x1d915d16199d15950150d84d6244c88c4829e5a1448d020e420d4c33aa19084194d0b8769543210824883841421110c08a047022c007e068) (c3aN (c3aN c3aZ
 (c3aU 0xca0684e4ac2e8e84acae82846ca621809441285120c04a4061058207e009) c3aZ)
 (c3aU 0x72650753572665246715634134421308a796531240b8b1052f14ca824076fe206a25d94c500a8fc20cc5bb28918258b5019a786534201b2a503811421208c409a068434007e0a8) c3aZ)))
 (c3aU 0x11609da1d950d90d494d89c99055cc5904c48029da6150c840d0e0253b4c2a18901a1c02a76985431023438034f2d0a684206824129e5a14d0480d048153cb429a0811a0901a786953421033f0894f0d2a6824067e10a9e1a54d0408cfc20dcbc32a19081a0604b9786543120340c0572f0ca86204681806e1e5950c840cfa425c3cb2a189019f482b879654310233e903421140a108c078007e1e6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xb203b0b2aba334389ca9a3aa191909054c3b2a18905e84c4a9876543210bca9858034052090c0c40a2068251007e049) c3aZ)
 (c3aU 0x3ab2033aab3902329b41b8cba290a11990854c3b2a19084b14c2b87965201439ac903811405141088c40a2068207e048) c3aZ)
 (c3aU 0x161cd951e004d581194a1950e0dc990488c42a61d95048c1e7e0154c33aa10981d3842a9876543201598705530eca84620d38d22a61d950c805b81a145d3b2a19083de3028ba765432017ba603172eca84260d58a0a2a5d94c90412012144d3b29209838318289a765142304c6285441209110c20a4098207e167) (c3aN (c3aN c3aZ
 (c3aU 0x4302b9332b238c192bbc11b09aa2190854c3b2a1009e035489a876541023c08a85809411203104c2094064058207e049) c3aZ)
 (c3aU 0x58559c991c1895a15e4cd1d494d0d042a25d94c9006c7240cd43b28992056c28298a76523140afa305885441209110c20a4068207e068) c3aZ))
 (c3aU 0x14191d1c215881195a61c4d590dd14848cc482629d9508c41964814c53b2a1180b2b901987a654231058f105530eca86402c41522a61d9508c4188aa154c33a921882fe502a98675243015e2a0352d0ea4862084120ae5da1504c81402214d433a91a082ff30287a695312403742858094110c0c2058234007e167) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x640716657305645932872467542132310a9876543021bc2989803441209105090c20a4068207e029) c3aZ)
 (c3aU 0x2b2a43b0833aa41b29413a2b1c0a19118854c3b2a081954fc01a97865302149b090352ed0a642093411062a5d94c841244180cd43b2a0109ccb2819a8675420139784834092051110c0c20a403a007e0c8) c3aZ)
 (c3aU 0x1585dc1855d1599519520e0d2450c88c482a259d450c0a40480d3cb4289a0147d841b896752341090a983712eca84261209206de1a550840e42220d5bb428190a450241b87965143027f0183805441120c10a087042c007e0e8) (c3aN (c3aN c3aZ
 (c3aU 0x46a4c6ac6ca4c2aca282864818214113030c0c40a049906a050807e00a) c3aZ)
 (c3aU 0xe708c0ca8e702b0c4c6ae4d0e2aa2446281530eca8642171b106a61d950c842e7600d43cb298210dc7841b7896503241b8e883441211104c20a4090878007e088) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRLRL : E19B.Tree :=
  c3aN c3aTRLRLL (c3aU 0x652170736812576486453017536483254321098a7653241008f209314eca6428011e40a629d94c841023c80d43b4a8821902e844a876951034205d08550ed2a206480ba106ea1d94c904023b025d43b2990a0047602ba87653210408ec036f0d2a208640b9112de1a5440d08172215bc34a8819202e4417ba9650143205c508f752ca026840b8a09eea59404c9017140c55cb280a1902e1848ab9650134205c3051572ca026480b8606a61d94c90403886254c3b2990a00710c2a98765321040e2183921440a4069007e2a5) c3aTRLRLR

set_option maxRecDepth 100000 in
private def c3aTRLRRL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe0a2c0ac2ce6ab02e88acc6e864468241409221084c109028c05a034007e009) c3aZ)
 (c3aU 0x33922b2931c0122bb3a09c209aa190854c3b2892184a5a02a9876523401949403512eca2486128e40aa25d948d00650480d4bc329920846f282a798654321093c3058111210c0c40a089826a007e0c8) c3aZ)
 (c3aU 0x1a15c85519421c50194d0619c9d8d50cc4882a61d950c841a060154c3b2a1900b40c01a897653421067f4a1712eca68420cfa90ae25d94d08059f520cd43b29a10833da029a87653420167b40334f0ca6284076a10a69e194c5008ed420c54bb299200b3c2c28a9765324106785833714ca46820ceca0a6e29948d0059d940bdc4b2a18902252427b89654310244a482f174ca64820ce8609e2e994c90059d0c0bd4db290a181c10c27a9b6521403382183241110c40a9092060807e267) (c3aN (c3aN c3aZ
 (c3aU 0x16705165460624765454642533213098a76540213be5103841405209090a2098868254007e029) c3aZ)
 (c3aU 0x12bb02b1b1aa9330a9b3a8a1920a05343ca9a090512842b8679543210a24889841421308d04a106821c007e048) c3aZ))
 (c3aU 0x8aecca808af0c530c26aeaf068ec42466421530eca8264088300aa61d950c4810ec8154c33aa1180a1a901a986754230142a705530eca84620824d22a61d9508c05011a145cb3a989201ff3028b9675412033f260314d2ea28640840a0a299e54904c0fa9214c53b2989201e618298a675321403b62854091110c0c20a4098207e187) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x106204a8eca80c6aeea6ce8c6c84a624218034051090c0c40a2061058207e009) c3aZ)
 (c3aU 0xeae6ad00a8ceeb0460ca86d302446282841350eca42681445322e59e14108c661a20d4bc32892185113509b7685403219864838214113030c0c40a0850407e088) c3aZ)
 (c3aU 0xc46f0cb008ec4ae0628d048a6eb06c82a6421512eca48620f3e20aa259d490c41e7c2154c33aa19083ab384a9867543201758705530eca86420eacd12a61d950c805d61a145cbb2990a03e53028b9765423017c8603730eca48260e1ca0ae619d4904c1c3921544bb2a1098363182a89675421306c6285809421240c40a1098207e187) (c3aN (c3aN c3aZ
 (c3aU 0x11981c9188194509cd9cd44c954d042e61d95008c701a40dd43b2a18095e0441ba976523014bfe303811421289140c08a0464058407e069) c3aZ)
 (c3aU 0x5763615675205634357367442134210a9876542130b6d805530eca862056d7006a25d950c48255c21453cb2909a059d28297a86523410af6305409211140c20a4098868207e0a8) c3aZ)))
 (c3aU 0x10ce84a08a6cf0ca928a6c0e62ad0e846264241750eca860422fa612ea1d950c8045f4c14d43b29a10814f9049a87653412029f205730eca86042496312e61d950c80492c6144bd3292188180884897a652413030110512f4ca482065fe20669e19490c406ec224d3c32920980dd842ba8765432102b8c09750eca8624057180aa61d950c084baa6254c3b2a19009754c2ba7965342102fc90974f2ca682405f920ae9e594d0408bea40dd343a9218808a444ba687524130114885374eca468204586126e9d948c5008b0c155bc329a1080940c4ab786534120128185821440a4068251007e306) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe4c4a0a8c6c2eea4ca8e2a8668241441209105090c20a4098268407e009) c3aZ)
 (c3aU 0x7356504725483178267836654314263210a98675403219dd403811205140c20a4048838207e028) c3aZ)
 (c3aU 0x20eca0eb0c280ae4a8cc930a66490e4866241530eca84620d1e342a61d9508c05b3c6154c3b2a11883678c1a978654123079310552f0ca82406f26206629d950c4814bc214c53b2a1881297841b897654132078ca05712eca82604f194066a1d950c841dd2624d43b2a1180ba94c29a876542310752983530eca42860d6120aa61d948500dac240dcc33a989201c7442b986753120438e88334f0ca82640ce0a0a69e19504c099c140c3cd32989201d70c2879a65312043ae183811441208c2069034007e287) (c3aN (c3aN c3aZ
 (c3aU 0xc0e4208eac6f0a8c50e8c8ae8a6264421405221140c08a108c060238407e009) c3aZ)
 (c3aU 0x32b82bb0c201b3aaa33b29214c1a091918854c33aa0811cdb841b9876530412b1e903730cea608253591066a1d94c0492c3180d4c3b29810a56e281a9867540213980483811441209104c20a403a007e0c8) c3aZ))
 (c3aU 0xead00a6c8ece6a490a6c10e432ca8628464214ed12a86240bba10a9e6194c904175344544bb2a1180ae6682a96785123404ecc0552f0ca46820ba9642a61d9490c05732c1534bc2909a0276502a76985321404ba9054ed30a642088e5206a5a1d4c85014d141534c3a918a029a1828769a5321403a61858094212111408c068207e187) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xce40ca8ea108e286d0c68e4a2a86644218092051030c0c1094062039007e009) c3aZ)
 (c3aU 0x213b312b3a28309aa34291b8a99a09054c3b2a0901d39c01a9867543201899083441209110c20a4098470207e048) c3aZ)
 (c3aU 0x7536604574087133267625653412432510b987653421088cc0384142121090888464038207e028) (c3aN (c3aN c3aZ
 (c3aU 0x4e0ca88ae4eac30c48a82ce46c82a24618094032111050c0c20a4078007e009) c3aZ)
 (c3aU 0x1660751840578415278434638223453210a9876513204a55083134eca6248171594229e594490c2e232243d4b2990a05bf641a9876532104b38c0350f2ca246095d1206a5e1948c41241a20c54bb2989025963019a876513204908483811405221108a4054038407e128) c3aZ))))
 (c3aU 0x4765705634804653754626734513a982123210a78965341202171894f12ca6842042e30aa1e59508c4083c42543cb2a1098107882a876953241020b08950ed2a6428041610aa1da550840c81420d44bb29a0108ff644a89765342011fec8552f0ca648203e5812a5e194c85007cb0154c3b29a1080ef550a98765340211d4a89530eca684023a950ade6194c904062a825bcc32990a00c5502b68975324101b48896d12ea6428036910ada25d50840c69220cd33c291a080f62449a6785231401ec4852d4f0a648203745125a9e14c85006e8a14bb5429920808a0c4976a853214011418581142124094070207e326) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x10b0238b2aa41a0c1bcb392aa319909054c3b2a18905dc4c4a9876543210bb69858034052090c0c20a4068251007e049) c3aZ)
 (c3aU 0xeca28c2a8d0ec0f0644f08c8a64866a241530cea80625322806a5da14c500a53420d44b3a98920431388a8967523140864703314eca28065318c06a61d94500ca1d140dbcc32a1810c0118198a67514230808283811205140c20a4098448807e108) c3aZ)
 (c3aU 0xe0c2a0ad0860a704ceca8e86d290e48642421350eca68402e6710a6a1d94d0841cce20d44bb2a0918398c02a8976541203731803530cea842609aa10aa619d50840d35420d4bc32891a034b482a9786512304696903512cea284608c910aa259d45080d19220c55bb2a11883973028ab7654230172e60334f0ca68240dfca0a69e194d0409bf940c5cb3a899202652428b9675132044ca483409211140c40a2038807e207) (c3aN (c3aN c3aZ
 (c3aU 0x765073865205631456467142342130897a6543012bf71038054112090c0a4099068252007e029) c3aZ)
 (c3aU 0x32ba03c30a81ab3c32a2392b12c109a19084c53b2a18905306449a876540213a9ac038054112090c094062038207e048) c3aZ))
 (c3aU 0x1e0595019c561499c24e0591d4d15c890cc482629d9490c4159c814c53b292180ab2901987a6524310563105530eca46802a81512a61d9490c4150aa154c33aa0990243502a9867541302454a0352d0ea8264072120aa1da550c841402214d433aa189024730287a695231403fa2858114090a0c4058234007e167) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x189c4149d099d4d5d994d4c510c842a619d50480ef8480cd3c32990825e9281a8976532104ba8303809405141090c20a4098468807e069) c3aZ)
 (c3aU 0xae4d0ca80eacc0f30264a8eca8682664241530eca68421472522a619d490c0664480d4c3b2a1188529382ab876530241994603805421140c10a4098248807e088) c3aZ)
 (c3aU 0x26475610763586048728715653414532320a987653142080670350f2ca64821008d0a2a5d9440d0a00980bdc4b298210c0028178b965403217fe303883409241104c40a2019007e0a8) (c3aN (c3aN c3aZ
 (c3aU 0x8ccaca8e0c46e2a86a8c24a668421809441205110c20a4098468207e009) c3aZ)
 (c3aU 0x60437655637041687243635721543120a8976524301b23103809421240c40a1098468207e028) c3aZ)))
 (c3aU 0x382a3021c3acca39b042b10bb2a1aba3109190853c4b299208164884a78965321402c910550ed2a64820332112a1da54c850066421544bb29a0108fc704a89765342011f8e05530eca846204c5812a61d95084c098b0154c3b29a10813d550a9876534021278a89530eca684024f150ade6194c9040cd2825bcc32990a019a502b7986532104326a034f30ca846202851129e6195084c050a21454bb2992081733048a9765321402e66050f34ca648205d06121e6994c8500ba0c14b53c29920819714496a7853214032e28581142124094058207e2c6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x1c405c98099594995d115d4d090c4c2e25d9504c0af4280dc4bb2982095e4481ba786531402ba4503805421241190c108c068430807e069) c3aZ)
 (c3aU 0x56770861406274586545834537613243210a8976541302a0b8034092051110c0c40a2038207e028) c3aZ)
 (c3aU 0xcaa0cf0680ca6c6e29310a4f0ae842846421530cea84260cd610aa619d50840d9ac20cd3c3299208328590a978653241064cb0552f0ca64802c9960669e194c9041df2a84d3c3291a083b05429a786523401760a83512eca46280dd540aa25d948c411baa80d43cb2918a0350482a87965231046a090352ed0a64280b7110aa5da14c84116e220c54bb2990a03d33028a9765321047a66030f52ca46280f2460a1ea5948c411e48c0cc533a918a02c814298a67523104590283811421209140c4058807e287) (c3aN (c3aN c3aZ
 (c3aU 0x636205166725485276873524141330a87b6503421bfc5038414a1209110c04a8292064007e029) c3aZ)
 (c3aU 0x87165045650467386276548326524313210a9876543210b53803421241108c40a1090438207e028) c3aZ))
 (c3aU 0x28b13c342893aa039933ab23c19a2109854c3b2921882bda04a987652413057b405530eca48206b0a806e5e194d008553cc25cbc329a100aa798298a76534201621209314eca68042c4240a9e61949040d90c80d3c4b2921882b8884a789652413057110572f0ca48620ad9812e5e194904c15b3014b45ba91a08207184968b752314040e3058210c0a109826a054007e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2c0ace486acf0ca8f050e8c86a4264218032091050c0c1094062038207e009) c3aZ)
 (c3aU 0x576046563547075135467624124323109768a531420a930852ed14a4280752a106a5da14c850226b014d433a8992050c3029786a532140956285821441209110b028c058807e0a8) c3aZ)
 (c3aU 0x46475660317485081747816468515232320a89765234108ee7034f12ca468211b8d09ee61948500e31180bdc53298a10470281789a65042138ec303883411209104c20a401c007e0a8) (c3aN (c3aN c3aZ
 (c3aU 0x82c0a8e64eaca8ecaea4c26684218054112031090c0c20a4098268407e00a) c3aZ)
 (c3aU 0x1c19081950d9c55c989d58d85c9544c8c502a61d950c842e4600d43cb2982095c7881b7869503142b8e883441211084c20a4090878007e068) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRLRRR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x15501676540487316547635463232210a9786543201ba6a85841203105088c2091064058207e029) c3aZ)
 (c3aU 0x3665408754626413877235865315423210a8967543102969803512cea8624127ce12a259d50c4824a1c0d4c3b2a19084ab3418a976532104920603350eca82407178a066a19d50840e39120cc53b2a1081c7d18198a67542103950283411205141088c40a2098407e128) c3aZ)
 (c3aU 0xd58189594d21d1d461d58e190d048c48229e5948d041b544255c3b29920837b604ab8765431206f4c05570eca86402dc0c12ae1d950c409b8980d5c3b2a11809d0244ba9765324016b4309821441284a4098251007e0e7) (c3aN (c3aN c3aZ
 (c3aU 0x31b12943b03a0c39ab32a28922189854c3b2a19085f5382ab876503241bc06038054112a1140c20a4098248807e049) c3aZ)
 (c3aU 0x67505640456356476155723821433120a9867532104abd083809421241110c40a8470207e028) c3aZ))
 (c3aU 0xe8caed0a26064acf0ca86ad0908ea2468421530eca826409bb00aa61d950c80536e00d4c3b2a190826c902a879653421049e90552cf0a2486094110a2e5d94508c0e71814534ba909a02682829a6785342104c04854091110c0c40a2038207e107) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x4c049d89141949d590d9d5908d04c2e61d94d040af6b00dcc3b2a18095d748198a76510342bcc303805421211188a088c068454007e069) c3aZ)
 (c3aU 0x2b3021ac3b80c11a3132a1b9b28a1912884c53b2a189050d6449a876531204980c0384140520909092064038207e048) c3aZ)
 (c3aU 0x51d588c1a0549e19194c55d8c9505022e59d50408df59a0c5d3b2a10982c13028ba76542103578602d52f6a80624a9c911aa5ed50048d51120c4d3daa18092a714889a7b541023544283885511240c40b081a007e0e7) (c3aN (c3aN c3aZ
 (c3aU 0xc2e80ace06ce8d04aec850ae4a8626421809403211104c20a4054038207e009) c3aZ)
 (c3aU 0xca0cae80ca8a90c2e64eceb06426484621811405209140c20a4058207e008) c3aZ)))
 (c3aU 0x438a9b0a83439329ca43bb21a1ac41322119085bcc329a0108eca44b79865342011d94856f30ca684203b29066a19d4c9040c8d024d433a990a0191a029a867532104323403512cea846202be412a259d5084c057c81544b3aa10818af901a876954231015708950ed2a842602ae10aa1da550840c55c20d3cb429a0108a9684a7968534201152d054f2d0a684202a5a06e5e19508c40c83025cbc32a1098190602b9786542103320c036f30ca846202d9412de6195084c05b2815bcc32a10818b6501b87965423101e690970f2ca842603cd20ae1e5950840c79a40dd343a91a080ce284ba68752314019c50574d0ea46208338a06e9da5490c40489225d3b4a92098091242ba7695241031224838111208c064039007e3c6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x23138b31282b2392b32a289a119884d43b2909a05e3a01a9786521340ba91038112410a0c40a8290860459007e049) c3aZ)
 (c3aU 0x3082a3b33811c2b9aa31a13a319a29090854c3b2a1900cf9901b86975103249e490370cf2a260493c91066a1d94c841223180cd3c32990824e52819a7685312049ca483805441111088c20a4038407e0c8) c3aZ)
 (c3aU 0x3a9b32822b93449b2a1b2c0bcc231209189054c3b2a19083d08c2a87965243107a910550f2ca48602f4e206a5a1d4d08410f42154bc32a11882d5384a97865423105ac705370eca26480f04c0aa5e19508c41c716254bc32a118838f2c2ab7865132406ca50556f0ca28406d14a0669a1d504c81489215c4bb292098362182a879651432048c185809421240c40a8291007e1c7) (c3aN (c3aN c3aZ
 (c3aU 0xc084c0c8aea6ace68ec28a28466241821411241105088c40b026a007e009) c3aZ)
 (c3aU 0x5762604586540563481576238714332120b7896543210b2e903805241120c40a0868251007e028) c3aZ))
 (c3aU 0x3b0a832a298c33b243c98caa1ac3b1a110904d433a9a100a889829a867534210511303152eca84260c3640a2a5d950840d86c80d4bc32a1890295882a978654310252b103370cea24680a4180a6e19d448c1148300d4c3b2a1900a8b342a9876543210516683152cea28460be4c0a2a59d45080d7c980c5b3ca921881e82428b6795243013d0482f152ca642807b4609e2a594c8410f68c0c3d34a990a022414287a69532104448283841409090a2098854007e247) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe8c60ec280acf0aece6aca86a26448421803409241104a2094049038207e009) c3aZ)
 (c3aU 0xcac0ae80ac4a8e6c9304e26cae28646421512eca86421512406a61d9504c825226454c3b2a19084a54c1a87965312409ee90352cf0a4802734510669e194c08528b140d3cc3298902425181a86975421038b01838094111050c0c40a2068407e108) c3aZ)
 (c3aU 0x60ddc1185950d5d99520e1e515508c8482a619d44c10a30500d4bb428a01945f841a98675431208b698370f2ca86025155206de1a550c0862d220d45b3a810a1c4f141a98765320147fa183809241120c40a0470849007e0e8) (c3aN (c3aN c3aZ
 (c3aU 0x64c4ca8e2aa4ceca6a2c88624618034092050c0c20a4098468251007e00a) c3aZ)
 (c3aU 0x303a882b390322baa33a1ac193a2190990854c3b292180d94881a98765243019cb08374f0ca820655b9206e61d95008c661220d5c3b29a100dba301ab87653420188e483841405220c08a1054038407e0c8) c3aZ))))
 (c3aU 0x32ba8318c031cc0a2c248933aba1b392c2118904bc5329a108162740a8796543021212e0950f2ca86402425c0aa1e5950c84084380d3c4b29a010961644a78965342012c2c85730eca64820581812e61d94c8500b03015cc3b2a108195f601a97865342102bcaa152f0ca86042575512a5e1950c804aeaa15bcc329920815c504b79865321402b8a056f30ca6420856d406de6194c904047a225bcc32990a008f442a78965432102147114f12ca6804242ce129e2594d0804859c1543cb2a1908135348a879654302126e68950f2ca864024dcd0a2a5d94c90408b982454bb2990a01173028a97653210421c60312f4ca4682052ca1225e9948c500a59414d33c291a080aa2449a6785231401544850f34ca648205286121e6994c8500a50c14b53c2992080a414496a7853214014828581142124118294007e446) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xac0cea2ae46d08ceea4c86a824664821803409241104a2089054038207e009) c3aZ)
 (c3aU 0x20cc3b02b8c02bc1332a411bb219a91920854bc329a0904e0c019a8765430129bf403241105088c10a2054038207e048) c3aZ)
 (c3aU 0x103b282a42ba13018b3bb2a32a189a11884c3d3291a083ae884a789652301475f10352ed0a64820b9a112a5e1948d041cfb0244d3b299200baa304879a65234106e0309821411240a8294058407e0c7) (c3aN (c3aN c3aZ
 (c3aU 0x1889959c595cdd15c8e11504cd0482a619d50c806f5c20d4c33aa1009ddb241a8967542013bd0283809405211140c20a4098470807e069) c3aZ)
 (c3aU 0x50386272670746615625745614341230a8976512430af78052f50ca642815ea40a5ea194c8412bcc80cc53b29a1084178427b8a6543210aea505441108c20a4098268831007e0a8) c3aZ))
 (c3aU 0x74866572306257076453574645331241209768a54210355d0836cf50a84026ab9206e619d48c0513e180dcbb429180a1c0241a7986523104380303811509240c40a841a007e0a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xcea08ecaa10e2870a8ecac6e286464421803205141088c209106403a007e009) c3aZ)
 (c3aU 0x10ba0289b129a330a9abb31aa10a04bb452a1810d23842b678a543201a46889811509240c40b046821a007e048) c3aZ)
 (c3aU 0x328a9389c00aa3933ab21b2921b218854c33a98a1042bc02b9a76521430864a05734eca648030c5406dea1950c84213a415bcc329a0814234819b87654312080e505483221110c088c064038807e0c8) (c3aN (c3aN c3aZ
 (c3aU 0x5c81d9588115995cd4dd0d49104c42e61d950c84304a40dd43b29a0095e9441ba976523014c00303805421289140c08a4061058407e069) c3aZ)
 (c3aU 0xec48c4cea2a8ece5086c86aa6286241512eca824616ae20aa25d950480ed5c40d44b3aa091853a842a8967541203a75083370eca624816cca0a6e1d94c4812d9940cc5bb2a091858818298b76541203b10303809411240c40a2099068807e108) c3aZ)))
 (c3aU 0x2c00a3383138c42b1b2a23b29489ba91a189055c3b2a19009c0c42ab87654321037f883712eca824606fb00ae25d950480cdee00d4db3aa11881bc8c8a9b6754230137718550f2ca286406ba20aa5da1450c80dd42154bb42921809b9841b8a67534120370a056f2d0a826406dd10ade5a1508c04db220bdd34a98a101ad242986a7542130356185441220c1094070228807e1c7) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xeca2a0ec6cae88eaec88ca6864246421811209120c04a4054048239007e009) c3aZ)
 (c3aU 0xea8ce6ac0ac80c6aac86c86a46228441811441304c82a4062018807e008) c3aZ)
 (c3aU 0x10ce22c0b08e0a5090ecaa906e46ac4866241530eca84260f2a20aa61d950840de5440cc53b2a189030d84298a7654310261b083530eca86402ec950aa61d950c841d92a0dc4bb2a09903e0502b89765413027c0a03530eca42860d0520aa61d948500da0a40dcc33a9892022a442b9867531204454883152eca68240d90c0a2a5d94d0409b2180cc533a899201fb14298a675132043f6283811441208c2058834007e207) (c3aN (c3aN c3aZ
 (c3aU 0x570657465754861345834721436322109a786534012c0aa85809405203140c4092061058207e029) c3aZ)
 (c3aU 0x303b21c2a183438abb132c23a918a992108544bb28091a504501a8796510234a0890350ed2a642093e91062a5d9404c9282980c53cb2881925052818a7695321049f64838094052211110c0c4038407e0c8) c3aZ))
 (c3aU 0x95a1c15181d84d551dd9520d09850c8c425e2994c9041984424bc5329900a32f881a78695342105cd08950ed2a86204baa10699e614d08410ca2244bd3291a082cc2849a67852340150a489821441210e0294038407e0e7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe6c80e2c0ce6b0a6c8aeca86a28446421803441205108a2094049038207e009) c3aZ)
 (c3aU 0x50167738656745043784653547643221120a8967524301aa3203805441120c10a085822c007e028) c3aZ)
 (c3aU 0x70465407160365786542654246721335210b9867514230920c038094112409208c060438207e028) (c3aN (c3aN c3aZ
 (c3aU 0x202ac0c8aa62c468ca84ca6642818054032091110c0c20a9058834007e00a) c3aZ)
 (c3aU 0xae820246a048cca6ae90ec8c64e82461803421110c04a407022881c007e009) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRLRR : E19B.Tree :=
  c3aN c3aTRLRRL (c3aU 0x41d952194a1940e61ca251d65cc51950cc90482a61d950c8045e54254c3b2a18108bca82a9876543102177503530cea864022ea912a619d50c0845d5214d343aa19080b9a049a68754312017340534d0ea862042e28065daa150c8405bc424bb542a18900b7882976a854310216d1032ed14a864202d61125da2950c4805ac215b3d42a19080aa484b67a854312015490550f2ca684202d0e22a1e594d0480599c2543cb29a1080b33828b976523410144609172eca46280288c0a6de1948d0404a9424dbc32918a00952829b78652310412250336ed0a468201f09126dda148c5003e12153dc3291a0807d184a7b865231400fa305811240c40a821a007e366) c3aTRLRRR

set_option maxRecDepth 100000 in
private def c3aTRLR : E19B.Tree :=
  c3aN c3aTRLRL (c3aU 0x1e10c5a0c106589d4d9e59c6125950e54c9d48482629d9504c8028ca44c53b2a189005194498a765432100a3285134eca864201b2422269d9508c403648244d3b2a109806c90289a765421030c520312f4ca864200f622225e99508c401ec4244bd32a109803d882a876953421003d09150ed2a6482007a112a1da54c85000f4214d3c32a10818267089a78654120304ce0934f0ca82046099c0aae1d94d08402530455c3b29920804a604ab876532140094c0534f0ca8420618154269e1950840c34aa44d3c32a09018695449a7865410230d2a856f50ca6842019d422dea194c904033a825bd432990a0067502b7a865321040bca036f14ca68420125222de2994c904024a425bc532990a0049482b87695342100d689170ed2a648201ad112e1da54c850035a2145cbb2a19080333088b976542310066609172eca842600ccc09e69a150c8400d0a43cd342a118801a14479a6854213003428584142058234007e4e5) c3aTRLRR

set_option maxRecDepth 100000 in
private def c3aTRL : E19B.Tree :=
  c3aN c3aTRLL (c3aU 0x521a55d8dd61015099d15ce60061da58e5488c4821e699504c801b4a443cd32a1890036944879a654321006d285314eca864200d6422629d9508c401ac824c53b2a109803590298a765421030692030f52ca826400da3221ea5950c4801b46243d4b2a19080368c2987a654321006b11130f4ca846200d621261e995084c01ac414c3d32a10818348819876a53421006309130ed4a648200c611261da94c850018c215bd4329a108033508b7a86532410066a096f50ca642800cd40ade2994d084019a445bc53299208033484b78a6532140066904f750ca684200c8c21eea194c9040191823dd432990a00323027b8a6534210064510f714ca648200c8a11ee2994c850019141435bca9a10801a14886b795324100342890d6f2a6428006850a19ee54d08400d064433dca9920801a0c4867b9532140034185821440c8234007e465) c3aTRLR

set_option maxRecDepth 100000 in
private def c3aTRRLLL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x30b0ab810c3aa9333a32a121aa19883cd432a1810dd0301798a6534021b9e503883405221140a4091048838407e049) c3aZ)
 (c3aU 0x28bb30ab2b983a133a8a31a91a2190854c3b2a1881498c01a987654213092f2054111090c0c20a4098468207e048) (c3aN c3aZ
 (c3aU 0x6cacac02ea4c8ca86248a846621841403205108c20a8891064058407e00a) c3aZ))
 (c3aU 0x1955c1a0d018e609c5194d149d5d18508c842a1da54c49019ac21543b4a98902335841a87965324015d8e0550f2ca64820bb1c06a25d948d04192b48544bb292180b1a682a8976524310634d0352ed0a62480c1980aa5da14c481183300d3cb42989202f8502a79685312045f0a034ed30a426808dd20a9da61484c111ba40d4c33a990a032a302a986753210465460352d0ea46280c38a0aa5a1d48c41187140cc33d2909a021c2429867a5213044384838094112211408c039007e267) (c3aN (c3aN c3aZ
 (c3aU 0x56650581637526874658624241334120a9876543210bd2683803405241088c10a2098454007e029) c3aZ)
 (c3aU 0x30aa31c381bb4121bac23b42b12a11890854c3b2a0981556c01a97865312049ea90352ed0a6420934d1062a5d950840e46980cd43b2a0901ced2819a8675412039c04834052091110c0c20a4038407e0c8) c3aZ))
 (c3aU 0x7108645854664750651448753953673212320a98765342103d7305530eca684207aa60626d9d4c9040fac8144db3a992009f4901b9a675243013e7184f350ca428607ca209e6a194c9004f8c40bc534a90a181f0842a8b675134203dea0556f0ca48620754a0a5ee194d0840f70c14bdc329a1009ed18198ba6521430354185811420c8294064028807e1a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2ce0c82ec6aa8d008cb2f068a84664241811405209102a409207104c007e009) c3aZ)
 (c3aU 0xae2cca4e0ae402ca8ea2ec4886426861134cea846031de106ea5d9490c063ba40d5cbb292180c0828189b67542301810283809421304c84a106401c007e088) c3aZ)
 (c3aU 0x1501a0dc0d601cd51d8495d9590c49084c26a1d948c501db481454bb29900a3a6901a978653241076d10950f2ca46208e9a206a61d950c40950c20dcbc329a0813664819b8765430126cc603821410c40a8858434007e0e7) (c3aN (c3aN c3aZ
 (c3aU 0x4575064765028173465568371263324109a786543012c0ca85809405203140c2091064058207e029) c3aZ)
 (c3aU 0xb0ecd0ea2e0a906ca8c8ae8c6482664421512eca286056c2406a25d944d00a0f420d3cc32891a0579650a7986541230b32c83750eca648036bd806e61d94c500a71220d5bcb289201d66281b9786534120820483805441120a4091060838407e108) c3aZ)))
 (c3aU 0x29c02b1322c0bb9c2492ab21c13ab21098854c33aa0819161842a98675410232c3083714cea860425c1422e299d5004c8b7a815c533aa009196f501a98765432102d26a1530eca86240594d0aa61d950c408b29a0c54b3aa01909433048a967541032274605152cea820464e8c066e19d4c4108951214dc33a9881212a241b8a76540132186305714eca8024630c606a259d50c084890a4544b3aa081911c142a8967541023238283821511240c4098807e246) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xbb03b0932b392acc21bc1a329a12189054c3b2a09185df4c8a9876543210bc0985803411205088c20a4068254007e049) c3aZ)
 (c3aU 0x380b1823390293b241aa1ac1abb2a118890544b3a90a01ce8901a79685314029cf083712eca68403379206e259d4d08061e220d4db3a81209cc930197a86514320912303805411120c40a085842c007e0c8) c3aZ)
 (c3aU 0xa8ce81064a0a2ea48c4caec8a6246c62152f0ca64820d36212a5e194c8501a6c415c4bb2a11883bb504b8976542130776a05712eca84206ee9406e5e19508c41dca425cbc32a10983b9482b9786542103770903730eca84620a25112e61d95084c144a2155c3b299208399304ab876532140732605841483220c1054039007e187) (c3aN (c3aN c3aZ
 (c3aU 0x326205436157536245564113420a9687531420be8485809421241182c40aa091070807e029) c3aZ)
 (c3aU 0x5072864062557371665285433141243097a86532140b0b2052f50ca64209612405e62995084c2c0c413c54b29a108418842ba876543210b06c05809440a4098268852031007e0a8) c3aZ))
 (c3aU 0x14185c061d91591d9d51cd4a2a0d0a4c908c42a61d950c84171e2154c3b2a19082e2c41a98765421305c3805530eca86204b83006a619d50c8416ec2154c33aa1900adb841a98765432105ae991530eca86420b49312a61d950c84169a6153c4b2918a02cb482a98675124304a4885530cea248068d51066a19d4d0840dc12144db3a891a01e7142a98765412303ac185409211140c20a4070207e1e7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xcac0ae20c8aeac8e86aea68826464421841409203084c10a2054039007e009) c3aZ)
 (c3aU 0x1030b80ab131b3c22ba98aba229990a054c3b2a1900d24982a9876543210a49303530eca842614ce40aa61d950840e99c80cd3c32a091852b8829a786541203a5710334d0ea824614a180a69a1d50480e94300c3d4b2a091842318287a965412038463038094110c0a2099068854007e148) c3aZ)
 (c3aU 0x141c58421d8d15c19d16158960c88d090c42a61d95084c21ce00d4c3b2a0990434544b8a76541203870a03211109084c2094064058207e068) (c3aN (c3aN c3aZ
 (c3aU 0x1d819d01195905589914c4950c84c269e19508c42f9c20d3c4b29908260148189a76532104c0c603841405209110c20a9058834007e069) c3aZ)
 (c3aU 0x195019cd6419515d861499d208c4c9084c2a61d950c482e0aa454c3b2a09905c054497a86541203adca03841411205108c2058234007e068) c3aZ))))
 (c3aU 0x5387263657695388542064712785441213089a765304211d7209134eca602843aa40a269d94c049075480cd43b2a10818e98c29a8765421301d318330f4ca680423a222261e994c410873c414c3d32988120e7881a87695324101cd08952cf0a8246039610aa59e150480c72c20bcd432a08190e430279a865410231c8602d52f0a8206438c909aa5e150408c71920bb4d42a08190850c2769a854102310a183841420d08a9034007e226) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x23176155760146524563564423310a9786543021baf8032051090c0c20a8891064058207e029) c3aZ)
 (c3aU 0x6eac408aec0c86e8e6cacea682a462418095052410a0c40a8291007e008) c3aZ)
 (c3aU 0x50487627046190654386546458735213322108ba76543210685889174eca86402d8710aa61d950c841c1e0154c3b2a1900b82c0198a76543210703205512eca286406ce10a269d948d0419e3284c5bb292180b5a642ba876534210700c05750eca68402dfd806e5e19508c411ea213dc53291a0837e282ab796534120364485441120a4091060838207e1a7) (c3aN (c3aN c3aZ
 (c3aU 0x620236365625147364413515420ab786523401beac038094113030a0a8494064058807e029) c3aZ)
 (c3aU 0x1626130623634652145645352410a9876543210ac3809530eca8624158700aa61d950c40ab0600cdc3b2a19085262449b876543120a4c485421241190c10aa094070207e0a8) c3aZ))
 (c3aU 0x10756487083566378465759813654323421209b8675342014f9905370cea684029ef2066e19d4d08053d62154c3b2a1908279c02a98765432014f1803530eca486208ea20aa61d9490c0511c40d4c33a921881ae842b8976542310474905712eca8460288d206e259d508c40d722145d3b2921881ac2829ab76542310358305421240c40a1068218807e1a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x48c4ae28a0a6d0c4886ec26a682414092111050c0c20a4098268407e009) c3aZ)
 (c3aU 0x2b9301a311b38ab9b2b1209a12a084d3b42a1809522a01b9786543201a36c09811289120b028c064058407e048) c3aZ)
 (c3aU 0x23b2b1c3aa23392b21ba298c3290b989090054c3b2a1900bc4c42a9876543210789883530eca82460fd700aa61d950480dfae00d4c33aa10983ee842a98675421037dd083530eca82640fd120aa61d9504c09fa240d4c33aa09903ec442a98675413027d8883441209110c20a4078007e147) (c3aN (c3aN c3aZ
 (c3aU 0x248f0ac08c4ecaea70b06c46a8c24621805403209140c10a2064038207e009) c3aZ)
 (c3aU 0xc04aecaeac40a4e8ca26ce8626886421530eca862416da40aa61d950c48256c215cbc32a10985bd282a8976524130af4305811409140c20a4098868207e088) c3aZ)))
 (c3aU 0x1c1950195d06114dd80e5ca15950e11d88c848429e2594c9040b1c4253c4b2990a0163882a78965321042c710350ed2a6482032e112a1da54c850065c21543b4a990820cb841a89765340211fae09512eca684023f5c0aa25d94d08407eb80d4c3b2a1188130604a9876542130260c05530eca842064c1806a61d94d0840a2aa854c3b29a010944544a9876534201288a85530eca68420511506de6194c9040caa825bcc32990a0195502b798653210432aa034f30ca846202811129e6195084c05022153cc32a10818a04418a9765324102e2609152eca642805c4c0a2a5d94c8410b8980c3cd3299208172184879a65321402e43050f34ca642085c86065a9e14c9040c78a24b53c2990a018f14296a7853210431e28381142124094059007e3e6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xec2aacc02aeeb08270cca68864462841805411108c20a029905402c007e009) c3aZ)
 (c3aU 0xd85c1c5959d0e05952114d1619148c88426299d48c5027fc80d44b3a91820c1e841a89675423108b8d03750eca642813f9806e61d94c810671240cdc3b2900a1c13281ab86750214396a483809441120a4089060438807e0e8) c3aZ)
 (c3aU 0xca8d0ea62ec6ca24ee682aca6482864401512eca46820f11412a25d948c501e2281543cb2992083c8484a8796532140790905883421241110c4078007e087) (c3aN (c3aN c3aZ
 (c3aU 0x181914159214d19cc5d5884914cc842a19e54048d2f7220c534ba881925ee281876a9532104bf61838094052411110a0c40b2069007e069) c3aZ)
 (c3aU 0x1d959c60151c5e10d821d90920d5054cc882de29950c842cf240dbcc328921859f1c2a79b6534102ae0303805483241120c40a0851007e068) c3aZ))
 (c3aU 0x47584657705364045635376763531221209768a5231045270836cf50a64028a4d2062e9d94d040941980cdb3d2918821eb24186ba75320143d6303841509220c10a841c007e0a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc20a6ec6ca8f0ca8e8d0e8686a424421803241105088c4091062038207e009) c3aZ)
 (c3aU 0x2e02b0a4ec04c68c4eb0ec6248a668214f12ca462814e120a2e59d50c4821692144db3a891a0475142a98765423108a4185883409211140c20a4070207e088) c3aZ)
 (c3aU 0x3022ba03c0903a31b2bc32a14231099a890544bb2a1890467c01a8b765042318cca03405209140c208c058231007e048) (c3aN (c3aN c3aZ
 (c3aU 0x4caa48e0c646ec2e8a2ca8668421811441203105088c20a4098268407e00a) c3aZ)
 (c3aU 0x28a3b92c22032c42b1b22a43b1b19099084d3c328a101d9c881a98765143029d108374f0ca6280565d206e61d9508c06a9220cdc3b2a0819589301ab867540132914483805409220c10a4054038407e0c8) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRRLLR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xeacc08aea0290e8ecca6c8a6264864421841403209104a2089054038207e009) c3aZ)
 (c3aU 0xc848ac08ac0c8a8eac6c46e26a624415052210c0c10a8294060807e008) c3aZ)
 (c3aU 0x1ce181189d509a01855209519d0d448c4c229e5948d041a4c42453cb2918a0349882ab8765423106a8c09570eca84260d5180aae1d9508c41a718255c3b2a109834e302ab87654210369e603570eca84620744912ae1d95084c0e892155c3b2a118833c184ab876542130678305821441290a4098251007e167) (c3aN (c3aN c3aZ
 (c3aU 0x7203563262651473641435421509b768521430be8c05841409305090a2098868254007e029) c3aZ)
 (c3aU 0x3715360165426615356445221430a9876543102ab3803411241184c20a8894070207e028) c3aZ))
 (c3aU 0xec2aacf0830a4c08ca68d22e50a6e8646421530eca842608df00aa61d950840d1be00d4c3b2a1890234902a9876543102469203530eca8640274530aa61d950c840e8a60dc34ba918a0236482b869752310446c90370cf2a426808d510ae19e5484c111aa20c534ba89a102272828a69751340244e5034f30ca8426076860a9e61950840ced0c0d4b43aa10981b90c2a9687542103372183441109090c20a4068807e207) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x520231761506145467653643154230b9876534201bd4c03805421211182a088c068454007e029) c3aZ)
 (c3aU 0xc2084ea4ec0ce28ce28b08a4a846266150d2ea428611d520a6a19d4c85021018143d34a909a0452142796a8514230810185821441303088c82a4051007e088) c3aZ)
 (c3aU 0xe0ca8a6108ec0cf024ca870c4aa86e2644821350eca82640cae40a6a1d9504c0995c80d4bc32a10982c9882a9786542103593103530eca84602afd90aa61d9508c415fb20cd343a909a03e86029a6875213047d0c0352d0ea264808ad20aa5a1d44c81115a40dc3b4aa109822a442b8769542103454883350cea24860c00c0a6a19d44900d80180cdb3c291a0824b2429b6785234014964838094110c0a2054039007e207) (c3aN (c3aN c3aZ
 (c3aU 0x1d1599d1418c9d145950c494cd0842a61d950c40af1420cd43b2a0109e0228198a76530214c0a303811441205108c20a4098468807e069) c3aZ)
 (c3aU 0x8e4cc20ca4c4a8ee86acae6a6286421512eca482616e240aa25d949040edc480d4c3b2920984b0842a987652410396108372f0ca284616cca0ae5e1945080ed9940d4c3b2a1098584182a9876542103b08303821409140c40a109886a007e108) c3aZ)))
 (c3aU 0x1a605cd440961d95224224d1cd5911d94d08c482a61d950c084bd4a254c3b2a190097a942a98765432102f5283512eca84620622412a25d95084c0c4481544bb2a1081988901a97865423102a310952f0ca8426054620aa5e1950840ca8c40d4c3b2992080ab844a9876532140157085530eca642082ae106a61d950c840c2aa84d3c329a1081815449a786534120302a8534f0ca68204605506e61d950c840bfa825cc3b2a189017f502b98765431022fea0372f0ca86420531212e5e1950c480a62415cbc32a188114c481b98765423101bc889730eca8426037910ae61d950840c6f220cdc3b29a10810e3049b87653412021c605370eca68204438c06a61d950c840418a254c3b2a1890083142a9876543102106283811420c4059034007e3e6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2c02cacae404c8ca4ea8246a886261883411209140c20a4070218407e009) c3aZ)
 (c3aU 0x230bba32832a313a2c391cc21b1a91188854c3b2a18814f6c01a87965132409eb1034212090c0c04a4091068207e048) c3aZ)
 (c3aU 0x3617868071450526348569417483722453120a987654321074118530f4ca26480f3620aa1e5950c805e6440cc53b29a0902b1842a897654123078ea05530eca86402ed1342a61d948d005db262544bb2992083a64c2b97865213406c090572f0ca42608d05206e619d4c4900faa214dbc32891a0357282879a65132403e4185811421208c4068234007e1a7) (c3aN (c3aN c3aZ
 (c3aU 0xcacb0e2a08ceec868ae8ec6826464421803409241084c10a2054038207e009) c3aZ)
 (c3aU 0x2b3b832a2032c38ac33192c1a390992118854c33aa1180d4f841a7986510423b1a903530cea042873691066a1d94c4812c4980d4c3b29810a577281a986754021399a483811405209140c20a403a007e0c8) c3aZ))
 (c3aU 0xe0c4a0ae8c50ac608ca4d2f028a86e28664214d2f0a82460b7240a9a5e150480d6e480d343caa09182f8842a68795412035f10834d2f0a48602831a0a9a5e1490c4106340dcb43a8a1182f5602b96875142035eac0370d2ea28460bdd20ae1a5d45080d7ba40d434baa19081f7282a86975432013ee5036d12ea86420bbc60ada25d50c805778c0d3b4c2a19082f30c2a76985432015e6183809441110a408a069007e207) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xce20ae840d0e68eac8ca8a6ea86426421403209141084c40a2091038207e009) c3aZ)
 (c3aU 0x293b312b3a882b1b22939a42099a09054c3b2a109853dc02a9876543102a79803530cea8642125210aa619d50c8064fc20c5cbb2a190842a24298a675123408de285409211140c20a4098870207e0c8) c3aZ)
 (c3aU 0x38b2a0318c4bc3b10abaa14c232a19118854c3b2a1900c4ec01a9867543120896709530cea86241124e06a61d9504c82259a454c3b2a09904493418a97654210388c603350eca82407070a066a19d50840e0e120cc53b2a0901c1e18198a6754210383c283441205111088c20a4098407e148) (c3aN (c3aN c3aZ
 (c3aU 0x2e84e24ac4aace8ceac668428618054030c0c10a0898268454032007e00a) c3aZ)
 (c3aU 0x31bb2b8242b1c0309221ab2bc1920a9118854c33aa1180cb3841a9876542130a80711530eca84261504e06a61d95084c2dc1a454c3b2a10985b93418a976542013b44603350eca82047608a06a619d50048e64120cc53b29881259b181a8967540123a2e283811405209140c20a4098807e148) c3aZ))))
 (c3aU 0x191d40dd860421d91a1d4ca60d51d90948c50822a5d9490c4095c82454bb29209812b902ab876534120254c89570eca684204a990aea1d950c84094b025d43b2a1890129602ba876543102250c0374f2ca6842049d212e9e594d048093a415d3c329a10809e444ba78653412013c885730eca86420498d42e61d950c480929a25cc3b2a1908125342ab976542310248609572eca84260490c0aae5d950c40891980d5c33aa1188097244ab86754213012e485356eca468204886126add948c500910c14d5b3a91a080991449ab67523140132285821441182a4051007e2e6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x53276505246527614365164342130a8976502431bb11038114210c0c40a089a068230407e029) c3aZ)
 (c3aU 0x2bc30833a2a3b0341b932a1a2939219890854c3b2a18814d5c01a89765140329a9103712cea846033391062699d50084e60980cc53b29920841518197a685403128222834212090c0c04a4091058807e0c8) c3aZ)
 (c3aU 0x2e80c2b0e4a8e24a724acea8c646c862152f0ca48620e5a212e29d948d041cea825c53b29a0813995018ba76542301740609174eca86240e8cc0a1ee9950c805b08c243dd32a1890342182b8a675243103e6289885421240c1094058207e107) (c3aN (c3aN c3aZ
 (c3aU 0x21809cd5915cc5d189195450d848c225e9950c086fe440d4c3b2989025dc60187a96531204bb43038054092110c0a4099068452007e069) c3aZ)
 (c3aU 0x6557810654547473568673242313210a9876532140a95085350cea84207522106a5da148c41259220c53cb28918253b2819a687531204a1e183821411209140c40b046a007e0a8) c3aZ))
 (c3aU 0x156064551367574360462727182431320a896752341056b20972f0ca86402ab9812ada1d48d041091424bd35a921881c0144876a9524310506189811485120b028c064007e0a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x63610537574263754376524143210a8976543210be12038094111050c0c40a2098270807e029) c3aZ)
 (c3aU 0x2c80d02e6c0a30ec50870a8ae4a4864621350eca628054aa206629d94c50828f3244c53b29892051d6419a8765032149d2c03314eca604293ad406a619d48c05248a20c53cb2990824372819a867532014a1048380542121108894064038407e108) c3aZ)
 (c3aU 0x18205411c561952158c5d5921cd90c8c8842a61d94d004a0ee00d4c3b2a1890418542b8a76543012820a03241105088c2094061058207e068) (c3aN (c3aN c3aZ
 (c3aU 0x610365748784542567546452321310b9876543012c0a903805441283120c08a4061058407e029) c3aZ)
 (c3aU 0x65374576074665176257435124321309a786541320b8110534f0ca8260570a2062a5d95084c285c2154bc32a189058148289b76532140b46605811441208c20a8258834007e0a8) c3aZ)))
 (c3aU 0x30aa832138339aa3391922b9aba1920885c53b29a081169508b8a765324012caa09714eca6408259540ae61a94050c87f2225cc352809a10fe4428ba675431022d2621174cea46802594c122e99d48c104b29814dc532882190fe2849b8a65103421fc505921491240c4038207e146) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x67074566546384717548562153432210a9786543201bcea858092031050c0c4091062058207e029) c3aZ)
 (c3aU 0xa2c210ec80a86eca8d04a72ea84e4864621530cea8260541f006a61d95084c257262544bb2a11884ab4c2a879654210399c903405209141090c20a4068207e088) c3aZ)
 (c3aU 0xdc59951c1920c6018495950e115c95088c42a61d950c481e760154c3b2a18813cec01a98675421303a5085530cea8420674a106a61d950c805669c154c3b2a19082cd381a987654231069e691530eca86402dc4d0aa61d950c841b89a0c5d3b2a19083db3028ba765432017b6603172eca84260ce4a0a2e5d950840d9c940c54bb2a11882282428a976542301450483134eca48260e0860a269d949040dc10c0c4d3b28a11826214289a765142034c4283441209110c20a4098807e267) (c3aN (c3aN c3aZ
 (c3aU 0x1c189584098d5899510dd8d055084c2629d94850c301c80d44bb289201ddd8419a786513402bfe503821405110c40a089846a034007e069) c3aZ)
 (c3aU 0xec0c8e30ca6c8ea4a692ef0a68a8424621530eca824073d2106a61d950c482d5a6254c3b2a09185aa4c1a9876541302b50903512eca648033c5106a5e1950840ec9940d3cc32a1081d9b181a87965421039b8183805441209110c20a4068407e108) c3aZ))
 (c3aU 0xc42a062ce6e846ecca248ac8a64281314eca68420c9e422629d94c904193c824c53b2990a032990298b76543102626a11316eca82604c4d412629d950840d91280db4c3a9a1082a7448b698753241054e889821441182d046a034007e107) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc2e0cae8ac048d0a6ae86e8c846a624218094212050c0c02a4091058807e009) c3aZ)
 (c3aU 0xe2acca2c10ae4b0ec8704eca8646886241512cea2086553a4069e5a1404d0a12420dc4b3a909a049c388b896751324093a703134eca28065530c06ae1d94d040a31140cdc33a810a1c70241b8a76532410852303811421140c08a049a02c007e108) c3aZ)
 (c3aU 0x2b0bc0843b2432282293a91baa191a190b053cc32a1908484c0197a865034218f2a03409211104c408a058234007e048) (c3aN (c3aN c3aZ
 (c3aU 0xc0ca20c8aaec4c8a8e842a664261809441205111082c20a9058834007e00a) c3aZ)
 (c3aU 0x1c1914195159c58d5dc85594dd8884cc8502a61d950c842e6e00d4c33a891a05c9841b9876534120b92903421211140c08a048c078007e068) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRRLL : E19B.Tree :=
  c3aN c3aTRRLLL (c3aU 0x21944dd61080d895d15d84150d86a5895084c2a25d950c84039e22544bb2a1890073c42a89765431020e7883512eca64820117012a25d94c850022e01544bb299082045c018796a50432109d0910f2d4a208641361121e5a9440d0826c2143cb528819204d841b976a54032109c8a172ed4a02864135112e5da9404d0826a215cbb528099204d4418ab765432100e6689156eca862401ccd0a2add950c408399a0c55bb2992080453048ab7653214008a605156eca64208114c066e1a9500c84271284dc35280a1904d2449b86a50134209a485370d4a02648134905e2da9410c84270a43c5b528821904d14478b6a51034209a284f16d4a20648134506a61d94c90403786254c3b2990a006f0c2a98765321040de183441320d10a4007e3e5) c3aTRRLLR

set_option maxRecDepth 100000 in
private def c3aTRRLRL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc2ca902e068caec8306ec8ea48646241441209103084c20a4068219007e009) c3aZ)
 (c3aU 0x4e28ac2ea640ce8a28acce6c6a86421530eca8246129300aa61d950480e52600d4c3b2a10984a1902a987654210394320316f2ca426811b0a0a2de59484c1236140cbd4329892042318297a865312048463034111090c0c40a2099068807e108) c3aZ)
 (c3aU 0x6120481765460653768245718355243310a7896534210652aa14f12ca68042c7d5129e2594d08058faa15bcc3291a082d5504b79865231405aaa056f30ca68204b654069e6194d008599a6253cc329a100b334c2b78965423106289096f12ca84260c5120ade25950c40991a40db4c3a91a08205444b698752314040a8854d2f0a84620a205129a5e15084c1440a153b4c2a11882aa0c4a7698542130554185811483241120c4071007e227) (c3aN (c3aN c3aZ
 (c3aU 0x6057284625841767245461435233109a876502341bd12038114210c0c40aa090860458207e029) c3aZ)
 (c3aU 0xac0cea2e8cac8ae6b04729084e84266421530eca80247516406a61d9504c824aa6454c3b2a18904984c1a8796543102ab090372cf0a806433d910669e194c0852aa940d3cc3298902473181a86975421038ce1838054111090c0c20a4068407e108) c3aZ))
 (c3aU 0x8ceaca80a8e4d130e26acc8e4aec62646421530eca8264087b00aa25d950c8410ec8154c33aa1180a1c901a986754230142e705530eca8462082cd22a61d9508c05021a145cbb28a1181fc3028b9765142033ee60314d2ea426807a4a0a699e14d0840ee9214c53b2a091820e18298a675421303dc2854091110c0c40a2098207e187) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xcae02ca06eb08caca4904ec4268864218034051090c0c10a4062039007e009) c3aZ)
 (c3aU 0x65720456762565412574547143321308a976541320a2b205152eca8260543a406a1e59508c0686440d4bc3292180c194818b97653120490a603841411088c20a9058434007e0a8) c3aZ)
 (c3aU 0xe0ca6caa8d230e070e8d0ac652ea488426421512eca82460f3a20aa25d950480de7440d44b3aa09183ce842a896754120379d083530cea86420ef0e12a619d50c805de9c154c33aa19083bd381a9876543210778689530eca86402ef4d0aa61d950c841de9a0c5d3b2989203e43028ba765312047c8603730eca84260e10a0ae61d950840dc2140dcc33aa1098384242b9867542103708483512eca48260d1060aa25d949040da20c0d44b3a92098344142a8967524103688283809411240c40a2099007e287) (c3aN (c3aN c3aZ
 (c3aU 0x166015756061572437436342524310ba786504321c04903821411283140c40a0460858407e029) c3aZ)
 (c3aU 0xb012ba3402b2312b3a1ba3199228988544bb291a085b4502b7986543210af4905821485241108c4061038207e048) c3aZ)))
 (c3aU 0xb0ec0f026acc04a30e6290f2ca872eca8462841314eca864204ce412629d950c48099c814d3c32a190817a5489a7865340212f2a8934f0ca684025e550ae61d94d0840b9a825cc3b29a090173502b98765341022e2a0372f0ca68420525212e5e194d0480a4a415d43b2921880a7444ba87652413014e88552f0ca684205e8d42a5e1950c084bc9a254bc32a19009793429b8765432102e6609370eca862405ccc0a6e1d950c408b8980cdbc32a19081492849b786543120292505570eca8462029c912ae1d95084c05392154c3b2a190807e144a98765431200fc285821411182c4034007e306) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x16610563564276317475524343210a9876543210bc3203805441109090c20a4098268407e029) c3aZ)
 (c3aU 0x8764764580681426424753543713232510ba8765423109dec03805421108a108c064038207e028) c3aZ)
 (c3aU 0x195d591441cda021d059a56091d094c508c8c2a61d9504c81e2a4154c3b2a19083c43c0a98765432015a2705530eca86420b40e06a61d9508c41a89a454c3b2a1900b743428ba76543210782605174eca86402efcc06629d950c841c31624c53b299200b8a2c27b8965231406aa504f712ca68402ce0a062e5d9504c80da9214d43b291a0834d1d09a8765234016de385136eca46280d7860a26dd949040da00c0c4dbb2899201e0142a8976541230358185883441209110c20a4007e267) (c3aN (c3aN c3aZ
 (c3aU 0x1819c415911cd9d0d5d5090944cc842a1da5408c52f8220c534ba881925e22817869a523104be41838114092051410a0c40b2069007e069) c3aZ)
 (c3aU 0x19215c1d46158821198d1d6149ccc850c842a61d950c842c7620d4c3b2a190858dc01a78965041329a108370f2ca8260534d106e1e594108c6b4140d3c4b2a0190d76181a879654321096e183421241108c40a1090468407e0e8) c3aZ))
 (c3aU 0x25941950d658a101cd958a15e45d0e0d0844825da2950c841774214bb452a1900aed841a76985321403a89054f12ca64820bb0b229e25950c8417496253c4b2992082e82c2a968753214052850512cf4a264809c890aa1e5948d041760e8543cb29a1082e91c4a87965234105d03854d30ea46280a5060a1a5e94c4901390a143b4d2990a02570c28769a532104470183809421211140e028c007e1e7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x65650567362851773458674214343120a9876543210bc0683803411205088c20a4098454007e029) c3aZ)
 (c3aU 0x2b183c32a300b942131ba29ab20a1912884c53b2a189052f6449a87653021499ac038054112090c092064038207e048) c3aZ)
 (c3aU 0x3ab23022ba8093c31abb2132a18991920854bc3288219412881a9768510342825083750eca86421111806e25d950c84221a80cdc3b2918824112819b86752301482248384141122090888464039007e0c8) (c3aN (c3aN c3aZ
 (c3aU 0xec0caea2ca4cec48eaeca826824482618094212050c0c02a4091078007e009) c3aZ)
 (c3aU 0xca60b08ec0ca8ce30468ee9046268442a1530eca8420746610669e195084c2e12a44d3c32a10985c0541a8976542103b30a034f12ca62409609206a25d950480e1da20c4d3b29890259330197a865321048b4283809441205110c2058434007e108) c3aZ))))
 (c3aU 0x61582741956572460653754781364342310a78965342102178114f12ca6482042f0129e25950840c85600c54bb2a11808fe6488a9765432011fcc89730eca68420391822e61d94c9040723025cc3b2a10980ed6028a9765432011e4aa1152eca846023a55222a5d950c80474aa25bcc329a1080be508b798653241017ca096f30ca642802fd40ae25d94d080442a245c4bb299200885444b897653210410c88336d0ea684022b89226da1d4c900457122345bca9a0090e014868b795304121c028942124118494070207e2a6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x309018ba8a3bab29b3b122921b21885c533aa10985db501b7968542130bae883809503221084c1094064038807e049) c3aZ)
 (c3aU 0x833a03ab08319243b2b92b24c1929a1890544b3a90a01cc7901a796850143298b0836f30ca860252e9206e259d4d00861da20d4db3a809924c630197a8651432091c303805411120c40a085882c007e0c8) c3aZ)
 (c3aU 0xc2a028ce4ca8d02472c4aeea864866a21314eca46820e2a412629d94d0409c3480dc3cb2a19083964849ba76524301716609374eca68240e40c0a2e9d950c805ad0c24d5bb29a09033c182a89765432103b2289885441120c10a4058207e107) (c3aN (c3aN c3aZ
 (c3aU 0xa8320bc204398bb129b22b9132a19908453cb281209df664489a76501234beec858114032051090a0a4054038207e049) c3aZ)
 (c3aU 0xca0ea6d046ceb02ca8ae4c90e628648421152eca860254da206629d9504c8296b244c53b2a091852e6419a876542013aa6c03314eca80247539406a5da14c409217220c53cb2988124a82819a7685310249bc4838054092110c094062038807e108) c3aZ))
 (c3aU 0xac0cb0e28e2ca900ca86f084a6d3046428461530eca84602ab990aa61d9508c4156b20cdb3c2909a02ac6029b678521403556c03350eca64820aa93226a19d490c0554a615cb43a899201c9482b876954213048e88570ed2a842068b5106a5a1d50c841529a254b43aa1180a9d3429b86751234042660536cf0a4682091890a6d9e148d00516120cbd342a09181ad142796a85321403581858094113030c0a2054007e207) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x624c0a480ca2ace64e2c8ac4828661809411283140d02a208c060407e009) c3aZ)
 (c3aU 0x2c024ec70c4a0ace86eaa8eca846862172cf0a462814a580ae59e14d040a94300cd43b2921885245509a876534201a36a85730cea4268124d40ae1da54c8502182215c3b4a9908243144197a6852314080e2858094213030c094061058807e108) c3aZ)
 (c3aU 0x8b0e2ce28cb0ceaa8c10ec8a8e64462641370cea84620feb206a619d50c841fce00b3c5ca892183f8881a87b95213407f09032410a0c4089068250430807e088) (c3aN (c3aN c3aZ
 (c3aU 0x4cc4c8ae0c2a6ae4c8a6a26868241811441209104c20a4098269007e009) c3aZ)
 (c3aU 0x20674031706255467654435653142130a9876542130b81105841409210c20a8458234007e028) c3aZ)))
 (c3aU 0x608450458376983154677265475346872123210a87965423102dd10950f2ca842605ba20aa5da1508c4082c2254bb42a1098105842a89765340211cee09512eca6840239dc0aa25d94d00849db22544bb29a10093b642a9786532410336c0952f0ca6428066d80aa61d950840cca300dbcc329920811e504b798653214023ca054f30ca846203691129e6195084c06d221454bb2992081803048a97653214030060512f4ca468205f8a1225e9948c500bf1414d33c291a081982449a67852314033048581142124094038207e2a6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x10b38bb1280ab3b2a3aa2a1a119884d43b2990a05e5a01a9786532140bc91038092110c0c40a8292060458807e049) c3aZ)
 (c3aU 0x30b2a41b8392431b2a41a2c1bb29920908544bb2a0819504c01a98765321049a8903530cea824073491062a5d94c841224180cd43b2a0901d002819a8675412039c24834052091110c0c40a2038407e0c8) c3aZ)
 (c3aU 0x839920ba81321ac1ac323bc29332a190854c3b2a1810bda8c4a98765432017b5185530eca86420f6a3066a1d94d08418ec424d43b29a09031d8829a87653410263b103530cea86420c76112a619d50c4818ec2154c33aa188131d841a97685243105b288952ed0a48260b6510aa5da149040d6ca20cd3c32a11882d92849a7865421305b250534f0ca84206b64a06a5a1d4c90416006254b43a990a02c00c2a9687532104580183811421240c40b2069007e247) (c3aN (c3aN c3aZ
 (c3aU 0x189cd941499949185d4d0514d084c29e6194c508301480d44bb298a015d38419a786531402c00503841405110c20a0898469034007e069) c3aZ)
 (c3aU 0x4282313c183123128b2baa3989a12898545bb2992085a3502b9876534102ade903841421209184c1068234007e048) c3aZ))
 (c3aU 0xad0e60a8cec6a8a6c08c4e3086a2484621530eca86240c823129e25948d0058e4424bc5329900a31e881a976853241062d08952ed0a64280c6a10aa5e1948d0418ab024d33c291a082be244976a8532410408189821411240a8294070407e107) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x671655061702678175434376243534120a9876543210bb66838034052090c0c20a4098451007e029) c3aZ)
 (c3aU 0xe4c02c8d0e4808a6ea6e4c8aa62846214cf12a4286152610aa5da14c850256b014d433a918a050e3028796a523140898285821409241110b088c058207e088) c3aZ)
 (c3aU 0xa3004ae04caec28a2ececa486426860f34d0a284611de10aa2d9d4c50823aa8155bc32a1890452282a9b865421307f4185821411302c8294064028807e088) (c3aN (c3aN c3aZ
 (c3aU 0x4ece42c0c68ca8e6ea6a288a24618034052090c0c10a2098468254007e00a) c3aZ)
 (c3aU 0xe4acc0e2aa0ec886ceea84ca8682664421805411140c20a4048838207e008) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRRLRR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x1b8313a80b2933b2a39920922a19885c533a8a1905d6501b7968514320ba6883841503211088c209046403a007e049) c3aZ)
 (c3aU 0x3765408754632467817536683515422310a9867540132967803512cea86241284e12a619d5084c24b9c0d4c3b2a19084ae3418a97654210391e603350eca824071eca066a19d50840e53920cc53b2a1081c5f18198a675421038e6283411205141088c20a4098407e128) c3aZ)
 (c3aU 0x20eca0af08c0ed0a28ca68d049064e4866421530eca68402ddb10aa61d94d0841bb620d4c3b2a1098375c02a98765421036eb803530cea84260c0a10aa619d50840d81420dbc4b2918a034a482b7896523104694903530cea2486094d10aa619d44900d29a20c5d3b2a18903683028ba765431026d0602f512ca68240d60a09ea2594d0409ac140cdc33aa18902492429b867543102492483409211140c20a4038807e207) (c3aN (c3aN c3aZ
 (c3aU 0x650678147563043683478534341522120a9876541302be4a89803441211109084c2058234007e029) c3aZ)
 (c3aU 0x6505744573678651835562412342310a6789541230abd0852cf14a8420757e106a5da1448d0251b014d433a918a052e3028796a523140928285811409221140b028c05a007e0a8) c3aZ))
 (c3aU 0x32ba2038b2c38428b240ba9ac332a1990919044db3a99208269902b9a675243103e6c85750eca824609a180aea1d950480d33b00d45b3a89a10266502a8b675134024caa03752cea8462099110aade19490c412f14155c33a921881b1242a8b7653421036430581142118294064028807e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x48ca0e4aac84e28cec682c6a864218114051090c0c40a2098468207e009) c3aZ)
 (c3aU 0x338321abc32a4009baaba19bb289a111084d43b2a099050e54898a76540123984a0380541124108894062058207e048) c3aZ)
 (c3aU 0x1951cc215819449e151d9d14e1cd084c90842a1e59490c41ce44154b43a9a10826e842b98765413206dca05730cea8426097510a6e1d944c901ef1815d3c32918a03df2829a6785413207d2485809421240c4091038207e0e7) (c3aN (c3aN c3aZ
 (c3aU 0x645751625037456474533214621309a876502431c11403811241120c40a0498269050807e029) c3aZ)
 (c3aU 0x328232bc32ba2838b14321c399291a0899055c3b2992085bd342ab976532140b74603805409221182c10a4054007e048) c3aZ)))
 (c3aU 0xc0a4e10e2ca6cf0aa6530e92e864b048c862421530eca8462058e212a61d95084c0b1c4154c3b2a1081963881a98675423102c7089530cea8426058e10aa619d50840cb1c20d4c3b2a1908147590a987653421028cb09530eca6824051960aa61d94d0408a32c0d4c33aa1908147550a986753421028ca89530cea6824051950aa619d4d0408a32a0dc4bb29920818d504b897653214031aa05712eca64208635406a61d9508c409424254c3b2a1098128482a9876542103250903530cea846204a1112a619d5084c09422154c33aa10819284419a876523410314609350eca46280628c0a6a1d948c410c5180cc53b29920817718498a765321402ee305314eca642085dc6066299d4c9040bb8a24c533a990a017714298a675321042ee283811421240c4059007e406) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x8c602ce08caf10e6ca8ea6ca24684421803405209140a408a051038207e009) c3aZ)
 (c3aU 0x30829bb3b2a23411ca91b3c239a1a9108854c3b2a1900cfb901b86975103249e090370cf2a260493c1106a61d950840e22980d3cc32990824e1181a79685312049c2283805441111088c20a4058407e0c8) c3aZ)
 (c3aU 0xcaeca90c0e8b06a106252e68d08a466482241530eca86420f45542a61d950c805e82a15cc3b2a09903cf502b987654320179ca03730cea8426075110ae61d950c841721c25cc3b2992082e5382b98765423106a8691730eca86420de8d12e61d94c9041bd9a14dc3b2899203633029b87651320468860374f0ca46280f0ca0a699e1504c81461215c4bb292098381182b89765142304c2285809421241182c4091007e207) (c3aN (c3aN c3aZ
 (c3aU 0x243206435617462645613554120a9876543102bea4838094112a1140c20a4098470807e029) c3aZ)
 (c3aU 0x2c0b81b0bc312822b0ab3aa3219120985cc3b290a01d9ac01ba786512430b32c05441211184a4090868252007e048) c3aZ))
 (c3aU 0x7053605467783250645236841975641423210a69785142305bf2054d0f2a28460c2e10a9a5e1508c05033415cb43aa0918305602b869754123061290570d2ea86402c19206a1a5d4d0840fe1415b44ba9a1082fa182a7698543210602185809441120a4089068207e127) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x8c0ca0ad0e82ac4ce6886e4246a684218094212050c0c02a4091038207e009) c3aZ)
 (c3aU 0x2313b28311b123abaa42b898a9a190854bc3291a08543942a8976524130a83205530cea6824126a10aa619d4d040a52420d4bb429920850a242a9867532410864285821409140c40a1098870207e0c8) c3aZ)
 (c3aU 0x1405d9811e0595012145d8d59d4cd08c8842a61d94d08062f600cd3c32a1900c5da019a78653412082ea836f50ca84027165406a5e1940c90629a20c3d5b2a1009c5018167b895231047f8283205141088c4092061058407e0e8) (c3aN (c3aN c3aZ
 (c3aU 0x642cc4a04a8ac8ac6ac288642618052031090c0c20a4098268451007e00a) c3aZ)
 (c3aU 0x6404a808e62ca4ac8c8a6ca822641530cea84621509112a619d5084c2a12214d43b2921885422849a876524130a84505811421241182c40b2069007e088) c3aZ))))
 (c3aU 0x1d45921921d9d150de54682144a50a1d88c4c82ea1d950c840a9ce05d43b2a18108fb984ba8765432011f7305750eca864203ea606e9e194d0084994a25d3c329a10093294289a765423102a5209134eca8426054a40a269d950c408a8c80d5c3b2a18109328c4ab87654320126518530f4ca4862054a21261e994904c0a94414c3d329a081151881a987654321015b089530eca862402b610aea1d9508c40a5a825d43b2a109814b502ab78652431029650956f0ca4826052ca0ae5e194d0840a00e84dc3b2a19081401c8a9876543021270389530eca864024e070aea61950c8408b0c25d4c32a1890116182ba98654310221a303530eca86420208512a61d950c480410a14d3c329a1080820c49a786534120104185811420c8294064007e3e6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe0a28460c2ac90e428eae6cac648a2641821211140c04a4099050848207e009) c3aZ)
 (c3aU 0x2ba343840b19b2b823aac3232a1918a109053c4b2a18904dcc01a879653042196e903409241104c40a2068219007e048) c3aZ)
 (c3aU 0x1059e1941909e0d896148d19cd494c50426a1d9508c41b7c425d43b29a10838a4849ba76534201758609374eca68240eacc0a2e9d9508c05b814245d3b2a189034e2828ba67542301598489885441220c10a4038207e0e7) (c3aN (c3aN c3aZ
 (c3aU 0x18899591d85d594e08dd144d0d0482a619d50c40af0c20d4c33aa1009dd6241a8967542013bc6283809441205110c20a4098470807e069) c3aZ)
 (c3aU 0x2b233c08819343843b2b2a42ba11218a99054bc32a1908575541b8a76541032ae8a036f30ca840270d9106e61d948c502b99a45cc3b2918a0572342b9876523140ae2683734eca084635c0c0661e995084c2b2140d4c3b2a1098450241b89765142308fc283805441221188c0891034007e148) c3aZ))
 (c3aU 0x4d5095c19d145589cd951c6609890c4c261da950c08552c214c3b52a1081a9d841b786a54320154a8896f0d4a84026a75106a61d950c841609a454c3b2a19082bc341b98765230144f460312cf4a6804271890a259e94d0408e2920db4bd29a1009c6144b697a53401238a283811509240c40b041a007e167) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xca06ecaec28b0b0670aace8264884421805403209140a209104c038207e009) c3aZ)
 (c3aU 0x26730465726465415746537154321308a976541320a57205152eca826054be406a1e5950840e98c40d4bc328a1814324819a8765214038606038094110c0c40a9058432007e0a8) c3aZ)
 (c3aU 0x3022c28438902329c323b2a132b9099a090544bb2a190842fc01a7b86504231842a03441209104c208c058231007e048) (c3aN (c3aN c3aZ
 (c3aU 0xc2a8ed00c86ecaec85046ea4a8626421809403205140c40a2061038207e009) c3aZ)
 (c3aU 0x40eca0b060a4ece2ae8cc6a826884261530eca8642170e20aa61d950c806e1c40c54bb2a09185158428a976541203a2b08352f0ca826415a920aa5e19504c0ab5240c4dbb2990a05bc30289b76532104b78603841411208c20a9058834007e108) c3aZ)))
 (c3aU 0x27865443876548367542653178865421132100a98675430212b3909530cea8640256720aa619d50c840ace40d4c3b2a1810959c44a98765432012b3885530eca86420567106a61d950c840d4e0254c3b2a18901a9c02a9876543102353803512eca4862068a212a25d94904c0d1441544bb2920819a2881a8967524310345089512cea4826068a10aa259d49040cd1420dcc3b2a11881a2484b9876542130344905730eca84206689206e619d508c40d12225cc33aa10981a2442b9867542103344883421240c40a1078007e2a6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x617564075810465386176457435231220a9786534102baa589809241105082c10a8494062007e029) c3aZ)
 (c3aU 0xce284cb084ec02caca830af26a4286610f4d2a6840300a106e9da54d08420122155c34aa190840224278b69543201804283811441304d02a4062018807e088) c3aZ)
 (c3aU 0x1d89581d4ca0119495d19451518d0c448c2a5e19508c41d1c4254bc32a10983a3882b9876542310762a09730eca84260ec540ae9e19508c41d4a425d3c32a10983a9482ba78654310277490374f0ca86402a29112e9e1950c0854522155c3b2a1908349304ab876543120692605811421282c4059034007e167) (c3aN (c3aN c3aZ
 (c3aU 0xa4ce2cc4a064ee8ae8c66828a4261821205140c40a0898468251007e009) c3aZ)
 (c3aU 0x7364610356685277534564352143210a9876541320b55205530eca864036ae406a61d95084c2254215cbc32a10985a3282a8976514320b34305809441110c20a4098268807e0a8) c3aZ))
 (c3aU 0xc2840b013c22bb11b293c3b2891a218854c3b2a11882e2904a98765421305c520572f0ca48620b89212e5e194904c1712414dc3b2a19082b42449b876543120568485370eca684207a85126e1d94d0480f50a155bc32a19081ea0c4ab7865431203d4185883411140c20a4070207e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xcc06f00ca84630cf0e6ae8ac26a844821805441203111088c20a4058207e009) c3aZ)
 (c3aU 0x504670457207816465456733254132362109a867513240aa5403809241120c108c060438207e028) c3aZ)
 (c3aU 0x1b3830ac00b2a2138b4339ac2ba212891985d43b2918a048d601b8a76523140918a038094112411829208c060407e048) (c3aN (c3aN c3aZ
 (c3aU 0xc0c2a0ac84c6ac68ac84a26642818094052111030c0c2099068834007e00a) c3aZ)
 (c3aU 0xc2eea404ac2ca0ac2ca4648286861441303084c82a4092050829007e009) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRRLR : E19B.Tree :=
  c3aN c3aTRRLRL (c3aU 0x10ea68ced02a88a6d0ae68c0f2470c8a44246214ed30a864202870129da6150c48050e0153b4c2a18810a0c01a697852431013f2094d2f0a4826027e40a9a1e5490c404f4225343ca9209809e842a6879543021110d094d0f2a86402221a0ae5e1950c8404eb025cbc32a189009d602b879654321013890970f2ca8624027120ae1a5d50c4084da40c5b53a9920807e2848b6a75321400fc5054d72ea468202686129ae5d48c5004d0c153b4c2a19080990c4a7698543120132185421140a108c068207e286) c3aTRRLRR

set_option maxRecDepth 100000 in
private def c3aTRRL : E19B.Tree :=
  c3aN c3aTRRLL (c3aU 0xb00c8e40a90ec2e8d2650b3086e4c730a64e62421512eca6842016a422a25d94c90402d482544bb2990a005a902a89765321040b520350f2ca6842018a222a1e594c904031442543cb2990a0062882a87965321040c510350ed2a6842018a122a1da54c904031422543b4a990a0062842a87695321040c5083730eca864200e1a22e61d9508c401c3425cc3b2a1098038682b9876542103070d03730cea864200e1922e619d508c401c3225cc33aa1098038642b9867542103070c83730eca68420191822e61d94c9040323025cc3b2990a0064602b98765321040c8c036f12ca684200d1222de2594c90401a2425bc4b2990a0034482b78965321040689036f0d2a684200d1122de1a54c90401a2225bc34a990a0034442b7869532104068883570eca68420154c22ae1d94c90402a98255c3b2990a0055302ab8765321040aa603530eca86420178a22a61d9508c402f14254c3b2a109805e282a98765421030bc503530cea86420178922a619d508c402f12254c33aa109805e242a98675421030bc483821440a403a007e585) c3aTRRLR

set_option maxRecDepth 100000 in
private def c3aTRRRLL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc028e06ec2caad090e28a8eca46842641821405208c40a106a05021c007e009) c3aZ)
 (c3aU 0x382133282b11a312b8bab21b09aa190854c3b291a00c9aa01a897652340192d2038111210c0c40a0898268407e048) (c3aN c3aZ
 (c3aU 0x6c2cca0ec8c4aea86a428846621805403241108c20a8894061058407e00a) c3aZ))
 (c3aU 0x61076418357367635448625938a125423210a976852314066d08552ed0a46208cda106a61d9490c4198aa454c3b291a0832f542a987652340165ea83512eca26480b8140aa25d944c81170280d4bc32a11883284d0a978652431063a99152f0ca46820c6d30aa5e1948d0058da60d43cb2990a02ce482a879653210459c90352ed0a64280c1110aa5da14c841182220cd3b42990a021b2429a768532104436483314cea26480b1050a6299d44c811620a0cc353a990a02950c2986a753210452a183809411221140c4070807e2a7) (c3aN (c3aN c3aZ
 (c3aU 0x8c0c24ceacea88a6f12ce6aa64286421803405209140c10a208c068207e009) c3aZ)
 (c3aU 0x32b022c2834093a39b22b9942a0a11990854c3b2a0901d56901a9687524013aa090372cf0a86403369106a619d50480e48180cd3c32990825532819a768531204aa44838094051110c0c20a4038407e0c8) c3aZ))
 (c3aU 0x48e2d0ac20ae6cd04eac68290aa686421530cea84620833012a619d5084c10660154c33a9218820ba04a9867524130417405530cea4820682a806a259d490c4104c82544b3a92098209902a896752410341120370ed4a46820790912e1da948c500f21215b43ca92188207144b687952413040e2851410a0c40a1098272007e187) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe02b00ac26c4cea830cec6ea4868642a1409205120c10a028c06a054007e009) c3aZ)
 (c3aU 0x12bb03a2ab930a33bb2a3228a199098454bb2a1180d0b901a8796541230a21105811441088c20a8458234007e048) c3aZ)
 (c3aU 0x288143b00b2ac10311bbb2a2ba19a210985d43b2a1810b22984ba876543201645305750eca86420c8a6066a1d950c841dac824d43b2a18903b59029a87654310276b20352f0ca68420ed6212a5e194d0481dac4154bc329a0813b5881a9876543210551089530eca86240aa210aa61d950c40954420dd43b2a19083d7604ba8765431207aec05750eca86204f5d806ea61950c8419f8c25d4c32a189033f182ba98654310267e303821410a409906a054007e247) (c3aN (c3aN c3aZ
 (c3aU 0x8cee0ca80d02eecca8706a4e2a6464821841403205108c10a2064039007e009) c3aZ)
 (c3aU 0xb823b11c023b312b92b1c2a29218988544bb29a0905b2502a8976534102b66a036f30ca4268166520ade6194c9006bca40dc4bb2891a045c4429a876542310b20505809483241110c4062038807e0c8) c3aZ)))
 (c3aU 0x30982130230ac193b2b43aa0a9943a9218854bb4298210908844a976853024121108552ed0a60428422106de6194c1084842425bcc3298120908482b7986530214210903730cea6482055cc12e619d4c8500ab9815cc33a990821573019a86754032118c489350cea8046231890a6a19d50084c63120dc53b2a01908c6184b8a7654023118c305714eca80426318606a61d94c90405d86254c3b2990a00bb0c2a9876532104176183821511240c40a9007e246) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x260a6ec80ec4ca90ca6e6488a4c24621841403109084c10a2064038207e009) c3aZ)
 (c3aU 0x1d519955a05d0818de1e151914c84cd0482a619d500c8675500d44b3a9892043038898a76523041992603811205140c20a4098248807e068) c3aZ)
 (c3aU 0xdd94185c15199d4d151ce1d149084c842a5e1950c4819944154bc32a1881332881a986753241077d08934ed0a84260eb610a69da150840dd6c20d4bb429a010b8e442a976853401271c883350cea64082ef4c0a6a19d4c8051de980cc533a91820bb914298a67523014772283821411240c40b085a007e167) (c3aN (c3aN c3aZ
 (c3aU 0xc02e80c4aa8cae8c6ce68a86246421809421205141090c40b2068207e009) c3aZ)
 (c3aU 0x63056723802675624716473515424130a8b76512430b16a05730eca284615c520ae61d945080eb9a40dc4bb29a0904404427a896543210ad85058114412091a0c2068234007e0a8) c3aZ))
 (c3aU 0x320830a8131b3a292b213c0b9a129a188543cb29a1082e2884a87965341205c5105730eca86420b41412e61d950c481682814dc3b2a19082922449b876543120524485734eca46802778512e69d948c104ef0a14dbc329a1081bf0c49b78653412037e185883421240c4091070207e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xeac2c0e46c88ecb04aeca68846a26241811421140c40a0860459028207e009) c3aZ)
 (c3aU 0x61042767851357464189728635543213207a986543021a6d103350eca840272a58066a1d950c482969644d43b2a18905332c29a876543120a6058314f2ca620493b4a05ea5a150804e07120c3d4b298812424181876a95310248141838054092110c0a8894062007e128) c3aZ)
 (c3aU 0x30b982c10b80ab123322b39192a2198854c3b298a10441c02b8a67512340880a05714cea468030fd406de9a1508c421a2215c533aa09814354419b7685321408044855032210c0c0891064038807e0c8) (c3aN (c3aN c3aZ
 (c3aU 0x8cca28c4a62cc28a4c6a82a4668401883441211104c20a4090878007e009) c3aZ)
 (c3aU 0x10059c085d995d591a0d64615d0d4c90c482ae1d94c5082de46455c3b2992085bd8c1a9786524301b2d103530eca2860510a1066e1d9450c82c62684dc3b2920985a64c49b876514320b4e98372f0ca62805679206e61d9508c0640220c55bb29810a564181ab8765124308a2183805409220c10a4068454007e168) c3aZ))))
 (c3aU 0x1687525466517835824074658243734213089a76540321201209134eca602843fe40a269d94c04907fc80d4c3b2a10818fe8c2a98765421301fd18312f4ca680423f622225e994c41087e44144bd32988120fc881a876953241019308950ed2a6428032210aa1da54c841064420bcdc32988210c330279b86531024186602d52f0a8206436c909aa5e150408c6d920b3cd42a08190880c2679a8541023110183821440d08a9034007e226) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xae2c20a6e0eca8aecae4e864868c46218054092209028c061054038807e009) c3aZ)
 (c3aU 0x32a3c203b2c2a380aba3a9b23b189911890544b3a80a194c2901a7968502341977083712eca682052d9206e259d50c80609220d4db3a881924c1301a7b8652104382a303841421110c08a045842c007e0c8) c3aZ)
 (c3aU 0x9e0591949d85404d1d9d16114cd5048c269e1948d041c9d024d3c32918a0393a029a78652310472540314f2ca68420e4621229e594d0481c8c414d3c32921882168449a78652413042d085712eca46820e41412e25d948c501c8281544bb291a08342184a8976523140684305821240c409826a051007e167) (c3aN (c3aN c3aZ
 (c3aU 0x9009a1b13122b09ab329a290a05d43b2a19085f8602ba876543201bf2c03821411303088a409906a054007e049) c3aZ)
 (c3aU 0x6557460654653675418734212433210a9876531240ac5085530eca8620557a106a59e144c81252a20c53cb28990253d2818a697531204a58183809411241120c40b046a007e0a8) c3aZ))
 (c3aU 0xe8cb10e06c8aa8e0ca87072a2c68ec264424152d0ea68420a3e60a2a5d95084c14a481543cb2a190829c882a879654320153710336ed0a24860a3180aa61d950c84145a6254c3b2a19082874c2b879652134048090570f2ca428068a1206e1da54c8500da22143cd32990a01b2182786a95321404bc185841409090a2068254007e187) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x922c2ba0b03229b0ba43b131aa1891054bc329a0905d82c4a9786534210bb45858052091030c0c10a8294062007e049) c3aZ)
 (c3aU 0x204e8ae2604708caee8c4a8cca684261152eca2684148240a2a5d944d00a90480d43cb298a10520882a8796531402a4110350f2ca826410fd20aa1e59504c0a1fa40c54bb28a19043f3028a97651430287e603811421088c40aa059034007e108) c3aZ)
 (c3aU 0xca0aed068a6e2c90ce6b30826c8ae482624150ed2a86240fde10aa1da550c409fbc20d4bb42989203f3602a97685312047e6c034f2d0a26480fcd40a9e5a144c811f9a80d3b4c2990a03ef482a76985321047de9038094212111408c078007e107) (c3aN (c3aN c3aZ
 (c3aU 0x58819c588058d9d154dd1148cd5042ea1d95080c703a40dd43b2a01895df441ba976520314bfc303805421291140c10a0864058407e069) c3aZ)
 (c3aU 0x6074305366450316425756432154123089a76513204b7f103809421210a4098468254007e028) c3aZ)))
 (c3aU 0x403a9a3320413ab9a42aa3b1498b432a18918905c3b4a9a0108b3984b87695342011673054d30ea846202e64129a61d5084c05cc814b3d42a1908198884967a85431203311052cf50a8620464220659e2950c8407b4224b3c52a18900f6842a7869534021166d094f0d2a684022cda0ae5a1d508c405cb025cb43aa10980b9602b76a85432103309096ed50a8624066120addaa150c408c8240dbb452a19080f6444b768a5431201ec88556f0ca46820250a12ade1948c5004a1414bdc3291a0809418497b86523140128305811440a406821a007e2c6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xce6aa02ec08ecca8ae868ae824644621805409120a028c061054038407e009) c3aZ)
 (c3aU 0x4673604576547014384563375615232210b8a76532140a06a03809241120c108c060458207e028) c3aZ)
 (c3aU 0xa0ec68aec0ac8c6a6c8f02aed042486421530eca86420f62306a61d948c501934414d43b2a1009b1c8819a86753241064d089530cea48206c72106a5da14d00496b220cd3c32a18812d6281a9687532104576183821411240c40b0868407e107) (c3aN (c3aN c3aZ
 (c3aU 0x5736804176505827654863424122633108ab76543201c01885411241120c08a0294060458207e029) c3aZ)
 (c3aU 0xb032c0ba021b312a0aba1bb1aa11098545bb291a085a5502b9876543102af0903811441209184c2068234007e048) c3aZ))
 (c3aU 0x21d8960dd009d5815d8d950994510c448c1e26995080c58d4413c4d32a1009b1a8817986a524310633088f30d4a46082c62109e61a948c0518c420b4d3c2990a031030269a78532104620602d2f14a64082804909a5e294c805100920b3cd4291820a09182679a8523014412303841421210d08aa01c007e167) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x6cc80cea26b08ceca8ee906a82464241841403209084c10a2098254007e009) c3aZ)
 (c3aU 0x27601745462753603746765453412310a6879512304a8d083811409221140b028c068407e028) c3aZ)
 (c3aU 0x101d881e1855951920d5dd520c984d4c8842a61d94d084239e00d4c3b2a189046854297b865341028c8a032091050c0c4092061058207e068) (c3aN (c3aN c3aZ
 (c3aU 0xe246c0e2484eac2ae6c6a4a28861803421205190c10aa09084c034007e00a) c3aZ)
 (c3aU 0x343881bab3832a31a2a2b9ba3121a8910854c3b280a195019019a786510342a0710374d0ea46281309206e59e14104ca60220d5c33a982094e53019b7685403129c84838214110c0c40a0850439007e0c8) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRRRLR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x8aa0e2406ce90e8aca84caec24668421803441209104a208c051038207e009) c3aZ)
 (c3aU 0x4267615062367582547357451343210a9876542130963805530eca862052c3006a25d95084c2574814d3c329a09045b282a7986541230830305409141090c40a2098868207e0a8) c3aZ)
 (c3aU 0x159c1915521c585d94e021d918e14850cc8826a1d94d0841b15015c53b2a19083625028ab765342106c25853714ca46820d80a0a6e29948d005af940bdc5329a0901ee2429ba765432106c2384f174ca64820d80609e2e994c9005af8c0cc5d32a18901ee1427a9b6532410482185883241110c4092060807e167) (c3aN (c3aN c3aZ
 (c3aU 0x58566487550874146377653413232120a9876543210bd06838034092050c0c40a2098451007e029) c3aZ)
 (c3aU 0x56045645637685175632475123423109768a523104ab9083811409221140b028c058407e028) c3aZ))
 (c3aU 0x3b29aa3b0c32b9023299c9423b2c3a09190854c3b2a1098256c02a98765432014ab803530eca8624094640aa61d950c840e82615c34ba918a0254482b86975231044a690370cf2a4268094910a29a5d44d0811f94153cc32a10981db182a9687541230374185441109090c20a4068207e147) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x4eca0c64ae48ce28c6ca2a68864218114051090c0c20a4098468207e009) c3aZ)
 (c3aU 0x1d581950d9d0a018c9660591d0e0c508494261e995048c28d440c54bb2a118850f2c48a79654012397a503841405209090a8292064007e068) c3aZ)
 (c3aU 0x32c081bb2aa03c1b41ba3293c3a29211890854c3b2a0918377902a98765412036ef203530cea84260c2210aa619d50840d84420dcbc328a118377482b97865142036ee90372d0ea48260c2110ae5a1d49040d84220d5c3b2891a03e0302ab8765123047c060336f0ca42680f80a0a6de19484c11f0140d4c3b2a18903e8242a98765431027d0483809411140c20a4038807e1c7) (c3aN (c3aN c3aZ
 (c3aU 0x3a3383093282c21b2ba419232989219084d43b2a1081e075489a786540312c06a89803411205108c2094064058207e049) c3aZ)
 (c3aU 0x19c1856149989d4d1d649d51890c4d042de25949040ec8240c53cb29a09057528287b96531420b06305885409211140c20a4068207e068) c3aZ)))
 (c3aU 0x870315604562705263786546842383576421310a9867543120275909530cea864204eb20aa61d950c4809d62254c3b2a190813ac42b987653421031d809730eca6824063b00ae61d94d0408c6e00d4c3b292188118884a9876524130231105530cea48620462112a619d4904c08c4215cc3b2a1908124484b9876543120248905730cea86420491112e619d50c480922214dd3b29a10818c3049ba76534120318605174eca846205d0a122e9d95084c0ba14145d33aa11881742448ba675421302e8485441220c10a4038207e2a6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe08c26c0ca2cea890e2aeac6a46824641841221110c04a9090864048207e009) c3aZ)
 (c3aU 0x5606475862534756751469825414233210b86975123049ee903811441105088c20a4068207e028) c3aZ)
 (c3aU 0x176482654872065173546265a93352143089a675430216a3085134cea84206dd2106ea59d50c805a8a225d4b3aa1009b74441ab8675342016a2489570cea48026dd090662d9d4d0085a88a14c5b3a92081b74141a98765431024f4183811441308d04a4062007e127) (c3aN (c3aN c3aZ
 (c3aU 0xca0c8ec08f042b06c86e4ace2a84664218094032111050c0c20a4038207e009) c3aZ)
 (c3aU 0x380b283b2902c1a332a322c1231a19099085bc4b292098569a44a9786512430b29403841221110c0490864038207e048) c3aZ))
 (c3aU 0x2833883439a1c03b12aa3392a323a9a19090854c33aa1890306c02a986754310260d803530cea86240c0a40aa619d50c40981480dcb43aa1890236482b968754310246c90352cf0a48260bd910aa59e149040d7b220cdc3b2a09181fe3029b8765412033fc60314d2ea48260beca0a29a5d49040d7d940c533ca8a1902fd2428a6795143025fa483409141090c20a4038807e1c7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xec20c8ac0e470ce8ea84c8a6a84626421803411241108c40a2088439007e009) c3aZ)
 (c3aU 0x32c3a32b9ab03a12aa309c23091a1908544bb291a00d3d901a986753241094b085811421140c40a0898270407e048) c3aZ)
 (c3aU 0xa02ce0c30e6ea6cb0e6ca90827284648241530eca8264114b106a5e1950c8422ae00d4c33aa1809454841b68975231048a6883409205140c20a4070219007e088) (c3aN (c3aN c3aZ
 (c3aU 0xc4c4cac2eaa48eca8a286862461803441205088c20a4098468251007e00a) c3aZ)
 (c3aU 0x18d9011d8e15cc9a2145950e1450884c2a61d950c842ac9c25d43b299200d8b3019a786523410b16505809411241182c20a8494007e068) c3aZ))))
 (c3aU 0x185495d05a618055d1d21588dd94d08d0c42a61d950c8409be0454c3b2a1188137c04a987654210326b8034f70ca684024b94229ee194c90049728253dc32a109812f502b87a653421024a91170f4ca64820495212e1e994c8500932415bc4b29a100888448b7896532401110889172eca684204c8c222e5d94c904099182453cb2a190812a2888a796542310254509485221140c4038207e1e6) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x338b28823ac0329b141bab92122998a1054bc32a18905de2c4a9786543210bba585805209103090c20a8294064007e049) c3aZ)
 (c3aU 0x823b03b2833c2a0ab11a2bb19211a9a10854c3b2a18814dac01a97865241309b1103730cea6480334d1062699d50084e5f980cdbc32898124262819a8675304128b24834212090c0c04a4091038407e0c8) c3aZ)
 (c3aU 0x15e21c0d518c1e1855d19595090a0d8508c842a5da150c481bec21544bb2990a039c502a879653214071290552ed0a462809b910a2a5d948c501ce181453cb2918a03892829a7685321404dc485821411209140c4038207e0e7) (c3aN (c3aN c3aZ
 (c3aU 0x31b040ba82b232b941c1229ba18a910a054c3b2a18095fb548a9786541302bf4a898034112051090c0c2058234007e049) c3aZ)
 (c3aU 0x1901a0dc5d94cc215a49d5909d155048c84269a1d48c502a3ac44d343a990a0546581a9768524130abaa9152cf0a2486157d512a5da144c902ae2a0d44bb281892557501a8796513024a8a90350ed2a246093d11062a5d94084d259980c3d4b28918253518187a69512304a322838054112211090c0c4058407e168) c3aZ))
 (c3aU 0x1c1854159061d5892194dc6249a14d0d0884c2a5a1d50c80552cc154b43aa19082a59819a87654123058d205350eca82406b1a406a1e595084c164441543cb2a1081ac88819a687521340556c0534d0ea42608aad806a61d950c8416126454c3b2a1900abd4c2a987654321057a98370f2ca4628092520ae1e5948c41124a40dc3b4aa10981c7442b876954210338e8830f34ca642806d860a1e6994c8410db0c0bcb542990a02230c2796a85321044461838094110c0a2068854007e267) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xca8aed00e30caca6a908d06268446421841403205108a109204c038207e009) c3aZ)
 (c3aU 0xc20c42e70c4a082eaea8ca6ca8468621750cea4862149d80aea19d50c80694300d4bb4291a08526588a9867543210a44b05512cea284610a940aa5e194d04824924154bc329a08149c48198a765341208dc3058094112831208c064058807e108) c3aZ)
 (c3aU 0x20ce4108ceaca8c8e306a6eea4ca8664421530eca6820509700669e1950c80612500cd43b29a0904235449a786543120844a83316eca6802508540699e6148104e04a20bc5cb28218940518169b785143027f62832051090c0c2094061058407e108) (c3aN (c3aN c3aZ
 (c3aU 0xaccaec4a0e6aca28a8c6284668421811405209140c20a4098468207e009) c3aZ)
 (c3aU 0x10276063105822757564564353442130879a6542130b8910550f2ca864036fe206a25d9504c0a8ec20cc5bb2899025a55019a786524301af0503811409220c409a068434007e0a8) c3aZ)))
 (c3aU 0x1951c915d85cd19499ce052610d5509ccc4804261e9950c840d34424c3d32a18901a6882987a654310234d10330ed4a8642069611261da950c480d2c214c3b52a18811a5841976a85234103409092ed50a4628068120a5daa148c410d0240bcb542992081a0284796a8532140340504f2d50a64208680a05da6a14c9040cf0c23b4d42990a019e182769a853210433c303821411240e801c007e1e6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x651073648617078564655734423152320b9876520314ba4685805409221190c108c054030207e029) c3aZ)
 (c3aU 0x2b23c32b3a2aa3b180c13cb11a891a190854c3b2a19084ad4c2b96875423019aa903811405141088c20a4068207e048) c3aZ)
 (c3aU 0x6507328026546505174762464534131230ba8765430215b1309750eca86402b6260a2a5d9490c41d3c82454bb2920983a79028a97653410277120312f4ca48620eca21225e994904c1d94414d3c329218828b8449a786524130517085750eca86420f45812ea1d950c481e8b0154c3b292188342184a9876524130684305821440a409826a051007e1a7) (c3aN (c3aN c3aZ
 (c3aU 0x6875307410274665645537641425233108ba76543102bfd885411241120c08a0294060438807e029) c3aZ)
 (c3aU 0x30bb2a302c21393a11ab33a191aa09885bc4b2990a058e4828a976542130b4a605152eca84207698c05ee259448d02ca9413dc4b291a00d722819a86754321087c485883409221140c10a4038807e0c8) c3aZ))
 (c3aU 0x80cae0ca8ec6a50612d02af04cae866244281350cea48620aa660a2a5d95048c196481454bb2a098132a901a978654312058b10534d0ea42680cb980aa61d950c8415e9a254c3b2a1180abe3428b976512340602605172eca24806bccc066d9e148d040df1213c54b2990a020e18297a685412304762858094110c0a2098254007e187) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2ec1028b0c0c48d0f24686ea86a446a218094212050c0c02a4091068807e009) c3aZ)
 (c3aU 0x389a22c3b984229232bc133229b128990854c3b2a1908550c01a98675143029eb083730eca80463361206a61d950c842a6180d5c3b2980924642819b8675032148cc483405221140c08a108c038407e0c8) c3aZ)
 (c3aU 0x32b00ba203c28a98c3b4133bb2111a09a905d43b292018c88601b8a7652403190ea0356f0ca04683218a066e19d40c4923f120dbcc3298210c6318197b685021348ac2838094112411849208c060407e0c8) (c3aN (c3aN c3aZ
 (c3aU 0x2062a046cac2ca8ac8ca84684261811421209105082c40aa059034007e00a) c3aZ)
 (c3aU 0x15a1c1951215d45da18d160d1d848d044c82a619d508c06e6420d3c4b29018a5ce481a9867502143b94883811405209140c20a4078007e068) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRRRL : E19B.Tree :=
  c3aN c3aTRRRLL (c3aU 0xe8ca7108e4a6e68c2a52a68cc70486b0ec224021314eca80642152522629d950c0842a4a24c53b2a190085494298a765432100a9283314eca864201e6422629d9508c403cc824c53b2a109807990298a765421030f320330f4ca864201e222261e99508c403c4424c3d32a1098078882987a65421030f110330ed4a684201da12261da94c90403b4224c3b52990a00768429876a5321040ed0836f30ca684201dd422de6194c90403ba825bcc32990a0077502b79865321040eea02f750ca684201d4c21eea194c90403a9823dd432990a00753027ba865321040ea6030d6f2a684201d05221ade54c90403a0a2435bca990a007414286b795321040e8283821440d8034007e385) c3aTRRRLR

set_option maxRecDepth 100000 in
private def c3aTRRRRL : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xc20ce28ac8e6aec8ca3290ea48664241803409241104c20a107021c007e009) c3aZ)
 (c3aU 0x141c58421d911880d9d21950995c8d0c9442a61d950c84254600d4c3b2a1890422542b7986541302912a032091050c0c2091064058207e068) c3aZ)
 (c3aU 0x1961d6451980a1d441d451920d920dc90c4c826a1d94d0805a4aa14d43b29a108349541b8976541320690a05712eca82604d21406a61d94850c19d24154c3b290a01b3a481b986753124045a885730cea624088b5106a61d9508c41a39a454c3b2a1900b46342a987654321068c683172eca68420d14c0a2e5d94d0805a2980cdc3b28a1183382829b876514203670503370cea8426089c90a6e19d50840d13920cc533a899201f614298a675132043ec2838114412091a0c2034007e267) (c3aN (c3aN c3aZ
 (c3aU 0xe4c04acc280e6aac48a6e6a2882461805409241090a2098268454007e009) c3aZ)
 (c3aU 0x19419d61091619c5d4dd4998e104d08c8422a5d95004ca8d440cc53b2a118850c6419a876540123aa4c03314eca80247311406a5da14c085232a20c53cb29809247d2819a8675401239bc48380541124108894062039007e0e8) c3aZ))
 (c3aU 0x357564035746764530456267251242130a7698543102445803530eca86204848c06ad9e549040cf5920c35cbaa10099eb181a76985431023be1835092210c0c10a8494007e0a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xcb06e02ea40ecaeacae9086c284864621409205120c10a028c054039007e009) c3aZ)
 (c3aU 0x1405da1449e596021d90d59d58d08d10c482a259d500c868bc80dcc33aa0918469388a987653204197e603811405140c20a4098228807e068) c3aZ)
 (c3aU 0x1d159014dc14e10659520dc9951a0848d8842a25d9490c41c4c41544b3a92188389842b98765423106dc905730cea84620db910aa61d9504c81f29815cc3b2920983de282b98675241307bc485809421240c40a1038207e0e7) (c3aN (c3aN c3aZ
 (c3aU 0x428b131b8312b3c2a21ba9218aa1884d3db2921885ff28187ab6542310bfc303883421241108c40a1090468407e049) c3aZ)
 (c3aU 0x4837610573574263764357652143210a8976521430b6f205512eca648036d6406a619d4c9042594215cbc3290a185b2282a9876543120b3e305811421140c40a0898269007e0a8) c3aZ)))
 (c3aU 0x615508061da41d851d8954dd94d20c90c42629d94d0840af4844c53b29920815e90498a765321402bd2054f12ca826403c9a229e25950c4807934253c4b2a19080f2682ab876534210280c11570eca64820501812ae1d94c8500a03015bd432a1881183508b7a86541302306a096f50ca8206460d40ade61950840cc3280dbc532a1881181488b78a65413023029096f14ca8206460520ae1e594c8410c2a40dbcc32a19080a9448b79865423101528896f30ca842602a510a29e594d08408a144453cb2992081142848a7965321402285058214831406403a007e2e6) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xcca0a8f06d0e28c44e8cc6b082a644621530cea84261788e12a619d50c842f09c154c3b2a09185e2348a9876542310bc2685805441203111088c20a4098207e089) c3aZ)
 (c3aU 0x3820b030abb29923b34c0aa1aba129a190854c3b2a19084f1c01b87965413209a6903421241108c40a1088468207e048) c3aZ)
 (c3aU 0x1021841950c9861c14d99e24561d50cd4849022a5d94d0805c8461454bb29a1083908c1987a654312079510530f4ca86204f2a206a61d95084c14ac2154c3b2a1081a958419a87653412077ec05350eca68204efd806a25d9508c41dc164544bb2a1900ba72c2a897654321074e583370eca64280d6ca0a6e1d94c8411ad940cdc33a989201dc2429b8675312043b8483316eca62480d0c60a62dd94c4811a18c0cc3d32a10981c30c2987a6542103386183841409210a8892064007e267) (c3aN (c3aN c3aZ
 (c3aU 0x65624578660718334584267412335120a9876543210bda6838034092050c0c10a2098454007e029) c3aZ)
 (c3aU 0x8506ca4082c6ace48aece6aa2c68241530eca8426164700aa61d95084c226421453cb2918a056928297a86534120af4305441211108c20a4098268807e088) c3aZ))
 (c3aU 0x20b0ce4c10a8ee10a26ca848ca8e6c8664421530eca86240bcf00aa61d950c40979e00c4d3b28a1182f290289a765142035e5203512cea826406da10aa259d504c08db420dcc3b2a1180a07682b987654231040ed03752cea82460bc580aea59d50480d78b00dcbc3289a1022e482b978651340245c903572eca826407e0a0aae5d9504c08fc140d5cb42a099027d242ab9685413024fa483411140a208c060839007e207) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x30a0ecb00ce2a8a68ca4ea464c6864821441203105088c10a2094039007e009) c3aZ)
 (c3aU 0xc202ec8ea6cca8eace85485306a8464621530cea864033d2106a61d950c4829d26254c3b2a09185394c1a9876541302a6e903730cea826053c5106a619d50480e0f920d44b3aa0901c60141a8796532104816183805441209110c20a4070407e108) c3aZ)
 (c3aU 0x7465051766544067387265265323134210b896751423088ea038094112409208c060458207e028) (c3aN (c3aN c3aZ
 (c3aU 0x8ec0cae82caec4d08a4d0ae26a2448261803441211104c20a4090878007e009) c3aZ)
 (c3aU 0x18dd95c115a0e01849150da1cd4905488c42a619d50840e27420d4c3b2a190853a384a9876543210a76703530eca84621648d22a61d950c842d59a254c3b2a19085ac3418a976541203b40603350eca8240759ca06a619d50804e61920cc53b2989025b0181a89675420139fe283809441205110c20a4098407e168) c3aZ))))
 (c3aU 0x10c8e0a68c08a6ca8ce470ea90c84e24642130f4ca8642042622261e99508c4084c4254bc329a1080fb608a97865324101f6c096f30ca6842031d422de6194c904063a8245b4ba9a1008b22488b697532401164488f14d2a86042388521e29a5500c84710a23c354aa181088e0c8786a954032111c18988542124094070207e186) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xca0f04b06e2cae8cc8aac4e284668421809403241104a208c051038207e009) c3aZ)
 (c3aU 0x300b928438a22c0b3b1c3b1a13b2a19910854bc32a18094ccc019a87653410299740330f6ca860250a5206de1a5404c9204a20bdcc328a1814863018b7965240318184832091050c0c10a4052039007e0c8) c3aZ)
 (c3aU 0x1e0d415c9a0d89411c588d598d505090c42a1e594c9041d04425d43b29a10839f604ba87653412073cc05750eca48602e35412ea1d949040dc8a80dd43b29a100a15444a9b865243106b430982141128494064058207e0e7) (c3aN (c3aN c3aZ
 (c3aU 0x6505365645762146737512344213097a86540213bf51038054112090c0a2098868254007e029) c3aZ)
 (c3aU 0xae50c0cb28ca0e68cac4e8902722866424172f0ca6842149e54269da14c1086a7420d4c3b2a19085274c8ba678503421a9c883805411140c20a4070248807e088) c3aZ))
 (c3aU 0x19c541894945d261518214d8c5d8c9050c2699e1508c415bd024d33c2a18812b6a01ba687523401552c0974f0ca68240aa980aa61d950c8415396454c3b2a18902a22c4ba79653420140050974f2ca6824081ca0a299e54d0840dd9224533ca9a0811bc241867b9523401502189811285120b028c064007e167) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x17615576406324176675253434210a9876543201be3803411205141088c20a4098468207e029) c3aZ)
 (c3aU 0xe80c8a084c8eac6ac84f0c6e6a2424618114093050c0c82a2054007e008) c3aZ)
 (c3aU 0xa02ce0cf0288caeb06cca832f0648664241530eca6284100f1069e2594d048205e00d44b3aa190840a841b8967540321812883409241104c40a2070219007e088) (c3aN (c3aN c3aZ
 (c3aU 0x2c0ca8e0ae6c4e88cb048e648a626421805403209140c40a2051038207e009) c3aZ)
 (c3aU 0xce08ca0c4acea288a6e86ca28646421821409211140c40a8458207e008) c3aZ)))
 (c3aU 0xa6cc08a2eaf0c8404330e62ca8e8ca428661712cea8246067150ae259d50480cce2a0d45b4a982108b4504a8b69530142166a05516d2a602482cd4069a5ed5004c857221534bdaa00918ae4418b976542130338705172eca84206670e062ae594d00845a184455cb2988210b33028ab96531024166602d536ea820642b8a09aa6dd50408c57140bcdd42982108ec18479ba85301421c6304f3750a6024838c6065ee294d0084760a44bdc52988210e314297b8a5310241c6283911489240c401a007e286) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x3880b2b940b292b323aa3921aa19883dcc32992085d2301798a6510243bcc503883405221110a409084c038407e049) c3aZ)
 (c3aU 0xacc1086c0430e908a6e8a66eca2648a4218094111050c0c40a2038207e008) c3aZ)
 (c3aU 0xacc106a8e0ca68b26e30ae4ce8c642846421530cea86240cde10a69e19490c058dac44d3c3299200b1c582a987653420175aa91530eca64820eb950aa25d9448d01bc281544bb289182352501a87965123406e690552ed0a26480b7d10a2a5d944c901ea18143d4b2891a03cb18298a67512340594285809411221140c4058207e187) (c3aN (c3aN c3aZ
 (c3aU 0x4ae0eca8c0e2aea8f06b086c286c64421803441209104c10a4052039007e009) c3aZ)
 (c3aU 0xcea0ea8cea042d08caec690a84628646421811441209104c20a4038207e008) c3aZ))
 (c3aU 0x4a1daa4d0058e0196091d95915d14c84c1e269948d04192c423c4d32918a0325882789a652310464b102f30d4a64820c96111e61a94c850192c213cc352990823258416a987532410642608d530ea64280c84c09aa61d4c841190980b4bc5291a082082446978a523140410484d2f14a462088209059e6a14c9041040c233cd42990a0208182679a8532104410303841411220d20a901c007e1e7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xec20ce84e0ca8a8ca8c6ea64a648264218034052090c0c20a4051038407e009) c3aZ)
 (c3aU 0x65803764065436817297426345713452210a9786514320a92b1152f0ca26841519612a5da1504c82a4aa854bb4298a10546544a89765320149b6a03805409241121090c4058207e0a8) c3aZ)
 (c3aU 0x280b38843b229383439ab2a391a91a1920854c3b2a189047dc01b8a765240138f8a03205141088c2091064058207e048) (c3aN (c3aN c3aZ
 (c3aU 0xccacea40a6c2e8a86c2846a684218094032111050c0c20a4098268407e00a) c3aZ)
 (c3aU 0x194d61d915909590d9d485d04d8c5084802a61d950c806e5e00d43cb2990825c7481a8769531204b8e883441205111088c20a4078007e068) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRRRRR : E19B.Tree :=
 (c3aN (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x15507166540483178547635463232210a9786543201ba8a85803241105088c4091062058207e029) c3aZ)
 (c3aU 0x63765062574834981758745873641253210a8976543210969203530eca864212c8e12a61d950c8424d9a254c3b2a19084a53429a87654102390e6038094111050c0c40a2098207e0a8) c3aZ)
 (c3aU 0x754670259275645638596718384621324310b98765324016f718550f2ca48620de220aa1e59490c05bac40d4b43a9a108305842b98765413206e6a05730eca8264095910ae9e194904c1b29415c4bb29209835c182a8796514320498185809421240c4091068207e127) (c3aN (c3aN c3aZ
 (c3aU 0x1881c995c559cc99d151d504d048c2a61d94050cafbc40d4c3b2918825df60187a96532104bbc3038054092110a0a4098868454007e069) c3aZ)
 (c3aU 0x6347610574635653478375252413210a9867532140abf085530eca86205572106a59e148c4124da20c53cb2891825412818a697521304a62183821411241108c40b046a007e0a8) c3aZ))
 (c3aU 0x14185c421d90115dd4d916588e19d0890cc842a61d95048c13a60154c3b2a1900a73c01a89765423104e5205530eca84620859322a61d950c8410ba615c3cb2918a0250482b879652410346690350ed2a6482093510a69a1d4c90413094153cc32a09181b2182a9687542130360185411141088c40a2068207e167) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x3391b2b1280a32923b9b0aa2119884d43b2891a05eda01a9786512430bb11038112210c0c08a829406045a007e049) c3aZ)
 (c3aU 0x23390318bb2292b1b92b2b22899218844d3b29a10852090289a76532401a3f20330f4ca4862147a20a61e99508c068ec40dcb43a9098243e4819b867541203882603821409090c84a405403a007e0c8) c3aZ)
 (c3aU 0xb04c870eca8a2eec4870ac64ec4a26284201530eca86420fbf00aa61d950c805f7e00d4c3b2a19083ee902a98765432017dd20370d2ea42680fb520ae1a5d484c11f6a40dc33ca918a03ed442b86795231047da883441111088c20a4078007e107) (c3aN (c3aN c3aZ
 (c3aU 0x6876075156027358546548374213324109a786543012c12a85803405209140c2091064058207e029) c3aZ)
 (c3aU 0x6137610653574263176753452443210a9876543120b6f205530eca864036e2406a619d50c84257c215cbc32a10985bb282a8976514320b32305809411140c20a4098268807e0a8) c3aZ)))
 (c3aU 0x10961d98205d154210dd0da1960dcd950c488426a1d9490c40bbc824d43b2920981779029a8765241032ef20312f4ca486205c621225e994904c0b8c4144bd32920819718819a78652431031f08934f0ca4826063e10a69e1949040cc7c20cdbc329a0109426449b786534201284c8536f0ca68420509906ea1d950c840c9b025d43b2a1890193602ba876543102326c0374f0ca486204b1212e9e194904c0962415d3c329208192c481ba78652431013688974f0ca4826026d10ae9e1949040c4da20d5c3b2a190810f304ab87654312021e605570eca8620443cc06ae19d508c404992255c33aa1098093242ab867542103126483821440a405103a007e366) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe60ea8cca90a2e6c6eb0c8628c464421805203141088c4091062058207e009) c3aZ)
 (c3aU 0x2ba343040ba423a8323baa1b2a199091890543cb2a18904fcc01a789652034196a903409205140c20a4068219007e048) c3aZ)
 (c3aU 0x184091909a605d405d598d5d5d0d4c90c42e5e19490c05eab025cbc3292018bd5602a97865241037aec0352f0ca86420ca4e42a5e1950c481939c254bc32a190832738289a765423106ec609134eca84260dd8c0a29e594c9041b3942453cb2990a03672828a79653210468e503350eca64820a949126a1d94c85015292143d4b29920835118487a965321406a2305821411283140a4099007e1e7) (c3aN (c3aN c3aZ
 (c3aU 0xcd0e88eca6ca0ec462ae8428a66241805411241121088c40b026a007e009) c3aZ)
 (c3aU 0x6ad0caca902ee6ca0a7050e48c48262841530eca684215f692269e1948d042cdd00d4bc32a09185992c28b796521403ad0503805241120c40a8291060807e088) c3aZ))
 (c3aU 0x20ecaacf306308ec06d28ea7088ca68644241314eca84620c3a40a629d9508c0587480cc3d32a1188297882987a654230152f10334f0ca84620a2950a69e19508c05452a0d4c33a9a0902fb502a98675341025f6a0352d0ea682407d120aa5a1d4d0408fa240dc3b4a909a027f442b87695213044fe883350cea4682089cc0a6a19d48d00513980c3d34a990a01e114287a695321043c2283809441090c2058834007e207) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x8c8d0e2c0ea70e8a8caa86ea26446421803409241104a209104c038207e009) c3aZ)
 (c3aU 0x6c0e2caec48ca86eb087250c868a246421512eca86241516406a61d9504c824ca6454c3b2a189049b4c1a87965314209f090352cf0a284073c510669e194c08528b940d3cc3298902428181a86975421038b41838054111090c0c40a2068407e108) c3aZ)
 (c3aU 0x82cce4c48ed0a204e8a2ea8a4628661530eca86205187006ae1a550480e29120bc5cb28a101c52181a98765432017fc183441285110d04a408a060807e088) (c3aN (c3aN c3aZ
 (c3aU 0x4226c4a0e46c828aec8a68a4261809203105090c20a4098268454007e00a) c3aZ)
 (c3aU 0xc0ae804c2e0b0e686c86b10e6c86248a421805441220c08a4051038207e008) c3aZ))))
 (c3aU 0x194e094121d921414d9dc6190c8e150490c42a619d5040c885c2154c33aa081190b841b89765421302d0b05712eca842065a1606e25d94d0840b3a845c4bb2a1098166502b89765421032cca03530eca8642059530aa61d950c804b2a60dcbc32a01908f1484b97865401321ce90572f0ca8024639d206e1da550c08477a245c3b4aa00990ea442b87695401231d4883714eca802642f860ae29d950048c5f0c0dbc34aa00990b30c2b7869540123166183821511240c4068807e266) (c3aN (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x18b8312b23aa9222b1923a132899885c533aa18905df501b7968542130bba8838095032210c0c1090464038807e049) c3aZ)
 (c3aU 0x7614307165746617388475654353224120a89675214309cb203841421110c08a045822c007e028) c3aZ)
 (c3aU 0x2bb1832883a29b2ba229b41233a1099084d3c329a009330881a986752341076108934ed0a48026eba106a5da14d0049c7a20cd433aa1009bac30198a67532104750283821411240c40b0858407e0c7) (c3aN (c3aN c3aZ
 (c3aU 0x4cee4c2ea0a6cec8e8a70a82668241805411209140c20a4098270407e009) c3aZ)
 (c3aU 0x6437250651672458472347625141330a9876543201afb8033516ca264815c8a0a6a2d944c812b8940bc55b292081d781817a9b65314028681834a1241110c40a8492060807e0a8) c3aZ))
 (c3aU 0x527486625863554607416635741341320a97865423015ad80952f0ca84206b57006a61d950c8416a462543cb29a1082d3884a87965341205a510552d0ea68420812112a5a1d4d040905c20cdbc32a1180a84244896b7524301376189421240c40a8491070207e127) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xeca2d0a840e6cc88b0eca86846264a21405241120c40a0889060238407e009) c3aZ)
 (c3aU 0x130c380b2a9303b2a3a89b1a21a990a054c3b2a099052e9029a786543102a631038114090c0a2098468254007e048) c3aZ)
 (c3aU 0x1499dc1159951d520da14a618504d0c8482a5da14c904212c20d44b3a918a04324c2b786951234085c883811205140c20a4070248807e068) (c3aN (c3aN c3aZ
 (c3aU 0xc602ea08caae848cc8a6842a64261805441209110c20a9058234007e009) c3aZ)
 (c3aU 0xca0e2c0ca8ac8e6ec848a6e8426642152ed0a8642152a10aa5da150c806a5420d43cb2891a05b5482a8796512304b6a903152eca42681648c0a2a5d9484c12c9180c3d4b2990a05c318287a96532104b86303811409241120c40aa059007e108) c3aZ)))
 (c3aU 0x745807843565048732481965427536261132098a7654312039f205714cea6284073940ae299d4c5008e6a80dc54b289a101b0482b8a69513420362885174cea26840738c0a2e99d44d008e6980c5d4b298a101b02828ba69531420362485821411182c4034028807e127) (c3aN (c3aN (c3aN (c3aN c3aZ
 (c3aU 0xe0c286c0c2a8b0ce2ecb0e86a64842641811209120c04a4098854048207e009) c3aZ)
 (c3aU 0x423b2a830a38232b22bc2399bab1909189053c4b2a0109d09c01987a6542013972903411209104c20a406821c007e048) c3aZ)
 (c3aU 0x3ab232a338420a82392c32a1a9c31189118854c3b2a10983d4c02a986754213043b085530eca86402b4ce0aa61d950c805c69a145d3b2a19083e33028ba765432017c4602f512ca68240d80a0a2a5d94d0841229214bd43298a1035c18289b675123405f4285409211140c20a4098207e147) (c3aN (c3aN c3aZ
 (c3aU 0x59881891945ce09c59d14d490514c225ed940508eff140d3cdb288211dfe181a8796521340ba0183805441291120ca0a4091060807e069) c3aZ)
 (c3aU 0x56718760127639465087648453724351320a9786543210aeb18930f4ca286416b6206a5e194490c2c096854bc328921859d2c2987a6542130acc503805441220c08a8291034007e0a8) c3aZ))
 (c3aU 0x726137504137636526156257453214089a76534021669211134eca64082cce409e6e194d08056a1843cdc32990822d83018b679534021618491821441182d04a8834007e0a7) (c3aN (c3aN (c3aN c3aZ
 (c3aU 0x2e86cf0e0ca8ac6ca6eae8ca68424421803405241088c40a2051038407e009) c3aZ)
 (c3aU 0x50167067520465783646254354742331120a8967520431aa9203811421140c08a045822c007e028) c3aZ)
 (c3aU 0x3ac183b2892b41b9b2c3aa421b2091920854c3b298821484881a9867523140923083750eca86025241806e259d50c08646a80cdbc3299082459281a97685241038cc48380942121094088464038807e0c8) (c3aN (c3aN c3aZ
 (c3aU 0x6e4cc48c2ca4cce8a82aa624681803411204c40a0898468252034007e00a) c3aZ)
 (c3aU 0xe62c4a0c640a2cc4a2aca48268861441283110d02a408a060818407e009) c3aZ)))))

set_option maxRecDepth 100000 in
private def c3aTRRRR : E19B.Tree :=
  c3aN c3aTRRRRL (c3aU 0xe2ad2c20e650a8b0c470ae90ead2ca86864240f314ca86420332211e629950c480664413cc532a18810cb8817986a543210195088f30d4a8624032a10a2a59d4d040864b44454b3a9a0810c86848a967534012190d0552d0ea4682029d812a5a1d48c50053b0144d33aa18810c959089a67543102190b09134cea8602432160a9a61d4c904053a82534c3a990a00a7502976a85324101309092ed50a6428026120a5daa14c841049a40cbb4529920807f4449768a5321400fe884f2d50a6482027ca11e5aa14c85004f9413b4d4291a0809f184769a852314013e3058414212106821c007e306) c3aTRRRRR

set_option maxRecDepth 100000 in
private def c3aTRRR : E19B.Tree :=
  c3aN c3aTRRRL (c3aU 0x3c0212b281c3b2031438a4b2a1ba1a922b4389908544bb29a10805b908a89765324100b7209512eca6428016e40aa1e594d084036444543cb29920806c884a87965321400d910550ed2a684201b2122a1da54c904036422543b4a990a006c842b987654310206ed11730eca826040dda12e61d95040c81bb415cc33aa1881037648b986754130206ec89730cea820640dd90aea1d94d084036b045d43b29920806d604ba8765321400dac05750eca84206191806de2594d08401aa445bc4b299208035484b789653214006a9056f0d2a684200d5122de1a54c90401aa225bc34a990a0035442ab8765342100ac611570eca64820158c12ae1d94c85002b18154c3b2a1908067288a98765423100ce509530eca8426019ca0aa619d50c8403392454c33aa1188067244a98675421300ce485821440a4038207e445) c3aTRRRR

set_option maxRecDepth 100000 in
private def c3aTRR : E19B.Tree :=
  c3aN c3aTRRL (c3aU 0x108ce0f2a2c8708c52e30a0c26b2e6a8870ec46241314eca864200f2422629d9508c401e4824c53b2a109803c902987a65432100a8e8130f4ca806420b9c2261e9950c084173824c3d32a190082e702987a654321005ae03314eca806420a9a22629d950c084153424c53b2a190082a68287a9654032106cc910f52ca860420d99121ea5950c8041b3215d43b29a108053608ba8765324100a6c09750eca6428014d80aea1d950840c29300c4bd32a0190851548897a65430210a2a8912f4ca8640214550ae29d94d0840282845c53b299208050504b8a765321400a0a05714eca8420613d406de2594d08401d2445bc4b29920803a484b78965321400749056d30ea6842006d122da61d4c90400da225b4c3a990a001b442a789654321009c6a14f12ca80642134d229e25950c084269a253c4b2a190084d3427ba86534210098610f750ca64820130c11eea194c8500261813dd4329908204b3017b8a6534210072510f714ca648200e4a11ee2994c85001c9414dbb429a1080212489b76853241004248936ed0a6428008490a5eda14d08400c8a44bdb429920801914497b6853214003228582144118234007e605) c3aTRRR

set_option maxRecDepth 100000 in
private def c3aTR : E19B.Tree :=
  c3aN c3aTRL (c3aU 0x914876534329876531976538424652873765182100a986750432102b921530cea80642057222a619d50c0840ae4254c33aa1900815c82a986754321002b903530eca08642057142a61d9500c840ae2454c3b2a1810815c44a987654320102b885530eca86420057106a61d950c8400c60854c3b29a108018c08a9876532410031809530eca6428006300aa61d94c84100c600cc53b2a190801791098a7653421002f211314eca6482005e412629d94c85000bc814c53b299082017901897a654321002d12112f4ca6842005a22225e994c90400b44244bd32990a0016882897a653210402d10312ed4a8642005a14225da94d08400b42444bb52992080168448976a53214002d08512ed4a6420805a106ea1d950c8400bb085d43b29a108017608ba87653241002ec09750eca6428005d80aea1d94c84100bb00dbcd32a1908016490b79a653421002c9116f34ca64820059212de6994c85000b2415bcd3299082016481b796a54321002c8a16f2d4a68420059122de5a94c90400b2225bcb52990a0016442b796a53210402c883440a4078007e5a4) c3aTRR

set_option maxRecDepth 100000 in
private def c3aT : E19B.Tree :=
  c3aN c3aTL (c3aU 0x76021598454068139a42769543731765284876532108ba7654321002b981530eca84206053242a61d949040c0a64454c3b290a01814c84a9876521043029905570cea6420804f206ae19d4c84100962855c33a91882012c48ab867521304025889570cea4206804b10aa61d950c84006e0854c3b29a10800dc08a987653241001b809530eca6428003700aa61d94c841004e00c4dbb2a108181199089b76524103023311136eca4280604661226dd948410c08cc14c53b2a190800591098a7653421000b211314eca64820016412629d94c850002c8155cbb2821908108d0ab976540321021191572eca86042042312ae5d950c8040846144bd32a190800b890897a653421001711112f4ca6482002e21225e994c850005c4144bd32990820088818976a5432100070a112ed4a6842000e12225da94c904001c2244bb52990a0003842ab976542103022d21572eca48206045a22ae5d948500c08b4255cbb290821811682ba87654321000ac21750eca68420015822ea1d94c904002b025d43b2990a000560289b765043210209a1136eca8064204132226dd950c0840826244dbb2a19008104c2b79a65432100169216f34ca6842002d222de6994c904005a425bcd32990a000b482b79a65321040109036f2d4a8642000d142de5a94d084001a245bcb5299208003444b796a53214000688516f4ca86420018a422de994d08400314445bd32992080062848b7a653214000c5052f74ca864200186425ee994d0840030c44bdd329920800618497ba653214000c305530eca8642003c342a61d94d08400786454c3b29920800f0c4a987653214001e185440a4068207e8a4) c3aTR

set_option maxRecDepth 100000 in
private def c3apre : List E19Cert.Row :=
  [⟨[63],[],[(449,1,205163983024656),(450,1,205163983024641),(452,1,205163983024161),(456,1,205163983012641),(464,1,205163982766881),(480,1,205163977851681),(705,1,205099558515216),(706,1,205099558515201),(708,1,205099558514721),(712,1,205099558503201),(720,1,205099558257441),(736,1,205099553342241),(833,1,205091505451536),(834,1,205091505451521),(836,1,205091505451041),(840,1,205091505439521),(848,1,205091505193761),(864,1,205091500278561),(897,1,205090750476816),(898,1,205090750476801),(900,1,205090750476321),(904,1,205090750464801),(912,1,205090750219041),(928,1,205090745303841),(960,2,205163983024656),(1217,1,203037974213136),(1218,1,203037974213121),(1220,1,203037974212641),(1224,1,203037974201121),(1232,1,203037973955361),(1248,1,203037969040161),(1345,1,203029921149456),(1346,1,203029921149441),(1348,1,203029921148961),(1352,1,203029921137441),(1360,1,203029920891681),(1376,1,203029915976481),(1409,1,203029166174736),(1410,1,203029166174721),(1412,1,203029166174241),(1416,1,203029166162721),(1424,1,203029165916961),(1440,1,203029161001761),(1472,2,204133190873616),(1601,1,202836647621136),(1602,1,202836647621121),(1604,1,202836647620641),(1608,1,202836647609121),(1616,1,202836647363361),(1632,1,202836642448161),(1665,1,202835892646416),(1666,1,202835892646401),(1668,1,202835892645921),(1672,1,202835892634401),(1680,1,202835892388641),(1696,1,202835887473441),(1728,2,204004341854736),(1793,1,202819786519056),(1794,1,202819786519041),(1796,1,202819786518561),(1800,1,202819786507041),(1808,1,202819786261281),(1824,1,202819781346081),(1856,2,203992262259216),(1920,2,203991255626256),(2241,1,153559950963216),(2242,1,153559950963201),(2244,1,153559950962721),(2248,1,153559950951201),(2256,1,153559950705441),(2272,1,153559945790241),(2369,1,153551897899536),(2370,1,153551897899521),(2372,1,153551897899041),(2376,1,153551897887521),(2384,1,153551897641761),(2400,1,153551892726561),(2433,1,153551142924816),(2434,1,153551142924801),(2436,1,153551142924321),(2440,1,153551142912801),(2448,1,153551142667041),(2464,1,153551137751841),(2496,2,171147842040336),(2625,1,153358624371216),(2626,1,153358624371201),(2628,1,153358624370721),(2632,1,153358624359201),(2640,1,153358624113441),(2656,1,153358619198241),(2689,1,153357869396496),(2690,1,153357869396481),(2692,1,153357869396001),(2696,1,153357869384481),(2704,1,153357869138721),(2720,1,153357864223521),(2752,2,171018993021456),(2817,1,153341763269136),(2818,1,153341763269121),(2820,1,153341763268641),(2824,1,153341763257121),(2832,1,153341763011361),(2848,1,153341758096161),(2880,2,171006913425936),(2944,2,171005906792976),(3137,1,149235455767056),(3138,1,149235455767041),(3140,1,149235455766561),(3144,1,149235455755041),(3152,1,149235455509281),(3168,1,149235450594081),(3201,1,149234700792336),(3202,1,149234700792321),(3204,1,149234700791841),(3208,1,149234700780321),(3216,1,149234700534561),(3232,1,149234695619361),(3264,2,167926616568336),(3329,1,149218594664976),(3330,1,149218594664961),(3332,1,149218594664481),(3336,1,149218594652961),(3344,1,149218594407201),(3360,1,149218589492001),(3392,2,167914536972816),(3456,2,167913530339856),(3585,1,148896472117776),(3586,1,148896472117761),(3588,1,148896472117281),(3592,1,148896472105761),(3600,1,148896471860001),(3616,1,148896466944801),(3648,2,167656838935056),(3712,2,167655832302096),(3840,2,167635699642896)]⟩,
   ⟨[63,449],[],[(578,3,205163983024656),(580,3,205163983024416),(584,3,205163983016736),(592,3,205163982832416),(608,3,205163978900256),(642,3,205163731366416),(644,3,205163731366176),(648,3,205163731358496),(656,3,205163731174176),(672,3,205163727242016),(770,3,205155678302736),(772,3,205155678302496),(776,3,205155678294816),(784,3,205155678110496),(800,3,205155674178336),(1090,3,204133190873616),(1092,3,204133190873376),(1096,3,204133190865696),(1104,3,204133190681376),(1120,3,204133186749216),(1154,3,204132939215376),(1156,3,204132939215136),(1160,3,204132939207456),(1168,3,204132939023136),(1184,3,204132935090976),(1282,3,204124886151696),(1284,3,204124886151456),(1288,3,204124886143776),(1296,3,204124885959456),(1312,3,204124882027296),(1537,4,205163983024656),(1538,5,205163983024656),(1540,5,205163983024416),(1544,5,205163983016736),(1552,5,205163982832416),(1568,5,205163978900256),(2114,3,171147842040336),(2116,3,171147842040096),(2120,3,171147842032416),(2128,3,171147841848096),(2144,3,171147837915936),(2178,3,171147590382096),(2180,3,171147590381856),(2184,3,171147590374176),(2192,3,171147590189856),(2208,3,171147586257696),(2306,3,171139537318416),(2308,3,171139537318176),(2312,3,171139537310496),(2320,3,171139537126176),(2336,3,171139533194016),(2561,4,188671308608016),(2562,5,188671308608016),(2564,5,188671308607776),(2568,5,188671308600096),(2576,5,188671308415776),(2592,5,188671304483616),(3073,4,186609724305936),(3074,5,186609724305936),(3076,5,186609724305696),(3080,5,186609724298016),(3088,5,186609724113696),(3104,5,186609720181536)]⟩,
   ⟨[63,960],[],[(1089,6,205163983024656),(1090,6,205163983024641),(1092,6,205163983024161),(1096,6,205163983012641),(1104,6,205163982766881),(1120,6,205163977851681),(1153,6,205163731366416),(1154,6,205163731366401),(1156,6,205163731365921),(1160,6,205163731354401),(1168,6,205163731108641),(1184,6,205163726193441),(1281,6,205155678302736),(1282,6,205155678302721),(1284,6,205155678302241),(1288,6,205155678290721),(1296,6,205155678044961),(1312,6,205155673129761),(1537,6,204962404774416),(1538,6,204962404774401),(1540,6,204962404773921),(1544,6,204962404762401),(1552,6,204962404516641),(1568,6,204962399601441),(2113,6,188671308608016),(2114,6,188671308608001),(2116,6,188671308607521),(2120,6,188671308596001),(2128,6,188671308350241),(2144,6,188671303435041),(2177,6,188671056949776),(2178,6,188671056949761),(2180,6,188671056949281),(2184,6,188671056937761),(2192,6,188671056692001),(2208,6,188671051776801),(2305,6,188663003886096),(2306,6,188663003886081),(2308,6,188663003885601),(2312,6,188663003874081),(2320,6,188663003628321),(2336,6,188662998713121),(2561,6,188469730357776),(2562,6,188469730357761),(2564,6,188469730357281),(2568,6,188469730345761),(2576,6,188469730100001),(2592,6,188469725184801),(3073,7,205163983024656),(3074,7,205163983024641),(3076,7,205163983024161),(3080,7,205163983012641),(3088,7,205163982766881),(3104,7,205163977851681)]⟩,
   ⟨[63,449,578],[],[(1154,0,135955449323856),(1282,0,135967528919376),(2178,0,201926146990416),(2306,0,201938226585936),(3074,1,186605193339216)]⟩,
   ⟨[63,449,1537],[],[]⟩,
   ⟨[63,449,1538],[],[(2114,1,205159452057936),(2178,1,205159955374416),(2306,1,205163981906256)]⟩,
   ⟨[63,960,1089],[],[(2177,2,205018523443461),(2305,2,205030603038981),(2561,2,205159452057861)]⟩,
   ⟨[63,960,3073],[],[]⟩]

set_option maxRecDepth 100000 in
private def c3astart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c3aT : c3aT.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
  have hc3aTLLLLL : c3aTLLLLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLLLLR : c3aTLLLLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLLLL : c3aTLLLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLLLL
    exact E19B.Tree.all_node_of hc3aTLLLLL (by decide +kernel) hc3aTLLLLR
  have hc3aTLLLRL : c3aTLLLRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLLLRR : c3aTLLLRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLLLR : c3aTLLLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLLLR
    exact E19B.Tree.all_node_of hc3aTLLLRL (by decide +kernel) hc3aTLLLRR
  have hc3aTLLL : c3aTLLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLLL
    exact E19B.Tree.all_node_of hc3aTLLLL (by decide +kernel) hc3aTLLLR
  have hc3aTLLRLL : c3aTLLRLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLLRLR : c3aTLLRLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLLRL : c3aTLLRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLLRL
    exact E19B.Tree.all_node_of hc3aTLLRLL (by decide +kernel) hc3aTLLRLR
  have hc3aTLLRRL : c3aTLLRRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLLRRR : c3aTLLRRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLLRR : c3aTLLRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLLRR
    exact E19B.Tree.all_node_of hc3aTLLRRL (by decide +kernel) hc3aTLLRRR
  have hc3aTLLR : c3aTLLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLLR
    exact E19B.Tree.all_node_of hc3aTLLRL (by decide +kernel) hc3aTLLRR
  have hc3aTLL : c3aTLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLL
    exact E19B.Tree.all_node_of hc3aTLLL (by decide +kernel) hc3aTLLR
  have hc3aTLRLLL : c3aTLRLLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLRLLR : c3aTLRLLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLRLL : c3aTLRLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLRLL
    exact E19B.Tree.all_node_of hc3aTLRLLL (by decide +kernel) hc3aTLRLLR
  have hc3aTLRLRL : c3aTLRLRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLRLRR : c3aTLRLRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLRLR : c3aTLRLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLRLR
    exact E19B.Tree.all_node_of hc3aTLRLRL (by decide +kernel) hc3aTLRLRR
  have hc3aTLRL : c3aTLRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLRL
    exact E19B.Tree.all_node_of hc3aTLRLL (by decide +kernel) hc3aTLRLR
  have hc3aTLRRLL : c3aTLRRLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLRRLR : c3aTLRRLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLRRL : c3aTLRRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLRRL
    exact E19B.Tree.all_node_of hc3aTLRRLL (by decide +kernel) hc3aTLRRLR
  have hc3aTLRRRL : c3aTLRRRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLRRRR : c3aTLRRRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTLRRR : c3aTLRRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLRRR
    exact E19B.Tree.all_node_of hc3aTLRRRL (by decide +kernel) hc3aTLRRRR
  have hc3aTLRR : c3aTLRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLRR
    exact E19B.Tree.all_node_of hc3aTLRRL (by decide +kernel) hc3aTLRRR
  have hc3aTLR : c3aTLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTLR
    exact E19B.Tree.all_node_of hc3aTLRL (by decide +kernel) hc3aTLRR
  have hc3aTL : c3aTL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTL
    exact E19B.Tree.all_node_of hc3aTLL (by decide +kernel) hc3aTLR
  have hc3aTRLLLL : c3aTRLLLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRLLLR : c3aTRLLLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRLLL : c3aTRLLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRLLL
    exact E19B.Tree.all_node_of hc3aTRLLLL (by decide +kernel) hc3aTRLLLR
  have hc3aTRLLRL : c3aTRLLRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRLLRR : c3aTRLLRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRLLR : c3aTRLLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRLLR
    exact E19B.Tree.all_node_of hc3aTRLLRL (by decide +kernel) hc3aTRLLRR
  have hc3aTRLL : c3aTRLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRLL
    exact E19B.Tree.all_node_of hc3aTRLLL (by decide +kernel) hc3aTRLLR
  have hc3aTRLRLL : c3aTRLRLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRLRLR : c3aTRLRLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRLRL : c3aTRLRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRLRL
    exact E19B.Tree.all_node_of hc3aTRLRLL (by decide +kernel) hc3aTRLRLR
  have hc3aTRLRRL : c3aTRLRRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRLRRR : c3aTRLRRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRLRR : c3aTRLRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRLRR
    exact E19B.Tree.all_node_of hc3aTRLRRL (by decide +kernel) hc3aTRLRRR
  have hc3aTRLR : c3aTRLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRLR
    exact E19B.Tree.all_node_of hc3aTRLRL (by decide +kernel) hc3aTRLRR
  have hc3aTRL : c3aTRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRL
    exact E19B.Tree.all_node_of hc3aTRLL (by decide +kernel) hc3aTRLR
  have hc3aTRRLLL : c3aTRRLLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRRLLR : c3aTRRLLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRRLL : c3aTRRLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRRLL
    exact E19B.Tree.all_node_of hc3aTRRLLL (by decide +kernel) hc3aTRRLLR
  have hc3aTRRLRL : c3aTRRLRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRRLRR : c3aTRRLRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRRLR : c3aTRRLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRRLR
    exact E19B.Tree.all_node_of hc3aTRRLRL (by decide +kernel) hc3aTRRLRR
  have hc3aTRRL : c3aTRRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRRL
    exact E19B.Tree.all_node_of hc3aTRRLL (by decide +kernel) hc3aTRRLR
  have hc3aTRRRLL : c3aTRRRLL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRRRLR : c3aTRRRLR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRRRL : c3aTRRRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRRRL
    exact E19B.Tree.all_node_of hc3aTRRRLL (by decide +kernel) hc3aTRRRLR
  have hc3aTRRRRL : c3aTRRRRL.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRRRRR : c3aTRRRRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by decide +kernel
  have hc3aTRRRR : c3aTRRRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRRRR
    exact E19B.Tree.all_node_of hc3aTRRRRL (by decide +kernel) hc3aTRRRRR
  have hc3aTRRR : c3aTRRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRRR
    exact E19B.Tree.all_node_of hc3aTRRRL (by decide +kernel) hc3aTRRRR
  have hc3aTRR : c3aTRR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTRR
    exact E19B.Tree.all_node_of hc3aTRRL (by decide +kernel) hc3aTRRR
  have hc3aTR : c3aTR.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aTR
    exact E19B.Tree.all_node_of hc3aTRL (by decide +kernel) hc3aTRR
  have hc3aT : c3aT.all (E19C.rowD 12 6 4 2 0 1 2 c3aT) = true := by
    unfold c3aT
    exact E19B.Tree.all_node_of hc3aTL (by decide +kernel) hc3aTR
  exact hc3aT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c3apre : c3apre.all (E19C.preQ 12 4 3 [4,0,12] c3apre c3aT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c3astart : E19C.startP 12 6 c3apre c3astart = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hs hB hf ht
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 2 0 1 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T hT => le_trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
        ⟨(hT x hx).1, let ⟨S, h2, hS⟩ := (hT x hx).2
          le_trans h2 (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))⟩)
        (ht))
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  obtain ⟨x1, bx1, hx1⟩ := hB
  obtain ⟨l1, hl1, l2, hl2, ne_l1_l2⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x1 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx1
  have ql1 : q ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx1
  have ql2 : q ≠ l2 := fun h => by subst h; omega
  have wsnd : [b, q, l1, l2].Nodup := by
    simp [List.nodup_cons, ne_l1_l2, bl1, bl2, qb, ql1, ql2, Ne.symm ne_l1_l2, Ne.symm bl1, Ne.symm bl2, Ne.symm qb, Ne.symm ql1, Ne.symm ql2]
  refine E19C.solveW (by norm_num) (by norm_num) chk_c3apre chk_c3astart chk_c3aT L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show q.card = 4
      exact cq
    | 1, _ =>
      show l1.card = 3 ∧ (l1 ∩ b).card = 1
      rw [il1, Finset.card_singleton]; exact ⟨cl1, rfl⟩
    | 2, _ =>
      show l2.card = 3 ∧ l2 ∩ b = l1 ∩ b
      rw [il1, il2]; exact ⟨cl2, rfl⟩
