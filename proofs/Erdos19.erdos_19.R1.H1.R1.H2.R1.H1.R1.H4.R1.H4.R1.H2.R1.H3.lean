import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-!
Step H3 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1: a complete linear space on 12 points with a 6-point line `b`, all other lines of at most 4 points and one of exactly 4 points, a point of `b` on at least three 3-point lines, none missing `b`, t ≤ 3, has a proper colouring of its intersecting lines with 12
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
Here: bounds f = 0, t ≤ 3; witness lines: the 4-point line, three 3-point lines through one point of `b`. Each catalog row is checked by the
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

private abbrev c2bN := E19B.Tree.node

private abbrev c2bZ := E19B.Tree.leaf

private abbrev c2bU := E19B.unpack 12 11

set_option maxRecDepth 100000 in
private def c2bTLLLLL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1665605476357463535241432210a9876543210a038034212111050c0c10a2094088864038207e02b) c2bZ)
 (c2bU 0x23919039aaa38ab29b28b130a2184dc3b2a1081be6301ab7865412307cc505841409221182c10a849204c034007e04a) c2bZ)
 (c2bU 0x767015306157852512486347241346320ab786543210552c0956f0ca86240aa580aade1950c40954300dd3b42a1908214444ba76854312042888556f2ca86420a9ca12ade5950c4815394155bcb2a18812a628197a865432103843092f50ca8624070860a61a9d50c841360685d34ba9a1081860c4ba69753412030c185821411283140a409106204c007e1a9) (c2bN (c2bN c2bZ
 (c2bU 0x165067457374365534621324210b9867543021a3e4a1809403221141090c10a049208c064038807e02c) c2bZ)
 (c2bU 0x38a29bb0309bb0aba2b1a90a112183cc5329a09049588187ab6543210928303841421209090c82a209046405101c007e04b) c2bZ))
 (c2bU 0xc24e0ae2c6c8ed082c6b0a46a84842612f4d0a8246066640a5e9a150480cccc80d343caa189017d842a68795431022fb083730cea86420649822e619d50c480c53015cc33aa188118a601b8976534210330a11714cea8624065d40ae299d50c408cba80cb543aa118819618296a8754230132c3038094411109408a06205882c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x2aa4e24ce4c2c486628a86a1811483209140c04b028c06405202a019007e00c) c2bZ)
 (c2bU 0xc6ec0ea8ec0ea28cb0a862a84644261314eca86421112122a619d50c805d1420d44bb2a1900c4d501b9786534120892911530eca84062eb92062699d50c8421c8a84c53b298a1035014498a7654130268e283809441205120c208c061058434007e10a) c2bZ)
 (c2bU 0x7410617365541865477345236423120a89675431026cd203712cea68240d41422a61d94c9041a5a825c4b3aa1081b47501b97865423106b690972f0ca84602d5920669da14d0841780a44d3b429920835f144a97685423105b42838054091110c0c408a062058434007e12a) (c2bN c2bZ
 (c2bU 0x18418995d099d0d8d4d490514c842a619d4d00866e500dcc33a9a010c97441a98765430129105038092111210c0c04a2094064049038807e06b) c2bZ)))
 (c2bU 0x84765025765076419836537875412334210a9876531420233405530eca62804466806a5e1944d0808b44154bc3289a01116881b98765432101fa92172f0ca862402f120ae5e1950c4085e240dcc33aa1908115450b976854312022688572ed0a8620444d1066e1d94d08408c1844dc3b2990a01173029b87653210422e60372ed0a84620400942e5da1490c40629245cbb42892180bf242b976851240317e4838112210c0c08a4054038807e228) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x6306106442757235621545343210a9768542130a2108374f0ca84621449212e5a1d144c0a88a40d5c3b2299085123089b867543102a22603811409241120c04a208c05404a038407e0ab) c2bZ)
 (c2bU 0x32b0aba81a42bb23b9a90992121b08544bb2a1890420c01a986753142082e889730cea6248100110a2e5d94c8501da9414dc33a9920838a2448a9765312406664854212051090c0c10a2094064038207e0ca) c2bZ)
 (c2bU 0x312b3013ab2a1c293ba309a0a892185d33c29a1082ce2c89a68754230159a58356d0ea68402abca22ada1d49040d2f140cdb3c292180aae2489b6785143204c648536cf0a28406974906e59e14d0840f68645cb3c2992081d20c4b96785423013961838114213050c0c08aa094064007e149) (c2bN c2bZ
 (c2bU 0x1941881c494d0d95904d0914d884269e1950c80652c40dd43b29a010ca9501ab678543021950483821411241084c089108c062054038807e06b) c2bZ))
 (c2bU 0x29b3833a932b8b29ba2c3920a1219188544bb2899201eb9029a87650423137d203530eca28460672122a61d944c900d342154c3b28992016f841ab78652431048cc03750cea6842089d122e9da150c40903a20d5bc3289218241284ab78650234147c503809421140a409046104c03a007e149) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x82048cace8cc8aca4626a864218032211050c0c20a1094064050849038207e00c) c2bZ)
 (c2bU 0xc0c4ae06ce2e8aae84b0e2a4688642150f2ca6248117520aa5e194c90422ba2254bc32989204164428a976534120840611152eca62841178c126a1d94d0481fd9244d43b2992084182449a8765321408b04858114032051090c0c20a4054038207e10a) c2bZ)
 (c2bU 0x1cc0e15995c59590dd590491508c4826299d4d0481bd4244c53b2992083bd50498b76542310778a03712eca86240c2d122a619d4c5081d1a2243d4b298a103b518487a96531240770305805409221140c409206105822c007e0ea) (c2bN c2bZ
 (c2bU 0x3ab31bb200b2b2baa189a12a110984c53b2a19084f2901b79864532109d68a18054111210c0c40a1090862058234007e04b) c2bZ))))
 (c2bU 0xc4ce8a2a106ec0e84d1028e8ca628a6464150f2ca84620295212a1e595084c052a4154c3b2a18108a4384a9876543201148705530eca8642028ce06a1e5950c840511a4543cb2a18108a1344a8796543201142684f730ca86420280c21ea61950c8404f9823d4c32a189009f3027a98654310213c602f712ca84620274a11ee2595084c04e9413dc4b2a188109c2816b897543210132490d712ea864201d0911ae25d50c4803a1213c55b2a190809b18478ab6543120136304f156ca8620426860626dd94d08403f0a43cdc32a118807614479b865421300ec285883441221110c20a401c007e308) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x10185081951d8d5cc90d8495490c42a259d4c104a82a225c4b3a980a150044298a765320419da305314eca642093b06066299d4c90426e8a24c533a99020cb014298a6753201494a2838034052211090c0c20a1094064059007e0eb) c2bZ)
 (c2bU 0x1c5018561995d10d5e1c4cc9950c8482a5da150c84207e00d43b4aa1188400444b86795431207e8882f14d2a86420d68521e69a14c5081a40a23c34d2a099039f0d0796a85314205fe189409221141084c20a409107024c007e0ea) c2bZ)
 (c2bU 0x36276715703683657248547145423210a987654321040988552f0ca86420afb00aa5e1950c8055ee00d4bc32a1908230848a9876543210457085730eca846208c1112e5e19508c4115a214dc3b2a19081f7302ab7865423103ee505409241120c10a209404c038207e129) (c2bN (c2bN c2bZ
 (c2bU 0xee0aeca8cac8c84a6286464218034112091410a0c04a209108c064052038207e00d) c2bZ)
 (c2bU 0x617043074548645653523416232109a86753412094d4038212111090c0c10a049406404a038207e02b) c2bZ))
 (c2bU 0x14032b9a03142c30bba33a29a298891905d43b2a19081fd502ba8765432013f0a03750cea684207a1122ea19d50c480aaa2155c3b2a19081f2302ab8765432013d6603570cea6842064c922ae19d50c480b59214c3db299208202184987a6542130402305841421211182c089205402c007e149) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x72071614265456564343253210ba678453012a348a18112211090c0c04a0294064052049038407e02c) c2bZ)
 (c2bU 0x466517706436226434751352243510a89765430128b9803730eca82640fd9112a619d4c490228a215cc33aa0109bf44417a986542130892505370eca86024ec0a062e5d95084c21c128454bb29892037b2429b8675402136da4834092051210c0c10a2094064039007e12a) c2bZ)
 (c2bU 0x18941d9019c60955cd0d84d14c908426a19d5080c5b3480cd3c3298920392602ba687542103722c0370ed2a64280ded10aa59e15080c5b6a20cdb43aa190838e2889b6875423107165038114091050c0a209406404a038807e0ea) (c2bN c2bZ
 (c2bU 0x71602147356361574634256512430879a65412309cf1034f12ca86421399222e1e59504c0a70a40d343caa18904ba448a79684521309928858094412110a0c20a406825043201c007e0ab) c2bZ)))
 (c2bU 0xc048e0ac2cae8e8a464ea8c662a48621314eca860424ee40a629d94d04089c480c4bd329a01093b882897a6543102271103730cea8624041d442a25d950840c68280cdb43a9a0901072888a7965241031a05038114210c0c8494064038807e108) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x2ace80ceaa6ec4e46c46ca8286421530eca86403401106a61d950c40a78940cd43b2a1908512250a98765431029b04838094052111210c0c10a2094064038407e08b) c2bZ)
 (c2bU 0xc48e4ca046c2c6ea828a66a4281530eca824610ba8061e6995048c1f48c843cd329a0903d3188879a65301247923038112051090c0c20a4098468854007e08a) c2bZ)
 (c2bU 0x61c1d8c559619d0d95d91490d08c482a619d4d004992484544b3a88121b1e502a8967521304644a0350f2ca62084c5d20aa5e194840d176a40d43b4a820992fb148a976850124362a285809405141082c108c064058832007e0ea) (c2bN c2bZ
 (c2bU 0xc2b020e8cceecaca86a84428646112f4ca6840333a205ea2d950c04a5e940bd434aa19084c82509b8765341028c6483821405241088c40a849106103201c007e08b) c2bZ))
 (c2bU 0xecac0ae4ca0ac6a306928e4c28466824152f0ca826409a2242a5e19504c8132c40d4c3b2a11882644c8a98765432104bc98952f0ca68420939222a61d94c904122a4254bc329a100a3b481a986753421046a891530cea64820889112a25d9508c40fa8c84c53b298a101d818498a765321403bc30552d0ea842605f8342a5e194d0480d106454b43a98a101690c4a97865321402c01858054092110c0c20a4068254007e209) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20c40acce48a8aca86c42864621803405221141090c20a409106084c038207e00c) c2bZ)
 (c2bU 0x67106156565187467454233421230a78965412308e710570f2ca864211d1222e5e19508c423aa4254b3c29a1084660c8a86795421308de185803441211088c04a208c068252034007e0ab) c2bZ)
 (c2bU 0xb0b1332b903123a2892a1a1a8985d43b29a090357148ba8765134205b0289572cea64280bbc50a69e1950c841ab86845b4ba91a082ef0c49a7865312405b0185883405241110c08a209407024c007e0ca) (c2bN c2bZ
 (c2bU 0xc15c8595d18951dcd9854910cc842a619d4d040a7cb00d44b3a9a0814ad4418a976543102956503805409241121090a209406104c038407e06b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLLLLR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60165765734847586353124432210a8976542301a04a094f30ca68241334622a25d9508c425f0c254c33aa18904e7150a986754231092a2898034092051210c0c2094089064058207e0ab) c2bZ)
 (c2bU 0xb030b1baabb21b8c232a91a211890533c4a8a1183fc848b67985413207f692170d2ea28640e80a22e1a5d44c9018394153c4b2a0990347190a78965312406e0305803421241108c40a108846821c007e0ca) c2bZ)
 (c2bU 0xb3103928320b411a38a99a128aa185d3b429a010a8c248ab7685420313c648556ed0a8402678c9065ea194d0085460c44bdc32a10189e318297b865420133c63034f30ca864209bc3429da6150c840ca06453b4c2a109818c0c2a7698542103318183811421289140d08a208c064007e149) (c2bN (c2bN c2bZ
 (c2bU 0x1832a8bb42b3ba18a12b219190854bc3229810d22601a9768345210a424918094052111210c0a409108a062054038207e04c) c2bZ)
 (c2bU 0xc0e6ace6cea2a8ea8c2a864844261512eca8426126940a9e5a14d084243a2443d4b29920848e18487a9653214092a305809441203121084c209406105822c007e08b) c2bZ))
 (c2bU 0x1b8b3aa030c32c38b23c2ba22919091854bc329a0901cf944b9786534120393283350eca4682071a412269d9450c08e0480cd43b2921881b28489a8765234102a9089530eca4860252a1066e1d950c840eb98845cbb2a18811d6301ab7865342103aa51136f0ca68402750a062e9d95048c0cb0a845d3b290a181841448ba765312402b8283841405120c08a109844c034007e1c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x82086ca6cc88caca4624a864218052211090c0c20a1094064051048238407e00c) c2bZ)
 (c2bU 0xacaec2c0ea908aa6ece6264864842152cf0a8620514f006e5da1504c81fea2254bb42a0918451442a96785410327f2883152cea62481104c0a6a1d9500c85cc980c5bcb2290984382909a68754230170c5034092411050a0c10a209404c039007e10a) c2bZ)
 (c2bU 0x283b1030bb39a3932a29b89a21929085cc33a9a090380c02b98675341026ff802f530ca68240c0620aea59d50c481bf3015d4b3aa188137d6017b86a5431205e24854092110c0a2094089064052038207e0ca) (c2bN c2bZ
 (c2bU 0x765063051646684573123445232109a8675341209bf4038092111210c0c10a049406404a038207e02b) c2bZ)))
 (c2bU 0x783650617308764583627584522144321098a6754321026d209314cea862404da40a6299d50c4089b480d44b3aa11880dc844a89675421301b9085512cea84206372106e61d950c840833425cc3b2a1890106682b987654310220cd03750eca864204d1812ea1d950c4809a3015d43b2a1881134601b987654231024c909730eca8426049920ae61d950840c93240cd43b2a19080c52849a87654312018a505350eca86204314a06adda1508c408912255bb42a1098112242ab768542103224483811421140a208c064039007e2a8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc208ece86cc8a8ea66a842a44621530eca864033a2106e61d950c48276a40cdc33aa1908512250ab876543201982483811405241120c08a208c061054038407e08b) c2bZ)
 (c2bU 0xca02e0aec4ca8c46e68c62488a4621530cea80642fde106e61d950c08612a80d5bc32a18903e5288ba78653214078650552f0ca84026f08a06e9e1950c841c91244d343aa091833f242ab87654123067c483805421211140c089208c064038807e10a) c2bZ)
 (c2bU 0x6317865560736654187454152234320a98765432105deb03734eca86420bf5406e1e994c90417e2425c3d32a1810afb48179ba65432105f4310f374ca82460be4609e6e99500c497c0c0db54c29a0902e80c8b8a975312405ce185805483221140c108c064052028807e12a) (c2bN c2bZ
 (c2bU 0x3b202ba33b3ab0ab238a99190921843cd32a18904c4881a87b6543210986903821441209090c10a406825043201c007e04b) c2bZ))
 (c2bU 0x995d849d4158dd18d5d104cc950426a1d94d08412f5014d43b29a100a5ca01a97865342104b311152f0ca6842095e20aa5e194d08052b440cbdc329a108203188b897652413039a3058092210c0c10a8294064058807e0e9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x3061564775577435124643232109a876534120a3a491803409211141084a209108c064052038207e02c) c2bZ)
 (c2bU 0x422664eace8aec88a6cc4a821809421291140c10b208c064058807e00a) c2bZ)
 (c2bU 0x2ee440ea2cea2acac8ac64826681572eca86420f48c42ae1d950c841e7180c5bcb29a0903d22889b78653412079c503841409211184c04a889204c034007e08a) (c2bN c2bZ
 (c2bU 0xc42c4ce8ac4ca8a826648a2618054092210c0c20a8894064058231007e00b) c2bZ))))
 (c2bU 0x6502817703185016484755266533424321078ba65421031cdc10f174ca8240639b811e2e9950408c737013c5d32a10818e5e01b96875432101c981172d0ea84620393012e5a1d5084c0726015cb43aa10818e3c019a8765432101c9411350eca846203928126a1d95084c0725014d43b2a10818e3a01896a75432101c511112d4ea8462038a21225a9d5084c07144155bb42a19080e4608ab7685423101c8c0956ed0a8426039180aadda150840c71b00dc3b52a19080e2448b876a5423101c488970ed4a8426038910a6e9d950c840711844dd3b2a11880e23049ba765421301c46052210c0a409205404a038207e328) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x31bb2030a92b31a0921aa921884bd432992084f618497a865321409e83058094052211110c0c20a9094064058207e04b) c2bZ)
 (c2bU 0x428aec06e8ab04ec8caec8a6264421530cea8624106b00aa619d50c40a0d600dcbb42a1890413442b9768543102826883350cea68420cdcc0a6a19d4d08059b980cd343a9a10830a2829a687534201614503409221141090c10a409204c038807e10a) c2bZ)
 (c2bU 0x167850658501676376545743342423210a9876543120517889530eca86420a2f10aa61d950c84163e0254c3b2a18902c7c02a987654310258d80352f0ca68420866112a5e194d04810cc215cc3b2a1908219444b9876543120432885370eca68420774c126e1d94d0480ee98155bc32a19081dd284ab7865431203ba505421241110c10a209404c038207e1a9) (c2bN c2bZ
 (c2bU 0x19d40dd1c1c5551958c4c9150884c2e61d94c841255a40d3db42a1900cac148a7b6853041291e2898094211110c0c40a048a060258434007e06b) c2bZ))
 (c2bU 0x61017647455467653884793532432120a678954231044b0a150ed2a82406892106e5e1948d04110b0254bc329188221d601b689753421042a8914d30ea4682086d112da25d504c0907a20d3cb42a190817f150a79685342103142914f2d0a842065845069da614d0840ab86453b4c2992081b20c4976a8532104294183805411209140a409207044c007e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xa062ac8eea8cec6c24688a464218034092051110c0a2094089064052038207e00c) c2bZ)
 (c2bU 0xe46ec4ae4ce82cc68286aa8426152f0ca864210ae20a6a1d950840e18440c54bb2a1180bd51849a8765412307963058094112210c0c20a4099068254007e08a) c2bZ)
 (c2bU 0x1c05501c4a15985509d95188cd504c82269d950c481d1c8144d3b2a188139e901a978654312062d105516eca68240e9940aa2dd94d0409d2a80dc3b4a299083a4450ba7685342106aa8858114210c0c0894064058232029007e0ea) (c2bN c2bZ
 (c2bU 0x8c0aec6ce2ab06ea82a648644281530eca86043282106e25d950c80676a80cc5bb2a19084e2150b79865341208e2283811441209120c209048c061058834007e08b) c2bZ)))
 (c2bU 0x5606547184856275748356762331242310a987653142028b105314eca846204ed922629d94c90049c3214d43b2921881356089a876513240258c05350eca26408465806629d9508c409ba884c53b29892012e502a97685423101928a152ed0a6842040d122a619d484d0061a21453cb29218810c2888a7965324101ba50914f2ca62480368a0a69da1490c40909244d3b42992081312449a86753124023c4858094212110c094064038207e228) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xec202cea6ec2ac668a448a26481803405241088c40a108a06825103201c007e00c) c2bZ)
 (c2bU 0xbb100ba1230392b28992a28a1985cc3b229908436308b9876452130756605730ec8a4206eacc069da6114c8421b06453b4c2290983ab0c2a7698452103756183811489241120c20b088c05402a007e0ca) c2bZ)
 (c2bU 0x375037607615374734651452422310a897654320167322156cf0a20648cf5806e59e14d084198a244d3c3281209b1c2848b796503124664503809405141082a409206104c038407e0aa) (c2bN c2bZ
 (c2bU 0x1d1811c0594e19511cc48d4d4908426a19d50c8066b500dc3b4aa1810c6c441a98765340218e05038212051110c0c08a109406404a038807e06b) c2bZ))
 (c2bU 0xe8ae2ce08d0448cc4a8ca42a668621530eca86420a2d822ae1d9508c40e73024dbc32a18811d360179a8653401250a610f350ca86420728c11e6a1950c480e81813cc5b2a11809cc284897a65420313a4505885421241110a209404c038207e109) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x2a6e0c8caca8ec6ca86424864218034212051110c0c10a2094064050838207e00c) c2bZ)
 (c2bU 0xa130b1203293a8a93198a2a184bdb429a10847f0c8ab9685312408f6185805483221140c10b028c064052028807e04b) c2bZ)
 (c2bU 0x611067283274758673653452541230978a65423017d5103314eca84260fa53226a1d95048c1f4262454bb2a10983e74c1b78965432107c891170f2ca84620f89212a5e19508c05f0a40dc4bb2a1908302448b9876542310656889530eca82604bf5106a61d94d08419486454c3b2992083000c4a98765432105f61838054092110c0c40a2068452034007e1aa) (c2bN c2bZ
 (c2bU 0x6301665472665724321544353210b97865432109f4c03805411221140a109088c064052038207e02b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLLLL : E19B.Tree :=
  c2bN c2bTLLLLL (c2bU 0x28cca104e270a90a2eec486ec464a82614d12ea6084219a2129a25d4c0904334415344ba9810a066881b79685423100caa896f2d0a8426019550ade5a150840c32aa0db543aa1188060504b6a875421300c0a056d50ea84206181406d9e6150c840322445b3d42a118805e484b67a85421300bc9056cf50a84206179206da1e54d084031a245b3c52a118805c444b678a5421300b88856cf14a842061711065ade14c1084130a24b5bc29812082614296b7853021404c2838216110c0c405a034007e287) c2bTLLLLR

set_option maxRecDepth 100000 in
private def c2bTLLLRL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x3032b1ab438a43239a8a9922191085c4b3a9a108500501a79865341209d63118094112211050c0c2094089064058207e04b) c2bZ)
 (c2bU 0x30ab8b303a0a9bb22b1ba91a1a11085cb3c281a10bf4444a96785023417e6885350cea28046d14c226a19d4480d1b7180c534ba88211b9a2848a69751023460a503405209141082c20a409104c03a007e0ca) c2bZ)
 (c2bU 0x1b033918230b2931ab91a0922aa1885c533aa1900aae504b8a67543012560a036f2d0a86402981112de5a150c0492d220cd3b429a08128b248b986754310239c4838115092210c0c2094064038407e0c9) (c2bN (c2bN c2bZ
 (c2bU 0xe2c0a8ac24e84ea46a8ce68642152cf0a8624148280aa59e150c40a90500dcb43a29890520602b9687453102a40c038092211110c0a409208906105404a038807e08c) c2bZ)
 (c2bU 0x1841958d5d8d15951d14c848d0842a61d94c49024cd015cbc32a1908497488ab86753124090c485803241121090c08a048c062054038207e06b) c2bZ))
 (c2bU 0x1cc498c19480519c91855094550cc29da6150c840ca60453b4c2a189018cc02a7698543102319803152f6a8604260490a2a5ed50c048c0920b4d5baa181098118269ab7543012302303421289140d08a208c064019007e0e9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60cacea2ce8ae68284ca8646421809403205141090a209108c064052038207e00c) c2bZ)
 (c2bU 0x4877036105646574665735123423210a987645321087b0a1530eca84206d9a106ea1d9508c4227b025d43b2a098144d601b987653412074a891712eca62841109112e619d50c409d0220bdc4b2a09904492849a786540231760503805411209140a409206204c038407e12a) c2bZ)
 (c2bU 0x5d41cd45595a1d158d91d890d08c482a619d50c409bbc80d44b3aa0990375504a89675410326e2a0350f2ca84620dad212a1e59508c056b240c53b4aa0990344144a87695413205b82838054091410a0c208c064058431007e0ea) (c2bN c2bZ
 (c2bU 0x9c18c185d8dd15498514d4908c42e619d508c06612824dbb42a18814d8248ab7685421039b64838114092410a0c049028c062054038407e06b) c2bZ)))
 (c2bU 0x4756025676748153977653658412334210a9876531420259405530eca628044ae806a5e1948d04093c4254bc3289a10123882b987654231020692172f0ca8642030d20ae619d508c4090a285cbb42a190811e4429a867534210254611350eca624804a4c0ae5da1508c40809285cbb42921880c6248b97685124301804858112210c0c08a4054038207e1a8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x32b438833a1bb2ba2998aa121118843cd329a0904f6641a9876543102a2cc03530eca86421439142a5e194d040a5f220cd3c329a10850c2489a8765431029724838054092111210c0a4091062054038407e0cb) c2bZ)
 (c2bU 0x389bb1032baa42bb232baa1909218854c3b28a118422908b98675423108308a1730cea64821025112e9e194c8501f71414dc3b2a1180b912509b87650234170e4858034091210c0c10a0494064038207e0ca) c2bZ)
 (c2bU 0x6771856061556658447584312234230b98765432105b0c83572cea84620b7d806de1a950c4816f2245bc352a09902dd444b786a5410325b8882f70d2a62480b6c909ee1a9508c056d120d5c3ca992082d10c49b67a5321405b21858214093030c0a049406405102a007e12a) (c2bN c2bZ
 (c2bU 0x599c41c49d1949951508cd094c42a259d4c49025e4214dbc32a11884862849b78653204197a505803411241120a049408886204c038207e06b) c2bZ))
 (c2bU 0x149a1815cc055d589521d8d050d08c842a61d94d0840e2c8254c3b29a0901c5902a98765342102eb089530eca682405d610aade1950c84129b0255bc32a1890253602ab7865431024a4c0374ed0a86420849112e9da150c4810922155bc329a10824c284ab786534120498505821411140a409106204c038207e169) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0c28aecb0acceaa268484646218034112051090c0a409108a062054038207e00c) c2bZ)
 (c2bU 0xec40aca0c2ece6e84c6a8268a84642152f0ca8642103210ae61d94d0842062215d43b2a18903bd3029a78653412077a505809421241110c10a209404c038207e08a) c2bZ)
 (c2bU 0x2b3b80b23182a322bb1a39a092910984c533aa18903a8848b8a7654213078ea05512eca86240f09406e61d94d0481dfa444c53b298a1032114498a76531240714285809441221104c208c061058234007e0ca) (c2bN c2bZ
 (c2bU 0x300acace6c8aece6886a424684218114052210c0c20a0894064051038207e00b) c2bZ))))
 (c2bU 0xc0ea2a0f026a8c0d024eac4906a86448621530eca8426035f00aa61d950840c6be00cd3c32a18900d6a029a7865431021ad403350eca8462034552269e19508c40652a14d3c32a11808ca541a7b8652431018aa114f70ca268402fd40a9ee1944d0085fa80d33cc29a1080b1448a679852413014c8854cf30a482062991061ea5950c8404d0c843dd328a19009418287ba65143021283030f52ca86420208541a69e14d0840420a434d3c29a09007714269a785341020ee2832091110c0c2094064058807e288) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x409415d198d591d8c98d49050c842a25d950c04a81a20d4c3b29a0814ef281a98765431029524838054112091210c0c20a1094064038407e06b) c2bZ)
 (c2bU 0x18959c5c195118dc95cd854d0c90842a59e150c4820a600d4bb42a0990413444b9678540123824883152cea62480f70c0a6a1d9500c8582180cd343a9892037c2829a687541230662503409241121084c10a209404c039007e0ea) c2bZ)
 (c2bU 0x195c149995cc6191551dc98c4c910c8426a1d95084c16150154bc32a1180ac0a01a8976532410552a094f30ca8246091540aa5e194c904119a225bb44aa09182164429a78653421049851134f0ca8426092ca0a6a19d50c8410c9244d433aa11882972449a8675421304304858112211090c0c2094064038207e169) (c2bN c2bZ
 (c2bU 0x1c58ddd4145cd945d914d0849188c25e29950c08655c40c3d5b2a1810caa18169b785430128f2283841421209090c88a209106405041c007e06b) c2bZ))
 (c2bU 0xe0c280c2aaec648ece2906a84a68642c1530eca8642083f0069e1a54904c1074245c3cb2a118820d490b789653240141890312f6ca682406b4a2225add4c8500a914153c5b2a1188177190a78b652134030a305421241108c40a108846821c007e109) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x206c08eaea8c6caac46828464218034212111050c0c10a2094064048838207e00c) c2bZ)
 (c2bU 0xb32a3a8339b139b392292a189920854c3b2a1890461c02a98765432018c1803530eca8624100110a2a5d950c481df94145cbb2a190843c2509b8675341206e84854092111210c0c10a2094064038207e0ca) c2bZ)
 (c2bU 0x10406ec2ac8ea50ce8eaca268846421350cea68240e5640a6a19d4d0409cac80dcc33aa1908392602b9867543201724c0352cf0a86420d4110aa59e150c805a8220cdb43aa190836f2829b6875432016de5038094211110c0a2094064049038807e10a) (c2bN c2bZ
 (c2bU 0xc08ce2cae8caa90caea2846466421350eca682053a1806a619d4d084275224544b3a9a0814c04418a976534102940503805421241111088a209406104c038407e08b) c2bZ)))
 (c2bU 0x2838b03b28b2b1c8c23ab9232c111a219084d343a992081429909a78652341027f30534f0ca468024fe6066a1d9508c409b4884d43b2a091812d9029a87654120325b20352f0ca86420436242a5e195084c06f44154bc32a10818de881ba678523410284a9174ed0a648204fd50ae9da14c90049faa0dd433a92188136508ba86751423025aa05750cea284064b5406e5da14d084086a245cbb42920980de442b97685241031bc883530eca86420268642e61d94d0840758c45d43b292188094182ba876524301128303530cea864203ac542e619d4d08404d0a44d433aa11880941429a8675423011282838094110c0c2094064058807e348) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x2e4ec4c22cc4864a26aa8861841405303090c82a089206405102a01c007e00c) c2bZ)
 (c2bU 0x303930bab2ba41baa4319298922190854c3b2a189042c548a9876541320860a8934f0ca842610ad506a25d94d084211a84544bb299208427504a9876542103840a03530cea86421019122a619d508c420ea2254c3b2a1081c05441a89765432107b0311530eca84206f58606a25d950c8419d0a44c533a99208395144a98765412036482838054112211090c0c2094064058407e1ca) c2bZ)
 (c2bU 0x38329830a9ba331aa3bab09221929085cc33a9a090338c02b986753410266f802f530ca68240bf220aae1d94d04819b30155c3b29a0813356017b9685341205d44854112090c0a2094089064052038207e0ca) (c2bN c2bZ
 (c2bU 0xe2c6eca0e286ca2ac848a62c8464130f4ca86043346205e2ad94d040a680c0bcdb421a8904c814889b765430128de2838114412090a0c88a409206045101c007e08b) c2bZ))
 (c2bU 0x280c332b0438a28a3c24332a2119189905c3cb29a081278b04b87965340124f160570f2ca682049dec066a1d950c8413b5024d43b2a1890276a029a8765431024eb403314cea684209da4126299d4d04813b4814c533a9a0812759018ab675432104e8609156cea862409d0c0a2ad9d50c40939980c53b4aa19082692508b76a5432102f648916ed4a862405ec90a1ea594d0841348c443dd329a10817b18487ba65341202f6305841121090c10a209825402c007e249) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x181855d91e159d154c50908c84c2de6191484c28fa814b543a2989051d148a8967540231a382858034052091410a0c209108c064058232007e06c) c2bZ)
 (c2bU 0xe02c628d0ae4c6cae848aa4686c212d70ea864211ef806de6194d08423d600bd44b2a1890479a01ba9865342108f2c032051410a0a409088906105204c038207e08b) c2bZ)
 (c2bU 0x6220ea44ccf08aac6ae8ca84866241512cea68240f7e40aa259d4d0409efc80d4c33a9a1083dd502a98675342017baa0352f0ca86240cad20aa5e1950c40995a40c53b4a9a1083271428a76953420164e283809441121090c108c062058834007e10a) (c2bN c2bZ
 (c2bU 0xc48ee646ac48aca2864c6a8218054092110c0c90a4092062054038207e00b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLLLRR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x6736067526464327542531524310a9876543102a0d8034112091410a0c04a109208c064038207e02b) c2bZ)
 (c2bU 0x18559d101d8d61ce55d19490c4c8842a5da150c08604600dcb3c2a18903f54419a86753412069a611350cea62480dd4c0a6a19d5048c18f180cdbc32a091830c2829a6875402315c6503409221141084c20a409104c038807e0ea) c2bZ)
 (c2bU 0xc1082930e06e4ceb0ca4aec8a46264821530eca86420ae3006a619d490c415142454c33a91a0824a844a986751430247d083730eca82460a7d242e61d95004c91ca40c5cbb2a19081fc290ab9765342104fe511570eca684026e8a062e59d50c8413d92855cb3a9a1081f8248ab867534201380483405221140c08a108c064038407e189) (c2bN (c2bN c2bZ
 (c2bU 0x300b33ab239a39aa09a91a9120854bc321a8815224489a876453120a444a18054032211110c0c08a4092061054038807e04c) c2bZ)
 (c2bU 0xcec2f0cac90a2eceaa8466842461512eca6428128a20ae25d94c900652242534bc2a099049c0d0a98765412308fa185803441221088c20a048c068251034007e08b) c2bZ))
 (c2bU 0x2e0ae2aec40c484cae82c46a8862616f12ca8642078d2429e2594d0480efa414d43b2921881812488a976523401318489152eca2468058c90a5ea19508c04da0a844d3b291a0095914497a86521430298285883421241108c40a107021c007e109) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe062ac8ec4e86ecc2a688a464218034092111050c0a2094089064052038207e00c) c2bZ)
 (c2bU 0x3b1028b3039aa391b3b228aa1a1910854bb429a10845bc02a97685342018b580352cf0a68240fe910a2e5d90d48421e1844d433a9a10838f3029a68754321074c505409221141090c20a409104c038207e0ca) c2bZ)
 (c2bU 0x31031ba33a8a133a2a398a1aa9190854c3b2a1908382908a89765430126f120374d0ea80426e1d806e5da150048dc2220cdb43aa118834d2849b6875431206925038094051210c0a2094064049038407e0ca) (c2bN c2bZ
 (c2bU 0x60641756385663775451243324210a98765340129bac03821409205141090a409106204c038207e02b) c2bZ)))
 (c2bU 0xc470a08ec72ac90c52d02e8e6a28a4624150f2ca84620486212a1e595084c090c41543cb2a1881115881a79685423101710894f2d0a842602e210ade259508c4090a425bc4b2a1098121482b789654310222a90372ed0a846202e1112e5da15084c05c2214d3c32a19080a02889b78654231013e50936f0ca8426027ca0adea1950c840500c453dc32a118809f184a7b8654213013e305811441220c20a406821c007e208) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x70670673165465437515324432210b9876531240a30a0552f0ca86241444a42a5e19508c426f14254bb42a11884e82449a678542130a2a4858094032211050c0c109408a064038207e0ab) c2bZ)
 (c2bU 0x30b0932821b0b1ba2a1299a90a054c3b2a0901c2aa0197a865423107e43218092051110c0c20a4098268854007e04a) c2bZ)
 (c2bU 0xc2c102a8ea2f08ea6e6c6a84486241314eca86420c42422269d950c40987c80d44b3a98a1030a504a897654130260ea0350f2ca84620c09212e5e1950c8057ea40cc3b52a19082f0148a97685413205d2283805441121088c108c062058434007e10a) (c2bN c2bZ
 (c2bU 0x1c588589c1589945490cc5150c2ea1d950c842320644c533aa11884640c4a98765421308fe185805483211140c08b028c06405202a007e06b) c2bZ))
 (c2bU 0x33a8339aa3033c10ab11a3a8a191218854c3b2a1081a65a01a97865431204bea8952f0ca86240951506e25d94c508127a82544bb288211a46501a67985314204528894cf30a4082682d1065ea1950c840f80c843d4b29a1081db18897a865321043b2303512eca8624067c5426299d4d0480b90a4544bb2992081a814498a675320142e22838112051090c0c2094064058407e1c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0640e28ac48a6c2a4688ca64218114032051210c0c08a2094064049038207e00c) c2bZ)
 (c2bU 0x38b30bb2bb00a42a32aa119a1091853cc32a1890469881b97865342108d89038114412090a0c04a208c068251034007e04b) c2bZ)
 (c2bU 0x600dc599595c591e15d14d090884c29e61950c841ec44453c4b2a18813d6881a89765432107a4a89512eca86420f21506629d94c9041e32824c53b2a1900bbc501b896754312074a891512eca82640c31112e259d50048d71a20cc5b3aa099036f14498b675401236362838054092210c0c4092061058434007e16a) (c2bN c2bZ
 (c2bU 0x21d58e11c1585599cd0550c890c48269e1950c04a7aaa1544bb2a10984f1502a798653412099889152f0ca8426135110a269d914c842738a844d3b2a118847514489a765421309162858094052031210c0c2094064058231007e0eb) c2bZ))))
 (c2bU 0xb3a013b0c2b39c2b2ca1c42a3a919a09054c3b2a118810da04a987654213021b405530eca84206436806a5e19508c4085c4254bc32a109810b882a9786542103217103530eca86042411312a61d950c8048226154c3b2a19081044c1b78965423102049096f12ca8426040920ade25950840c81240dc4b3aa11880f9444b89675421301f2885712cea842063e51069ee19508c40740c253dc32a10980e8182a7b865421031d030370d2ea8642038c342de1a5508c40420625bc34aa10980840c2b78695421031081838112210c0c20a4069054007e2c8) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1c2bb22b0322aa1928b0a199105d43b29a09050a0c8a98765431029961838114413090a0c84a209406105202c007e04b) c2bZ)
 (c2bU 0x480ae2610aececac48c8ec28a64642152d0ea8462106d812a59e150840e0c300d43b4a9a10841d448a8769542103832883530eca84620f7cc12a25d950480d87180cd343a99208382284a8796541203676503805411241121088a209404c038407e10a) c2bZ)
 (c2bU 0x32b283a8b2b13a433a1c299118a218904d43b2a1188268882a987654321055c689530eca86402ac0d0a2a5d9508c416498245cbb2a09182c53028b976541302572603370cea64820aa49126dda1504c812292144d3b29a1081dd1888a976542310504309350eca8246077060a2699d4d0840e28a4454b3aa11881f31449a8675412303882858094112210c0c20a4098254007e1c9) (c2bN c2bZ
 (c2bU 0x1840511c551dcd9d4cd491894c8426a19d50c08659d00dcc33a9a009491441a98765431029045038092111210c0c20a0494064049038807e06b) c2bZ))
 (c2bU 0x21017548635486264795376645323120a876954213046f08550ed2a842068de1069e2595084c11a24153c4b2a1081a34481a6879543210464891730cea842608b510ae619d50840d16a20d4b3c29a1081e7248a96785421302a848552cf0a842065509069a5e14d0840c90a4534bc2a109816a142a69785421032d4283809441221110c20a407081c007e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60533865176575415423642213098a67453021a362a1805441203121090c209088c061058234007e02c) c2bZ)
 (c2bU 0x301bab28338c12133bab20a29912188544bb298210c1f504a89765320418b8a05530eca64820fdd112a61d94c050a0a22154c3b2990824534418a79653401283e51114f2ca60429170a0669e194d0805fb9244d3c32989204532429a7865310248284838114092031050c0c209406403a007e14a) c2bZ)
 (c2bU 0x76677061506714651745314232543207b9a6541230760503374ec8a2640e60942ae5d94d0841781244dd3b2a01892da24198ba654132075e3093174ca82460eb860662dd94d0481b38a4545bb298a103421449ab76540123626283885441221110c08a409206041c007e12a) (c2bN c2bZ
 (c2bU 0x5607137465767756334125422130a987653142098108950f2ca804631ae10ade6194d084277a845bcc32a19084c3148b7986540231904285803441221110c209048c060858234007e0ab) c2bZ)))
 (c2bU 0xbb1b03891ac3b22a93aa4329221891854b3c291a0816aa04a96785234012c340350ed2a268405ca112a1da540d048b8c20dbb4c29a108168488b76985340212be9036cf12a862405c1142dda294d0048b7a20db43d2a0918165150b687a5302412b8283805241120c40a087044901c007e149) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc02c0acaeca8ca8a28648644621803411241121084c20a109406084c038207e00c) c2bZ)
 (c2bU 0xc3103388142a930aba91a18a2185d3c32a19084362908b7a65431206ba50516f4ca86204d74a065e9a14d08421b0a44bdb529a09035d14297b6a5341026ba283841489221110c10b088a06401c007e0ca) c2bZ)
 (c2bU 0x7016406154217742657655233426310b9867541032693802f134ca84620d22211e26995084c179c4155c3b2a18903476017ba6954231068c4894112210c0a0894088464052038207e0aa) (c2bN c2bZ
 (c2bU 0xcc0e62ac0a8e8eaca6a4268846241512eca8426136540aa5da14c900635a2254bb42a10984d344297a865321409723058034052091210c0c2094064058229007e08b) c2bZ))
 (c2bU 0x30ba340ac2b98423b0aa39b211a91890543cb2a109829cc02a87965421035398034f12ca68420a59222a1e595084c149241543cb2a1081a92481a786953421051c89150ed2a8426082910aa1da550840d05220c4b53aa1908275288897a654213036450512f4ca842066c8a061e699508c41368c843cd32a10981a1182879a65421033423034412111090a0c20a406881c007e1c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xec88ca4c2c8a24ca6a6426818214112091050c0c40a1098868452034007e00c) c2bZ)
 (c2bU 0xaecac6c80a6ca8c8264426a841811485221140c08b028c064052029007e00b) c2bZ)
 (c2bU 0x195c0c5958a189d51d0d904c9490c42a61d95084c1f3b214dc3b2990a03f1602ba8765410327d8c03730cea68420c2d122e259d4c4901ef2214dc33a992083382449b8675321407004858094112050c0a4092062054038207e0ea) (c2bN c2bZ
 (c2bU 0x3032b03a0c31ba9a2b0aa119a11085cc3b298120cfe502a968754231094a50952d0ea84207358a06a5da14c90063b1224d33c2990a04e42429a7685321049304838094212031050c0c109408a064039007e0cb) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLLLR : E19B.Tree :=
  c2bN c2bTLLLRL (c2bU 0x30c3abb11834288133a3a0b4122992a09853b44a98210869844a76895302410d30854ed12a604281a6106d9e614c108434a425b3cc298120869482b67985302140d2903730cea86420164c42e619d4c90402a1825cc33a990a0054302b98675321040a860330ed4a864200e494261da94c9040161224c3b52990a002c2429876a5321040584836f14ca864200e4642de2994c9040160c25bc532990a002c182b78a6532104058303821511240c40a901c007e247) c2bTLLLRR

set_option maxRecDepth 100000 in
private def c2bTLLL : E19B.Tree :=
  c2bN c2bTLLLL (c2bU 0x578164745601378056245128967533221340a987654321005d809530eca862400bb00aa61d950c80416d4254c3b2a181082da82a8967534102059503350eca846200ae8126a1d95084c015d014d43b2a108182aa019a78653421005311134f0ca486200a221269e194904c0144414d3c329a081027881b8a7653421004c5a1714eca68042094b12e29d94d0804129613dcc32a19080242907b986542310046508f730ca8426008ca09ee61950c40811140bdcb42a19080212507b869542310040488f70d2a8426008090aa6e194d08400f8c4545cb29218801e184a8b9652413003c304d314ea86420074341e9ae14d08400e86434bdc29920801c0c4697b85321400381852210c0c10a8294064007e3a7) c2bTLLLR

set_option maxRecDepth 100000 in
private def c2bTLLRLL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x18185815cdcd551d951450c908c842e1e5950c84281a40d4c33aa1881478301a9768534102950483805421241111088c10a208c054038407e06b) c2bZ)
 (c2bU 0x6e04eacc2470a8ea8c248c86a621734eca84620fc940aea5d950480df4280dc3d32a11883e6482ba7965412037d2903811483221140c088c064052038807e08a) c2bZ)
 (c2bU 0x13033a2bac30a329a1ba13b09a29190854c33aa118829e842b9786543120558c0572f0ca86204aa9806e1e5950c84154a44543cb2a10982a5482a9876532410508609512eca82460a00c0aa5da1508c41391284d33c2992081aa2449a678542130352485809411241120a208c054038207e149) (c2bN (c2bN c2bZ
 (c2bU 0x2c6e40ce8e8aea6a46c88264a218054032111210c0c10a2094088864058407e00c) c2bZ)
 (c2bU 0x31bb11332340aa3a98a2929a099054bc329a108493881b879654312092c903805421241090c10a088c068254032007e04b) c2bZ))
 (c2bU 0x3039a82b9329300a3c31aab20a12198904bd432a09181a0902a69875413023332034d12ea8462060220ae619d50c840d13015c4b3a9a1081aa508b8967543210352a05712cea864026a1406de9a14d0840c78a45bd34299208186144b7a6854231030a2858094110c09408a064058232007e149) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60a2cecac8aee86c482a86426418054032411110a0c10a208c068454030807e00c) c2bZ)
 (c2bU 0x6305674471657648763515423223109a87654312074f085350eca86204e9e106a61d94d048227b0154c3b29a08144f601a897653421075e905512eca68402ebd2062a59d4d08421d92445cb3aa189034b2428b967543102696483821409241110a108c062054038807e12a) c2bZ)
 (c2bU 0x38c3223830ab43422bbaa299109a1905c4bb2a1900b64a82b89765432016c7503172eca68420db280a2e5d94d0805b5d00d3cc32a189036a882a79865431026d31035730ca68240da0a0aae6194d0409b3940cd33c2a19083580d06a8b75341205b21858112210c0c20a8294064049030807e14a) (c2bN c2bZ
 (c2bU 0x660137075426764653215344532109a8675341029b4c038054092111210c0a2094064049038207e02b) c2bZ)))
 (c2bU 0x3627756148637504268534684745123120a879654312014388950f2ca8642028710aa1e5950c84090e02543cb2a1890121c02a8796543102241803530eca846202da112a61d95084c05b421543cb2a118811f484a879654213023e9054f12ca86204451206a25d950c84059a24544bb2a19080b2444a897654312016488514f2ca86420274a1229e5950c4804e94143cdb2a118809b184879b6542130136305441221110c20a406821c007e228) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x19414d5d45d9d0d194508c918c482629d950c4828ac80dc4b3a9a10850f44897a86453120a1a3218094411110a0c20a049406105822c007e06b) c2bZ)
 (c2bU 0x166752054676356478323524143210a9876534210849805530eca6840308f006a61d950c481ffa2145cbb29a0903b82829b86753412063a4854212111090c0c10a2094064038207e0aa) c2bZ)
 (c2bU 0x8418c4c99d1985551d14d948502e9da150c805673025d3b42a1810ace602a968752410359ec038214113030c0a409906a054007e069) (c2bN c2bZ
 (c2bU 0xc40cace2ac84ae8ac28a66844621512cea624812de10a6de194d0086391444dbc32a09904882849b786532041970505811403241120a049408886204c038207e08b) c2bZ))
 (c2bU 0x62405760517683845634672135423210a96875423104710a172f0ca4268092580ae61d9500c4923300dbcc3290a182455048a79653421038251114f2ca624807f4a0a69da1508c40d01284d3b429a108173248a967853214033a4858114092051409208c064038207e129) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe20cacacec88a684ac264864218032051210c0c20a1094064050849038207e00c) c2bZ)
 (c2bU 0x2c0caad06e4cc8e6e4a884a6264821512eca8462117a242a61d94c5082134425c4b3a9209845e448b986751324084c885750eca86420f8ca426a1d94d0482261445d433aa190844c2509a8675341207c64918034052110c0c08a2094064038207e10a) c2bZ)
 (c2bU 0x6e06ce2accae8ecaae86a428846241314eca68420e56122a619d50c40992420dc4bb2992083c3504a8b76542301784a034f12ca64820f01212a61d9508c05dca40c4dbb29920839b14498b675431025c0283805409221140c208c064058431007e10a) (c2bN c2bZ
 (c2bU 0x1841599d4ddd915d0d0d4848d0842a61d950c80678440dcc33a9a100ca74419b8765431208ec4838054212110c0c10a2094064050838407e06b) c2bZ))))
 (c2bU 0x2b13ac238b0329b1a3c22b43922099189053cc32a10980c3c02a798654320118580352ed0a846202da142a5da15048c056c214c5bb2992080c150498b76532140180a05316eca642082fd40661ed94d08405f2444c3db2989200bd4828b97653241013e609152eca6482022cc0a269d9508c40400a834dc3a9920808514469b875312400f0285441211108c208c058234007e1c8) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x18184191cdc9591c8d544c9090d442a61d94d040a80a20d4c3b29a0814f0281a987653410294e4838054112211090c0c20a1094064038407e06b) c2bZ)
 (c2bU 0x6075464638715467567351532432210a9876531420810c09530eca64280ff980aa25d94c50820728254b43aa10983652908a79653412064851114f2ca64280ddca0a29da54d084172924453b4a98a1039c2448a76953124061c4858114032051090c09408a064038207e12a) c2bZ)
 (c2bU 0x65708424651784655372753132436210a978654321057f403712eca42680a9540ad9e254c50814aa225bb44a9892022e4429a78653421047e51134f0ca64820a8ca1269da14d0841069244d3b429920822b2449a7685321405264858112091050c0c2094064038207e129) (c2bN (c2bN c2bZ
 (c2bU 0x78065574646564253143232109b876534120a484918034052111210c0c08a409108a062054038207e02d) c2bZ)
 (c2bU 0x15053564765476537623414232109a8675432109514038112051210c0c20a0894064049038207e02b) c2bZ))
 (c2bU 0x700ca28ec4064e4eaea2c4ac86826150f2ca84620815212a1e595084c102a414d3c329a0811e92486a7985423012b2488d4f30a8406256490a269d94d0408ca0a444d3b2a118096d14489a765420312da285883441221110c20a407021c007e109) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x6065674165374731342534225109a687453021a344a18114032051210c0a2094088864051038207e02c) c2bZ)
 (c2bU 0x32ab8b382993aa9c39230921a19308544bb2a189045ec01b98765413207f4889530eca84261151109ea6195084c22514145cbb2a109843a2508a9765312406fc4854092051210c0c10a2094064038207e0ca) c2bZ)
 (c2bU 0x2420ce6caaed08a4c68ea68c844261530cea86402e5a406a25d94c5081c6282544bb2a0189389501b879653421060491172f0ca84620dad212e5e1950840d6b240c4bb52a0990342144a87695413206822838054091210c0c408a061058434007e10a) (c2bN c2bZ
 (c2bU 0x1a032b9a8a3a32b3a0ab121190985c4b3a9a0904e9501b79685432109cc2a18094212110c0c4092089060458234007e04b) c2bZ)))
 (c2bU 0x4e820306c4eaea28e8ac6cec6a84261152eca486205024122a5d94904c0a0481454bb292081940901a879654231028110950f2ca8426050220aa1e5950840ca0440d43cb2a11880d3484a87965421301a690550f2ca8420634d2062a5d9490c4069982454bb2920980d33028a9765241031a66038114210c0c40aa059034007e188) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe2c042e4a6c2ac66a848ca26481803441221088c10a408846825203101c007e00c) c2bZ)
 (c2bU 0x522357476125766356134451230a9786541320861121530eca826410a6206629d95048c1f40c844d3b29a0903d218898a7653012479c3038054112090c0c20a4098868454007e0aa) c2bZ)
 (c2bU 0x2ec4084c0ea2ca42c86a4828a66150cf6a28460bbc922e5da944c9018c9214b45baa09182ef190879a6531240632305805441283110d02a408a06081c007e08a) (c2bN c2bZ
 (c2bU 0xc130bb10132b28a91a209a9a053cb42299084ca0d0897ba5341028c8183811485221140c20b048c064050829007e04b) c2bZ))
 (c2bU 0xdd85820551c5609e561989c9150cc84269e19508c4138d024d3c32a1098271a029a7865421034e340350f2c8a64209b6212a1e5914c48136c41543cb22988126d881ba8764523104e2c09750ec8a42609c580aea1d914840d38b00dc4bb2a190826d504b89765431204daa05712eca862049b540661dad508c41351224c3b5aa109826a2429876b5421034d44838112210c09408a064052039007e1e9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x100cacecea2c8a8e268a484642616f30c8a406347940a9a5e150c4828e8a44b53c228190d1a14497a68540231a362858094052031410a0c209108c064058232007e08c) c2bZ)
 (c2bU 0x2e0e8a8ecca8ecc8aa8642644621530eca620851e280ade1a550c04a36a245cc33a9900a474441ab8765310428e05058092411110a0c20a049406024c038807e08b) c2bZ)
 (c2bU 0x388b940312a3b13a8b121aaa189855c3b229900bab1508b9675324105ec289172cea84260b6050ae9e194d0805ae8645d3c32a1180b630c4ba786542130632185883421211140c08a409207024c007e0ca) (c2bN c2bZ
 (c2bU 0x2ca4e0ca8ac466ec8684a2c86421350eca86241372122a61d94c850259c215cc33a9a0094f8448ab8765423109f4509809403221140c04a409206104c038207e08b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLLRLR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1098501d5990dd588c4d94d490842a61d950c40a82e00dd3c329a1084822819a7685342109004834112091410a0c04a109208c064038407e06b) c2bZ)
 (c2bU 0xe280c2acab0e886ed02e664ac86424152ed0a86241017006a5da14c904201222543b4aa10983ff442a86795423107e6882f14d2a86420d54521e61a94c49016e8a13c34d2a099034f0c47869a5312405f21854052091410a0c20a409107024c007e10a) c2bZ)
 (c2bU 0xca0a8ec8cf0a2aceae66ec826486442152f0ca86420a72142a5da150c80511c20dcbc3298a102b5604b9786520134568c034d30ea42860a411129e6194c104905a20cd43b2a19082863108a976534210386611350eca642086f8c0629e594d0840e3144453cb29920827b284a9786542103380503811405209140a409204c038407e189) (c2bN (c2bN c2bZ
 (c2bU 0xe0ec0caea8a668c684ca28464218094052111410a0c10a409206204c038207e00c) c2bZ)
 (c2bU 0xec20ae266ca8ca2ce88a644c2846112f4ca8206528220aa1ed950c40a4fa445c33caa1018c9c450b98765320148fc883809441221090c04a406885203021c007e08b) c2bZ))
 (c2bU 0x31b2838b432c0a384289b21b8a922191054c3b2a19009e4382a98765432103c6703572eca86240760c0aae5d950c804ea980cdbd32a19081e2288ab7965431203c250556f2ca86204780a066e1d950c840e98e255bc32a11809ce1c2b78965423103843096f30ca846206f060ade619508c04db8c0c55bb2a19081b11508b96753241029c289152cea8426051c50aade594d0840bd86455bcb2a11881830c4ab7965431202b6185883421211140c08a409204c007e249) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x4eace402c8ca8ac2ca8686462418054112031410a0c209088c064058231007e00c) c2bZ)
 (c2bU 0x656517057363656745741423423210a96785432108b180372ed0a82641001112a59e14c85022a221454b3a989204433028b7964521308745214092411050a0c10a209404c038207e0aa) c2bZ)
 (c2bU 0x132831b93b438a1ab3a28aa1a118904c53b2a190838390298a76543201703203530eca68420df940aa61d94d0805bda80d4bc329a0902f54828976a5342105fe2858094111210c0c4089062058234007e0ca) (c2bN c2bZ
 (c2bU 0x260ea0ace8aa6c8c448ca28664218094052210c0c2094089064051038207e00b) c2bZ)))
 (c2bU 0x2ec8cae4e48c0ca2c8e9124a6a428660f14d2a862043be1421e9a54d00844742143cb529188208d841ba8695430121de8a174ed2a68402239112e5da948c05046a20d5bb4a9a0090ef248ab86954320111c489370d4a640282349061eda54d0408778a43c5b4aa181088e14278b6a53210411a283811441308d04a406201c007e188) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x3832b8328a399b2b9a0a2931a11085cc33aa0118d00502a9867540213a30a0352d0ea86421440a42a5a1d508c066e94254bb42a11884e4244a9678532014a284838094052211030c0c109408a064039007e0cb) c2bZ)
 (c2bU 0x260ac0ce6aa8cea4e46848ca268421530eca864210a240ae61d950c842022214d3c32a18903c72829b8765342106804858094111210c0c20a1094064038207e08a) c2bZ)
 (c2bU 0x3809b030ab9b30aaa3b2a22911a09904c533a9a09030d90298a6753410261920352ed0a68240bb210aa2d9d4d048185a81545b3a9a08130a501b87965342105f8905811421140c088c064058232029007e0ca) (c2bN c2bZ
 (c2bU 0x1607554676576337432451423210a987653421098b4038092051210c0c20a1094064049038207e02b) c2bZ))
 (c2bU 0x2ae462a4c04c8ce8aea6c688a4261530eca4826098e80aa61d949040d31d00d4c3b292188261888a98765142304ad105530eca2840695a206e29d9490c40fd8c45c53b2899201cf182b8a7651320439e3038092210c0c10a409a068854007e109) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x701652755647764564134321320a8697534021a361918034112411050a0c20a108c068254030807e02c) c2bZ)
 (c2bU 0x3c3022b3b2ab8b2b3a8a119189a103c4d329a010c6b881a87b65342018d49038114412090a0c04a406825103201c007e04b) c2bZ)
 (c2bU 0x70126766125824754745323543109a876543120791205350eca86204f4a40669e1950c805eac44453cb2a18903cb8828a7965431027a71038214090c0c82a1094064052038807e0aa) (c2bN c2bZ
 (c2bU 0x6271264726565454133245130a98765432109e71038054092210c0c20a8894064058431007e02b) c2bZ))))
 (c2bU 0xce6a8ad02f04ca0ea4ce8d0a6882464261512eca8642040f012a25d950c48081e01544bb2a1881102c01a97685423101f108952ed0a842603e210a62dd9508c4080a824c5bb2a109810150298b76542103200a0330f6ca864203fd22261ed9508c407f2424c3db2a10980fe4828a9765432101dc609152eca862403b8c0a5eda150c840720a843db4aa118808314487b69542130106285441211120c208c058234007e208) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x3b203a1c1bba30ab228929b10a1904c3d32a189050f882987a6543201a1d10330f4ca8624143520a5e29914c80685a40d434b9aa108508448b87694531209928858094112210c0c20a406825403101a007e0cb) c2bZ)
 (c2bU 0x650236385177435642751234456210a9876543120839405530eca8640306a806e1e594d04820f2415cc33a9a108336302b967853421061a4858092211110c0c10a408a054038207e0aa) c2bZ)
 (c2bU 0x1805d1d52140d9d89d90d909494c4c9042a61d950c84164e0254c3b2a18902c9c02a9876543102591803530eca8642090e212a61d950c48121c415cc33a9a108243444b9867534120486885370eca68420720a126e1d94d0480e414155c33aa19081c8244ab8675431203904854212110c0c10a2094064038207e169) (c2bN c2bZ
 (c2bU 0x650437561576542371324625413098a675341209632038114211090c0c40a048a061058234007e02b) c2bZ))
 (c2bU 0xe048c0c2acea48ce706aea8c6a28462416d12ea864208cf012da25d50c48119e015b44baa1881232c01a876954321046308950ed2a862408c610ade25950c841182425bc4b2a1890230482b789654310245e90312f4ca8642054ca1225e9950c480a994153c5b2a1908167184a78b65431202ce305421241110c40a208906821c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20c40a8e6a8cea4aec4828646218054032111410a0c20a409106084c038207e00c) c2bZ)
 (c2bU 0x303293b1bab40a22b41398a9922190854c3b2a091842b542a89765412308c2a05530eca80427171406a619d4d048208a2454c33a98920456442a79865423107b4309314eca6428112c60a6299d50c8421f0a8544bb2a118837a144a89765421307062858094052111210c0c2094064058207e14a) c2bZ)
 (c2bU 0x10ca08ae6caea28d0ec8a628644c6241314cea68420ea2422269d950c841ce480d44b3a98a103a6504a8976541230732a0370d2ea86420ea924261da950c841b00a444bb5298a10368144a87695412306282858054411090a0c108c062058234007e10a) (c2bN c2bZ
 (c2bU 0x19c419018d1d159cd15508c4c948426a1d950c80653420dd43b29a010cec4819b8765342018ee483811405221140c20a088c064051038407e06b) c2bZ)))
 (c2bU 0xed02aca210a48086f04c8a68864642ca170f2ca84620532c066a1d94d0480a5d0454c3b29a09014aa0198a67543210297221512cea8642052a4062add94490c0a498245d33a909a01493028ba7652143029060314d6ea2864051ca226de9948d040a31424353daa091814715097b6a53214028c285841105088c20a109824c034007e189) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0e28caeb0aeaeca24868646421803411205141088a209108c064052038207e00c) c2bZ)
 (c2bU 0x3830a020baab09b32baa19a9132190845cbb2a1890441a028b9765431028834034f2d0a684210ca1225e9a150c481acc214bd342a1881359841ab967534120882c05572cea68205105806de61950c842192485bd4329a090359482b7a865341026b2903809221140a108c06405104a038807e14a) c2bZ)
 (c2bU 0x625071606475267346533154423210a9876543120679211370eca82460d0180a6e1d9500c499eb00d4b3c2a09183364429b68754231063e5098094211050c0a2094064049038207e0aa) (c2bN c2bZ
 (c2bU 0x18c18595d119d150dd05488d4c842a5da14d080639c20dd433a9a100cd86019b7865430128d0503805421241108a209408906104c038407e06b) c2bZ))
 (c2bU 0x705610615752668475728154324432130b8976542310521805712eca84602a430069e1a5504c8147c2153c34aa098128f841b789654321051c9116f12ca8624087920ade25950c4090f240d5bb4aa190826a2509876b54132032c48530ed6a82604658906de1a950c841398a45b4bd2a10981ab142b697a542103356283411241120c40a208887081c007e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xec24cca8cca88a24664a82618054092211030c0c20a8894064058431007e00c) c2bZ)
 (c2bU 0x38b3923030b930abaa292189a29904bc532a189048b88187a9654321090c3038114212090c0c82a2094064050419007e04b) c2bZ)
 (c2bU 0x730631747566275327362154453210a9867543120679085530eca86420fc580a6e1d94d0805f8300d4c3b29a0903ef4828b976534120612485809421211140a208c064051038207e0aa) (c2bN c2bZ
 (c2bU 0x6cc2c0e8a6ce866ac28a46a4842174f0ca8624130ca22e9e195008c6469414d3b42a09904b42449a7685420318e2485421205141090c02a209088c064038207e08b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLLRL : E19B.Tree :=
  c2bN c2bTLLRLL (c2bU 0x306750524768754864815976348753124312098a765432100df209314eca862401be40a629d950c40837480cc3d32a190806c884987a65431200d9105530eca68204171522a61d950c8042daa254c3b2a181085b542a897653421009aa11512eca6842011d412a25d94d048023a81544bb29a08103f501a879653421007091150f2ca684200ad212a1e594d048015a415cbb429a108057448b87695234100a488970ed2a4628014910a2a5d950c84027188454bb2a19080483048a9765431200906050f4d2a864200905421e9a54d0840198a443d34a9920802314487a695321400462858214110c0c4058234007e327) c2bTLLRLR

set_option maxRecDepth 100000 in
private def c2bTLLRRL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x14185c158cc99d099508518d14c842a59e150c08682220d4c3b29a081477301a978653410294c503805421241111088c10a209404c038407e06b) c2bZ)
 (c2bU 0x1080caa6ce86ed0e268ca24ac8462414cf12a28604fe2122d9e615040c9fba485c34ba8a101b99288b869751240360850970d2ea26408b80a069e25950480da18c853c4b298a0136d184a7896531204634303803421241104c40a108886841c007e10a) c2bZ)
 (c2bU 0x2381338bb2ab439a1c33a2c28919a10854c3b2a18902b2a02a987654310256540352f0ca8640296550aa5e1950c8412caa0d44bb2a10982ab502a8976542103556a036f2d0a86420a611229da6150c4814a22153b4c2a1881294441a78965421304f43054f12ca842069e86066299d14c841388a84c533aa109819c14298a675421033382838092111210c0c2094064058807e1c9) (c2bN (c2bN c2bZ
 (c2bU 0xdd84195d119d4c54910d488c42a61d950c84291600d5c33a299085202489b876543102a3a4834092411110a0c04a109208c062054038407e06c) c2bZ)
 (c2bU 0x673075051764534365152442632109a867534120937403809241121090c20a049406104c038207e02b) c2bZ))
 (c2bU 0x3831ab282a3c40a2b2b23a1b2091189904d43b2899201c19028a976513240381203350cea284605621226a19d44c900d74214dc3b2a18901bf3108ba7653421037c603370cea864206909426e19d4d0840c59245c3d3291a081bd184b87a6523140378305841409120c04a109825402c007e149) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x602ac6c8eaecea8ca28484642618034112051210c0c4090889062058234007e00c) c2bZ)
 (c2bU 0xc82cc08e44e8c4a8ca42a6a68621570eca86402f30c122e9d94d0085ea1814dbc329a100bcc2849b7a65430217a8505885421241110c10a209404c038207e08a) c2bZ)
 (c2bU 0x19601d519a0e145d1a19d448d0c90482629d950c841bd48444d3b2a1908377901b89675321406e8a05712cea86420db5406e5e195084c1b1241543b4aa09902d31448a7695412306d02858094051210c0c4089062058234007e0ea) (c2bN c2bZ
 (c2bU 0xc208cce86c8ea86caa468264a421350eca8046337a80ae5da150084e66a20d4c3b298120c94282a98765312049a45038112031210c0c08a049406404a039007e08b) c2bZ)))
 (c2bU 0xde1592055d5d18194dcd22159c904c84829e25950c48077e2253c4b2a19080efc42a78965423102638094f12ca842604c700aa1e5950c40898600d4c3b2a19080ae844a987654312015d0854f12ca864204bd222a1e5950c8408e242543cb2a189011c482a8796543102224903530eca864203d5122a61d950c84054a2254c3b2a18900a9442897a654321012c50912f4ca86240258a0a1ea594d0840750c43c54b2a190809118478a96543120122305411241120c40a206821c007e268) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1dc059561194d94d9d0c5909088c42a61d950c40a8bb00d4c3b29a10850f4489a786543120a1e4a18094052211110c0a4092061054038207e06b) c2bZ)
 (c2bU 0x5995d14189cd9c99d50cd50848d042a61d950c84213600d4c3b29920840a444a98675321407f488536f0ca68240fbca222e5d94c8501e09414dc33aa19083512489b86754123066c4854092051210c0c20a1094064038207e0ea) c2bZ)
 (c2bU 0xeac08acecad028b0ceae82864466241512eca68420b9a422269d950c48172c80d44b3a98a102e4504a89675312405c4a05512eca82460b81406a5e194c49016ba414c3b52a18902db148a97685314205a6289821441109084c108c062058234007e10a) (c2bN c2bZ
 (c2bU 0x18411a155d8995099d4c9084d04c26299d4d040a60c80dcc3b29a100cc0481a7b685430128e22838054211090c0c40a2089061058434007e06b) c2bZ))
 (c2bU 0x1809d505d894188d4d915904cd48502a61d950c4092be00cd3c32a0990257a0287ba65432103e83212091110c0c20a4098468254007e069) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x104c4e88cca8a6a2c2a8466418114413050a0c82a209406105202c018807e00c) c2bZ)
 (c2bU 0x806a20ac4a8cc8ace6c624a842614f12ca648210c1212a1e594c805214a40bd4c32918a04303028a9765231048526038114212091050c0c40aa059034007e08a) c2bZ)
 (c2bU 0x1d0981909d855d09590c495504cc26e1d94850c1e79824dd3b2901a0bce301ab7865124307965098094112a1140c20a409824c030407e06a) (c2bN c2bZ
 (c2bU 0x2761766462574554133245130a98765430129eb1038054092210c0c20a8294064058431007e02b) c2bZ))))
 (c2bU 0x322c28313a2b0329a4bc09a9338919a09054c3b298a100dfa02a97865234101bb10952f0ca2684036a20aa5e1948d0046bc40d4c3b2a19080d44d0a987654321019c9856f12ca86420325242e1e5950c48061a415c3cb2a19008bc481b87695423101708a172ed0a862402c110ae29d9490c40488c45bd43291a0809d184b7a8651243012030572d0ea8462020c342d9e61490c403c864533c4a992080800c4b78695214300f01858112210c0c08a4068254007e248) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x26762045632574334165524310a89765423109e83098094112051210c0c20a9094064058207e02b) c2bZ)
 (c2bU 0x6eea8c60ae4e8cc4aca6ca8424682152cf0a86421063006a5da1504c820ba22454b3a989203de3029a687531240700505409241121084c10a209404c038207e08a) c2bZ)
 (c2bU 0x19d4095d94218591cdd5159cc4c910c842a61d950c4816044854c3b2a08192bf881a978653421055491152f0ca68402919206e619d4d08415b2245cbb42a09812b44419b876532140588605350eca46028b0cc066e19d4904c1559244d433a990a02502429b86752103448e4838054092110c0c20a4054038807e169) (c2bN c2bZ
 (c2bU 0xc45d6115d61d1a18d9508c9048c2a5e1950c80656c40dbc4b2a18814af481b68795342018f2183805441221090c10a088c068452034007e06b) c2bZ))
 (c2bU 0xa2cece2aca0ca8ea7123068648864241530eca8642079310aa61d950c840f1e20d4c3b2a1188222c02a9876542301443803530eca84620852112a5e19508c410742154bc32a1180a0a841b978654321044089172f0ca8642087d10ae5e1950c8050f220dcc33aa11881b11508b9675324102a0289152cea8426051850ae9a1d4d0840bd8645d343aa118817c0c4ba6875421302b6185421211140c08a409207024c007e209) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60ca8aae2cc86ce2c8a46484261805441203121090c109088c062058234007e00c) c2bZ)
 (c2bU 0x184194159ce1508dd1c98914c4d0842a61d950c84230484544bb2a188145e901b98675423108b4889730cea84603161106e5e1950048e24140d5c33aa190843f2509b8765423107204838054091210c0c10a2094064038407e0ea) c2bZ)
 (c2bU 0xe02c808e2ce4ca248ecea4a66a82641136cea86420e6e42226d9d500c49cd480c53cb29a090344888897a65413206d310952f0ca82046c56206a2d9d50480dcca80dcbb42a1890398450b97685430126a88838054210c0c1094064058432028807e10a) (c2bN c2bZ
 (c2bU 0x58a09d841c55949148c54cd101eea6114c842650645bb4c2a11884ca0c4ba97654230193c1838094413050a0c84a209406105202c007e06b) c2bZ)))
 (c2bU 0xc2eca881024d0a8ec6f22aae646a48246112f4ca6248051220a25e994c4810a2440cd43b2a118810d6109a8765312401bcc05350eca624083798066a1d9508c40a01684d43b2a118813c2c49a876542301276585350eca846204ecb0629e59508c4092148453cb2992081262848a79652134024450514f2ca42608488a05ea1a5508c405b928453b4a992080f92449a86752134015e485350cea426082bc9061ea594c9040840c243d4b2909a00d618287a965213041ac3030ed52a846203dc3421daa54c90405a86243b54a909a00ac0c2876a95213041581838094112210c0a9094064007e308) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc02ceaeaace8c8ea48268642641805403241121090c10a208c068454030807e00c) c2bZ)
 (c2bU 0xece0ca80c64ec2aea684e684224a861714cea864210e940ae299d50c8061ca80dd3b4a29908433448ba76854123073e885174ec8a64210e8c0a2e9d914c8061c980d5bcb2a1908433288ab78645123073e505841421211182c089204c03402a007e10a) c2bZ)
 (c2bU 0x1b28313b1b40ba3293aa0aa121909854c33aa1890339901b896753142066ca09530eca80642cbd406e5e194d08419624444bb52a0990328144a87695412305f42858054211090c0c408a061058234007e0ca) (c2bN c2bZ
 (c2bU 0x2ecec2af0a10ac8c90a8466842461512eca8640334e206e25d94d08066aa40d34bc29a1084b50c8a96785431028dc1838054412110a0c10a208c068450834007e08b) c2bZ))
 (c2bU 0xc02e80eca2caa902f06cce8664a84624136f0ca8462074a50a6de19508c04e94a0d44bb2a1098286902a897654210350d203530eca846209b6142a619d5084c0bec2154c33aa108197d841b8976534210502a11734eca862409f540ae69d950c4093ea80dc3cb2a1908279488b87a65431203aa90570f4ca86204755206e259d50c841398a45cc3b2a18901ab142b9876543102356283809411140c208c064058832007e209) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x606561746576754152434323210a9876453201a3cc038054112091210c0a409108a062054038207e02c) c2bZ)
 (c2bU 0xe8208a2e6a8aca2e6c6c4a4c2864112f4ca6208521220aa1e594d040a412445c4bb29a010c79448a69785410238fc8838094212110c0c04a406885403021a007e08b) c2bZ)
 (c2bU 0x188195cc999d45d14d21c550d08c4826299d4d0841c0c2454c3b2a1900b39841a89765432017c6a03730eca86420f71122e61d9500c4982a20cbd432a11883e218487b965421037c2303809421205140c409206105842c007e0ea) (c2bN c2bZ
 (c2bU 0x68542753071536756214236352140b98765432019568916f12ca6480324d1129e61950c806490a453cc32a1180caa144a79865421039182838034111090c0c40a0492062058434007e0ab) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLLRRR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x8144159cd891195cd9854d10c8842e5e1950c08683240d4c33a9a0814b2301a97685431029364838054092211110c0c10a408a054038407e06b) c2bZ)
 (c2bU 0xc20c8ae8cc6ae8f0690aa4866422414f12ca6482102e2129da61504c0a04c40dbb44aa188140d441b87965432106e651152d0ea84620d2ca12e1a5d508c418e140d3c4b2a189030a188a78965421305c2303805421241090c40a089206841c007e10a) c2bZ)
 (c2bU 0x1d4da0056541cd9cd995119cc50908c842a61d94850c15d600d4c3b2a0990293850a978653241042308972f0ca28460a4d122e61d948c50108a2145cbb29a09027e308ab7965432104fc521405241110c08a209404c038207e0e9) (c2bN (c2bN c2bZ
 (c2bU 0xe0c2cae64ca662a8c4a8864218054092211110c0a109408a064052048238407e00d) c2bZ)
 (c2bU 0x147041075636743564652332542109a86754023194b40570ed2a86025211122e619d4c805251a20d4c3b299020c8c282a987653210493e5038212031110c0c08a049406404a038807e0ab) c2bZ))
 (c2bU 0x50673032686268417653857414254312098a765413203ef205314eca846027da406a1e5950c480fac415d43b2a19009ed548ba7865432013e8a85712eca684207cd422e69d950c480f92815cd3b2a19009f1501ba876543210322891730eca864205a510aa259d50c840f30a45cc3b2a1188153144b98765431202a42858094110c0c2094064058232007e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60240aceca868eaa284c86c4621803405241121090c10a209406084c038207e00c) c2bZ)
 (c2bU 0x68e0cac6a70ece8b30e282ac484624152ed0a8642115a10aa59e14d080629420dcb3c29a108456442b97685432018a4883730eca684210d4522a259d4d0481b60a154bc32a19084350d0b86975431206d8185809421241110c10a209407024c007e10a) c2bZ)
 (c2bU 0x380b2030ab8a1a3ba9b22a99121b1085cc33a9a09038fc02b986753410271d802f314ca86240d5620aea19d50c481c6b015d433aa188138c6017b9685341205a64854212090c0a2094089064051038207e0ca) (c2bN c2bZ
 (c2bU 0xac064eacea28e6ac82846c8a6241512cea86043392406de5a150c80651a20d45bb2298904e2190a8b7653420197e3038114411090a0c20a049406105842c007e08b) c2bZ)))
 (c2bU 0x80ec6a6ec06caeca2c9050e824a84261152eca640824e640a2a5d94c80509c480d43cb291a00939884a879652310427110350f2ca68204415222a1e594d040867240c54bb2a18091053108a97654301219c6038214110c0c40a8858434007e108) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20566017534572476313654432210a9687543120a265218054092211110c0c109408a064038207e02b) c2bZ)
 (c2bU 0x145854981cd14514d8c9911484c26a1d950c48215d0154bc32a1081c2ca01a78965412307903058112091210c0c20a4098269054007e06a) c2bZ)
 (c2bU 0x7516857061556681744754322134320b8976542310633503172eca86420c628222e5d950c8418bd00c3cd32a0990316884879a654103262b1033714ca82460c50a0a2e699504c0989940c5b4baa09903120d06b8a75412305d01858052210c0c20a8294064048831007e12a) (c2bN c2bZ
 (c2bU 0x2ecce2ceca0b0e88b0a846684246152f0ca684032f2206e1e5950c40a66a40dbcb429a1084c80c8b69785342018ca1838054412110a0c10a088c068452034007e08b) c2bZ))
 (c2bU 0x8575850174605632736846572413314209a7865413204d140534f0ca8460299e806a5e19508c413116454bc32a19082592c4a97865423104b058514f2ca86420930a2229e59508c4121942453cb2a109823f2828a796542103474503350cea684208c49226a19d4c90410a1224d433aa1098213242879a65324103c43094f12ca8246077860a61e994d0840d28644c353aa118816c0c4987a65421302c41858092111210c0c20a8294064007e229) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x602a064488c66acc2a48864ca218034052111210c0c08a4089062054038207e00c) c2bZ)
 (c2bU 0x38aa303a8a328a32b21b2110a991844bd329a0904738817a8b65432018e4503809421241084c40a829106103201c007e04b) c2bZ)
 (c2bU 0xb82c0b32b398b2a43a1a1a911a09054c3b2a1900bd6881a98765432107a6a89530eca86420f2d506a25d9508c41e1a82545bb2a1180bbb501b896753412071c891712cea62840dd5112e259d50408d8f220c4db3a9920830614498b765421035c02838054092210c0c2094064058431007e14a) (c2bN c2bZ
 (c2bU 0x181d58d9c51d99614d054d09088c42a5e1950c8427b3224d43b29a0904f6642a98765431029d8c038114212051090c0a4092061054038207e06b) c2bZ))))
 (c2bU 0x328bb2bab09c02a3448922b39911a2099054c3b2a1900910a84a9876543021221505512cea8620443ea066a1d950c840875024d43b2a189010ea029a87654310221b403530eca8642042a212a61d950c4808544154c3b2a1881108881b896754310220c591712cea8620441cb12e259d50c048839615d43b2a19080ff288ba8765432101fc509750eca862403f8a0aea1d950c4087d940cd3b429a1080f62489b76854231015648936ed0a842602ac90adea194d0840790c453dc32a1188093184a7b8654213012630550d2ea864203883429da6150c8403f06453b4c2a118807d0c4a76985421300fa1858112210c0c20a8294064007e348) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1b830baaba33a9b422a091219890544bb2a18904ea882a89765431029d5103712eca8624144940ae25d950c40a89280dc4b3aa19084e2142b89675432019c42838094412110a0c109208c062058834007e0cb) c2bZ)
 (c2bU 0x3120319302c38a32124118a9ba1298854c3b29209841f908b987654230182a8a1730cea648030391129e2594d0841f58c45bcc32892183b0184a798653120475a303512eca82046e18542a25d94d0049a28a4544bb298209331144a89765310246362838034091210c0c10a0494064058407e14a) c2bZ)
 (c2bU 0x2602656155763726443734154123089a76532410595105530eca86420ab9842a61d94c85012eb0143d4b29a10826018887a965321404aa3058094112210c0a4098268854007e0a9) (c2bN c2bZ
 (c2bU 0x604e2c6ec8aeae8ecaac248864261512eca648212c94129e5a14d048257a24543b4aa1018c8544287a96542310956309803421205141088c409206105822c007e08b) c2bZ))
 (c2bU 0xc0e26042ecf0c2a6f08aeca8a84864621512eca862406e640aa25d950c408dcc80d4c3b2a1908198848a98765432102e5085530eca864025ca106ae1d950c8411eb0155c3b2a1900a3d601ba76853421045e891750cea8624084110aea19d50c40908220d5bc32a118823a282ab786542301474503809421140a409206104c038807e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x14024652346435352616543210b9867543201a388a18032211050c0c08a1094064052049038207e02c) c2bZ)
 (c2bU 0x1851d98121dd50d959d4d4c904c8842a5a1d50c84201c2454bb42a18813fb841b96785324108b488972cf0a846030251066a1d950480dd9180cd3c329920844f284b9786540213762503805421209140c10a409204c038407e0ea) c2bZ)
 (c2bU 0xc608ec30eeac8c8aea6ca824466241314cea68420c42122a61d950c40972c20dc53b2a11883b3504b8976543210762a03512eca86420dcd122e259d504c81c6222544b3aa018931c44198b7654310275a303805441221108c209406105842c007e10a) (c2bN c2bZ
 (c2bU 0xc6cae02caece8e86a2a848466421350cea68025262122ea19d4d08426ca245cc3b2a11884e0444ab8765412309de505805421241108c02a209406104c038207e08b) c2bZ)))
 (c2bU 0xd94095cd58191d8955184910c48c26a19d4c9040b75025c354a9218816e48876a8b5432102dc2a1885241120c40a087024901c007e069) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x2a48c4c2284ac8462a66a8c1805441303090c82a409206085102a01c007e00c) c2bZ)
 (c2bU 0xc60ce82eaa8ec8aee6c8a824644261512cea68421112122a619d50c409ce420d44bb2a1810c48501b978653421088c911530eca84620f01212a61d9508c05da240c4d33aa189043815098a76541302686283805441209120c208c061058434007e10a) c2bZ)
 (c2bU 0x3a8b42b830abab40a3a2c219109a19054c3b2a190835ea82b89765432016bb503172eca86420d7280a2e5d950c805add00c3d4b29a10835a88287a965342016b31033750ca86240d18a0a6ea1950c409a1140b5c54a9a1083580c8896b75431205a21858092110c0c10a829406404a032007e14a) (c2bN c2bZ
 (c2bU 0x18818c9d5d858d11d8514d508c482a259d50c4826d480dbcc329a100c87481a7b685432019282838094211110c0c40a048a061058434007e06b) c2bZ))
 (c2bU 0x31033a0b38abc1300ac19a2ba98a192105d3c32a19082a0602ba786543201540c0374ed0a68420a39122ea19d50c481052215d433aa188120a441ab79654132053e50556f2ca82604a7ca061ea594d0841448c443d4b2a18901b718287a9654310236e30330d4ea864209a8342e9a5d4d0840c70645d34baa09901840c2ba697541302308183821411289140a409086204c007e1c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x2c8e0a66c4cea844c8a62a648218094032111050c0c10a4092062054038207e00c) c2bZ)
 (c2bU 0xec20c2e8acc6c2a8e6684a4a268414f12ca6842123d2229e2594c904246a425343ca9a100c7d448a68795324018f28898054092110c0c40a2068452034018207e08b) c2bZ)
 (c2bU 0x2864e0a4308aeacec6a6c4c28861570eca86420fa0c0aae1d950c805f4180cdbc32a11883e82829b7865423017d0503841411221188c08a909204c034007e08a) (c2bN c2bZ
 (c2bU 0xc02ea08ceae868eac6a26486c4421730eca602853fd40a69e194c90426b94254bb42a11884992449a6785321409d04858034212091050c0c109408a064038207e08b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLLRR : E19B.Tree :=
  c2bN c2bTLLRRL (c2bU 0x105509d58c4159c8e1d189d50c985502ae6194d0480390e155cc329a0810721c187ba65324100ca3090f74ca6428018460a1ee994c8410308c0cbdb529a10806514897b6a5312400c22852f6d4a62408184505e5ae950c840328683cb5d2899200610c2796ba5132040c2183a215110c0c8894064007e167) c2bTLLRRR

set_option maxRecDepth 100000 in
private def c2bTLLR : E19B.Tree :=
  c2bN c2bTLLRL (c2bU 0x30210bc380c22c0190b3291232ba9b299920854c3b2a1908050c08a98765423100a1809530eca8426014300aa61d950840c27e00cc533aa190804e90898a6754231009d209314cea8426013a40aa259d50c84014c24544b3aa1188029844a8967542130053085750cea826400d1a22ea19d50c4801a3425d433aa1908034682ba87654321009ac11750eca84620135812ea1d95084c026b015d43b2a108184c601b987654321008a911730eca84620115212e61d95084c022a4155cbb2a1908024288ab976542310048509572eca84260090a0aae1a550c8402592455c34aa118804b244ab869542130096485421140a208c064038207e347) c2bTLLRR

set_option maxRecDepth 100000 in
private def c2bTLL : E19B.Tree :=
  c2bN c2bTLLL (c2bU 0x1b03a94813a32c2a34c0bc31bc93c29a30a19085434baa188100ea88a869754130201d50950d2ea8206403aa0aa59e14d08400d50454b3c29920801aa04a967853214003540534cf0a84206066806a1a5d50c84009c445434baa1188013884a869754213002710550cf2a8642005a122a19e5508c400b4225433caa1098016842b896754310201ce11712cea82604039c12e259d5040c8073815cbb429a10801a608b9768532410034c0972ed0a6428006980ae9da150840c0cb00dc4b3aa1908013508b8967542310026a09712cea8426004d40ae1da550c8400b2245c3b4aa1188016444b876954213002c885750eca8642002cc42ea1d950c840051845d43b2a118800a304ba87654213001460534f0ca8642002ca4269e1950c840051444d3c32a118800a2849a7865421300145058212409404c038207e446) c2bTLLR

set_option maxRecDepth 100000 in
private def c2bTLRLLL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0c2e06acea8ca8a6ca2648864421530eca64821405412a61d94c8106812814d3c329a1084c52889a7685421309d24858034092211050c0c2094089064038207e08b) c2bZ)
 (c2bU 0x313ab809b0290bb0aba318a9a131a103d45b2a11883e12819b8765431205fe491370eca82640ca091262ad950c841f08c0d45bb2a1890328148a8b765413205fe289883441221108c20a409106041c007e0ca) c2bZ)
 (c2bU 0x506720653775162766455734143423210a9876543210511205530eca846209ca1426a19d50c840d042155bc32a11882ac602ab786542301556c0374ed0a68420a5d122ea19d50c84149a2155bc32a11882a7284ab786542310546505809411140a409206204c038207e129) (c2bN (c2bN c2bZ
 (c2bU 0x2ce0a8ce6ca8e6aa6c4828644218034212111050c0c10a2094088864038207e00c) c2bZ)
 (c2bU 0x38b0338a3a9b30ab9a1a129289a104c3d329a090497881a78965342109249038054212090c0c40a106825103401a007e04b) c2bZ))
 (c2bU 0x121c1855806151e050cd5a11c8d450c882a1e5950c804c1381543cb2a1908181701ba86754321034ac11750cea8624069180aea19d50c804d1b00dc533aa18901a2502b8a76543201342a03536eca6482066cc12a6dd95084c0cd18154dbb2a1081996301a876b5342102a049172ed4a6482060c912e1da950c840a31214bdc32a118817b18497b865412302f43058094412111829408a05202c007e1e9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xce6c6e0a2cc8c8a2a8468a442618114412031050a0c209088c061058234007e00c) c2bZ)
 (c2bU 0x1d9da144184d9591dd4d114c88d0842a61d950c481ec44154c3b2a18813d8881a98765432107aac85530eca86402f55906a61d950c4822730154c3b2a188144e601a8976435210876891730cea68240d3510ae619d4d0409a6a20c5cb3a9a09039b2428b9675341027364838094212110c0a2094064051038807e16a) c2bZ)
 (c2bU 0x7127041606526241653245514330897a65423016ba50912f4ca82640d5ca0a9a1ed4d08417b0a45343da99200b63144a687b5432105b0285809483241110c40b028a06201c007e0aa) (c2bN c2bZ
 (c2bU 0x815cc595d0991d5d8d854d108c842a619d4d040a6e300d44b3aa18814954418a9765431029145038054092111210c0a2094064049038407e06b) c2bZ)))
 (c2bU 0x18145c561d80a1d95521a0d1d94cd0890c426299d508c408d4814c533aa118091a901a89675423102130a1512cea8264035e10aa259d504c086bc20d44b3a9a1008d5682a89675342101aad03750eca6842046580aea1d94d08048cb00dcc3b292188116482b987652430122c903350eca846203f0a426a1d94c90405d9424d43b2992080ba2829a876532401174503750cea84620450942ea19d4c9040891225d433aa0918111242ba867541203222483809411140a208c064039007e268) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x76206765065172474614532433120a8976534021a29203712cea68421431122e259d4d040a66220cc53b2a190850b190a8b765342019763038094411110a0c20a049406105842c007e0ab) c2bZ)
 (c2bU 0xec20ac80cae4c64ece86a6a84246821530eca86403087006e61d94c904209a225cc3b2a0901bf34419b8765342107c4511172eca84206edca062a5d950c841a59244d43b2a099038c2449b8765402136384834052211090c0c20a1094064038407e10a) c2bZ)
 (c2bU 0x12831929b12b20b1a2a09b0aa1054c33a921882cd6049a68752401359cc038114213030c0a8494064059007e049) (c2bN c2bZ
 (c2bU 0xec20ae244e6ac2ac6e6a848c2648150f6ca680432d1222a61d94d00863722454b3c2a1018c7d442a69785420138c48838094412110a0c20a406885023041c007e08b) c2bZ))
 (c2bU 0x53686057205175636456724142432310a897654312037f205530eca8642067a122a61d950c840ba42155c3b2a1188249602ab876542301490c0374ed0a684208c1122e9da150c48108a2155bc32a1188243284ab78654231047e505809421140a409206104c038207e129) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20ac06cce6a8a8e8a4c62648421809403211141084c10a208c064052038207e00c) c2bZ)
 (c2bU 0x6602750376157454776521523443210a978654210384a90352f0ca64821165112a5e1950480e04220cd43b2a19084233089a8765324108c0609350eca84207088c0669da14d0842019244d3c329920841b2449a8765421038024838114052211090c0c20a4054038407e12a) c2bZ)
 (c2bU 0x31a338c3102b3b12229b920aa998904c533aa1890311848b8a7654213077aa05512eca86240eed406a25d950c481ba2245c4b3aa091838d44287a96531420774309809441221104c209406105822c007e0ca) (c2bN c2bZ
 (c2bU 0x2b80b1b2b3a32bb1a1a092a110985bcc32a19084f1501b79864531209cc2a1805441211120c209108c060858234007e04b) c2bZ))))
 (c2bU 0x1267658714056367427549437845323120a9876543120149889530eca8642029310aa61d950c84051e20d3cc32a19080b8c04a7986543120171805530eca862042df006a619d50c8405b42254c33aa18900b6842a986754310216b08350f2ca846202d1212a1e595084c05a2415cc33aa19080b3448b9867542310164889730cea842602c910ae619d50c40858a20c533caa19080992488a6795423100e848914cf2a842601d090a6299d4d08403f0a44bd342a190807614497a685431200ec285441221110c20a407021c007e2a8) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x82b013b2a3a9b3b1a1a3128921885cc3b298a10505444a97865342109f451134f0ca642813bca0aa619d4d0482609244d433aa11884df2449a86754213094c4858054032211090c0c20a1094064038207e0cb) c2bZ)
 (c2bU 0xbb338b281abbb2a2c249aa119a109054b3c29a108406848a96785431027f908372ed0a64821041112e59e1508c0607a20d4c3b2a11883a9150b9867534210604291712cea86204b58506a1a5d4d0841b08645434ba9920835b0c4a869754120362e183805421209140c10a409207044c007e14a) c2bZ)
 (c2bU 0x26648575087146832646537134523210a987654321047108552f0ca84260af980aa61d950c4095b300dcc33aa1908233448a789654312045c885530eca648207f8c12a25d95048c0fe9814d3c32992081f3284a87965412303e4505809411241120a209404c038207e129) (c2bN (c2bN c2bZ
 (c2bU 0x4057657257462136564343210a9876543210a48c038094052111410a0a209108c064052049038207e02d) c2bZ)
 (c2bU 0x3661707456554663551422343210ba867543210952c03811421241108a049408a06104c038207e02b) c2bZ))
 (c2bU 0x1a028b31422bb921abaa310ab1a18854c3b2a11882046049a786543102406c02f350ca846027fcc12269d95080c4fd1813cc532a11809f4284897a65420313da505885411241120a209404c038207e0c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x16075567374645452312643210b9687534120a348918092111210c0c20a0494064051048238807e02c) c2bZ)
 (c2bU 0xca0c40aec2a8e86cc4e6264886a421512eca80643172406e619d50c4822ca245cc33aa1810c57441b978654213089e50572f0ca82047134a06699e150c4821f92855b3c298920392242a97685421307224838054111210c0c08a2094064038807e10a) c2bZ)
 (c2bU 0x671107635608574375547524342312098a7654321072b211134eca86402e52406a259d504c81c7282544b3aa081938b501a87965423106b690950f2ca84206d59206a1da550c841800a444bb5298a10369144a97685413205a82838054091410a0c108c064058432007e12a) (c2bN c2bZ
 (c2bU 0x328239ba0bb39ab2a0a1191b2890544b3aa18904e8901a8b764531209cc3218114411090a0c20a049406105822c007e04b) c2bZ)))
 (c2bU 0x8a46e8cac28ce6a84cea26c4a8212f0d4a806245061129e1a54c04909f420dbb452a1809141448b768953102427c883821611140d08a404c038407e088) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x705605674572648732236541432109a867543120a264a18094052111210c0c10a2094064038207e02b) c2bZ)
 (c2bU 0xa462cea0c48a8cac6c6288a426152f0ca846210c280aa5e19508c0618500d3c4b2a09183d2182a78965412037a43038112091210c0c20a4098869054007e08a) c2bZ)
 (c2bU 0x120441cd994159e1d50d154c990884c2a619d50c48192c885c4b3a98209320504b8976530241638a0552f0ca48260bf5222e5e1948c5018ba41543b4a882192e9144a87695103426262858034051090c0c408a061058234007e0ea) (c2bN c2bZ
 (c2bU 0x2ecec30eea10ac8a90a84668424614f12ca8620533e206de2594d08065f240d3c34a1a9084c80c8a68795342018c4183805441211088c10a208c068452034007e08b) c2bZ))
 (c2bU 0x19595951d94a020dc8d15cc508850c269da150c841031284d433a992081e4244b7a8653420140c311714eca46802790612dda2550c804c1068533cc29a1081820c8a76985324102dc1898095052210c0c10a8294064007e0e9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x3282bb0aba33aa0a19219129884d33c22909851c8429a867542103a37083811409221140a409048a06025204c038807e04c) c2bZ)
 (c2bU 0xc202ccea2acea8c8aa8648644621530eca802651de80ae259d4c08523aa20d5c3b2a0981468284ab8765410328e2505811241121088c20a049406024c039007e08b) c2bZ)
 (c2bU 0x3665605383658417346741522134209a7865432107af103530eca86420f2cb09ee6195084c1e09413dcc32a1009bae2818b9765341206b8491172eca64280db090a2a5d91448c1cf868454bb2a09902de0c4a89765412305e61858054092210c0c20a8294064031007e12a) (c2bN c2bZ
 (c2bU 0x2c0c4ca6f08a4c8aea68482642c1730eca864212b5122de2594c90424aa2253cc32a1890494148a79865413209582898034111090c0c40a0492062058234007e08b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLRLLR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x3032ab1b40abb23baa09a292119085c4b3a9a0904fe501a89764352109d6311805409221141090c109208c064058207e04b) c2bZ)
 (c2bU 0x587185501376745636456243432210a976854312080380352ed0a64821001112a5da14c8501ffa214d433aa18903533088b7965314207465094052091410a0c20a409104c038207e0aa) c2bZ)
 (c2bU 0x19215c1d45c1590e151da158c48cd08842e9e194d0840e6e20d4c3b290a182b4c01a978651423051f091530eca4628081e106e61d9508c41492285cc3b299208210444b9786532410418883572eca684209e8c22ae1d94d0804eb180c5bcb2a190827d290ab7865342013b2503409221140c04a409104c038407e169) (c2bN (c2bN c2bZ
 (c2bU 0x1c1d41515cd950d8d8914508c842e61d9508c06912424d433a291885232449a867541230a3e4858054032091210c0c10a408a062054038207e06c) c2bZ)
 (c2bU 0x20714645677675264551463233210a9876534012930c03821405241111088a109406204c038207e02b) c2bZ))
 (c2bU 0x32b9b283ab22ba2a30c43a1a0918911854c3b2a19081d08c4a987654321039518514f2ca6482072221261e99504c80e0c414c3d32a11809bb8819a7865423102ad08934f0ca8462052e10aae1d950c840ef18145bcb29a1081dd2889b7a65432103b850536f4ca8640276ca062de9950c840cd86445bd32a11881860c48b7a65432102ba185841421210c08a829204c034007e1c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xa026ac8eca8e6ecc24688a464218034112051090c0a2094089064052038207e00c) c2bZ)
 (c2bU 0xec60c2ae6ac8ece6b068ea48286424152cf0a6824115b00aa59e14d08062ae00d43b4aa1890454442a86795342018a2882f12d4a684210cc521ea5a150c841b50a13cb452299084330d07a6985432106d0185411221141088c20a409107024c007e10a) c2bZ)
 (c2bU 0x39392841b2430bb1abab28a1a18910454b3a9a0903839028a967534201705203152cea68420e00c0a2a59d4d0805be180cd3c32a1890303282a87695342105e6285821409141090c10a409824c032007e0ca) (c2bN c2bZ
 (c2bU 0x9c184194d159148d8c5910948c4269e194c04926d440dcc33a98a014e05049b6785432019824918114092410a0c049208c060254038407e06b) c2bZ)))
 (c2bU 0x1bb0b830a233ab29bc8c29baa329219090543cb29a108130888a879652413023b10550f2ca482064762069e5a14d08407cc24543b4a920980af842a876952410315f0836f12ca864204c1242de2595084c08ea415bc4b2a108191d481b97685432101f28a16f0d2a842602bd10ade1a550840c57a20dd3c329a1080ed288ba78652413011450574f0ca48206228a065ea1950c840768c84bd432a109808a18297a86542103114303809421240c40a106881c007e248) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x5261705643645362514633524210a9876543102a3180352f0ca6842142ca22e9e1950c84269140d4c33a2990850b2509a7685342109a0483409221141090c04a109208c064038407e0ab) c2bZ)
 (c2bU 0x560140456754737576323124265310a967854312081909156f0ca84620fc4a12e9e194c8501e29415d3c32a11883932449a687542130680485805421209140c109208c064038207e0aa) c2bZ)
 (c2bU 0x1c059011c54d994615d14cd489904c8226dd950c8418348444dbb2a0109b059018a7695341205e509152ed0a82046bae106a2dd950480d82280dc3cb299208300484b87965430125f6903805421140c108c064058432028807e0ea) (c2bN c2bZ
 (c2bU 0x5261704756532456331462543210b987653412098cc03809421241110a049408a06104c038207e02b) c2bZ))
 (c2bU 0x19c49905c9408d858d95114cd48502a61d95048c12fe0154c3b2a0901a5fc019a7865421304bf40534f0ca8420697e8061ee9950c840f70c843dd328a1901d118287ba65143023a23032111090c0c20a4099068854007e0e9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x665776640715547125434321320976a8534021a381918054112411030a0c20a108c068254030807e02c) c2bZ)
 (c2bU 0x2f0c80a6ec2ac8a6eaa464c8684212d70ea8642119f8069e61950c84233600bd44b2a1908465a01ba9865341208cac032411090a0a049408906105204c038207e08b) c2bZ)
 (c2bU 0x2cc4e0c42c48c2aa8e68a4a28661570eca42860f4cc12ae1d94850c1e4980cdbc32892183d32849b786512430792503809421241190c10aa09404c030407e08a) (c2bN c2bZ
 (c2bU 0x7264761662565414535233140a79865431209e91058114212090c0c40a8492061058234007e02b) c2bZ))))
 (c2bU 0x3830a8340aa42a3ba9b23c48aa19219909054c3b2a18900f1c44a98765432101e3885530eca864203c3106a5e1950c8407d60254bc32a18900fac02a79865431021f3803512cea864203e2112a259d50c4807c421544b3aa18810f7841a78965432101ec91150f2ca864202ad212a1e5950c48055a415c4b3a9a1080f5448a98765432101e8889530eca862403d110aa61d950c40879a20cd3b42a19080e22509b76854231010248936ed0a8426020490a1a9e550c840738a44353caa118808914486a79542130112285411241120c40a207021c007e2c8) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x2f0c40a8ec2a50ea8ea8664c864212f74ca6820542b8125ee994d004a857014bdd329a081509e01a9786534210a1180952f0ca6824142300aa5e194d040a83e00cd43b2a1908508a049a876543120a11405350eca8620541e806e9e1914c842843025d3c3229890508602ba786453102a0ec032211110c0a109408a064052049038207e18b) c2bZ)
 (c2bU 0x39b030a9b93ab1b3a3a2c1228a190b054b3c29a10841ec02a967853420183b80350cf2a8642105d10aa19e550c80609a20bc4b529a1082ec1427869a5342105d4185409221141090c10a409207024c007e0ca) c2bZ)
 (c2bU 0x15819d1551d8618de159d14c4d088c842a61d950c8411342154c3b2a11882c7604a9786541230578c0552f0ca82604ad5806e619d4c90414ca225bcc32a091821c4429a876534210390611350eca84620a10c12a25d95084c0e098154bc32a19081c5288a879654123037e505811421241108a209404c038207e169) (c2bN c2bZ
 (c2bU 0x2ec0c20eca6e86eca88a4664a8421350cea802472c2806e619d50c8065722454c3b299208480284a98765321049545038092211110c0c04a029406404a038407e08b) c2bZ))
 (c2bU 0xe08260ac2ce648a4ee30aca8ac4864261530eca864208a700aa61d950c80514e00d3c34aa1890228842a786954310245108370f2ca8264089d20ae1e59504c0913a40cc35baa19081e5288897a65421302a250512f4ca84206544a069e2d950c840c70c453c5b2a0990165182a78b65413022ca303421241108c40a208906881c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x40c20acc8ca6e8662a8c84a6421803421211141084c08a208c064051038207e00c) c2bZ)
 (c2bU 0x67026563068541764537215324432109a786541230860a8934f0ca824610bd506a25d9508c422fa8254c3b2a0901c5d501a98765423108a4889530eca824070391065ea194d0841ec0c44c53b2a1188447184a98765421037ae303314ce8a64210f45426299d4d0841bc8a4544bb2a1188382144a98765402136f02838114092051210c0c2094064058407e1aa) c2bZ)
 (c2bU 0x6184517665640841745635242312309b867452301759905370ce8a4602eaf206e619d508c41d56015cc33aa1180ba9c01789a6542310749108f134ca86240e7e209e629914c409cc440dcc532299083a4488b98a645132073e9057134ca82604e61205e1ae550c841ac0645b4d42a11883580c4976a85431206241854112410a0c20a088c068254032007e1aa) (c2bN c2bZ
 (c2bU 0xace02c0a4c68eae46882466a48c21350cea68403362122a61d9508c066fc225cc33aa1881499448b98765421038f0883805403221140c20a409086104c038407e08b) c2bZ)))
 (c2bU 0xe0a2c08ad00ac8e4c8ac46f0ea646826421530cea864204d6442a619d5084c0964814d3b42a11881358509a76854123025908572d0ea684204d5222e5a1d4904c0962415d33c292188135448ba678514230258885570eca468204d4c12ae1d94490c0961814dbc32992081352849b786521430258505809411140c20a404c038207e188) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xce0c2c28ceaca8a486864a64218212091110c0c04a1094064052048238407e00c) c2bZ)
 (c2bU 0x2606753657186274543714354232109a86745312087b205350ce8a62050f6406e5e1950c4821fb015cbc32a188143f601a876954123087088550ed2a824070e110629e5914c8421d944453cb2290984392828a7964521038725038114091210c0a209406404a038807e12a) c2bZ)
 (c2bU 0x630672154675638462575124432310a8976543102677221730cea02648cf9806e59e14d04819a2245cb3c298a1031e4448b79650321465e503805409141082a409206104c038407e0aa) (c2bN c2bZ
 (c2bU 0x30839b2ba2b22bb1aa91a0a119085bcb42980924d5441a98765312049705038112031210c0c08a2094064048439007e04b) c2bZ))
 (c2bU 0x2b02ba22b381c2ba33b1a89219909053c4b2a190828d488a87965432103c890934f0c8a60429c09422e59d508c04c11224c53b29a010a7814878a6954321036a289885411241120c40a207021c007e0c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1657047653675343645212432109b786543210a3e4a18054032111210c0c10a2094064050838207e02c) c2bZ)
 (c2bU 0x38b2b82b8a3a30ab9b11aa30a119044bd329a0904898817a8b65342109105038094052410a0c40a829106103201c007e04b) c2bZ)
 (c2bU 0x900dd860915d995e11d5584d08c4826299d4d0841c142454c3b2a188133b841b89765431207d8a03730eca86240f75122a259d4c5081862225cc3b2a009930844187b965420137d6303805421209140c409206105842c007e0ea) (c2bN c2bZ
 (c2bU 0x4c02ece86cac8e64aa286648a421809421211140c04a208c064051038207e00b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLRLL : E19B.Tree :=
  c2bN c2bTLRLLL (c2bU 0xe0c2ac8eb0a8ca130286c284f2e6a44682641530eca862401aa612a61d950c840354c154c3b2a1908069981a89765324100d9209512eca642801b240aa25d950840c35c80c53cb291a0806c8848a7965231400d910514f2ca482061ae206a25d950c8401da88544bb2a118802e504a897654213005ca0514f2ca684200eca2229e59490c4017142453cb29209802e282a97865431020c03a1350eca68204180722a61d950c8042f8e254c3b2a181085f1c2789a654321008a3210f52ca684201146221ea594c9040220c243d4b2990a004418287a9653210407c302f14d2a86420084541e69a14d0840188a43cd3429920802014479a685321400402852ed50a864200c43421daa54d0840108644bb54291a080200c4976a85231400401858114210c0c8294064007e407) c2bTLRLLR

set_option maxRecDepth 100000 in
private def c2bTLRLRL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0c2c06f0a90ae8c6aa2648864421512eca8460340d41269a1d4d0842609444d3c32990a04d82829a7685321409344858034092051210c0c2094089064038207e08b) c2bZ)
 (c2bU 0xec20c2acaae6cc8e7082e84a668424170cf2a06842fd5112e1da544c901f9a213cc352a0190afb1507896a5043216a8290f30d4a02684b70509e5a295008c56d0683c34d2882193410c47869a5103425f0185405209141082c20a409107024c007e10a) c2bZ)
 (c2bU 0x19581d4991c161c4d4d9a090508cd0842a61d950c48158d0154c3b2a18812b1a01a97865432014c4a8552f0ca86420989506a25d95048c155281544bb2a0901aaa501a76985413205208854ed30a82604a411065ea194d0841408c453c4b2a109827d182a78965421034fa303512eca864209c45426299d4d0840cc0a4544bb2a1098197142a897654210332e2838112091210c0c2094064058807e1e9) (c2bN (c2bN c2bZ
 (c2bU 0x12c3304f04ec2486a6a82a861889421211140c40a209107084902c01a007e00c) c2bZ)
 (c2bU 0x6750366301575466451432542213098a76534120933203811441121088c20a049406105822c007e02b) c2bZ))
 (c2bU 0x1849d591e055815c6109da1114c8c4c82a5da1508c40dad815c3b4aa19009b4b019a867543210367405350cea864026ca806629d94d0840d84844c53b2a18901ae90298a76543201359203356eca846206bcc126add950c840d69814d5bb2a19009ab3018a7695423103624a116ed4a864205e890a1ee9950c840be0c443dd32a118818318487ba65432102b6305841121088c10a209825402c007e1e9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60c2ac8eea8ae6ca24c88646421803409205141090a209108c064052038207e00c) c2bZ)
 (c2bU 0x1b2bb830a030baab0baa18a92121990453db29a1084492828a7b6534201892503374ec86a4210c8922ae5d950c481af92155cbb2a188135f24197ab65432108923052f56ca864031246062add914c842190a844dbb29a09035f14289b765341026be283889441211120c20a409106081c007e14a) c2bZ)
 (c2bU 0x2ba8389ab338a42b1a2bb121a11890544b3a9a09037a90298a765432016f3203512cea86240dc940aa259d50c409b7a80d43cb29a1082d7482a87695342105bc285821409141090c108c064058232007e0ca) (c2bN c2bZ
 (c2bU 0x10409d915d95195c918c9450c8c42de25950c40a69a445c3cb2a1081c95481ab76853410296c4918052111210c0c08a408a060254038407e06b) c2bZ)))
 (c2bU 0x2a33a838b2034392c2341ac391989121884c533a9a10812d90298a6753420125b203512cea6842042e122a259d4d04806cc21544b3a9a0810d9841a896754320119ed05512cea8642033da06ea1d950c84095b015d43b2a190092b601b9876543210248921730eca8624048920ae61d950c40891240cd43b2921881002889a87652341017e505350eca468022fca06adda14d08408a12455bb42918a0111242ab768523104222483809421140a108c064038807e248) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x67447647630751367513525231240a8796534210a2f1036f12c8a6241431142de25950c04a67220cc3d321a89050b0c8a789654312097a1838054112210c0c40a1090868852034007e0ab) c2bZ)
 (c2bU 0x566757016363546757421423243510a978653421084911172cf0a648210711126e1d94c4901de9815cb43aa0990393244a96785321406804858054212090c0c10a4092054038207e0aa) c2bZ)
 (c2bU 0x1c19501915d855955d1d1848cc908c426e1d95084c1725014dc3b2a18812e3a01a78695432105ab0914f0d2a62480b7610aae19d508c417130255c33aa1009ae1601b78965314205bc909821209140a048c06405104a038207e0ea) (c2bN c2bZ
 (c2bU 0x5c08d91d595c914d988d0514c842e1da550c04a45a245cc33a9900a4be441a98765310249765038092031110c0c04a209406404a038807e06b) c2bZ))
 (c2bU 0x9c1d15959c520dd918d509c4d148c842a619d50c481134215cbc32a1188253604a97865412304a2c0552f0ca8260493d806e1e59504c812724154c3b2a19081c83089a8765423103fc609512eca8426071cc0aa5da150c840ba92454bb42a118819e244a97685421302e8485811421241108a208c054038207e169) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x38b0091b391ab0a992a2a30a190533c4aa190851d841b678a453021a36883805409241120c20a109407024c02a019007e04c) c2bZ)
 (c2bU 0x2c0caed0a6c50c68a84e84a6264821530eca6824109220ae619d50c4821222154c3b2a19083c5282b986753421078a4858094212110c0c10a2094064038207e08a) c2bZ)
 (c2bU 0x1909c1949c5595c9d19448d0c4d022e5d950c481e51884dd3b29a100bc9301ab796534120790511841405289120c08a109824c034007e06a) (c2bN c2bZ
 (c2bU 0x62166246265754541332451309a7865431209e71218054092030c0c20a8894064058431007e02b) c2bZ))))
 (c2bU 0xe0ac8a0c270a900904ecac4ce6a26448621530eca84620377012a61d95084c06ee0154c3b2a18810dcc019a7865432101b740934f0ca8624036e80a69e1950c408692a454c3b2a19008cc544a9876543021198a854f70ca6842031d4229ee1950c84060a8253dc32a18900c1502a7b86543102176a034cf30a684202cd12299e6150c84054222533cc2a18900a844287b9654231012c3090f72ca84260258609a69e14d0840430a44c533aa190807914498a675431200f22852211110c0c2094064058207e288) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x28a328131b29a2b312099a90a0544bb2a1900cfc19078a965312409ea3058094052111030c0c20a4099068854007e04b) c2bZ)
 (c2bU 0xe40acc4eaec870a62ca826a88462414cf12a86025056106d9e61508c060a240dcbc32a18903dc288b978654213060c50572f0ca84260c14a06da61d50c481bd8c45b4c3aa1098330182b698754312065e303805421241108c40a208906881c007e10a) c2bZ)
 (c2bU 0x761840456056372647537264253132410a9876543210587803530eca82640a8e242a61d94c508125c425cc33a8a1182a3448b9867513240496885572eca864207f4a422e5d94d04814014455cb3aa19082802508b9675341203fa4914052110c0c08a2094064038207e129) (c2bN c2bZ
 (c2bU 0x1c5011c551d4d945cd8c995884d08261e994d040a57440d3c4b29a0814ac481b96785341028f48838054092210c0c40a106845103401a007e06b) c2bZ))
 (c2bU 0x1c04d8185618d591c855c9d509510c84c2e25d9508c410e6015c4bb2a1180a1bc01a78695413204350856f12ca86420865222de25950c4810c2415bc4b2a1881217481896b75324102a650930d6ea82640524a0a9e2d94d0840bc0c453c5b2a1188186184a78b65431202ba305411241120c40a208886821c007e169) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x206a0c8cace8ae6ca46828464218034112051210c0c20a1094064048838207e00c) c2bZ)
 (c2bU 0x3281331b2bc0a39ac3120a11a9a108544bb2a1908461902a89765432018bf203730cea6842101d10ade25950c481e08c15cc33a2990843c150a89765432106ec2858094111210c0c20a1094064058207e0ca) c2bZ)
 (c2bU 0xc80ac6ec250ac8ae4e6c2a6448682152ed0a80642e1d806e1da54c8501a62214db43aa18903802889b6875413206ec5098094051210c0a109406404a038207e08a) (c2bN c2bZ
 (c2bU 0x5d9d855e1411a2159150c890c4c82a1da5148c427542253cb42289814e7841b78695432109d489172ed0a8620539d106e61d950c84264064544bb2291884c80c4a9867543201938183805421211140c08a409207044c02a007e0eb) c2bZ)))
 (c2bU 0x3083293b14338a281a8b139a1a128a1854c33aa188110f510a98675324011c0a09530cea6408238140a69a1d4d0408879444d343a91a008e02849a6875230411c0504f14d2a8642028c541e69a14d0840780a43cd342a118809714479a6854213012e2852ed50a864203c03421daa54d0840518644bb542921880970c4976a852413012e1858114213030c0c8294064007e1c8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xec4ea40e28cac862ca8486a62418114052031410a0c209088c064058231007e00c) c2bZ)
 (c2bU 0x1d461818555e160519d5d090d0c84c826e19d14c40a1be424dc33a29809437c829b86745310286d903730cea864210d7012e619d50c4821ae015cc33aa1881434c01798a6453210867108f314c8a62410ce209e629914c40a19440dc4d32a1908433484b89a65431208669057134ca862050c9206a1a5d4d08421886454c3b2a19083580c4a98765431206b01854112410a0c20a108c068254032007e1ea) c2bZ)
 (c2bU 0x18d01cd991a145d4d90dc550894c482a259d4d04819e48444d3b2a189033b901a8967531240670a05512cea80462cc5406a1e595084c196241543b4aa189032a148a97685314205d8289809421141084c108c064058232007e0ea) (c2bN c2bZ
 (c2bU 0xe2c4ac40ae28ac2c8e8a462c6684130f4ca86043352205e2a5950c40a690c0c4db3aa18904c815086b795430218de2838114212090c0c88a4092060454019007e08b) c2bZ))
 (c2bU 0xcb0ce6aa08ce0e82ccaf0a68864224461530eca8640272950aea1d950c841402815d43b2a1900a7f501ba8675342104ec891750eca864206b910aae1d950c8413f18155c3b2a1900a7d301ab7865342104f851136f4ca86420784a0aa61d950c841358a84dd3b2a11881791449ba765423102ee285841421211182c089204c034007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x6037016437456541453256223109b876435210a3e511805403241121090c20a109406084c038207e02c) c2bZ)
 (c2bU 0xec20ae26f0a8ca28ec8a644c2846112f4ca8206520620aa1ed94d040a402445b4bc29a010c7d448a98765420138f48838094412110a0c04a406885203021c007e08b) c2bZ)
 (c2bU 0x826402a6e4804caa2ca4c6c28861174eca68240cb4c0a2e9d94d040996980cbb5d29a09032d0c2976ba53410265a183841489221110c10b088a05402c007e08a) (c2bN c2bZ
 (c2bU 0x25312354562456641352461309a8765423019fb1038094112050c0c20a9094064058832007e02b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLRLRR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20616535476847562754163324210b8967541032a0ca05512eca684212246229e2594c8502568c1544b3a9a1084af148a78695321409162858034052091410a0c109208c064058207e0ab) c2bZ)
 (c2bU 0x575716506737466537641243432210a987653412081980552f0ca6840302f006a5da14d0482052214d433a9a10831f3029a6875432105c8505411221141088c20a409104c038207e0aa) c2bZ)
 (c2bU 0xcae04aece0ca2d0686eaeac8284668421350eca80642ade206a5e19490c4150a4454c3b291a0823d484a978653420147890352ed0a48620ad9122a619d48d0415aa2254c33a99200ab44419b876523140572605370eca26048ae0c066e19d4904c1551244d433a918a024f2429b86752103448c4838054092110c0c20a405403a007e189) (c2bN (c2bN c2bZ
 (c2bU 0x3b283a32bbb231aa9b120a1910854bc329a010d23288a9867453021a464a18094032111210c0c04a2094089064038807e04c) c2bZ)
 (c2bU 0x38930b1382b1328a92198a2a184dbc32a099049e0d0689ba5412308fe185805483221140c20b028c064050829007e04b) c2bZ))
 (c2bU 0xc026ec42108e4cea908ea86c84aa626416f12ca862047aac12de25950c048f55815bc4b2a18811e9b019a8675432103d1409350cea862407a280a6a19d50c408f3d00cc53b29a1081e890498a765341203d1205314eca6820479e4062e9d950c840f318245d3b2a18901e63028ba765431023ca60316ed4a684205909122dda94d0480b212143dd32a190816418487ba65431202c83058411110a0c10a209825402c007e209) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0c206c6cae8ca882a64a468421803421241111084c08a208c061054038207e00c) c2bZ)
 (c2bU 0x2b03232c20ba1bb2a3b1891a1a910854bc32a189045ba02a97865432018b340370f2ca6824104520ae25d950c8421e18854c3b29a10838d302b86795432107464858092111210c0c10a408a054038207e0ca) c2bZ)
 (c2bU 0x18d41d8819c5cd4919d5051490c8c42a61d95080c5b2c80d4bb42990a0388602b986754310270ec0372cf0a86420e1910669a1d4d0481b994445bcb29892037d2829a6875420316e0503811409141084a409206204c038807e0ea) (c2bN c2bZ
 (c2bU 0x63046647165654347142553223109a8675410329c9405712ec8a462138d242ae19d4d004a5092455c33aa1180cd2244ab8675420319704858112411090a0c02a048c062054038207e0ab) c2bZ)))
 (c2bU 0x8260a648c4eaec302eae48cca428661134cea8064228e1122699d5008c451c2144d33aa01098a3841ba976540321146909752eca8046228d20aea5d950084c51a40d5c3b2a01908a3284ab876540231146505570eca8042628ca0662d9d500c84518a24c5b3aa01188a314298b67540213146283821441310c90a406201c007e188) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0ca0ace2c6eea8ec626a48864421530cea864033f940669a1d14c8428914854b43a9a0814e0281a96785341029d24838094052211110c0c109408a064038407e08b) c2bZ)
 (c2bU 0x1598499410dd9514dcc8511484c26a1d9504c8216d014d43b2a098142ca01a78965421307a03058092211110c0c20a4098268854007e06a) c2bZ)
 (c2bU 0x82c40a4e02aca48c2aa64c26886114cf6a86402bd8922299ed508c0577920cb55baa1180af618496ab75432015de303841409285120d04a108a06401c007e08a) (c2bN c2bZ
 (c2bU 0xe2c640e4268eca2ca8a846c28a64112f4ca6840333220629e5950c40a5d940c54b3a299084c82506b9785341028cc4838214052090c0c10a8494064032019007e08b) c2bZ))
 (c2bU 0x74037165475648726288475513224310a98765412034cd40352f0ca86240959512a5e1950c4812baa0dc4bb291a08250504a897651240348ea036cf12a6842086d12299e6148d04116a22533cc289201a0f441a79865432103ec3214f30ca842067586066299d50c480cc8a84c533a992081a614498a675320142de2838052111090c0c2094064058407e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe02c0ac8e4686ca62ac884a64218034052111210c0c10a2094064048838207e00c) c2bZ)
 (c2bU 0xe0c2a30c8a86a88a6e64846ace4210f52ca682411938069e5a150c84237e00bd34c29a09046fa01ba9865432108dcc032051090c0a409208906105404a038207e08b) c2bZ)
 (c2bU 0xea0a2ce6caecaae90e8c8264468421512eca86420f66242a25d950c085e4b214dc3b2990a03c2602b9867504213716891730cea04826c89112e619d40490db8a214dc3b2a11883992508b96750234160a4858034092050c0a2094064051038207e10a) (c2bN c2bZ
 (c2bU 0x1c1459d95195dcdce18d054890c48269e1950c04a79aa1544bb2a10984f2502a798653421099a89152f0ca64803291112a5e195084c26aa2144d3b2299084e315089a765421309142858034052091210c0c2094064058231007e0eb) c2bZ))))
 (c2bU 0x8165824627376107258617532414350a987654231021f809530eca8426043f00aa61d950840c87e00d5c34aa01908f0244ab8695402311e0485570d2a804263c0905e2e59500c84780c23c5cb2a01188f018278b965402131e03032f70ca86420394342a61d9508c404386254c3b2a10980870c2a987654210310e183421291140d10a208c064007e1a8) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x8306156657463774554122433120a7986453210a1d1114f12ca8640339e206e299d148c0688a80d45b3a2990850b14898a674503219c22838054412090a0c109208c062058434007e0ab) c2bZ)
 (c2bU 0xacaec2c084ec6ea4c8e62864648a21730eca60825049112a61d9484d01faa2154c3b2909823f94418a9765412037d6521172eca46208eb8a066e19d5008c5a19284d43b281209b842448a97650132465e4834052031090c0c10a2094064039007e10a) c2bZ)
 (c2bU 0x1b8329ab12b9b3a0b1ba0a12a10984c3d32a09182ca882897a6541203597103530eca68420abd822a61d948c5012f30143d4b291a0826218487a965231404a83058094212110c0a409a068254007e0c9) (c2bN c2bZ
 (c2bU 0xca06ceae0ec28e6ca8268a4844261512eca642812cd40a9e5a14d08425722443d4b2a118849018487a9654213095a305809421203141084c409206105822c007e08b) c2bZ))
 (c2bU 0x367061506516753284175674241543230ab786524310476c0374ed0a86420879142ea19d4d0841142245d3b42a1881209441ab79651243047450956f2ca048628e4a065ee1950c840db8c843d4b291a0820018487a9653410236c30374d2ea82460594342e9a5d4508c0cb0645d34ba90a181760c4ba6975102432b8183809421285140a409046104c007e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x7065461762367531345634252109a786543021a364a18054032111210c0a2094088864051038207e02c) c2bZ)
 (c2bU 0x6170655073662762445734253132410a98675341208bf091530cea86025086106e25d9504c0a0fa40d5c3b29a09044f288a9876542130766505350eca86204ec4a06ae19d4d0481f812454c33aa10983c62429a867543102788483805409221140c20a108c064038807e12a) c2bZ)
 (c2bU 0x6477063165056457657435213423120a89765432106f3091530eca86402c96106629d94c9041d9a824c53b2a1900bb2501b8976543120614891530cea62840e79112e25d95004c970a20c3d4b298a103af18497b8654210375a303805409221140c409206105842c007e12a) (c2bN c2bZ
 (c2bU 0x6706135534765347652144326120a987654132098908952f0ca6048320e10ae25d94d0842782845c4bb2a19084bf148b89765402318d4285803411221140c209048c064058230807e0ab) c2bZ)))
 (c2bU 0x141d8dc09580592194d15d6084910c8c42a61d94c9040bad024d433aa0990173a029a8675413022e1403512eca846205b2412a259d508c40b14815d3b42a1908175608ba7685431202e8c0574ed0a862045c9806e19e550c840b02215d343a9a108167288ba6875432102bc505821141090a409086204c038207e169) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xec20eae8acc2aa88a6464c248618034412090a0c20a108c068250434019007e00c) c2bZ)
 (c2bU 0xc2c102ee6ace308aac686a8484246150f2ca8624111e20aa1e5950c40a23c40d4c3b2a19083d44c2a98765432017a8983530eca8624111920aa61d950c40a23240d44b3aa1908434450b98765431206c2885730eca86204d85106a25d94d08421906444d3b29a1083440c289a765342016881838094112210c0c40a1068852034007e18a) c2bZ)
 (c2bU 0x3832a030ab29bbb2ba29b89911a21085cc33a9a090353c02b98675341026a5802f530ca86240b7a20aae1d94d0481a8b0155c3b29a0813506017b96853412069e4854112210c0a0894089064052038207e0ca) (c2bN c2bZ
 (c2bU 0x181d9458dd11d1cd9150494cc948426a19d4d040a6bb00d44b3a9a0814754418a9765341028d2503805421209141090a409206104c038407e06b) c2bZ))
 (c2bU 0x308338a2b1ba3aba2b48c21aa19118905433caa109829d842a867954210353b083512eca86420a694229e6195084c110a8153cc32a1081a21501a678954321053089172f0ca84260a5110ae5e1950840d4a220d4b3c29a108275248a976854213035848552ed0a842066b090699e61148c4136868533cc2a10981a30c2a6798542103346183809441221110c209407082c007e1c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x402a0eac8a6cea4e2a8c8466421803405241121090c08a108c062054038207e00c) c2bZ)
 (c2bU 0x39b012a3b39ab0aabb0a921b0921843cd329a09048e881a87b653402191a903811441221088c20a406825043101c007e04b) c2bZ)
 (c2bU 0xc60cea4ce2a4ca8eea6828a4866421530eca68240c4210aa61d94d040988420d4c3b29a0903f0602a98765341027e0c03712cea68240cc110ae259d4d040998220cd43b29a0903e22829a8765341027c4503821409241110a109406204c038807e10a) (c2bN c2bZ
 (c2bU 0x2ce280c2e6eeacc6a6a48a864421370ec8a2047384a4269e194c9006491425d3b42a18814bb248ba7685403129704894032211110c0c04a089408a064038407e08b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLRLR : E19B.Tree :=
  c2bN c2bTLRLRL (c2bU 0x301c2a28343881c32baba14231ba9310a19084d43b291a0806d9049a8765231400db205350eca462081b6406a5e19508c403744254bc32a109806e882a97865421030dd10334f0ca6842018191269e194d0480303214d3c329a0810606419b8675324100e0c09370cea642801c180a6e19d4c841038300d4b43aa190804f490a968754231009290952d0ea8426012520aa5a1d50840c24a40dcb3c2a190804c450b967852341008c88972cf0a4628011910ae59e148c41023220cd433a91a080413049a867523140082605350cea46208104c066dda14c90401f9224dbb42990a003f2429b76853210407e4838114210c0a4054039007e347) c2bTLRLRR

set_option maxRecDepth 100000 in
private def c2bTLRL : E19B.Tree :=
  c2bN c2bTLRLL (c2bU 0x19d16045e19500961da4dd8d221194c88d042a61d950c84020e0254c3b2a1890041c02a9876543102083803314cea486201024126299d4904c0204814c533a92081840901a896754321006b0a1512cea8462009e112a259d5084c013c21544b3aa1081827841ba86754302104cd09750cea86402099a0aea19d50c84013340dd43b2a118803f604ba87654213007ec05750eca842060fd806e61d9490c401f2425cc3b29209803e482b987652410307c903572eca864200c8a42ae5d9508c401114255cbb2a1098022282ab976542103044503572d0a864200f4942ae1a5508c401e12255c34aa109803c242ab869542103078483411140a208c064039007e367) c2bTLRLR

set_option maxRecDepth 100000 in
private def c2bTLRRLL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x3030ab2b1a3c323ba9a9892219108544bb2a1188501504a9876532041a06a054f30ca6842131c6229e6194c90423a0c254c33aa118848e144a98675421309882858034092211050c0c2094089064058207e0cb) c2bZ)
 (c2bU 0x98bb12392811b3ab092b221a8985d43b2a19082f6148ba87654230165a289750eca82640bbc50a69e1950c805968644d3c32a11882f60c49a7865431205de185883409241120c10a209407024c007e0ca) c2bZ)
 (c2bU 0x29b3b1b1281a3ba0b1ba89222909854c3b2a11882b0a04a987654213055f405530eca86402962212a61d950c40931440dc53b2a1809285188a7b865423013943098112210c0c20a4098468254007e0c9) (c2bN (c2bN c2bZ
 (c2bU 0x4ca0ec2c86e8c64286ca6a484218094112051410a0c02a109208c064038207e00c) c2bZ)
 (c2bU 0x19cc1d5181d44d595905508d0884c2e619d4c481245220d45bb29a00948d188a8b76542301928309811441121088c20a049406025842c007e06b) c2bZ))
 (c2bU 0x53766052856386547251467124431230a967854321034940530cf4a862406a610aa1da550c804d3420dbb5429a108191488b67985432103109056ed14a8624067510ad9e2550c804cba20db43d2a1188178144b687a5413202ee285809241120c40a207024901c007e129) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60a2cec6c8aee8ac8a2448626418054032211110c0c10a408a068454030807e00c) c2bZ)
 (c2bU 0xd06ea0e2cec4ca2ea6a684428861374eca86240f54c0aae1d94d0409e8980c5bd329a1083d52849b7865430127a2503841411221184c20a889104c034007e08a) c2bZ)
 (c2bU 0x7065406156537757465371322344210b98675324106e5809730cea84206dc7005e2a594c8501b544155c3b2a11883706017b86a5312406c04854112210c0a049408a064050838207e0aa) (c2bN c2bZ
 (c2bU 0x18d95c1d45914d9914514890cc842a1da550c80634c20dcc3b2a18904dd6019b786534201986503811405241120a089408a06104c038407e06b) c2bZ)))
 (c2bU 0x70615056128871356754547832632443210a987654231024f809530eca8426049f00aa61d950c40893600cd3c32a1908125a049a78654312024b40534f0ca862044928069ee194d08407fa8453dc32a19080be504a7b8654312017ca056ed12a684202cd122dda25508c40542225bb44aa10980a84427a8b6543210188508f516ca86240310a09ee1a550c8407a9243dc34aa11880a92447b8695421301524852211110c0c2094064038207e228) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x198051c1d509915c990850d54cc842a619d4d040a8a300d4bc321a89050f4889a768453210a1e4a1805409241121090a208c061054038207e06b) c2bZ)
 (c2bU 0x10ca0c46c0c6ac2a8eae842846a8624150f2ca86421092222a1e5950c84210c40dcbc32a118841e444b87965342107de31172f0ca84260ee860aa1e594d0841a7064543cb298a1038f0c4a879653124063e1858054212090c0c10a4092068254007e10a) c2bZ)
 (c2bU 0x18118a1d61d9450dd915960c84d490c842a5e194c9041653224d43b2918a02ca642a9786532410584c09350eca46280b0980aa61d94c84115bb00d44bb292098268508a8976523410566a0952cf0a68420899122a59e148d0411c22254b3c2990a029e4428a7965423104d052114f2ca64280acca0a69da150c481131284d3b4291a0829e2449a7685321404704858214112051090c094064038207e1e9) (c2bN c2bZ
 (c2bU 0xc8a08c0ea2c6ec8a86246e6a4842170ed2a86205229122e619d4c84125ca20d4c3b299200cb4284a987653210496c5038092031110c0c04a209406404a038407e08b) c2bZ))
 (c2bU 0xac46a0c8e062cac46b0ce682e8648421350eca846207b24122a5d9504c80e1c81454bb2a09811c39019a86754231034f089350cea846205c210a6a19d508c04b8420dd3c32a118824f602ba78654230149ec03750cea8624082110aea19d50c40904220d5bc32a099024a282ab786541302494503821411140a409086204c039007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20ac0acec8e686e864ac26484218094032051110c0c10a209406404a038207e00c) c2bZ)
 (c2bU 0x902b1343a929ba33a29a1b289920854c33a98a10461844b9876534120850911730eca82641140a12a61d95048c1de9415cc33aa09903f1244a986754123078e485805411221140c20a088c064038207e0ca) c2bZ)
 (c2bU 0x640371646756575856845123423210a987654312064d085370eca68420f1d80a6e1d94d0805e3300dcc3b2a18902e24428a976534210774505811421209140a409206104c038207e0aa) (c2bN c2bZ
 (c2bU 0x2cae40ca468eaec6886a42c684218094212110c0c10a2094064050438207e00b) c2bZ))))
 (c2bU 0x651704360287546246357574234153108b9765342011a1409172eca6820433e806e61d950c84050a485d3c329218808d4848ba7652430119c609174eca68240334c09eea1950c0486614845d3b2a11808cb2848b976542031194505885221140c10a404c038207e128) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x415811d595d48dcd88c9194490c42a619d4c49027f22154bc329a1084fb2889a7865324109e050934f0ca642813c8a0aa61d94d0842629244d433aa11884a82449a8675421309644858094032051210c0c20a1094064038207e0eb) c2bZ)
 (c2bU 0x3203b0832bc19abba2ab228a119190854c3b2a190840b608a9867542310806c0952cf0a82406fed806a1da550c84208224543b4aa0901c0d441a987654321074e611350cea64820c40c12a25d950480d72980d4bc32a1188379284a879654210364a503805421241111088a209404c038407e14a) c2bZ)
 (c2bU 0x1960189d95cc619155d1c98c4c910c842a5e19504c816150154bc32a1180ac1a01a897654213049ca0552f0ca68420a651229da6150c4810e2214d3c329a1082a72889a78653241048650934f0ca82460908a0a6a19d4d0841181244d433a992082122449a8675421304224858092111210c0c2094064038207e169) (c2bN c2bZ
 (c2bU 0x203389b2ab3a1ba3aa298b1211098544bb2992084a6504a8976532140950a054f2d0a68421245122a1da5508c065222243d4b2992084a018487a96532140902305803409221141084c409206105822c007e0cb) c2bZ))
 (c2bU 0x1c995c1854418d21961c9d14c514cc9082a61d950c805031c154c3b2a19082053818ba765432103ea605174eca864027bcc066de99508c40fa9414dbd32a11809ef2819a786542310406391750eca8642080c712a61d950c805020e15bcc329a108202188a78965324104043094f30ca8642080460a9e61950c805000c0dd43b2a1908150148ab9765324102c8289750eca8264053c50a2de594d0840b20644d3c32a11881500c49a78654312029e185883409241120c10a209404c007e269) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0ac0c26ee68ac8284a6684a421811421205141082c08a409206104c038807e00c) c2bZ)
 (c2bU 0x8c194d8da055dd51149c551908c842a61d950c4822b4245cc3b2a118845d501b87965342108943114f12ca82460ed460aa619d14c8421d0a85c4bb2a1890380148b89765312406e4285805421209140c109208c064058207e0ea) c2bZ)
 (c2bU 0x23b3029bb283c0aaa331a091aa11890544b3a9a090397902a896754320172b203712cea86240e2940ae259d50c805c2a80dcbc32a18902d7482a876953421069e2858114091210c0c408a061058234007e0ca) (c2bN c2bZ
 (c2bU 0xc20d0ace8cb08e8aca8462466421350cea860433a6806e5da10d4482752245cc33a9a0094c7441ab87653410293e5038092411110a0c20a049406104c038807e08b) c2bZ)))
 (c2bU 0x13a880b1a8ba132ba3b1aa1b12a0853c34aa0190943844a876953014228308550ed2a60248506106dda2550c084a1a245c33ca98821141442b8679531024282883821611140d08a404c03a007e0c8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe2c0424e68c2aa886a4ace284618034092410a0c20a108c068254030419007e00c) c2bZ)
 (c2bU 0x66057356041872562736514532243109a876542103852a91350eca820470b950aa25d94d048210a84544bb298920425502a98675342107f0891530cea6428105510a9e61950c481f50c843d4b29a1083d918887a965314207ac309314cea82460d985422699d4d04819d8a444d33a9920832514489a6753214072c2858094112031050c0c2094064058207e1aa) c2bZ)
 (c2bU 0x1c1854158585d0ddd19d4cc910c94842e619d5040c998e00bd4c32989203298827a9865412035f7103752cea82640cc1812ea59d5040c997b00bdd34a992083272447b9685421035d24834112090c0a2094088464052039007e0ea) (c2bN c2bZ
 (c2bU 0x3031abb8a332ab22b98a91a21190854c3b2a18904c6608a9876541230984c05530cea8426133110a6a1d950c842449444d43b2a11884732849a87654123099e505809403205141090a409206204c038207e0cb) c2bZ))
 (c2bU 0x4170173732264052665125354143098a764523104df209314ec8a42609be40a629d914840d37c80dd43b2a118826f604ba8765421304dec05750eca842069bd80625ae9148c413786244b5d22909826f0c2896ba4521034de183891421140a409207104c02a007e129) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x3016056754535645146243223109b876435201a3c511803405241121090c20a109406084c038207e02c) c2bZ)
 (c2bU 0x60716457546748764554132322130a89765423108f0a09512eca642811dd40a9e5a14d048239a24543b4aa1018c6b44287a965324108d2309803441221105088c209406105822c007e0ab) c2bZ)
 (c2bU 0xe028c08e24ac2470eac686a4ca86421172eca68240f7280a2e5d94d0409ee500d3c34a9a090329842a7869534102653083572cea86240f7180aae59d50c409ee300dbc4b2a1890329482b7896543102652903809211140a208c06405104a038807e10a) (c2bN c2bZ
 (c2bU 0x981859d18d915cd49450cc914842a61d950c80658c20dd43b29a100cfb4819b876534120930483805421211140c08a208c064051038407e06b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLRRLR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1c1959559d0620d09cc50d94c90842e259d504c8282a82544bb29a090487188a78965324109563094f12ca8426120460aa259d4d0482570a453c34a9920848a144a78695321409082858054092031410a0c109208c064058207e0eb) c2bZ)
 (c2bU 0xc80c2ac6e8ead0ec6e8aa4628462414cf12a8462101a1129da25504c0a02c20dc34ba9a108403488b679854310280290370f2ca82640e94a12e1e59504c8171940d3c4b2a1890350188a7896543120640303805411241120c40a088a06841c007e10a) c2bZ)
 (c2bU 0xc40ae8cc90e2aae6c4ed068268a46421530eca862408da10aa61d950c4091b420dcbc32a09182b6602b978654120356cc034f12ca824608a510a9e25950480d14a20d4c3b29a1081f9308a89765421303f0605512eca842067e0c0669e194d0840f6144543cb2a10981eb282a87965421033d6503811409241120a209404c038807e189) (c2bN (c2bN c2bZ
 (c2bU 0x100b02b3aab222928a1b211990854bc32299085234909b768435201a444918034052411110a0c08a108c062054038207e04c) c2bZ)
 (c2bU 0xec20ce266ce8ca28ea8a464a286412f14ca8206528e20aa1e594d084250a4454c3b2a1810c9c450b86795340218f88918094212110c0c04a4068854032018207e08b) c2bZ))
 (c2bU 0x18d5e1954218c1205cdd559d08510c4882a61d94d0840e5ca44d43b28a1181c490889a76523140371203350cea482606221226a19d48c500d14214dc3b2892181dc3048ba765213403ac60356f0ca42860784a122a5d95048c0a48a84dc33a8a1901521489a86751342035a289809421140c10a409824c030407e169) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x40288c8eb0caec4ca28646a62418034112051410a0c209088c064058231007e00c) c2bZ)
 (c2bU 0x2a032ab9b23a9a32c0bb0931a11890533cc298a10456884b67895431208ae88372ed0a8264110c912e5da15048c1d0921534bc2a118843a150a7869542130714285805421241090c40a089207021c007e0ca) c2bZ)
 (c2bU 0x13310322829bba9b2a28a198a11044bb529a0812f7241b79a65340125ee3038115092410a0c40a849206101c007e04a) (c2bN c2bZ
 (c2bU 0x4415d01d8d59cd551d9490cc90842a619d50c40a6f300d44b3a9a08146c4418a9765341029885038114052091410a0a409206104c038407e06b) c2bZ)))
 (c2bU 0x6b08cea0a6eb0c8a6ec8ec648226441314cea862043c61426299d4d04084c420dd43b2a18090f1490ba876534012130903572eca680243c4a22ae5d950c0484c140c4db3a9a0810f114889b67543102130283811441308c84a406201c007e108) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60617556478363775453142423210a8967534021a32a03512ec86a421438622a5e194d040a698c0d3cb42a190850e150a97685341029aa283805421209141090c109208c064058407e0ab) c2bZ)
 (c2bU 0x3132293013189b2ba0a299a90a053c4b2a09183e7190879a653412079e3118112051090c0c20a4098468254007e04a) c2bZ)
 (c2bU 0x1b283242ba40b3b22bb18a1299109854c33aa189030f901b897653142061aa09530cea80462c15406e5e1950c8417aa44453b4aa09902ff144a97685412305f22858054411090a0c208c061058234007e0ca) (c2bN c2bZ
 (c2bU 0x3b1ab0322bbab0aa3990a298a119044bd329a0904c78818a7965431209685038094212050c0c10a8294064032019007e04b) c2bZ))
 (c2bU 0x4c8e904ac02c6e6c8a8e2a664a821350eca4862099280a6a1d9490c0531d00d4bc3292188262888a97865243104a910552f0ca4860297e206e25d9490c41018c4544bb291a081d318497b8651324039a3058092210c0c10a829406405a007e109) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x701657755467764543122431320a7698453021a361a18034112211050c0c20a4089068254030807e02c) c2bZ)
 (c2bU 0x3b20321ba3b1b0abaa0a919289a103cc532a189046d881a78965432018d09038214112090c0c40a0468252034019007e04b) c2bZ)
 (c2bU 0x2ec6a0e2ccace9030a68a684824460f512ca68420f6222261e9950c409ebc40d44bb2a18903d22c4a897654321079458334f0ca84620ef8a122de5950840ddb140c54b3aa11883a92509a8765324105e8489370eca86204b7c906269d950c841ac864544bb2a09903690c48a97654132062a1838094052210c0c40a8492061034007e18a) (c2bN c2bZ
 (c2bU 0x3230a3a33293a2a89191a298844d3b29a1084f788287a965432019e91038094212110c0c84a2094064051038807e04b) c2bZ))))
 (c2bU 0x34288ac1bb2c2402bb1312b21ba191218854c3b2a1188109c04a9876542130213805530eca8420642700669e19508c40845024d3c32a1098108a029a786542103211403530eca86420349512a61d950c480692a154c3b2a18810d2541a7b86543210200a094f70ca8624040140a9ee1950c40880280dbb44aa11880f3444b76895421301e68856ed12a842063cd1061ee59508c40758c243dcb2a10980eb18287b965421031d63032f50ca8642038c54226d9d508c403f8a244db3aa109807f14289b675421030fe2832111210c0c2094064059007e2c8) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x32b832ac43abb2438a0a19121899053c34aa190850f842a7869543201a1908370ed28a642143d10ae1da514c80686220d3c34a9a1085080c8a9867543120974185809421211140c10a409207024c02a007e0cb) c2bZ)
 (c2bU 0x3932bb2a9432339cc0b98a1a9a109054b3c29a10841e848a967854321082b08372ed0a64821079112e5da1508c420aa20dc4b3a9a10832c148a89675423105ea289730cea84260bb850ae1a5d50c8417a8645434ba9920832c0c4a96875412305dc185805409221140c10a409207024c007e14a) c2bZ)
 (c2bU 0x768067257051664565345273132443210a987654231058510552f0ca8642094d222e5e1950c48128a4154bb429a1082c7448b9768543120578885350eca64820b24c126a19d504c81629814dc33a992082532449b7685413204924858094112210c0c20a4054038207e129) (c2bN c2bZ
 (c2bU 0x1d40c55e118dd19949850d4908c429e1a54d048241c20dcc3b2a1810cb26019b786534021918503809421241110a109408a06044c038807e06b) c2bZ))
 (c2bU 0x12475861364707261875654546323120a879654213046d80550f2ca842068db0069e25950c84117a44543cb2a091822a482a879654120345490350ed2a842608a110aa1da550840d14220c4bd32a19081e7288897a65421302ae50512f4ca8420655ca061ea5950c840c80c443cd32a1098168182879a65421032d0303441221109090c20a406881c007e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x38b03943b2328a2a2919ab0a190543cb2a180951b881b7896453012a369038054212110c0c10a408a068454032018807e04c) c2bZ)
 (c2bU 0xace0cac0ea2ae6a8ce6c8284668442152ed0a82640fde106e59e14d04822ca245cb3c2a18094084419b87653214078c605370eca86024ef0c06ade1950c4822714455bc32a10983c3282a9786542013776503805421211140c08a409204c038807e10a) c2bZ)
 (c2bU 0x1c9581195914115899104d484cc82ea19d50c805d61884bb55aa1900b640c8867ba5423106c81898415052110a0c08a829204c034007e06a) (c2bN c2bZ
 (c2bU 0x39833c323ab3aab39aa091a110985c53b29a1084ee50198b765432109cc2a1811441209120c209048c061058234007e04b) c2bZ)))
 (c2bU 0xc2eacab08e2c0ac626f0ac8486628441512cea6842058ea0669a1d490c40b15044d343a91a08161a01986a75234102c110930f4ca0682457e20625ed9508c40af14844bdb2891a015d282897b65023142b850330cf6a2846053c922259e944c900ad9215345baa091814d190a78b65213402b63058052410a0c40a829106081c007e189) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xcce2ca08aeacae8a628484642618034052111210c0c4090889062058234007e00c) c2bZ)
 (c2bU 0x30a00c32bb3c0aaba2a42a11919890544bb2a1890444902a8976543102889203530eca6842110940aa61d94d080621280dc33caa1908434450a97685431206b688552ed0a86204d6d106a1e590d4842190c4453cb29a1083421828a796534201684303809441121090c109406205882c007e14a) c2bZ)
 (c2bU 0x535027601475634582561624432310a987654321064d20534f0ca86240d0180a69e1950c4099fb00dcb3c2a19083234429a687534210642505811421141088a409206104c038207e0aa) (c2bN c2bZ
 (c2bU 0x5818d59d15d921cd548d0508c842a61d950c0866cd00dbcb429a010c6d441a98765341028e45038092111210c0c10a2094064048438807e06b) c2bZ))
 (c2bU 0x701540615857374861543847236423120b68975342105338096d12ea68240a6700ada25d4d04094c600d43b4a9a108220844a87695341204410856f12ca86420a5d212de25950c4814ba415bc4b2a1881296481896a753421035e50912d4ea682406bca0a1ee594d0841360c453c5b2a190819b184a78b6543120336305411241120c40a208906821c007e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x482ceace4ca8ca28664a82618054032211090c0c20a8894064058431007e00c) c2bZ)
 (c2bU 0x33a831a3b2ac0a3b9b09a1292091854bc329a10848a881b789653412090e9038054212110c0c40a088a068251034007e04b) c2bZ)
 (c2bU 0x19180c9d1989205d5d94c4d495048c2a1e5950c841f5440d4c3b2a19083e64c8a98765423107e49896f12ca86420fbd222e1e59508c41f6a4254bc32a1180beb481b8976543210606891730eca84620cb1112a61d94d08419506454c3b2992083010c4a98765321405f81858054092110c0c40a2068252034007e16a) (c2bN c2bZ
 (c2bU 0x65410234746654736132462355109a78653140291850934f0ca642091c0a06e9da150c40a5f9245d3b42a0189472244ba76854021391e4834212031110c0c04a089408a064038407e0ab) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLRRL : E19B.Tree :=
  c2bN c2bTLRRLL (c2bU 0x12a2ec8e10ca2eca06d0a28e904b04e4686421530cea8604219a612a619d50c804334c154c33aa1908066981a89765324100dd209512eca642801ba40aa25d94c841037480cd3c3291a0806b8849a7865231400d710534f0ca462081ae206a61d94c904033b0254c3b2990a0067602a98765321040cec0352f0ca6842019154269e194d08402f2a24d3c329a09005e5429a7865341020bca83712eca8642013d442e25d94c904024a825c4bb2990a0049502b8976532104092a0372ed0a864200dd142e5da148d040152225cbb42918a002a442b97685231040548830f52ca864200d46421ea594c9040138c243d4b2990a002718287a9653210404e302f14d2a864200f4541e69a14c90401e0a23cd342990a003c14279a685321040782838114210c094064059007e407) c2bTLRRLR

set_option maxRecDepth 100000 in
private def c2bTLRRRL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1985d580d1d61d51d59504c8c90842e61d9500c8681a82544b3aa0819504502a89765341208e63114f12ca648212406129e2594c8502600c1544b3a9a090491148a78695324108ea289803409221141084c109208c064058207e0eb) c2bZ)
 (c2bU 0x757516306276757546241423423510a96785431207f780372cf0a62840fe91122a59d4c5081d0982454b3a989203093029a6875421306e4505421241109084c10a209404c038207e0aa) c2bZ)
 (c2bU 0x30b03892b3b22ac8c1a3139a9922189054bc32a10982b2882a9786542103565103530eca86420ab5322a61d950c8055726154c3b2a19082ae4c1a978654321055091172f0ca86240a9120ae5e1950c40952240d4bb429a10829a448b976854312044288572ed0a86204885106a25d94d08413c8c44d43b2a09181e01829a8765412033c030352d0ea846209b434269a1d4d0840c806454b43aa10981870c2a968754210330e1838094112210c0c20a4068854007e249) (c2bN (c2bN c2bZ
 (c2bU 0x2bb2821b992ab213218a192b0854c3b2a1908523c019b876534120a424914052111210c0c08a409108a062054038207e04c) c2bZ)
 (c2bU 0x3776501566364556414524232310b9867534120934c038094212110c0a4092089060454038207e02b) c2bZ))
 (c2bU 0x2331043aa28bbab31222b091a9a1885cc3b29a1081ce608ab78652340139ac03314eca64820731412629d94c8500e5a814c3db2921809ca488987a65143203929058214852111408c064050838207e0c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe206ccac6e8ec884a62a4864218052091210c0c20a1094064051048238407e00c) c2bZ)
 (c2bU 0xe6ac6c6ace090aec8a2a84846241370ec86a0250dc522ae59d50c805b20a255bc32298094370d08b6975342016c8189885421241110c10a209407024c007e08a) c2bZ)
 (c2bU 0x32bb02a3831a9ab2b210a198a11044bb5299208364244b79a65324016c83098095052410a0c40a829206101c007e04a) (c2bN c2bZ
 (c2bU 0x1606246573762576335421452310a98675431209c14038092211110c0c20a4089060454038207e02b) c2bZ)))
 (c2bU 0x1411d9c194811a05e14d94d15c9848cd0842a61d9508c409ad0254c3b2a1098135a02a987654210326940352f0ca84620496212a5e195084c092c415cc3b2a19080c9484b9876543120192905730cea864204c5112e619d50c48098a214d43b29a1081333089b876542310254609370eca842604a8c0ae5da14d0840639245cbb42a11880c1244b97685421301824858112210c0c20a4054038207e1e8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x16065675635743745345214223109a867543120a2b091530cea642813a610ae61d950c40a8ba4455c3b229188511250ab86754132098a489809403241120c04a208c061054038207e0ab) c2bZ)
 (c2bU 0x3083132b2b9c22b9ba132a1198a108544bb2a1908427908a897654310284d203730eca84621041112e61d9508c0606a20dbcc329a1083e2188a789653241077c3096f12ca86204edc606a25d950c481a90a4544bb2a0990337144a89765410326442838054091210c0c10a2094064058407e14a) c2bZ)
 (c2bU 0x1086365587638467517684522134320a98765432105df483370cea84620bba8126e19d50c84176d00c3cb529a0902ec8488796a5401325d7083172d4a64280ba890a2e5a950c40974920c4bb5a9a1082e80c88b76a5412305ce185805221140c10b028c064052028807e12a) (c2bN c2bZ
 (c2bU 0x1c418d91d5c95d0d5958d0508c8426a19d50c40a61500dcbb42a1900c74441a987653410297e5038052111090c0c10a209406404a038407e06b) c2bZ))
 (c2bU 0x33a91330a81a322b92b198a22891854c3b29a09025da02a98765341024b9403530eca4862096e222a61d94508c12bc41545bb2921809fa188a8b765132403923058092210c0c10a4098268854007e0c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x7061645738655475164242323109a768435120a3a4918034092111050c0a409108a062054038207e02c) c2bZ)
 (c2bU 0xa6c6acac684a28c824c42a861821409283140c10b048c06405a007e00a) c2bZ)
 (c2bU 0x2e402aeeaeacc48ac8846ac68621750eca68420f35422e25d950c049e4a80dcbc32a19083d0490b879654301279c903805483221140c088c064051038407e08a) (c2bN c2bZ
 (c2bU 0x108b0b3a312ba2a2b19299a083c54b29a0904f6888978a65430219eb1038094052210c0c82a4092061054038407e04b) c2bZ))))
 (c2bU 0xc8ee8a0ac60ac4a48ecc6e826442681530eca86204387005ee5a150c408521283dc34a99082098241a9b865340121483115172ca460282606059eae150c8404406845b4d29a1080880c8a8b965420130f61835092210c0c10a8494064007e108) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x21662054735264334165524310a89765423109ec3098094112211050c0c20a9094064058207e02b) c2bZ)
 (c2bU 0x13830a93b39aa3241ba2a9b0a11890533c4aa1180c19841b679854310283090372f0ca82640f74a12e5e195048c184140db4c3aa099037d184b6987541320664303805421241110c40a208886841c007e0ca) c2bZ)
 (c2bU 0x159941d58558a1cd9cd21148904cd04826a1d950c481594484d43b2a0819266881a98765432104b8685530eca86420978d062a59d48c50162181454bb2a08192c33019b86752413049a491350cea64280a9090a6e19d4840d120120c54bb2a18901f019098a765321404fa305152eca840267646062a59d50c481430a84c533a990a01eb1428a96754201337c2838054092110c0c20a4098854007e1e9) (c2bN c2bZ
 (c2bU 0x17264152062461532455146330a76985341028f6183809485221140c10b048c064052029007e02b) c2bZ))
 (c2bU 0xb328a3c0329bab2418a3a3212991890533cc2a1098224c01a78965341204309114f12ca648208452129e2594c805103a40d3c34a9a10821f448a786953214042688512f4ca682406b8a2225e994c9040aa94243cd32a091817e190869a7531420310309441211105088c20a406821c007e149) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x602ac8ca8eecea6ca2846484261803441205121090c109088c062058234007e00c) c2bZ)
 (c2bU 0xc44e2cce6a4ea8c86682aa82461350eca846210b220a6a1d9508c0616440cd43b2a09183d31829a8765412037a63038094112210c0c20a4099068854007e08a) c2bZ)
 (c2bU 0x380b20320bbb30aa2bbaa291992099044db3aa19083a190889b6754031273b20314f2ca68240d2222225e99504c81b5442545b3aa09183a0501b876945312073e8a18054210c0c1094064058232028807e0ca) (c2bN c2bZ
 (c2bU 0x32832338ab1b2b9aa0a191a9120854c3b2980a14eca02b897653421090289170f2ca648211a5112a5e1950c8063412454bc32a1180c80244a97865421309684858212111090c0c02a4090462054038207e0cb) c2bZ)))
 (c2bU 0x6305876344287166483857637515242310a978653142028910552f0ca62804512206629d9490c40a03284c53b291a0093a64298a76523410274c83350eca846204c98426a1d94c4900943014d43b29890212860198a76512340234a05314eca24608469406a5da1508c407ea2854c33a909a00bc442a986752130417888314f2ca8462042ca4229e594c90406e142453cb2909a00d92828a7965213041b250334ed0a846204809426a19d4c9040981224d433a909a011d2429a86752130423a4838094112210c094064039007e2a8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc02ceaeaac8ec8ea862448626418034112051210c0c20a4089068254030807e00c) c2bZ)
 (c2bU 0x1c598055d94215059cdcd0c91508c482a259d5048c21ec81544b3aa0901c3d901b9876452310876a09730ec8a26410e540ae61d9144c0a1ca80dcb43aa1188434484b968754123075290572d0ea82406ea5206a5da1508c42190a254bb42a1188398142a97685423017302838114091410a0c208c064059032007e16a) c2bZ)
 (c2bU 0xe2a4084c0a2ea4828aca462866c172ed4a84620cb4912e5da950480d77920c3cd32a190832d188879a65421035de303821441285108d04a408906201c007e08a) (c2bN c2bZ
 (c2bU 0xca0848ce2a6ac6e482684ce64a2152ed0a8426133a10ae61d94d040a6b3044dbc3298210c6a2849b7865302419a4505809403241110a049408a06204c038207e08b) c2bZ))
 (c2bU 0x832c32b3c0a02c23c39aa1b219118a9044d3b29a10828390898a765431204ff205314eca862049fe4066a1d950c8413ac244d433aa18901b28429a867543102365083172eca84260a1cc0a2e5d950840d43980cdc33a2918826d2509b8675421302fe485370cea842065fc906e1e9950c841448c454bdb2a10981b7182a97b654210336e303841409120c10a209885402c007e1c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x2061567463747324135635224109a786453102a3c4a18114052211030c0c08a4092061054038807e02c) c2bZ)
 (c2bU 0xa2e026cac6c902e8eac4868a42641530eca8046320e20ae61d950c80642a445c4bb2a189047c0c8a89765421308f21858034112410a0c04a208c068254030807e08b) c2bZ)
 (c2bU 0xd08c1d099585909d958495504cc26e9d950c481f418145d3b2a1900be73018b7965431027cc503821409291140c10a409844c032007e06a) (c2bN c2bZ
 (c2bU 0x7301774566426652321543542310b98765431209f6c03805411241120a109088c062054038207e02b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLRRRR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x8185d5d5920cd51c994c59108c842a25d94d048283280d4bc329a009483181a976853401290a283805409221141090c209108c064058407e06b) c2bZ)
 (c2bU 0x308b3b2ba2b32b9c1aa4aa1919209054b3c2a1188405850a976853241081b08972ed0a48261015122e59e148c50206a21544b3aa18902df150b89675143205fa291512cea42680d5850aa1a5d5048c17e8685c34ba9a1082df0c8b86975124306ac189803411241104c20a089407024c007e14a) c2bZ)
 (c2bU 0xe0191c55d920d19cd59d4d14490c8842a5e1950c8414ec2854bb42a1900a24841b9786523410576c0952f0ca46208ae98069e619490c410aa24534c3a91a08294444a798653240141e883530eca86420a1cc42a61d950840cdc180c53cb29920827f2849a786532104374503805411209140a409204c038407e169) (c2bN (c2bN c2bZ
 (c2bU 0xc0482ca8cae42a648c6a48621805403221141088a409108a06105204c038207e00d) c2bZ)
 (c2bU 0x5206557165426765414633422310ba86753421094ec03811421241108a209408846104c038207e02b) c2bZ))
 (c2bU 0x26375870854561484366847415231320a98765423013f528952f0ca846027fe50a269d94c9040ff4824c53b2a09901fd90298a765423013f9203350eca846207a21126a1d9508c40ac42145cbb2a10981f73028ba765432013e060336f0ca824607d4a0a2e9d950c840b38a445d3b2a118818f1448ba765432102cc285841411120c08a209824c034007e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x3a3029b1a3b0aba8a919320a1904bb542a1900d1a881b67a8453021a349038114212090c0c04a408a068254032019007e04c) c2bZ)
 (c2bU 0x6406710685738374755645142323210a96785423108b4c0952cf0a84207161806a1da54d084203224543b4aa1188455444a87695421037f8883530eca64821110c12a25d950480dce180d4bc322990843d290a879654120372c5038054112411090a0a209404c038407e12a) c2bZ)
 (c2bU 0xc408caea2ecb046cee6c268a648421350cea86420e0e42269e195008c5c8b00dcb3c2a109834e4429b78653142071a5098094051410a0a409106204c038207e08a) (c2bN c2bZ
 (c2bU 0x1841e1955d199d151950c8c4884c2e1da550c04a6aa245bcb42a1009cbe441b7a864502319c23218094411110a0c20a049406025882c007e06b) c2bZ)))
 (c2bU 0x34876036545705762765163412542130a987654321027d303530eca840624ea40aa61d950804c9c480cd3c329218093a8849a78652410327110374ed0a862044f5805e2a5950c840660c843cd329a0900cc18887a965321041963038114210c0a4098468854007e128) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x382b1a82b2393a3b11931aa2099085c4bb2a099051844498a76542310a2c3092f50ca642813b860aa259d14c842888a84c53b2a11884db144a89765421309ae2858054092031210c0c20a1094064058207e0cb) c2bZ)
 (c2bU 0x19c8999c0d19509d94cd4511448c26a1d95048c215c4844d3b2a09183e719089a765324107943098054092110c0c20a4098268454007e06a) c2bZ)
 (c2bU 0x823b03b2a8b3c1b22bb19a911a21085cc33a9a09031fc08b986754103263d802f512ca82460bb220aae1d9508c418eb0255c33aa1810b1c6017b9685324105f44894212090c0a2094088464051038207e0ca) (c2bN c2bZ
 (c2bU 0xb9330b9029430aa92198a2a1835cd429a1084ca0c8976a85431028ce183809485211140c10b048c06405202a007e04b) c2bZ))
 (c2bU 0x65605724750573185637264142334210a98765421304d140552f0ca86420981512a5e1950c8052d2a1544bb299208253504a7986541230492a054f30ca826048f5406de5a14c904119a22533cc2a0990216442a79865432103ba3114f12ca8246076860a6299d4d0840ba8a4544bb2a11881aa144a89765421302e62858112211090c0c2094064058207e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0ae0c26c8cac862846a684a4218114032051410a0c08a409206104c038807e00c) c2bZ)
 (c2bU 0x3ab032a3b3ab30aaba0a119189a104bc532a1890474881a78965342018e29038114212090c0c40a2068251034018407e04b) c2bZ)
 (c2bU 0x1d5c158d5861955d1d90c50c9088c42a61d950c481edc414c53b2a1900bd46449a876534201798c85370eca68420ef580a6e1d94d0805d9b00dcc33aa18902e44429b86754312063e4858114212090c0a4092061054038207e0ea) (c2bN c2bZ
 (c2bU 0xc41489959d191d58d949104cc482a259d4d00867cc80dbcb429a010caf441a8b76543012954303809441121090c20a049406105882c007e06b) c2bZ))))
 (c2bU 0x10762068547768364288154437545323120a879654302114588950f2ca8640228b10aa1e5950c84051620d43cb2a1188115c04a879654213022b80550f2ca84206457006a61d9508c405ac2254c3b2a10980b5842a987654210316b08370f2ca84620451212e1e595084c08a2415c3cb2a1081914481a8976542310162889512eca842602c510aa25d950840c58a20c53cb2a118809c2848a79654213013850514f2ca84206270a061e6d9508c404d0c243cdb2a109809a182879b6542103134303441221110c20a406901c007e2a8) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1c1cd855d9195d1a14d448d108c842a619d148c42893024d43b2a0901d11601a97685432109d4891530ce8a4621439112a259d50840e73a20cd43b2a118850c2848a9764521039c65038054112091210c0a209406404a038407e0eb) c2bZ)
 (c2bU 0xca0c40aec2ca668e48ec284668a42150f2ca8460307e206e59e14d04820d2245cb43aa1810bfe4419b876532140766605370eca86024ec8c06e5a1d50c481c412454b3c29892033f2429b78654123067a4838054212110c0c08a4092054038807e10a) c2bZ)
 (c2bU 0x8ecacae90ca80684ee62c624a42861530eca64820b34b126da1d4c9005581424db43a98a01264281ab67852341056048956cf0a2684099090aa59e150c804e60685cb43a9a1081cc0c8a96875324103e8189809411283140c20b048c064007e109) (c2bN c2bZ
 (c2bU 0x184194159d0d9514d8d1484908c4269e194d0086534445cc33a989024b0501ab678541032966485821409241082c109048c062054038807e06b) c2bZ))
 (c2bU 0x29b8309830a9bab1420bab3a120b2291855bc3292188240601ba76854321043e8a1750cea684208b1122ade594490c11f94255bcb28921823e28197b865432103783210f52ca46820804612e9a5d5048c0b30685d34ba8a11819a0c8ba6975214302ee189809421283140a409046104c007e149) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x61016617465654524343253210ba876453210a388a18092211110c0c04a1094064052048238407e02c) c2bZ)
 (c2bU 0x1b9028b8329b121b2baa330aa21910854c33aa190841b848a976854320183108372d0ea8462106d112e59e1508c060c220dcc3b2a0091bec301a97865410237d8503805409221140c10a409204c038407e0ca) c2bZ)
 (c2bU 0x4aaee0ca60a48ec2ac8e628c64682413714ca82460ee8a0a6e299504c81dc940c5d3b2a19082ea2488ba7654123069e4853174ca82640ee061262e995048c1db8c0cd5bb29a0902d31489ab76541320694289883441205110c08a409206201c007e10a) (c2bN c2bZ
 (c2bU 0xeac0ce0c6ce8eaca868246a648421811405221140c20a088c064051038207e00b) c2bZ)))
 (c2bU 0x83ac2b2843a342b1b18ba2b92198a11054c3b2a190818da82a896754320131950334d0ea8624062e80a69a1d50c804c5500cc3d329a108189888986a754312031110530f4ca8640261e20625ed94c9040c314244bdb2a1098185282897b654210330850312cf4a648205f091225dad50c480a392153c5b299208183184a79b654312028c3058092410a0c40a829206101c007e1c9) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xec20ece6c6c2aea6a488a424861803441221088c20a108c068250434019007e00c) c2bZ)
 (c2bU 0x76658736508515477634134242213097a8654321088f1114f12ca86402f5e206a25d950c841e6aa0d44bb2a1900c4c501b9867543210882891730cea80426e69106269d914c8421c8a84c5b3a98a1035214498b675401236922838094212050c0c4092061058434007e12a) c2bZ)
 (c2bU 0x716061736554861764537523442312098a675431026cb203512eca68240d49422a25d9508c41a6a82544bb2a1810b49501b87695342105e889150ed2a84620d85112a1da5508c056fa20cd3c3299208359184a97865423106a83038054091110c0c209406405842a007e12a) (c2bN c2bZ
 (c2bU 0x18408d1d59d1cd5c99490d850c482a25d94d00866dc80dbcc329a010c89481a7b685430129242838094211110c0c40a048a061058834007e06b) c2bZ))
 (c2bU 0x62507460687148536377425134523210a9867543120539085530cea86204a72106e5e195048c150b015cbc32a0901aa1601a879654123054090550f2ca82406a81206a61d94d084141984544bb2a109827f302a89765421034fe60352ed08a64209c4942699e14d0840d392454bb42a10981a6242a976854210334c483811409241120a208c054038807e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x46246ea8cc8aac8268c42a618094112031050c0c20a4099068854032007e00c) c2bZ)
 (c2bU 0x17501347565674837663245421230a789654231092310972f0ca86241241222de6194c8502472415c33caa189047e0c8b96785412308f41858034112050c0c40a2088868252034007e0ab) c2bZ)
 (c2bU 0x536718467045747236452416533120a89675341207c1091712eca86420f8d406e619d50c841bf224544bb29892033644297a865423107de309809441205120c209406105822c007e0aa) (c2bN c2bZ
 (c2bU 0x2eaca0e64eaec8c86864a2864c21530eca8620540300669e194d008650940cd433aa18904e2250ba7685342108d04834052111210c0c10a2094088864038407e08b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTLRRR : E19B.Tree :=
  c2bN c2bTLRRRL (c2bU 0x2a106ec0ad04eec290e50a8cac6846864216f50ca86402223812dea1950c084447015b54baa1881087e01a678954321010d8114cf12a8642021701299e2550c48042e01533c4aa1881084c018b67954321010740916cf2a8624020e80a2d9e550c40841500cc33daa19080818449867b543120103085572cea86420201812ae59d50c4804030155cb3aa188107f601b9a685432100fca11734d0a864201f5412e69a150c4803ea8135cd42a190807c2846b9a85431200f85052211409208c064049038207e288) c2bTLRRRR

set_option maxRecDepth 100000 in
private def c2bTLRR : E19B.Tree :=
  c2bN c2bTLRRL (c2bU 0x4dd8a1d86116594c1099a0d52151d148c482ae19d50840c2d64455c33aa090185ac84ab8675410230b5905570cea84206167206ae19d50840c2c62455c33aa0901858c44ab8675410230b1885530eca8642015f022a61d9508c402be0254c3b2a1098057c02a98765421030ad803530eca8642010e222a61d9508c4021c4254c3b2a1098043882a987654210307b103530cea86420086122a619d508c4010c2254c33aa1098021842b8976543210086911712eca8462010d212e25d95084c021a415c4bb2a108183d481b8967543210042891712cea84620085112e259d5084c010a2145d3b2a190801f2888ba7654231003e509174eca8426007ca0a6add950c8400f8c44d5bb2a118801f1849ab7654213003e305441220c20a406821c007e3e7) c2bTLRRR

set_option maxRecDepth 100000 in
private def c2bTLR : E19B.Tree :=
  c2bN c2bTLRL (c2bU 0x68ec30614b2290ec40a50c50eac2ae4a8261314cea6842005e4226299d4c90400bc824c533a990a001790298a6753210402f202f0d52a6842005e221e1aa54c90400bc423c354a990a0017882786a953210402f103750cea6842005d822ea19d4c90400bb025d433a990a0017602ba86753210402ec036d152a6842005d222da2a54c90400ba425b454a990a0017482b68a953210402e902f4d16a6842005c921e9a2d4c90400b9223d345a990a00172427a68b53210402e4832d516a6842005c5225aa2d4c90400b8a24b545a990a001714296a8b53210402e2838a1440a407201c007e306) c2bTLRR

set_option maxRecDepth 100000 in
private def c2bTL : E19B.Tree :=
  c2bN c2bTLL (c2bU 0x2830c39bb2a304209cc93aa0c21bc1bb292189053cb42a1881018b08a79685413020316094f2d0a82064062c0a9e5a150840c0bd80cd43b29a108016a089a87653241002d409350eca6428005a80a6a1d950840c0ad00d344baa1881014988a68975413020293094d12ea8206405260a629d94d084009c844c53b29920801390498a76532140027205314eca8420604a406a1e594d084008c44543cb299208011884a879653214002310572d0ea68420041822e5a1d4c9040083025cb43a990a0010602b768954210301e6a16ed12a84206038d22dda2550480c071a25bb44aa081180e3428b976543210016621172eca68420028c222e5d94c90400518245cbb2990a000a3028b97654210301260356ed0a86420020942adda14d08400392455bb4299208007244ab76853214000e4850f34ca864200206421e69950c840038c443cd32a1188007184879a654213000e3052f6d0a864200345421eda54d0840060a443db4a9920800c14487b695321400182858210c0a4098254007e546) c2bTLR

set_option maxRecDepth 100000 in
private def c2bTRLLLL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xbb2b8321192b239a9b120a1928854c3b2a1900d02c019a8675431209cc4a14052111210c0c10a2094088864038207e04b) c2bZ)
 (c2bU 0x46ece02a80ce24ca2e86a2ca8486640f516ca84620faca066e1d950c4817f1244dc3b2a09903272448ba765410235f04833156ca86420fac606a2dd950c481938a4545bb2a09902fe1449ab765401235f0283885441221108c20a409106041c007e10a) c2bZ)
 (c2bU 0xac4e0eac6cae24ace8b0c68286846421350eca82640a1a40a6a1d9504c0943480d4c3b229188271850a9876542310333085530eca84602666106ade19508c415530155bc32a1180aaa601ba86754321051e885750cea86402a3d106ade19508c415314255bc32a09902a2282ab786541302544503809411140a409206204c039007e189) (c2bN (c2bN c2bZ
 (c2bU 0x150654736475735635241432210b9768453021a3c4a18094032111210c0c10a2094088464038207e02c) c2bZ)
 (c2bU 0x1c581c509d58d9458d0d095944d08261e994d040a4b440d3c4b29a081494481b86795342018fc8838054212090c0c40a106845103401a007e06b) c2bZ))
 (c2bU 0x2c1382b39ab1c3a0b32a13b0a1921098534bc2a09901a0902a697854130233f2034f0d2a846205fa10ae619d50c840c9b045cc33aa190818b602b897653421033ca11712eca8642067540ae25d950c804ce280cb543a9920819b18496a875423103343058094411109408a06205822c007e149) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x640ac2cc4c886a28ac864a64218212111090c0c04a0294064052049038407e00c) c2bZ)
 (c2bU 0x33aa00b3b183ab33a1aa39a09291098544bb2a1890445848b8976543210898a0372f0ca68241129222a61d95084c1e0a4144d33aa190843a15098a765314206a2289809441205120c208c061058234007e0ca) c2bZ)
 (c2bU 0x10ca0a6cecae82acac8f062468846241512eca84620d96406e25d94c9041a8a8254c33a9892034c502b8976543210686a0372ed0a82460d7110a69e194d04816d8c44d3c3298a102f11849a7865312406c0305811405141088c409206205822c007e10a) (c2bN c2bZ
 (c2bU 0x67062674562374653352414532109a8765431209b74038092111210c0c04a2094064049038207e02b) c2bZ)))
 (c2bU 0x3b40a3108432282c39b3a29a313a919a09054c3b290a1811aa02a987652140323540352f0ca46820422212a5e194490c06b44154bc32892018d6881a98765423101a6691530eca86402350d0aa61d950c8406a1a0c54b3a921881183088a96751432022e605152cea2860445cc06e5da1490c407d9245cbb42892180b9242b9768512403172483714eca486203a0622a2dd948d0404e0c2545bb2891a008f182a8b7651230411e303714cea48620278522a2d9d48d040768a2545b3a891a008a142a8b675123041142838112210c0c08a409a054007e2c8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x9c1d8194d155898d0d194490c84269a1d508c4289c425cbb42a1890513448ab876541230a266058054112210c0c08a409205404a038207e06b) c2bZ)
 (c2bU 0xc202c6cc8e250e6acae4a846468a21530eca28461082422e61d9504c820ca285cc33a9920840f444a78965342107c23116f30ca24860ed8612a25d950408dc58a8544bb29a009349148a89765304126682898034091210c0c10a0494064058207e10a) c2bZ)
 (c2bU 0x10808d595159c51c99d8d84d5048c29e619504c8165c4153cc32a09812cb881a98765231404c6c05530eca4620898d8061ea594d0841308c443d4b2918a025618287a965231044ac3038094112210c0a409a068854007e0e9) (c2bN c2bZ
 (c2bU 0xac0ca0284c646aca82684486ac21821411241084c089108c062054038207e00b) c2bZ))
 (c2bU 0x11a0c1885dd1958d5159609d4490c8c42a25d944c900f948154c3b28a11819d8489a86752314035308556f0ca4862091d806e9da150c8410c2285d433a9a10822b448ab786521430484509809421140a409046104c038207e0e9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0e26e8acecece66824aa8442618034412111050a0c109088c062058234007e00c) c2bZ)
 (c2bU 0x6705620613765446557231523443210a97865342108be91152f0ca84207085206a61d94d08420d22454bc32a0901bfe4419a87654231084e609350eca82407098c066a1d94d08422d1244d33c29920840b2449a8765412038124838094052111210c0c20a4054038407e12a) c2bZ)
 (c2bU 0xe01195d9d459115d5cd851488cc842a25d950c841d1428454b3a9a09030e848ab876532140778c05530eca28460db5122e619d4c0509c22214d43b2a09903b62908a796521430772509809403241104a209406104c038207e0ea) (c2bN c2bZ
 (c2bU 0x6a0e2aecea8acae86c824684426150f2ca6840328a106de61950c80679280dbcc32298904e2150b79865342108e4283805441211120c209108c060858434007e08b) c2bZ))))
 (c2bU 0x1945e1451d9d194194dd1a0c52490cc8482a61d94d08404c62154c3b29a108097c41a879654213016180550f2ca846022bf006a619d50c84057428544b3aa19080ad842a89675432011590836f12ca684202ad2229e25950c480552415c4b3a9a1080a9448b8967532410150889712cea8624029d10ae259d50c80453220bd4c32a118807c2509a8675324100fa489350cea428601d490a5e9a14d0840448a44bd3429920807414487a695312400e6285411241108c40a207021c007e268) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60714706437456732553124623510b8967530421a04889512cea6028541910aa25d9508c42770c2544b3aa11884b114498a765321409bc2858034092211050c0c20a1094064058207e0ab) c2bZ)
 (c2bU 0x1d9018555e11d59d0cd51cc9450c8482a59e14d084208e0154b3c29a100c10c01b87695432107f488570ed2a86402fd9105e25a950c8418b0a13c34d2a19083a40d07869a5432105a6185409221141090c20a409107024c007e0ea) c2bZ)
 (c2bU 0xa0115c559e0d0d9dd0a194d85148c842a61d950c4811bc2154c3b2a1881237841a978654213057ac0552f0ca84206af5806e619d50c8411922453c4b2a189022d442a789654310245a883512eca842607f0c0aa25d950840cfe180d43cb2a10981f1282a87965421033e2503809411241120a209404c038807e169) (c2bN (c2bN c2bZ
 (c2bU 0x80515637756331245624432109b786354201a48c038054092411110a0a109208c062054049038407e02d) c2bZ)
 (c2bU 0xecec208cacae484ca42866a846214f0d2a8206528a10aa1da550408e47420dcc3b2a18094a86089b78653014293e505809421241110a049408a06024c038807e08b) c2bZ))
 (c2bU 0xa06cec40e48cd0e28e8a8ca6824a62641152eca684207fa4122a5d94d0480ff481454bb29a0811f99019a8675342102ad089350cea6824055a10a2e9d94d0840f998245d3b29a0901f33028ba765341023d8603370eca684205b09126e1d94d0480b61215cbd329a108202184b97a6534120404305841411120c20a109825402c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60533465175674515423642213098a76543021a342a1811441203121084c209088c061058234007e02c) c2bZ)
 (c2bU 0x31c32238230baab139930a9211a98854c33a9a090452848a98765430217f1083730eca82641171406e1e594d0842248c453c4b2a09183af182a789654130275c303530ce8a64210e0542e25d950c481be0a45c4bb29892036f142b89765401326dc283805421209140c109208c064058807e14a) c2bZ)
 (c2bU 0x6250716063725747354641533242109a786531240726c0552ed0a86402e41806a59e14c5081ba2225c3b4a990a037e4429b68754321071e5118114091050c0a209406404a038207e0aa) (c2bN c2bZ
 (c2bU 0xc20c8ce90ac8ea8aea8462644621350cea842613a280ae25d9148c4273a4855c33aa1180cd0244ab86754203197a4858032411090a0c10a048c062054038207e08b) c2bZ)))
 (c2bU 0xc1c9995cc1584995dd5098d051490c42269d94d08409e48244d3b2a181093990289a7654301227320330f4ca8642050221261e994d00849d4414c3d329a00913a881a87965420311aa90550f2ca840263552066e19d4d084083184454bb2920188cf3028a97652401319e6038114210c0c88a405403a007e168) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20a40ace8c6c8ae64cc6a48286421530eca86025409106a61d950c40a79140d4c33a29908512250a98765431029b24838054092111210c0c10a2094064038407e08b) c2bZ)
 (c2bU 0x998dd941891851d4c4d511484c2a5e19508c4217d014bd432a1900bd4188a78965421307943058112091210c0c20a4098868254007e06a) c2bZ)
 (c2bU 0x815501735607416456653623442312098a6754321064d211134cea86240c96406a25d94c904191a82544bb2a091831f502a8976541302636a0352ed0a62840bb9112a1da54c49018c221543cb2a18902fc188a978653124062c3058214051090c0c109406405822a007e12a) (c2bN c2bZ
 (c2bU 0x1d95e01591d94519d18c508854c8c225e994d048267c40bd45b2a1810cb82817a8695432109924a1821405241088c40a829106103201c007e06b) c2bZ))
 (c2bU 0x4093013980b2a3b29318ba29189aa05d3b42a1900a05250ba8675324013c648974ed0a6420877c9065ea194d0805028c44c53b291a009e318497a865231043be3034ed12a86402604342d9e614d0804c086453b4c29920816d0c4a76985431022c6183809411285140d04a208c064007e149) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20c40a8cea8cca4ac6482864621805403221141090c20a409106084c038207e00c) c2bZ)
 (c2bU 0xca0688a2eeaac8ec62864c4a6421530eca802651da80ae25d950c8423624455c33aa1180c6a244ab8675420318e4485821241109090c02a048c062054038207e08b) c2bZ)
 (c2bU 0x18559805d4dd5e0511d8d0d4884d08269e1950c049ecc40d4c3b2a19083d32c2a987654321079e582f730ca84260f00a09ee61950804dda140c5cbb29a09035b2488b9765321406d6485172eca86024c5c9066a1d95048c1cc068544bb2a09182f20c28a9765402315b81838054092210c0c20a8894064031007e16a) (c2bN c2bZ
 (c2bU 0x36017505472675324521546433210a98765431029f0c03805409241121090a108c062054038207e02b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRLLLR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xcce2ca0b08e66aeec8a6284846421712cea682413fd4069e6194d0842750c454bc32a180946b181a9768543012948283805409221141090c109208c064058407e08b) c2bZ)
 (c2bU 0x18545d1c050e0d515d1d9508d88c842a59e150c409ff600d4b3c2992083fd444b96785432017e6883172eca62840e78c126a19d5008c570980cd343aa18903522889a6875420316445034052411090a0c20a109404c038407e0ea) c2bZ)
 (c2bU 0x159940d9c1951951c9d48c84d104c8269da14d0409469244dbb42a10819e4241b7a8653401251a3114f70ca84026790606de61950c4813806853b4c2a19081950c8a769854210331a1838115092210c0c20a8494064007e0e9) (c2bN (c2bN c2bZ
 (c2bU 0xa0c20eac6a8c6a88246c6a48421530ce8a206547910aa5da114408e91220cd43b2a098151e2849a786541203a445038094052031410a0c10a409206204c039007e08c) c2bZ)
 (c2bU 0x19809d41d458951d5905148d0cc8426a1d94d040a4cb00d44b3aa18814814418a976543102920503811405241121088a209406104c038407e06b) c2bZ))
 (c2bU 0x214d9d95c15200515959dd8d1048c848c2a61d950c480e4ca14d43b2899201c79028a976513240375203350eca482606ce1226a1d948c500aac214dc3b2a18901da3108ba765342103b260356f0ca68420760a222e9d9504c80cd0a845d3b298a1015e1448ba7652134030a285841409120c04a109824c034007e169) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60a2e8a8ceca6ecca2846484261803441211121084c109088c062058234007e00c) c2bZ)
 (c2bU 0x656470476765336485411243325120a76985413208a51094ed30a8062503a206d9e2550c08629a20dcbb42a0990441244b976854123073648572ed0a82640e689069a5e1508c421c0a853c34aa0918385142b6879542310708283805421241090c40a089207101c007e12a) c2bZ)
 (c2bU 0x244c206eacf0a8ac708eac86862441152cea68240e0640a2a59d4d0409c0c80c54b3a9a10837f3028a9675342016fe60334f0ca86240c08a0a69e1950c40981140d43b4a9a1082f2142a87695342015e4283821409141090c10a409884c032007e10a) (c2bN c2bZ
 (c2bU 0x158098104d9494d9504d0950c9842ea1d9504c0a6ca825d433a989024dc501ab6785341029be491811409241082c049208c062054038407e06b) c2bZ)))
 (c2bU 0x265780275605149653783257461344321098a6754321026f209314cea862404de40aa259d50c8406ec22544b3aa18900dd842b987654320120ed09730eca8604241da0aea1d950c8409ab025d43b2a1890135602ba876543102264c03730eca8642049d212e61d950c48093a414d43b2a19080c72889a87654321018c509350eca86240318a0ae9da14d08409792455bb42a118811c244ab768542130238485811421140a208c064038207e228) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x7657206523456763443521634210ba876534120a268918094212110c0c04a2094064051038207e02b) c2bZ)
 (c2bU 0x19d4185815c9d908dd15ccc491148c42a5a1d50c84205c2454c33aa1900bfb841b987654230184ca0334f0ca64820fc0a12e5e1950084de2140dd3c32a11883882449a68754302167a483805421209140c109208c064038407e0ea) c2bZ)
 (c2bU 0x5870615631864683575474132235420a98765432015eeb05530eca86420bd9606a2dd950c84181a81545bb2a1900b02501b87a653421060290570f4ca68402c01205eae1950c4817f8c13d5c32a18812fe181b79a85342105d0185811483221140c088c064052029007e12a) (c2bN c2bZ
 (c2bU 0x1d95c41d9195cc994cc514990c842a1da550c08662420dd433a9a0094c56019b7865340128e0503809421241110a049408a06104c038807e06b) c2bZ))
 (c2bU 0x275447625057374365646133254109a8765342014bb40352f0ca48620962222a5e19490c052ac40dbd4329a100a0418897a8653240139c3098092210c0c10a8294064058407e0a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x24056614246475165343253210b9678543102a3a8a18092211110c0c04a0294064052049038407e02c) c2bZ)
 (c2bU 0x2f0ac0ea6c2acb0ce664848c864212d70ea864211938069da6150c84231e00bd4b42a1908462a01ba9865341208c4c032091410a0a049108c064052049038207e08b) c2bZ)
 (c2bU 0xe8c40c4ae4ace2aca8a264826681572eca86240f40c0aade194d0805ea1444dbd32a19083cf2829b7a65432017a6503841421211188c08a829204c034007e08a) (c2bN c2bZ
 (c2bU 0x2b0b2b23b12b22a0919299a0843cd32a18904f6888978a65430219e71038054092210c0c82a4092061054038407e04b) c2bZ))))
 (c2bU 0xca0ca82a10ec8cb06f2e830c906248664414f12ca864203c9222a1e5950c84049a42543cb2a1890093482a98765430211e2709530eca864023c4e0aa61d950c840781c0d3c4b2a18108ef344a78965432011de684f370ca846203b8c11e6e195084c0771813cdc32a18810ed3017b8a65432101d8508f714ca862403b0a09ee29950c40875940bdcc32a19080e22509b7685423100f848936ed0a842601f0909e2e5950c840750c43c54b2a19080e918478a965431201d2304f152ca862043a0605e6e1950c840738a43cdc32a190808914479b86543120112285883411241120c40a201c007e308) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x218a303a2b29231b109aa92188454bb2989204f7182a98765421039ea3038094052211110c0c20a9094064058807e04b) c2bZ)
 (c2bU 0x266714046376257367541453532210a9867543210839805530cea8640306f006e5da150c4820ba214d433a9a1083383029a687534210616505409221141090c10a409204c038207e0aa) c2bZ)
 (c2bU 0x63047165687346485878375512432210a978654312044b08552f0ca86204896106a5e1950c8416330454c3b2a10982bb602a9876542103576c0372d0ea68420a61122de2595084c10da215bc4b2a1081a1b441a8976542130372605512eca842066e4c0669e1950c84141944543cb2a10981bb282a8796542103376503809421211140a409204c038807e1a9) (c2bN c2bZ
 (c2bU 0x15810d89e1459518d44c9158904c2a259d50c08658480dcc3b2a1900c81481a7b6853401291a2838114211090c0c40a048a061058434007e06b) c2bZ))
 (c2bU 0xca0ce8690a86ecec6aa70322648a42414cf12a8642089a142a1da550c84111c20dcbc3290a18222604a69875214304388896d12ea6248085910ada25d500c8505a20d34bc2a1890180150a79685341202c42914f2d0a6428062c50a9da614d0480a586453b4c298a101b30c4a76985321402b0185811405209140a409207024c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x40ac0c2e4e6886c286ca684a421811405221141082c08a409206104c038807e00c) c2bZ)
 (c2bU 0x119dcd901855c9598d084d55048c26a1d950840e17c40c54bb2a19083cc18898a765324017a23098094112210c0c20a4098468254007e06a) c2bZ)
 (c2bU 0x1cd8115d5951c6118dd9051488cc482a25d950c841d44814c53b2a1900ba7901a9867534210742a05530cea68402e6d406a5e194d08418c24154bb429a1083a4148a9768543210694285821441111088c108c062058234007e0ea) (c2bN c2bZ
 (c2bU 0x1c02b28ba2332b3a18b291a11188543cb2a00994e3850a978654013290f08574f0ca846033b5812e5e19500c865b1225cbc32a08194d0242b978654102393e483803411241108a049208c062054039007e0cb) c2bZ)))
 (c2bU 0xace6e0ca206ecab0684c8eea4c42886421350eca2486046640a6a1d944900c8cc80d4bc3290a18119882a9786521403233103750cea864204c9442ea19d5084c0942815d433aa1081928501b97685423102688a172ed0a824604ad10ae5da150480c95a20d5b43a9a108132288ab68752413025050556d0ea482064a0a066d9e1490c409a1244db3c28a11812b2429b6785142032564838114210c0c0894064038807e208) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xae0a2c28caeac8c486864a64218112091210c0c02a2094064050449038207e00c) c2bZ)
 (c2bU 0x70ca06aee6c0c86ac8428a826441730ec8a62410dcc22e61d914804dd6180d3b4c2299084370c8a7698452103758183811489241120c20b048c05402a007e08a) c2bZ)
 (c2bU 0x19d81c4c1d15589610d5944d108c842a61d950c4819d484544bb2a1810b249019b87654123067ec0552ed0a82406cf9806a59e15048c19aa2154b3c2a0118b204419b6875432106365038094211050c0a2094064049038807e0ea) (c2bN c2bZ
 (c2bU 0x1c4185459cd99d1d0d0d488d50842a5da15048c267c215d433aa19084d76089b7865302419a0505803409241110a049408a06204c038207e06b) c2bZ))
 (c2bU 0x610175025767428267514235443130a789654321051891150f2ca8642078d212a1e5950c480f1a414d3c322988126f2508b967542310302489172cea8426060490a629d94d04093b8a43cdb42a11809b414479b68542031368285883411241120c40a207021c007e129) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20a46aee8ca4e8cc846a268c4218034212111050c0c10a2094064050838207e00c) c2bZ)
 (c2bU 0x1c5a1415c511d9459cc8d518508c8225e994d040a43c40bd45b29a0814862819a8765431028fc4838094052410a0c40a849106103201c007e06b) c2bZ)
 (c2bU 0x38883391b4393422b3aa2a1921a9084d43b2a0901bea881a89765413207d2c89134eca84260f99906e61d94c9041f2b025d43b2a09813e3601b986753412066e891730cea62840dfd112e619d50408d9a220c5cb3a992083dc2449b8765431026084838054112090c0a2094064052038407e14a) (c2bN c2bZ
 (c2bU 0x1854dc15891d4919cc914c590c8426a1d94d08064cc20dcc3b2a18904b0441ab7865431029f4503811405241120c08a209406104c038407e06b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRLLL : E19B.Tree :=
  c2bN c2bTRLLLL (c2bU 0x32843a8a33b420aaa39b032294891c118a19054c3b2a181086a644a98765432010d4c85530eca864201a5906e9da150c840343025d3b42a1890068602ba7685431020cec0334d0ea6842019954269a1d50c084312a24d343aa1900862542b9867543210076a21730cea648200b9412e619d4c8500172815cbb42a190804e450b976852341009088972ed0a4628012110ae5da148c41020220d4c33aa19080662c8a98675340210c4589530cea68402188b0a6da1d4d08401d9444db43a91a0802e2849b68752314005c50536cf0a684201389226d9e14c9040241224db3c2990a00482429b678532104080482f14d2a8642007c541e69a14d0840180a43cd3429920801e14479a6853214003c2852ed50a864200c03421daa54d08400f8644bb54291a0801e0c4976a852314003c1858114213030c094064007e447) c2bTRLLLR

set_option maxRecDepth 100000 in
private def c2bTRLLRL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60566031764557456315324432210a968753412098451134f0ca64821364a1269e194c8502539414d3b429920849b2449a7685321408f04858054032091210c0c2094089064038207e0ab) c2bZ)
 (c2bU 0xb0ce2a0a8ecca8ec6a6e264864842152cf0a86204fdf006e59e14c5081fb22254b3c2a09813f54418a967531420736609152cea62480c18c0a6a1d95008c570180cd343aa109836f2829a687542031636503421241109084c10a209404c039007e10a) c2bZ)
 (c2bU 0x30932b3c0a031abb0c1c2292a1198a104d3c32a10982b1a029a78654210356340352f0ca86420984b22a5e1950c8053016154bc32a19082602c18a79654321054c51114f2ca84260a88a0a29e5950840d51140cd433aa190828e2489a86754213043c485350cea842068789065e29950c8413c8c453c4b2a10981d5182a78965421033aa30330f4c8a46209b434261e9950c840c90644c3d32a109818a0c2987a65421033141838112211090c0c20a8894064007e249) (c2bN (c2bN c2bZ
 (c2bU 0xec60f0c2a70eaa62a4848c86421530ec86a42148680a6a1d914c80690500dcbc329a108521602ba867543201a40c038092211110c0a409208906105404a038207e08c) c2bZ)
 (c2bU 0x2881bb1abc23b2322b21928910985cc33a9810a48b441a8b76540312924309811441121088c20a049406025902c007e04b) c2bZ))
 (c2bU 0xc4aac406ae08ecac8ca62688264414ed30a864206570229da6150c408c6e00b54bdaa180918224189ab75431023043035092210c0c20a8494064019007e089) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x240a8caa6ea6c86c8a24c864218032111210c0c04a2094064050849038207e00c) c2bZ)
 (c2bU 0x119dc14581195951cdcd94c49508c842a61d9508c421f4284dc3b2990a0450602ba876541032890c03730eca68420e99122e25d94c490221a2145bcb2a09903bf2847b896541230894505809411205140a409206204c038207e0ea) c2bZ)
 (c2bU 0x2b3b81ac2b0420b22b29b891a21189054c3b2a1810b78901a89765412306eca05512eca84602db9406a1da55084c1b6221543cb2a09902dd1848a7965412306903058094051210c0c2094064058229007e0ca) (c2bN c2bZ
 (c2bU 0x4c15811d9498d4990991450cc842a5a1d4d040a63440dd43b29a010cdd501ab6785342019ae4838094052210c0c2094089064051038407e06b) c2bZ)))
 (c2bU 0x40322b283a28b2b193c1a3b2c211099a09054c3b298a1012ea02a987653140225b40352f0ca4682042a212a5e1944d0806c44154c3b2a11880cd348a987654320119c685172eca486204a8c222a5d944d0809498145cbb291a00917301b97685423101884a172ed0a486203f8922e5da14490c05e9215c53b2921880e9188a8b7653241013a309516eca4268024060ae299d490c404f8a4545b3a992080ee144a8b675213401162858112210c0c08a4098254007e248) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x67301605675564745351424322310a9876534021a2b091530cea6408339610ae61d94d004a8b2445cbc32a1009cf24819b876540312a204a1809403241120c04a208c061054038807e0ab) c2bZ)
 (c2bU 0x191e0580d1d5cd1889519448c90d442a5e194d084211c44543cb2a1881420881b967853241083688972d0ea846030051066a1d950480dde180dcb43aa0990392244a967854302167c4838054212090c0c10a4092054038407e0ea) c2bZ)
 (c2bU 0x3830a03238b0a9b2a3239992a9219084dc3b2990a02e0a02a79865403125a91214f12ca20684b7220aae19d48d041703025bcb42820992d4448b78695014325b88898032090c0a049406405104a038207e0ca) (c2bN c2bZ
 (c2bU 0x1c5899d01c549855195490c4d18c81e26994d04825f440c3d4b29a100cbd18198a765341209742918114212090c0c82a2094064051018407e06b) c2bZ))
 (c2bU 0x62076146478535376455276514323210a986754213044b085530cea84206896106e5e1950c8412930454bc32a1098250602a97865421034a0c0370f2ca8624093520ae1e5950c40926a40cd43b2a19081f9308a897654213038c605512eca84206718c06a5da150c840cc12454bb42a0918172242a97685412032e4483809421241110a208c054038807e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x38b00bb1b91ab28992a2a30a1904b43d229900d1d841b6879453012a38883805409241120c20a109407044c02a019007e04c) c2bZ)
 (c2bU 0x2c0caed0a64eac690e8484a6264821530eca6824108e20aa61d94d040a11c40dcc33aa1890423442b9867543102846883530eca86240f0ca0aa61d950c409e1940dcc33a9a0903c3242b98675341027864838094212110c0c10a2094064038807e10a) c2bZ)
 (c2bU 0x560761447653765476533142522310a98765432105cd085750eca68240f1580aea1d94d0805e1b00d44bb2a19083b84829a87653421063a485811421241108a208c061054038207e0aa) (c2bN c2bZ
 (c2bU 0x2bb0b2b212b2ba20919299a0843cd32a18904f4888a87965430129e71038054212090c0c82a4092061054038407e04b) c2bZ))))
 (c2bU 0xe0ca8a0702c8ac0ce490ac46a8e26448621530eca8426036b00aa61d950c8046ce00cd3c32a09180d8a02a9876542301194a89350eca8460232d50a9ee1948d0406328253dc328a1900c0502a7b86514302174a034cf30a486202a512299e6148d04059222533cc2892180a744287a965423101363210f74ca2864025460a1ea59508c40418a834d3c29920808514469a785314200f02852111090c0c2094064058207e208) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe0ca0ae8cc6ca4e48646a8c2864218094112051210c0c20a1094064038207e00b) c2bZ)
 (c2bU 0x7160651483674285787152534324160a976854320182b80370cf2a8462104d112a1da5508c0609220bd434aa19082f014879a6853142064e288f12d4a80642ba4505e5a2950c841948643cb54298a102f20c47869a5403215d6183409241121084c10a209407044c007e12a) c2bZ)
 (c2bU 0x185019c819e11195cd58d49d4c904c84269e19508c4160c484d3c32a1180abf881a9786534210556911530eca64820921212a5e194d080523a40d4c33a9a1082bd448a986753241057688952ed0a82604ae91066a19d49004d5c180cdc33a9a0902a12489b8675210344784838054092110c0c20a4054038407e169) (c2bN c2bZ
 (c2bU 0x38b1b3a8289bb0abb229a109231184bc532a18904ad88187ab6543210958303841421209090c82a209106405041c007e04b) c2bZ))
 (c2bU 0x1c19501856194d9d50d09d1d88c508c542a61d950c8410b60154c3b2a1900a15c01a876953241042908950ed2a8462084e10ade2594d0841092445bc4b2a1908211482b879654320142090312f6ca648206bca1261e99508c40a494153c5b29a108179188a78b65431202bc305411241120c40a088a06821c007e169) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x206a0eaca68cca8c86a428446218034112051410a0c20a409106084c038207e00c) c2bZ)
 (c2bU 0x160627556784363757245423314210a89765431208c1205512eca86205182406e61d94d0482032215cc3b29a081406441b78965431207803056f12ca86204f00606e619d14c8421d8a8544bb2a1908375142a89765432016ea2838094111210c0c20a1094064058807e12a) c2bZ)
 (c2bU 0x23032b993b0b4232b9ba8a99121a08454b3aa1881396901ba687540213720c0352cf0a84602d0d1066da1d50c481bf9444db43aa09903752849b6875412306e25038094051210c0a109406404a038407e0ca) (c2bN c2bZ
 (c2bU 0x3038b233a2b3b2a3a2a8a1911990854c3b29a0094e46019a7684352109d6491821405241111088a108c062054038207e04b) c2bZ)))
 (c2bU 0x3ab138312b2b2c218c942a313989a219084db43aa190093f9909a68754230127b305350eca846204de4426a1d95048c0974814d43b2a098111a901a978654321021d12152f0ca8426037e20aad9e14d08049faa45d33c29218093d542ba86752431026ea11750cea284604b940aea19d450c088d280dcbb429a10810e448b97685241301be885530eca8642026c642e61d94d0840760c45cc3b299208096184ba87652341012a305530cea864203b0542e619d4d08404d8a454c33a91a080961449a86753241012a2858094110c0c2094064058207e2c8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xec0c2c28eeaca8a486864a64218212091110c0c04a0294064052049038407e00c) c2bZ)
 (c2bU 0xcc02e4ea0ae690ac8e4c6a624886421530eca864210b5522a61d95048c217aa1544bb29a090424508a8976531240850a05530eca8204707d406a61d950c84203a2454c33aa109841e44298a765342107b4311314eca62840f6c612a25d950c4819e0a44c533a98a1032614498a6754123072e2858094112211050c0c2094064058207e18a) c2bZ)
 (c2bU 0xc2c10288e82f0aea6e6c6a844a6241512cea68420cea422269d950c4099cc80d44b3a98a10337504a8967540321668a0350f2ca84620cad212e1e5950480d7ea40d43b4aa1908329148a97685413205d6283805421141088c108c064058432007e10a) (c2bN c2bZ
 (c2bU 0x1d889d941951d855d15504c4d08c8261e9950c48269c40bc55b29a100cd218179b684351209922918114412090a0c82a409206045101c007e06b) c2bZ))
 (c2bU 0x18d8055c11c59e15059d594d11484c88c2a61d950c804e82a154c3b2a19081d0541ba8765431204f6a05750eca862049ed406ea19d4d08413aa245d43b2a18901ac442ba876543102358883570eca862409e8c0aae1d950c4093d180d5bc329a1082792889b7a65432103c050536f4ca86402780a06a61d950c841350a84dd3b2a11881761429ba765423012ec283841421211188c089204c034007e1e9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x6062061275744651543245332109a768543120a3e4a1811403241121084c08a208c061054038207e02c) c2bZ)
 (c2bU 0xc26e2e8b0e8ca8c6884a46c6a4214f36ca864211ff806de5a14d08423f600bd4b42a190847da01ba8965341208f8c032411090a0a049108c062054049038207e08b) c2bZ)
 (c2bU 0x1c2841313a430bb1abab0aa1219890544bb2a18903e090298a765432017bf203530cea68420f7940aa619d4d0805ee280d4bc32a189032c4828a769534210650285809441121090c108c062058234007e0ca) (c2bN c2bZ
 (c2bU 0x62412336765754541362351409a8765423019f91038094112050c0c40a9092062058834007e02b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRLLRR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x81c40d95dd51891d5984d510c8842a619d500c4a8328254bc32990a04db282a97685321409f24858034092051210c0c109408a064038207e06b) c2bZ)
 (c2bU 0x7650516503677646357541243432210a976854321081380350ed2a846210091126a19d4d0481a71844d433a989203763029b78654123061a505409221141084c20a409104c038207e0aa) c2bZ)
 (c2bU 0x64186457035766278248745253132410a9876543210573805530eca86402ae7006a619d4d08415342454c33aa1890241842a9867543102483083730eca826408e920ae61d9504c091d240d5c3b2a19082832888b976543120376505172eca862046eca06ae19d50c840fc92445cb3aa18901c62428b96754310238c483409221140c20a108c064038807e1a9) (c2bN (c2bN c2bZ
 (c2bU 0x2b3028bc1ba29ab8a3191a9210854bc329a010d22288a9867453021a444a1809405221141090c02a109208c064038207e04c) c2bZ)
 (c2bU 0x9959d5989a1c511d4514cd0848c2a5e1950c48250440dbc4b2a19084a3481a697854321093a1a1811441221088c20a048c068251034007e06b) c2bZ))
 (c2bU 0x620465672407536453547154332120b78965432103c8921350eca486206089226a19d48d040c69224b543aa11881b515098a675324102b4289885421241108c40a107021c007e0a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x60a20eacee68ca8c28a48644621811405241121082c08a209406104c038807e00c) c2bZ)
 (c2bU 0x610746578434854577365234132210a97865431208b540552f0ca8620516a806e1e594d0482082415c3cb29a081410481b8976543210876621530eca68420e30c0aa61d94d0805c6180dc33caa190839e242b867954320173c4838092111210c0c10a408a054038807e12a) c2bZ)
 (c2bU 0x10604ec2ae8ce6ace8caea248864621530eca86240de640aa61d950c409bcc80dd343aa1890388602ba687543102710c0372cf0a86420d4910ae59e150c805a9220cd343a9a0903852829a68753410270a503809421141090a409206104c038807e10a) (c2bN c2bZ
 (c2bU 0x38b038a1399ab28c321922ab0a11844bd32288194e3881a87964532109c491170f4ca80427385206e59e150c4825aa2454bb42a10984c8442b96785420139388838094112210c0c20a406885403041a007e0cb) c2bZ)))
 (c2bU 0x2e864a6e8ce40ac2b08f30acca428660f14d2a8064228a111e29a55040c850c213c534aa08118a1841ba869543021144891750d2a8026428510aea1a550048c50a20d5bb4aa18108a2248ab76954013214248556ed2a802462849061eda5500c84510a243db4aa08190a114287b69541023142283821441310d08a406201c007e188) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0c20ca6ee8a8ae6aea2648864421730cea80643409412a61d94c410a8ca814d343a29890511290a9768532140a2a4858034092211050c0c109408a064038207e08b) c2bZ)
 (c2bU 0x13b1b1281230a332989aa22909854bc32a1081c2ba01a79865432017a23118112211090c0c20a4098268454007e04a) c2bZ)
 (c2bU 0x18d418d191a105cd5950c55089cc482629d94d048188c8444d3b2a189030e901a8967531240616a05512eca82640c11406a1e595084c181a414c3b52a18902f1148a97685314205d4289809441121084c108c062058234007e0ea) (c2bN c2bZ
 (c2bU 0x2f06c06a4acc4c2a6e4a8e8c28641370ce8a640332f20a6e19d14c80665640dcc3b2a19084bac02b987654320196b802d0f72a86421326209a1ee550c80664440d3c5ca299084c9482a78b94532019909034112410a0c20a108c068254032018807e10b) c2bZ))
 (c2bU 0x3b2baa80b2402b14391b1a2b1a0910a184d3c32a1908266a01a97865423104ae59152f0ca86420950b1229e594d048121144453cb298a1024b2848a79654021347250334ed0a6842083892269da14c9041161224d3b42990a021a242978a65423103ea3210f52ca6824078462261a9d5048c0c00684c3d329a10816b0c8987a65314203481898112091050c0c20a8294064007e1c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc06c02ce8c8aca62a4688a464218054032111210c0c10a2094064048838207e00c) c2bZ)
 (c2bU 0xb930bb10132ba8a91a209a9a03d5c32992084670c49b6a75321408c8185821483205140c08b028c06405102a007e04b) c2bZ)
 (c2bU 0x3ab32ab3c1b280a342a1b98a12091183cc532a19083da888987a65432107b3103512eca86420f20b0a69e195084c1df94145bcb2a1009bb02818a9675421307544a1350eca64280bd490a269d950c481ad064454bb2a09903160c4a89765412306d41858054092210c0c40a8292061034007e14a) (c2bN c2bZ
 (c2bU 0x3039b0abb22bb2c321a8a1912190844d3b29a0904f764487a965431209e8c83530eca862053b9806a61d90d48427522454bc329a0814744419a7865341029464838054212111090c0a2094064051038407e0cb) c2bZ))))
 (c2bU 0x151d815ca1160dd9525a05de09848cd0482a61d9508c408750254c3b2a109810ea02a978654231021910952f0ca8426043220aa5e1950c40884c40d4c3b2a18901054c4a987654321020a9856f12ca8462040d212de2595084c081a415bc4b2a18810fd481b87695423101f488970ed2a842603e910adea1950c840750c453dc32a11880e9184a7b865421301d230570d2ea86420390342de1a550c840430645bc34aa11880850c4b786954213010a1858112210c0c20a4068254007e268) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x233b23983289b3ba28a99129a09053cc322989050c888a78965430219c7103712cea80643441406de9a150c482858a44bdb42289184e2142a79685412309c22838054412090a0c109208c062058834007e0cb) c2bZ)
 (c2bU 0x94191e01d8515cdd08d144d1588c842a5a1d5084c20e30154b3c2a0811c14601a876953412083c891530eca62840c44c12a619d4c8501f01814d343a98a1033c2849a687531240706505809411241121084a209404c038207e0ea) c2bZ)
 (c2bU 0xc4e0c4aa2c0ac64ea86c8682a82460f530ca64208b2a206a61d94d08415830443d4b2a190825a19087a965234104b03098094212110c0a4098468254007e089) (c2bN c2bZ
 (c2bU 0x16064456764763375352412532109a8675431209654038092111210c0c20a0494064049038207e02b) c2bZ))
 (c2bU 0xc40a8ec8f04ca86ceb30c2e2a68642414ed12a824608e210a9da25508c051b420d44bb2a1098235502a876954321046689170d2ea842608b910ae1a5d50c40914a20d4bb429a108193248a96785324102d848952ed0a842605ac90a99e614d0840f4064533cc2992081560c4a67985421302aa185809421211140c409207022c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x21074656376654654312543210b9786453210a368a18052211110c0c08a1094064052048238407e02c) c2bZ)
 (c2bU 0x6170562067557843675434325132410a89675243018bb091530cea26805096112e25d95040ca2e2484dc3b2a1810bec290ab87653420189a511530eca46208ec8a066e19d50c0862412855c33a9a100bee248a9867523104778483803405221140c08a108c064038407e12a) c2bZ)
 (c2bU 0x11d981d44115d590dcd5d8c49508c842a25d950c481cb428454b3a9a010b78848a9876523041762c05730cea68420c1d122e61d94c104971a225c4bb2980a139d4428a79652104375c505803409205140a409206104c038207e0ea) (c2bN c2bZ
 (c2bU 0x6501637465765765334125422130b8a765342109e0a03811441221108c209048c061058234007e02b) c2bZ)))
 (c2bU 0xaec6c04b0ca70ac904a28ce24886246152cf0a468205ae812a1da544d080ba422543b4a81a1096f841b76985341202d29116cf12a862405cd142dda294d0084b8a20db43d2a0918166150b687a5312402ba285805241120c40a087024901c007e109) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc02c0acaeac8ca8a28648644621803421241105090c10a209406084c038207e00c) c2bZ)
 (c2bU 0x4eca0a8c08a4e86ca882ca42664174f0ca862410dca422da9d50c409af140cbd3429a10843714887a6b5341026bc283841489221110c10b048a06401c007e08a) c2bZ)
 (c2bU 0x38329830ab193bb12bba98922192a085cc33aa190834ec02b986754320169b802f530ca86240b7620aea59d4d0841a63015d4b3a9a100b4b6017b9685341206944854112210c0a1094088864052038207e0ca) (c2bN c2bZ
 (c2bU 0xc0c68e8cce2aea88e62486aa46241512eca84603361412a5da1508c0668a224bd43299200cbe18498a765421038e83038034092051210c0c2094064058429007e08b) c2bZ))
 (c2bU 0xcaad082e06ae8ceb0e6cb0884264624150f2ca82460a7b00aa1e59508c054ee00d3c4b29a108297488a879654123052690550f2ca82406a3d2069e1a54d084148a2453c34aa1188214444a876954213041c88512d4ea864209d8a2225e995084c0d994143cd32a118826e190869a75412303443054412111090a0c20a406821c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x402c0caa868cc6462ca884a6421803405241121090c08a108c062054038807e00c) c2bZ)
 (c2bU 0x1d840dc559151855d5914c8984c902a1ed950c0864624454b3c2a1018c79442a69785420138f8883809441221090c20a406885023041c007e06b) c2bZ)
 (c2bU 0x18c15d889da1455d1d0d855090cc4826299d4d0841efc2454c3b2a1900b0f841a89765432017dca03730cea86420ded122e619d50084d97a20cbd432a11883e418489b765431027c2303809441205120c209406105842c007e0ea) (c2bN c2bZ
 (c2bU 0x18195918e055dd1595c550c8c90842a25d95048c27f281544bb29a0904ce188a78965423109403094f12ca842612dc60a9e1a514c842718a8544b3a9a108496148a78695324108d8289809421203141084c109208c064058207e0eb) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRLLR : E19B.Tree :=
  c2bN c2bTRLLRL (c2bU 0x5638548620675403765834746732143120a76895310420d50854ed12a620481aa106d9e614c0508352415b3cc29809206a481b98675423100b4621730cea62480154c0ae619d4c48102a980c4b3d2a190803a2508967a54213005a48512cf4a842060b49069e2d950c8401d0c853c5b2990a002d182a78b653210405a303821511240c40a881c007e1a7) c2bTRLLRR

set_option maxRecDepth 100000 in
private def c2bTRLL : E19B.Tree :=
  c2bN c2bTRLLL (c2bU 0xca8e30a8ce0250a0ca712628c84ca4662481530eca864200ef022a61d9508c401de0254c3b2a109803bc02a9876543102075511530eca826040eaa12a61d95040c81d541544b3aa1081839a819a876543210071411350eca846200e28126a1d95084c01c5014d43b2a1081837a019a78654321006d11134f0ca846200da21269e195084c01b4414d3c32a1081835881b8a76540321068591714eca860420d0b12e29d950c8041a1613dcc32a19080332887b986542310066508f730ca842600cca09ee61950840c19140bdc34aa19080312487b869542310062488f70d2a842600c490aa2e5950c840180c4545cb2a1188030184a8b96542130060304f2d508a64200bc3422de5950c8400e86445bcb2a118801d0c48b79654213003a1852210c0c20a8294064007e407) c2bTRLLR

set_option maxRecDepth 100000 in
private def c2bTRLRLL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe0ac0ce268ceca6ea82a684846421809421211141084c109208c064038207e00b) c2bZ)
 (c2bU 0x21b3b03a1123992a3290ab29a1884dc3b2a10983e7302ab7865412307ce505885409241120c10a209404c038207e04a) c2bZ)
 (c2bU 0x1c09598859590dc9d514dcc511448c2a61d9508c415750254c3b2a10982aea02a987654210355b403530eca84620966212a61d95084c12cc4153dc32a11881d0184a7b865421303a03058112210c0c20a4098269054007e0e9) (c2bN (c2bN c2bZ
 (c2bU 0x2e0c8eacaad0e86c684a26844218094212031110c0c10a049408a064038807e00c) c2bZ)
 (c2bU 0xca10886e2e6ac8ec62864c4aa421350eca8206526280ae5e19508c424b24255c33a9a100c82248ab867531240910485811241121088c02a048c062054038207e08b) c2bZ))
 (c2bU 0x5cd9c05895cd951d895e1514910c48c2a59e150c480d1d0154b3c2a18811a3a019867a54312035108530cf4a862046a2106ddaa14d0840c82445bb4c2a1890187482b769854310230e9036ed14a8624067110adda2950c408ce220db43d2a0990176142b687a5413022ec283809241120c40a207084901c007e169) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xee6cca0a2c8cc682684a8a442618214112031050c0c4090889062058234007e00c) c2bZ)
 (c2bU 0x3283a0b232b9bb2a2bb198a129118854c3b2a18903a8842ba8765431208a0c05750eca86403139806a25d94d0841daa41454b3a9a10843c2488b967543120698485821409241110a108c062054038207e0ca) c2bZ)
 (c2bU 0x18105c1d45c594d99d194cd488d10842e619d4c9041b7e025cc33aa0901b6ec0178a965321406d3104f512ca84206b52206ae1d9500c49b6b00bdc3529892035f2427b8695412035b44834112210c0a049408a064050839007e0ea) (c2bN c2bZ
 (c2bU 0xe4c0ce0c2ae8e48ac626a88a446216f12ca86025345222e1e5950804e49a40d5bb429a010cbb248ab76853204197e4858052111210c0c08a408a060254038807e08b) c2bZ)))
 (c2bU 0x3830aa84321229b94123c2b3b1199209b0854c3b2a0918123c02a987654230124580334f0ca8426048e80a69e1950c80491500d3dc32921880fe508a7b8651342017aa056ed12a684202c912299e6148d0407a2225bb44a918a00a74427a8b65234101fc508f516ca286402f4a09aa5e1490c407a1243dc34a992080b22447b86952134014e4852091110c0c2094064038207e1c8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x66074105746547845751423233210a9867543102a2ac0352ed08a6421439142a259d4d040a5e220cd3c321a90850c2888a97654310296e503805409241121090a109406204c038407e0ab) c2bZ)
 (c2bU 0x610133837562178454675423246150a879654321084711150f2ca8620508a206e5e19508c420ea225cb43aa1180c05441b87965342107c831172f0ca86204ee4606a1e594d0841a6864543cb298a1038e0c4a879654032163c1838054212090c0c10a4092068454007e12a) c2bZ)
 (c2bU 0x3203ab41304398ba2aba13298a91a1908453cb2920982cb64889a76512340598c88f134ca26480b29906a61d9490c416030454c3b2992082c1604a987653210457ec0350f2ca64820ac5212a1e5948c41132a40d4bb429a10829c448a976853241046c88952f0ca6240888d1062a5d9508c4133988454bb29a1082b23088a9765123044cc60334cf0a86420894942699e14d08411b9244d33c29920829d2449a8765321044484838214052091110c0a4054038407e249) (c2bN c2bZ
 (c2bU 0xe2cc4ea0a308ca308ea846268c640f134ca680432e62061ea594d040a5c0c0cc53b29a0904b514886b795430128c42838114212090c0c88a2094064051018407e08b) c2bZ))
 (c2bU 0x737065306156257374286574241541320ab78654231049cc0556f0ca84602935806e9da14d0841102245d433aa190821a442ab79653241049850956f2ca8264092ca0aade59508c0525140c3dcb29a1081c218887b965423104043090f52ca862406f460ae9a5d4d0840b38645d34ba992081790c4ba6975412302bc185809411283140a409206204c007e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0e2caa8cecae48a428686c6241803405221141090c209088c064058231007e00c) c2bZ)
 (c2bU 0x2e0accb0e6c4e84ac6e884a6264821530cea64821182112a619d508c0611420dcc3b29a108427488b8976543201840903730eca84621138a126e1d9504c09dd940dcc33aa11883e52449b867541302784483805411221140c20a088c064038407e10a) c2bZ)
 (c2bU 0x339280bb3102339b2ba9a1a8a2118904c53b2a1890397848b897653142078aa09714eca84602f114069e2594c9041e0a4244dbb2992083a114498b765321405c8285805409221140c208c064058231007e0ca) (c2bN c2bZ
 (c2bU 0xe2ea60caacc8a8c64c86a2844621350eca684033c6222ea19d4d040a742245cc33a99082477441ab8765314209ba4898054032210c0c20a4090861054038407e08b) c2bZ))))
 (c2bU 0x6537786154056258246546843741232130a8976542310193809512eca8426032700aa25d950c40864600d43b4aa11880ae844a876954213015d085316eca8642031d42262dd9508c40632824c5bb2a10980c650298b7654210318aa0330f6ca8462031121261ed95084c062241454bb29a1080a03088a976543210118609152eca86240230c09a6e1d4d0840430a44c5bb2a118807914498b765421300f2285441221110c208c058234007e228) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xcae4e02ca6eca8e4c626a488c64218054112211090c0c20a1094064038207e00b) c2bZ)
 (c2bU 0xc0cae2ec6a90ae88ca86e8264a64421530eca64821025812a61d94c850200b01544bb29a090405508a897653142081ea0952d0ea84260d98a4229e594c0905bc141453b4a992083a22448a76953214061e4858034112051090c09408a064038207e10a) c2bZ)
 (c2bU 0x617012667581365474556325324432109a876543120581405350eca86204b02806a25d95084c126a81544bb2a1081a4d501a97865342105308914ed30a8624086d10a9da6150c4090da20cd3c329a1082a62889a78654213048250534f0ca84206904a066a19d4d0841179244d3b42a10982102429a7685421034204838092111210c0c2094064038807e1a9) (c2bN (c2bN c2bZ
 (c2bU 0x8eceaa48c426caac86864218094052111410a0c02a209108c064052049038207e00e) c2bZ)
 (c2bU 0x80761356547667435652134423120a8976532410952a09512eca8426129d40aa5da14c900641a2254bb42a10984a244297a865321409463058034052211090c0c2094064058229007e0ab) c2bZ))
 (c2bU 0x270684356702746457456145323120a879654231040c90934f0ca680427a8921e9a2550c840ad1224c533a9a01099514898a675432102dc289885441221110c20a407021c007e0a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x601667584765657543122431320a6798534012a341918054032111210c0c10a408a068454030807e02c) c2bZ)
 (c2bU 0x4e0c2accb06e8e6a8ce4a628846421530eca86421156122a61d950c805fe420dcc3b2a1180c5e501b879653421088c3114f12ca82604ed0606a619d14c8421c8a85c4bb2a189037f148b89765402316e2283805421209140c109208c064058407e10a) c2bZ)
 (c2bU 0x215815ca195c519589d1944d090c84c2a619d50c481ca480d44bb29892038d502a8976540132708a0370f2ca68240c0d222e5e195084c1b6241543b4a98a1034a1448976a54123068c2858094051210c0c408a061058234007e0ea) (c2bN c2bZ
 (c2bU 0x76406758485761575415232313420978a64532109d710530f4ca864033aa206a1ed914c48273241543db2298814e2481a687954321093a8858114412090a0c20a406825103201c007e0ab) c2bZ)))
 (c2bU 0x861d81e04994194ddd950d20d15084c2a61d950c084a1cc254c3b2a1900943982a9876543210287303530eca468204f2412a61d948c5009e48154c3b29188213c9019a78653241027910934f0ca642804f220a69e194c84109e440dd3b42a1908142604ba768543120284c0574ed0a862045098061ea594c9040688c243d4b2990a00d118287a965321041a23038214110c0a409906a054007e1e8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x2c4ec4e22cc4864a26aa88618094053030c0c82a409206105402a019007e00c) c2bZ)
 (c2bU 0x6753657026414573561234452130a978654132085f121530eca806250ba206a25d9508c41f90c844d3b29a0903c818889a765321407a03058054112090c0c20a4098868254007e0aa) c2bZ)
 (c2bU 0x6187558013764784563562344135220a987654321065d505712eca68402cb6a062e5d94d08419650145cbb29a100b2ba01978a65432106551052f14ca86402ca62066ea194d0481941414dd4329a081327281896a75431205ce1858092210c0c10a829406404a031007e12a) (c2bN c2bZ
 (c2bU 0x52626573075443641633154220a79684532109961a1811485221140c20b028c064050829007e02b) c2bZ))
 (c2bU 0x503760526846817872953765142433210a96875432104e540952d0ea862409ca80aa5a1d14c40938d00d43cb22990826e884a87964531204dd105750eca846209c9812ea1d95084c1393015cc33aa1881271601b89765432104dca09712eca862409b940a61dad50c841361244c3b5aa118826b2449876b5421304d64858112210c09408a064052038207e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x3041047657347455146262332109a768543102a3c4a1811405241121082c08a208c061054038807e02c) c2bZ)
 (c2bU 0x65036615756743654142342532109a8675431208ef4038112411090a0c20a049406104c038207e02b) c2bZ)
 (c2bU 0xeaacea0ca8a6ceec682648864241570ec8a6402eb05422e59d4c90057b8a25d343a9a10835e0c8ba7865423106c8189885421211140c08a409207024c007e08a) (c2bN c2bZ
 (c2bU 0x1c8184d1d89d95d59144d10c94842a25d94d080647420dd43b2a18814fb601b987653421091e483805411221140a109088c064052038407e06b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRLRLR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20650671546752373414365342210a9867540132a0aa0552d0ea84603368a12a5a1d50804e58140d4bb42992084f8244a96785420139304838034052091210c0c109408a064039007e0ab) c2bZ)
 (c2bU 0x1d8c1854de19519d4cd15d49050c8482a5da14d048203e0154b3c29a100c06c01b867954321080088570cf2a86402ff5105e61a914c841d20a83cc3529a1082d51427968a543210628185421209141090c10a409207024c007e0ea) c2bZ)
 (c2bU 0x476256717065482534787361353422109a876543201407885350eca8642080f106a5e1950c8415b60154bc32a1900ab6c01a978654231044f08552f0ca8460289e106e5e1950c84117a245cc3b2a190822a442b9876543201454883570eca862407d8c0aae1d950c408fb180d5bc32a18901f0282ab7865431023e0503411221140c08a409204c038807e1a9) (c2bN (c2bN c2bZ
 (c2bU 0x280b032a3b9a3ab18b12212990854c33aa18905224509a876534102a44511803405241121090c08a109406204c038807e04c) c2bZ)
 (c2bU 0xd901d951d9459d8d05508c848d41e62994d048251440d3c5b29a0094a1481b687954312093a8a1811421241088c40a046825103201c007e06b) c2bZ))
 (c2bU 0x2830bab038b2b3c20ab19aba11a21891054bc329a1081d1950b9786534210397283350eca8246070e4422a5d95004c8df480cd43b2a09181878509a876531240343085350eca6428057e1066e1d94850c0ed98245cbb2882191d9301ab7865124303c050916f2ca20684750a066e19d504c80a88a84d433a98a101ab1448b976520134290283809411140c20a409904c030407e1c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x2c06c8cc6aec8aa486284a64218032051110c0c08a2094064052049038207e00c) c2bZ)
 (c2bU 0x19018560ddd1591d5920d48c508c48299e614c90422ac4253b4c2a098140f881b67895431028b088372ed0a82641108912e5da1504c81ce920d34bc2a1188439150b6879542310712283805421241090c40a089207041c007e0ea) c2bZ)
 (c2bU 0x26640e480ca24ca28cca4828a66172ed4a68042bd890ae5da94d00497b120c3cd329a010af6182879a65340125ec303811441289120d08a408a06101c007e08a) (c2bN c2bZ
 (c2bU 0x66052757071574245613452432130a89765324109c0a094f2d0a68241259122a1da54c90426a22243d4b2992084bc18487a965421309803058054092031410a0c409206105822c007e0ab) c2bZ)))
 (c2bU 0x8ec204f0e904102a2ca8ae4c6a428661314cea860423c21426299d4d00844bc214c533a9a009097841ba8765430211e0921750eca6804225d20aea1d94d00484ba40d5cbb29a0108f0288ab97654302112e505572eca8602425ca0626d9d4d0084780a444db3aa181089714289b6754301212e283811441308c88a406201c007e188) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x15d9419d08c9590dd4d89050c9442a61d950c40a8ce00d4bc329a10850d288a9867453210a1a4a14052111210c0c08a2094089064038207e06b) c2bZ)
 (c2bU 0x11d9095818d058d518494cd4850269e19504c0a14d00cbd432a11883e6190879a65341207963118112051090c0c20a4098268854007e06a) c2bZ)
 (c2bU 0xc44151d6121d59d91d8d9094c884c2a619d50c80587480dc4bb298a1030c504a9867540231610a0372f0ca86420bd1222a1e59508c0576a40c53b4aa09902fe144a97685403215f02838054411090a0c208c061058434007e0ea) (c2bN c2bZ
 (c2bU 0x76104167387561537632455214320a879653410297e91150f2ca6280530d212a25d94d080631224544bb299200c7c444a69785421038de8838054112090c0c20a406845403021a007e0ab) c2bZ))
 (c2bU 0x1589d8d89418911c59d4c4d11484c2a61d94850c13250154c3b291a08260884a98765134204ab105530eca2680497e206e29d9490c40e80c45bd432992009fa184b7a865214303923058112210c0c08a409a068254007e0e9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x775664650516742153462431320986a7453021a381a18054112211030c0c20a4089068254030807e02c) c2bZ)
 (c2bU 0xec208e246ea4ca2e6c648aac2864112f4ca620851b220aa1e594d040a352445cc3b29a010c65448b69785310248c68838094112210c0c04a406885403021a007e08b) c2bZ)
 (c2bU 0x5980dc559951c5614d9d4d090848c29e6194d0481eb4444d43b2a18813ce4c498a7653401279298572f0ca46820edd212de61948c501dca415cc3b2a0990356450b89765234105da889730eca46280b5910aa25d94108c5aa064544bb280a192d40c4a89765013425d61858034092050c0c40a1068252034007e16a) (c2bN c2bZ
 (c2bU 0x262774615626454153531234089a765342019ed1038094112210c0c40a1098468852034007e02b) c2bZ))))
 (c2bU 0x1459c0d20091e19891d4d91d48d054c426a19d50c08483d044d433aa0190907a049a86754102320d403730eca864203bd222e61d9508c4077a4245d3b2a19009053088ba7654230120a609174eca84260410c0a2e5d950c0846614445cbb2a01908cc2847ba865410321a4505885221140c20a404c038207e168) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x5d8186155d5e519d2150c890c4c829e1a550c4828742153c34aa188150e841b8769453120a1c88570ed28a62054391069e1a54d08428386454c33aa18904b50c2a986754310296a183809421211140c10a409207084c02a007e0eb) c2bZ)
 (c2bU 0xb9028b2a93b3a31c31ca321a9a109054b3c29a10841d848a967854310283308372ed0a64821075112e5da1504c0a0ca20dc4b3a9a10832b148a89675423105e8289730cea86204bb4506e1a5d50c8417a0645434ba9920832b0c4a96875413025da183805409221140c10a409207044c007e14a) c2bZ)
 (c2bU 0xeac0aec4c0ae2e8aac68c64e264886421530eca82640b0620aa61d9504c0960c40dcbc32a109824f482b978654210349e90372ed0a84260ad510ae5da150840d5aa20cd43b2992082c83049a867541320588605350cea82604b10c066e19d4c9041291224dbb42a09902482429b7685413024904838094112210c0c20a4054039007e189) (c2bN c2bZ
 (c2bU 0x18419119d611cd9d4cd490494c842a619d4c409258d00dcc33aa1810caf448a98765310249585038092211110c0c04a029406404a038807e06b) c2bZ))
 (c2bU 0xc2e4ac2ecb2c680ae50e2688a6648241530eca8642081b10aa61d950c84102e20d4bc32a1908235c02a978654320146980352f0ca864208c6122a61d950c8411642154c3b2a1900a28841b987654231046288972f0ca846208b110ae5e19508c0514220dd43b2a190814e148ba8675423102c8289750eca8264053450a69a1d50c840b20644d3c32a118814e0c49a78654312029a185409241120c10a209407024c007e209) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xa40eac284ceca82c86864a64218212051090c0c02a1094064052049038207e00c) c2bZ)
 (c2bU 0x149c1958205495d50cdd1850d8d08842a5da144c10a29c215cb3c2a01893fe450b96785304128ae889750eca24681120c0aae1d9404c91e2180cdbc3290218c4c2849a786510234784503803421209140c10a409044c039007e0ea) c2bZ)
 (c2bU 0x1862051725607255615243314430ba876543210756621174eca84602d5cc065dae950c841b1864433d5aa11883630c4976ba543201632183841485211120c08b048a05402c007e0aa) (c2bN c2bZ
 (c2bU 0xc60c2ae8caeeaa6eca8246844261530eca826412f2112a1e594c490269c214bd432a18814e1150b7986541230910285803441211120c209048c060858234007e08b) c2bZ)))
 (c2bU 0xc1bb2ac3a0b023b432a31ba1291899054bc32a118815ab02a86975432012b3603350cea8624056280a6a19d50c804abd00cc53b29a10815690898a765432102ab205314eca864025524066ad9d508c40a99824d5b3aa19081523029ab675432012a260334ed6a8462054091269dad50c840a7921435d3aa190814e18886ba754231029a3058411090a0c10a209825402c007e1c9) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xcec2086cc6acea8a2486864a4218034112051210c0a4091088862054038207e00c) c2bZ)
 (c2bU 0xe0ca80c86ec2aecea886e2644a86421172eca8624110e80a2e5d950c40a21500d3cb429a10843384897a685431206b5085572cea6824110d80aae59d4d040a21300dbcc32a1908433490b7a865341206b4905809221140a108c06405104a038207e10a) c2bZ)
 (c2bU 0x350572875165636457421426432310ab678531240680c0556cf0a80624cf9806e59e150c8419c2244d343a98a1031d2848b796532140666505809421141084a409206104c038207e0aa) (c2bN c2bZ
 (c2bU 0x6506241677365773213425342510ba8675342109b2c03805421241108a209408906104c038207e02b) c2bZ))
 (c2bU 0x3830a832a3aa333a9a3941a11219908a85c4bb2a1188295c02b89765423015298034f0d2a82640a4e10a9e1a5508c0549420dbc4b2a1908291488b789654312043e90556ed2a864209ac94261dad504c80cd1215bc352a1908274148b697a54213035a285411241120c40a208887021c007e149) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xccecae4c88ca82a4646a86218114052091210c0c88a2094064051038207e00c) c2bZ)
 (c2bU 0x185c04d51955d205cd94d0989048c2a5e194d080645c40dbc4b29a081489481b68795432018f81838054212110c0c40a088a068451034007e06b) c2bZ)
 (c2bU 0x1a1aa03ab3138ab22b30a910a19845cbb2a1081bf2301ab7965412307e4505821409241182c10a849404c032007e04a) (c2bN c2bZ
 (c2bU 0xc2e4e0c8ac68a6a4c6a4828c642156f0ca80625384a4269e194c49024a1415d3b42a18904b6248ba76854023197a4854032211110c0c08a049408a064038207e08b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRLRL : E19B.Tree :=
  c2bN c2bTRLRLL (c2bU 0x8e2c0ac4b0802d06a48ce712cae64a28612d0f4a8064219a1125a1e94c4108314214b43d298812062841b678a5430210cc8916cf14a6028418910ad9e294c049031220d4c3b2a19080651d0a98765432100c2385530eca86402184706de619508c402c0c85bcc3298920053182b79865312040a63030d4f2a820640d05421a9e5500c84130a24353caa081902514286a7954102304a2836cf52a802640d0342d9ea550c084130645b3d4aa00990250c2b67a954012304a183821611140d08a404c007e287) c2bTRLRLR

set_option maxRecDepth 100000 in
private def c2bTRLRRL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc02ac0ea648ee648ca42a8686c421809421211141084c10a409204c038207e00b) c2bZ)
 (c2bU 0x175176603715476357645243432210b96785034127f2889350cea28046d24c226a19d4840d1b8980c534ba88211b9d2848a697510234610503405209141082c20a409104c038407e0aa) c2bZ)
 (c2bU 0x1581d895d51961c4d4dd0a18508cd0842a61d950c84159d0154bc32a1180a58542a8976542130558a05512eca86204a85406de5a150c8414ca2453b4c2a189029544297a865324105043094f12ca824609f860a6299d50c841390a84c533a9920819e14498a6754213033a2858092111210c0c2094064058207e169) (c2bN (c2bN c2bZ
 (c2bU 0x19d8819451d91c945094d4d0c842e61d950c04a91300cd3b42a19085202489a876543210a384838094052111210c0a409108a062054038407e06c) c2bZ)
 (c2bU 0x10c1451e14d99d159d854908c8c429e2594d048242c40dcc33a9a010c9b6019b8675340129184838094212110c0a4092089060454038807e06b) c2bZ))
 (c2bU 0xcb06eca80eca0ae30a8ee6c8824462641134eca84620722412629d9504c80e3c814c53b2a11809c69019a867542310361089350cea8264052e10a2e5d94d0840e29844dd3b2a19081c43029ba76543201386603370cea684206949226e19d50c480b11215cbd32992081c2184a97b654123037a305841421110c08a209825402c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xca0a6c2c68aa8c284684ca64218112051090c0c02a2094064052049038207e00c) c2bZ)
 (c2bU 0x388bb13392012b38a29229a9a0984dc3b21a881436148ab9675432016c6289572cea86042d8c50aade1914c40a1b06845b4ba9a100b630c48b6975340216c6185883421241110c10a209407024c007e0ca) c2bZ)
 (c2bU 0x2cc404e80c2ee4a8c26a4828a66172ed4a64820d8c912e5da950c4096c120c3cd3299208363184879a65431025b0303809441285120d04a408a06101c007e08a) (c2bN c2bZ
 (c2bU 0x1cc41881591cc959d15590850c8c42a619d50c0866fd00dbc4b2a189046b481ab7685430219684838092211110c0c20a4089060454038807e06b) c2bZ)))
 (c2bU 0x23b083193c2b239b4aba9b49242918a10854c3b2a1188132a04a9876542130265405530eca842064ca806a5e19508c409244254bc32a1098124882a9786542103249103730eca84620321212e61d95084c0642415cc3b2a10818c8481b976854231026088972ed0a842604c110ae5da150840c98220cd433aa11881183049a867542130230605350cea84206460c06e5da1508c405d9225cbb42a10980bb242b97685421031764838112210c0c20a4054039007e248) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x16735065455622634243516423109a786543120a2d11152f0ca842613c620ae619d4d004a8a22455c33aa1188511250ab87654231098c4898094032210c0c04a4092061054038207e0ab) c2bZ)
 (c2bU 0x165467063756256387242543132410a9876534120851805530eca6840309f006a25d94d04820122145bcb29a0903ba2829b8675341206424854212091110c0c10a2094064038207e0aa) c2bZ)
 (c2bU 0x2ec40ae2ca404ac2caa468826681174eca48620b60c226ad9d44d0816c1824bb5d2a10982d80d0867ab5312405b0185841483221108c04b028905402c007e08a) (c2bN c2bZ
 (c2bU 0x6507246517664576213245432130a89675341209852038054211090c0c40a2089061058234007e02b) c2bZ))
 (c2bU 0x407511766520735463754623325410a97865420314b780552f0ca8402696b0066a1d950c8052cd024d43b2a1081a58a0178ab65430123983032211110c0c20a8894064058407e0a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x506547157876657163424232310a9867534210a3a4918054032111090c0a409108a062054038207e02c) c2bZ)
 (c2bU 0xc0ce2ac40c6aca8e866842a8426152f0ca648210b18126a1d948c5021630154c3b29908242a60187a9652301485c3038114212051090c0a409a069054007e08a) c2bZ)
 (c2bU 0x8cecc0ea8a2ec48c8a624a482661374eca84620f44c122e9d9508c05e8180d5bcb2992083cc2849b7a6542310790505809411285140c20a409824c032007e08a) (c2bN c2bZ
 (c2bU 0x26166427625465514323453109a7865341029ed1038114212090c0c82a2094064051038407e02b) c2bZ))))
 (c2bU 0xae2ca4046e02c8ae48cce26846268a1530eca8624038300aa61d950c40870600d5cb42a18108a3250ab86953204112e485570d2a6402825c905e6e194d0084518c43c5cb29182089718278b9652301412e3032f750a8642021c341ade294d0840438643c5cb2a109807a0c278b965421030f4183411289140d08a208c064007e188) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x67162064565373434125524310a98765421039e63038094112211050c0c20a9094064058807e02b) c2bZ)
 (c2bU 0x1c58185514d91d49da1c4894d0c90582a5da150c4820ce00dc33caa1188417444b8679543210824882f50d2a86420bc4521e69a14c5081940a23cb452a190832a0c8796a85314205e6189409241121084c10a209407024c007e0ea) c2bZ)
 (c2bU 0xad004ace0c2eaae8e68d0ea626488642134f0ca82640b0a242a5e194d08415624454c3b299208249484a986753421057c891530cea64820af11126e1d94c8501629814dc33a920982ac2489a8675321404a24858054092110c0c20a4054038207e109) (c2bN c2bZ
 (c2bU 0x1b33aa3b2ac0a39bb0aa1192091854bc32a19084ab881b789654312095c903805441221090c10a088c068252034007e04b) c2bZ))
 (c2bU 0xc2cb02e8e6ca0a8e29068ec84a6462414cf30a8420688f0069e2594d04810ba44543cb299208210484a78965320144189034f0d2a684208791229e1a54c841104a20c4bd329a1081ac288897a65324102a850914f2ca84206528a061a69d508c40be8c843cd3299208187184879a65410232be303441211105088c20a406841c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x28068cb068e8caca4624a864218032111050c0c08a2094064052049038207e00c) c2bZ)
 (c2bU 0x670560567347572372642453134210a98765431208c3211730cea8462116d11269e194c4902281415cb43a29908440250ab6785321407264858054091210c0c10a2094064038207e0aa) c2bZ)
 (c2bU 0xc2c02e8b08e30aa8eaeca846644261530cea86402e72406e61d9504c81cf28254c33aa0190b9d501a97865342106c291152f0ca64820dad212a5e1950c8058ba40d43b4a28990398150a9768540321682283805441121088c208c061058434007e10a) (c2bN c2bZ
 (c2bU 0x299b3ab28321229120b0a291983dd4c229900ccb0c8b76985423019961898094413050a0c82a209406105202c007e04b) c2bZ)))
 (c2bU 0x56845640762565845837197623312412308a79654213028b104f512ca846025122066a1d9490c40873044d43b2899200df6029a876523410274591350eca468204e4b126a1d948d0409c161453cb2921881252888a79653241024e50914f2ca6248048ca0a29e594c48108b140c54b3a921880b82488a9675234101f4489350cea642802c090a1ea59508c406d8c843d4b291a0810a18487a965132401b03052ed50a846202b83421daa5490c407c06443b54a91a080b60c4876a951234015a1858094212110c0a8294064007e2a8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xeecaca02cac8a8e268a484642618214052031110c0c4090889062058234007e00c) c2bZ)
 (c2bU 0x1c380a98439930aa931ab92a0b221905c533aa190843c504b8a67543120878a05714cea862050ed406e9da150c841d22225d3b42a18903a44428ba76453210878609174ec8a62410f0c0a2e9d914c40a1d980d5bc32299083a4284ab786453120748505841421211182c109204c03402a007e14a) c2bZ)
 (c2bU 0x39281b3c12438b3b2ab18a9a2118904c533aa190833c90298a67543201675203530cea68420ccd40aa619d4d080598280dc3b4a9a0902ee442a87965342105f2305821411141088c409106205822c007e0ca) (c2bN c2bZ
 (c2bU 0x189d5959c9a0515d14514cd0848c2a25d950c84268c40dc4bb29a1084d4481a69785342109741918054412110a0c10a208c068250834007e06b) c2bZ))
 (c2bU 0x8674370635650541637654371254231209a876542310399285314eca82640a2240a629d9508c0543c80d4c3b2a118826e850a98765413202fd085712eca68420a09422e69d950c4813f2815cd3b2a1900a7a501b87965432104f891170f4ca8642076120ae259d50c8413a0a45cc3b2a11881af144b987654312035a285809411140c208c064058232007e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc08cce26ccae8a62a8646a448218114212031050c0c08a4092061054038807e00c) c2bZ)
 (c2bU 0x3a30339a33a330aba28a91928a1903c4d329a010c85881a87965432019009038214112090c0c04a4068254032019007e04b) c2bZ)
 (c2bU 0xc40ce2acea84d06ea8e662a8846421530cea86240cea10aa619d50c4099d420d4c3b2a18903e5602a98765431027cac03530eca68240f9120aa61d94d0409f2240c5cbb29a0903062428b97653410260c483809421211140a208c064051038807e10a) (c2bN c2bZ
 (c2bU 0xc4e0260acaca488e6aa28684c6421530cea680433e6122a61d95080c64dc215cc33a9a0094db448b9876532014964883809403241120c04a209406104c038807e08b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRLRRR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x40ac0a2ce4e868aec626ac88644218054092211110c0c10a408a054038207e00b) c2bZ)
 (c2bU 0x19411920d995cd45e1914490d48c482a1e594c50820644253b4c2a1188408881b87965432106e851152d0ea84620d30a12e1e595048c18e94153c4b2a189030b188a78965421305c4305805421241090c40a089206821c007e0ea) c2bZ)
 (c2bU 0x3038aa2bc283a33a3329c1b299209910855bc32a11881cec42a9876542310579805530eca84602aef006a61d9508c410942254bc32a118820d842b978654321052e89172f0ca8642086110aae5d950c480ed18155bc32a1908282288ab7965431203b8505421211140c08a409204c038207e149) (c2bN (c2bN c2bZ
 (c2bU 0xe026caeca6aca26488c4486218054092111210c0a209408826405104a038407e00d) c2bZ)
 (c2bU 0x9c1c5195d5d499d95450cd088c42a25d94c481248440dcc33aa18814a66089b768540312900489805421241090a209088c060254038407e06b) c2bZ))
 (c2bU 0x20ec6500f028a90ecc72c48e84aa6264152f0ca846207ee522e5e19508c40fd4a15cbc32a11809fa94189a765342103f3211314eca862407e240a629d950c408fc480cd43b2a19081e78489a8765431202af085350eca8620455e1062e5d95084c0fb18145cbb2a10819f63019b7865421303de50536f0ca842067bca062e9d950c840c70a445d3b2a11881651428ba765423012ca283841409120c10a209884c034007e209) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x3b08099ba330aa2a29192b0a1905434ba29180d1a884b6897543201a349118034212110c0c08a408a068254032018407e04c) c2bZ)
 (c2bU 0x32833a0343a0a9bba2b3989a129190854b3c2a1188459604a96785421038aec0350cf2a64821149112a1da550840dfc220cd433a9a1083a73089a867542310888609512eca84206e88c0669a1d50c8421e94854bc32a1908395288a87965412037285038114052411090a0a209404c038407e14a) c2bZ)
 (c2bU 0x3b03ab2309bab13a9b228aa19921084d433aa19083819088a9675432016ef203730cea80624e41806e59e150c841a2a20cdbc3298a1038c2849b7865402137125038094051410a0a409106204c038407e0ca) (c2bN c2bZ
 (c2bU 0x60716476645754784554132322130a89765324109caa094f2d0a6824133d122a1da54c904269a22543b4a990a04a244287a965431209c63218034412051090a0c209406105822c007e0ab) c2bZ)))
 (c2bU 0x33a1041aab932338b92a1b389aa1098454bb29218813c9048a976524031277205152eca480264ee406a1e594c81049d441543cb29900a13a881a87965430211a890550f2ca860243512062a5d94d008482184454bb2920188cd3028a97652401319a6038114210c0c40aa058834007e148) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1818d1c19d449591cc8490d5490c42a259d4c09068c2215c4bb2a0109cfe441a79865423019da309314eca6408345c60a6299d50c40a880a84c533a99200cd614498a675320419b42858094052031210c0c20a1094064059007e0eb) c2bZ)
 (c2bU 0xc44cc2c6e848eaea66a288a246152f0ca826410b2242a61d9500c8615440cd43b2a09183e91909a8765401237923038054092110c0c20a4098868454007e08a) c2bZ)
 (c2bU 0x320b8bb203b29b2ba39a192a9921085cc33a92081b1bc087a89652134062b104f512ca42608bae206ae1d940d0498d3023dcb4291a00af82447b9685231406264854212090c0a049408826405103a007e0ca) (c2bN c2bZ
 (c2bU 0x189d5d99588205d1950514cd0848c2a5e194d08425bc40dc3cb2a19084cc481b79685342109921918054412110a0c10a088c068252034007e06b) c2bZ))
 (c2bU 0x10e042ec8caad0e86c710ea8a24668421530eca8426099e80aa61d950840d33d00d4bc32a1188261548a97865423014b6a8552f0ca8462096d506a25d94d08412928453cc32a1098248502a7986542103490a036f2d0a684208c912299e6150c4810aa21533cc2a1881215441a78965421303ae3054f12ca8420675c606a25d950c840d38a4544bb2a0918170142a89765412032e02838092211110c0c2094064058807e209) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe0260aec8c6a84cc2a8684a6421803405221141090c08a108c064052038207e00c) c2bZ)
 (c2bU 0x1d841945d91598551d5148c8c4d0829e2594d040a392445cb3c29a010c6e448a69785420138ca8838094212110c0c40a2068850234018407e06b) c2bZ)
 (c2bU 0x11dd15a19404d99d1cd584d488d0482a61d950c841e7aa2544bb2a09903c5504b8a76542301762a03712cea68240e3d122e259d4c5081bb22244db3a9920830914498b675321405c42858054092210c0c2094064058231007e0ea) (c2bN c2bZ
 (c2bU 0x18c148915d85d18dd4549190cc482a259d4d00867c480dbcb429a100cae441a8b76543201958303809441121090c20a049406105842c007e06b) c2bZ))))
 (c2bU 0x145d9d960511d9418e1a1460d1c90cc8482a1e594d080447621543cb29a10808ec41a879654213022780550f2ca8420644f006a25d950c8407bc28544bb2a18900ac842a89765431021590836f12ca68420449222de25950c48088a415bc4b2a1881111481b89675342101e6891530eca6824029910aa61d94d040853220c4bd32a19080eb2908a79651234012850514f2ca24608250a061ee594d0840740c443d4b29a09008f18287a9653410211e303411241108c40a206881c007e268) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xa60ca8eac2eca6f082c8448662414f30c8a62413ae20ae259d50c84289a815c533a29900d12501b89675432109cc2858094412110a0c109208c062058234007e08b) c2bZ)
 (c2bU 0xd018c0859d195cd1d14c5499094c42e619d500c860b2285cc33a98210c08444ba7865321407d850556f0ca62048ec4a06a5da150480dc392854bb4280921b90242ba68751230467c4838034091210c0c10a0494064039007e0ea) c2bZ)
 (c2bU 0x18809d5d455cd99c90d1cd055048c2a61d9450c816644154c3b28a1812cc881a987654321055ac21530eca6428097180aa61d94c84112e300c3d4b2990a025f18287a965321044be3038094112210c0a4099068854007e0e9) (c2bN c2bZ
 (c2bU 0x660713045726264653215344532109a867534012960c038054212111090c0a2094064049038207e02b) c2bZ))
 (c2bU 0xc40cf0908e6c28aeca6ae4c2a684642152d0ea864208da142a619d50c40911c20dcbc3298a1023d604b9876540132478c03712eca806248ed40629e594d0840dd944453cb2992081fc284a978654210337450352cf0a8624066494269da14d0480b812454b3c29920819c244a96785420132de4838114052091409208c064038407e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x301667465775573541263422130a7968453021a382a1803441205121090c209088c061058234007e02c) c2bZ)
 (c2bU 0x657520517675427353461324436210a967854312080909172cf0a6482116d1126e1d94c4901e398155bc32a1188450284ab78654213078a505805421209140c10a409204c038207e0aa) c2bZ)
 (c2bU 0x1d94dc184c0d05d855d950508c991481ee6995048c1db140c5d3b2a099039f250ab9765342105e24913174ca82640ed461262e995048c1da0c0cc5bb29a090368148a8b7653142068c289883441221110c08a409206041c007e0ea) (c2bN c2bZ
 (c2bU 0x16657036574757543453212342109a7865431209dd11134f0ca842613c220aea1d9500c4a6b22255c3b2a19084e92489b8675324109364898214032090c0c04a1094064052038207e0ab) c2bZ)))
 (c2bU 0x1059d94120e159195c4c55e094c50c882a1e5950c840c1461543cb2a19081818c1976a85421303011052cf50a864025fe2065da295084c0bf4214b3c52a190097d841a876b53421029c49150cf6a648205f0912e1da950c840a39214354baa118817b18486a975413202f43050ed36a864205e43221da6d508c40bc06243b4daa09181770c28769b5412032ec183809441210e029408a05202c007e1e9) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe2c0628ae6c2ac8864aca4248618034212090c0c40a108a068250434019007e00c) c2bZ)
 (c2bU 0x171076553655874663473642421230a87965342108971052f14ca6840311e206269d94d0841e626154c3b2a189044a482a9876543102892903512cea864210d5142e61d950c481b1221544bb29a1084330c889a765342106901858094112210c0c40a1068252034007e12a) c2bZ)
 (c2bU 0x38c2b33830aab34213baa21198aa11854c33aa1908364a82a98675432016c7503172eca68420d8a80a2e5d94d0805b0d00cbd4329a09034888297a865341026891035712ca86420d80a0aae25950c805af940c3cdb2a19083580d07a6b85341205a01858112210c0c20a8294064048831007e14a) (c2bN c2bZ
 (c2bU 0x1881915d849dcd990c4d14d4908426a19d4d00866d500dcc33a9a100c96441a987654320190c5038092111210c0c04a2094064049038407e06b) c2bZ))
 (c2bU 0xc84ec0ae20e8aec486ce6a862a846421530eca86240a1e40aa61d950c40943c80cd433aa19082718509a86754321033f085350cea8640267e106ade1950c84150b0155bc32a1900aa1601ba76853421052c891750cea86240a4910aea19d50c40949220d5bc32a118829f282ab78654230153e503809411140a409206204c038807e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc624a6cc8a8ca8426c8426a18094112031050c0c40a2099068852034007e00c) c2bZ)
 (c2bU 0x3b18321bb29b30aa1b8a129289a104c3d329a108491881a78965341209189038214052090c0c40a106825103401a007e04b) c2bZ)
 (c2bU 0x8c11d459d91d51c9d4d990548cc482a25d950c841efc2454c3b2a188130e841a89765430217d8a03730cea86240df5122a25d94c50819aa225cc33aa0091b3244189b765430127d6303805441209120c209406105842c007e0ea) (c2bN c2bZ
 (c2bU 0x60615667543874565354132324210a89765410329fea05512eca6842133c6229e2595084c25e0c153c34a299084e7150a896753421092e291803421209141084c109208c064058207e0ab) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRLRR : E19B.Tree :=
  c2bN c2bTRLRRL (c2bU 0x5102768061873748565646525733424321089ba65423010f7c051374ca846021eb806e5da148d0403ce025b43ca92188078c02b68795243010ef80334d0ea684201e6821a9e6150c8403c501353cc2a1900877a01896a75324100ed108f2d50a864201d620aae1d9508c403cb0855cc3a99208078602ab9875324010eec0370ed4a864201d9142de1a9490c403aa214dd3b2921880763089ba865324100ea6052210c0a4091054048838207e228) c2bTRLRRR

set_option maxRecDepth 100000 in
private def c2bTRLR : E19B.Tree :=
  c2bN c2bTRLRL (c2bU 0x722caed0e28aae8c0ca708e328a6e4864241370cea682041572126e19d4d00482ae414dc33a9a081054c819b8675341020a7889370cea6802414f10aa61d950c8402960254c3b2a1890052c02a98765431020a3803530eca6842012e222a61d94d08402144254c3b29a090042882a9876534102079103530cea684200c6122a619d4d08401042254c33a9a090020842b8976543210096921712eca86420109212e25d950c480212415c4bb2a188103c481b89675432100628a1712cea86420081112e259d50c4801022145d3b29a1080302888ba7653421003c509174eca68240078a0a6add950c840180c84d5bb2a190801e1849ab7654312003c305421240c40a106821c007e387) c2bTRLRR

set_option maxRecDepth 100000 in
private def c2bTRL : E19B.Tree :=
  c2bN c2bTRLL (c2bU 0x8e6c6a30e090a404ea6c2ec8b30ec842a86174cf0a6482006d912e99e14c85000db215d33c29908201b641ba786532410028c0974f0ca6428005180ae9e194c84100a300dbb4529a10800f448b768a53241001c8896ed14a6428003910adda294c841007220bdc352a190800f2507b86a52341001c488f70d4a46280038909ee1a948c41007120bb55c29920801b1c476ab8532140036384ed570a6420806c7061ead94c90400a0c243d5b2990a001418287ab6532104028302d16f4a8642003c541a2de948d040070a2345bd2918a000e14268b7a52310401c2830cf74a6842003c32219ee94c904007062433dd2990a000e0c2867ba53210401c1839216110c0a4054007e386) c2bTRLR

set_option maxRecDepth 100000 in
private def c2bTRRLLL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1465732064774545323674132510a9876543201a078034052111210c0c10a2094088864058207e02b) c2bZ)
 (c2bU 0x2bb13821b02bb130ab9b2091a2a18903dcd329a1083ef2827b9a65342017c8503374eca68240be4909e6e994d0841f68c13cdd329a100be21818ab765341205f4285883411241120c40a109086201c007e0ca) c2bZ)
 (c2bU 0x4c0c8e2aed0686cee8a8ca4a28646421530cea86240a7610aa619d50c4094ec20dcbc32a18902ab602b9786543102556c0370f2ca86420aa1222a1e595084c152241543cb2a1081aa4481a89765421304f6605512eca842069ecc06699e150c841389284d33c2a10981a82429a678542103350483809411241120a208c054038807e189) (c2bN (c2bN c2bZ
 (c2bU 0x166054737754635536241432210b9768453201a3e4a18054032111210c0c10a2094088864038407e02c) c2bZ)
 (c2bU 0x59d849d9185215d48914d4d04c82a5e194d08064ac40dc3cb2a1881497481b86795342018fa183805421241090c10a088c068454032007e06b) c2bZ))
 (c2bU 0x20e6c0cae2a4e0f08aca64c848a8662412f50ca8246067e40a5ea1950480ccfc80d3c4b2a189017f882a78965431022ff103730eca8624068580ae61d950c408d0b00dc4b3a9a1081a7508b8a7654312034ca05714eca86204699406de9a14d0840c70a45bd342a1188184142b7a685423013082838094110c09408a064058832007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x10206eac6cc8c8a8a4624a864218052111210c0c20a0294064050849038407e00c) c2bZ)
 (c2bU 0x1d01519d9c4d95951e10c54c88d08426a1d94d0841ed441454bb29a1083d1642a98765432108a0c05370eca6840313d806a25d90d48421e2245cc33a9a09034e4428b9675341207424858094212110c0a2094064051038207e0ea) c2bZ)
 (c2bU 0x191581cd4190d591158854d04c88225a9d508c41af1425343da9a1082f7148a687b5324106c8289809485241110c40b028a06201c007e06a) (c2bN c2bZ
 (c2bU 0xd80dc81d449d4d8d905189550c8426a1d950c40a6db00d44b3aa18814934418a9765431029165038094052111210c0a2094064049038407e06b) c2bZ)))
 (c2bU 0x4215996611d5d18194d1c60d19c90cc848261e9948d04046e21543cb2a091811ec02a879654230123b803512eca864203e2142a25d950c48056c215bc4b29a10811c488a789654312023690550f2ca68402445206e259d4d08407a22454c3b291a080a8444a987653421014e88512f4ca864203b0a4229e594490c04a94143dcb29a1080e918887a96534210120305411241108c40a206821c007e1e8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x6104856546767464554232133120a8967534021a2b203712cea68241439122e259d4d008666a20cbdc322989050b190a8b7653401296c3038094411110a0c20a049406105882c007e0ab) c2bZ)
 (c2bU 0xb32ba28313b1b3939a29aa1091a0854c3b2a1908422c01b8967531420804889730eca6428105d10a6e1d94d0481f6944454bb2a189034c2489a87654123071a4854092211050c0c20a1094064038207e0ca) c2bZ)
 (c2bU 0x2cc4e0c42e8a6c508c2ae684aa2861530eca86420b3cb12a61d950c8416716154c3b2a1900ace2c19b68752341055a50936d0ea24860970a0a6da1d44900d2e140d5b3c2992082ad244ab6785214304b848556cf0a42806970906a5a1d4c9040f706254b43aa19081d10c2a96875432013a2183809421291140c10b208c064007e189) (c2bN c2bZ
 (c2bU 0xe2d0e8a0a2e4ca2ec8a684268c4612f14ca680432de2061ead94d00865b0c0c35bca9a0904b514868b795430128ca2838414112090a0c88a209106405041c007e08b) c2bZ))
 (c2bU 0x188195c614d9d151d90d1c9904d48c842a5a1d50c8411bc2854c33aa1881224841b9786523410490c09730eca8620491d806de619490c41222845c4bb2a09812405018a7965324103f050934f0ca64208700a0669da150c480cf9284d3b4299208197244a96785420132e24838054112091409208c064038407e169) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20ea08aec8c6c6a6c4a82846421809403211141084c10a409206204c038207e00c) c2bZ)
 (c2bU 0x19c18540d95dd09915d498854d10c842a5e19508c421424254c33a9920840c444a97865312408b6885350eca86241090c226a1d94c4902309814d433a9a1084042489a7865321408384858114092211050c0c20a4054038207e0ea) c2bZ)
 (c2bU 0x1da1dc054c1c4d185594d0495108d8826e29950c841e09414dc532a1900bc02818ba76543120628484f156ca86420efc609e2ad950c805df0c0c55bb2a19083a4150a9b765342105b6285883421241110c40a089206101c007e0ea) (c2bN c2bZ
 (c2bU 0xcae0c20ca6cc8ee6a862848a44621350cea68025392122ea1d94d0842792444dc33a98a104de244ab867531240952485805421241108c02a208c061054038207e08b) c2bZ))))
 (c2bU 0x2176784961653704813645765445323120a79865421301798054f30ca842062f3006a5da150c8405ac2854bb42a10980ac842a9768542103159083316eca684202ed42262dd94c49005d2814c5bb2989020ba501987b653214017290530f6ca642082e52062e5d94d08404f184454bb29a09008a3028a976534102114603134eca864201fc541a6e1d4d0840420a434dc3a990a007714269b875321040ee283441209110c208c058834007e228) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x10350562764652437664532124310b8967530421a06889730eca6208541910a6a1d94d08427d9444d433a9a1084c22489a8675421309c04858034092211050c0c20a1094064038207e0ab) c2bZ)
 (c2bU 0x233832a33b29b3aa48c298a919a109054bb429a090407848a96785431207f108372ed0a64821045112e59e1508c4207220d4c3b2a11883aa150b9867534210606291712cea84260b5c50aa1a5d4d0841b10645434ba9920835c0c4a8697541230630185805421209140c10a409207024c007e14a) c2bZ)
 (c2bU 0x185c1909950e1d1595d1c98d4c904c8426a1d950480d5fd00dc4bb291a082a4504a8976512403480a036cf12a68420a51122dda254c904116a225bb44a9098220f4419a78653421054451134f0ca642088f8a0669da14d0481151244d3b42992082922449a8675420134184838052111090c0c2094064038407e169) (c2bN (c2bN c2bZ
 (c2bU 0x2601647746251563442533210a9867354102a484918034092411110a0c04a109208c062054038407e02d) c2bZ)
 (c2bU 0xc206e8eaccaecaae6a4682846421530eca804632a680ade5a150480e52220d4c3b2a081948d282a98765420139425038112031210c0c20a0494064048839007e08b) c2bZ))
 (c2bU 0x62ea2c402cb0e8c46aa8e48ac68621750eca8462080d812ea1d95084c101b013cdc32a19009fa30479b865430213f4604f350ca862047ecc05e62d950c804f69423cc5b2a18109ed282798a65431023dc503883411241120a209404c039007e109) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x601657655746764524134321320a8796435021a34191803411241121084c20a108c068254030807e02c) c2bZ)
 (c2bU 0xc2d0e80e4c6ac6eb08a4a486264821512eca86403177006e61d9508c4228a225cc33aa0109bf94417a98654231088c509370eca86204ed8a062e5d9508c421c928454bb298a1037d2449b8675421036e04834052091210c0c10a2094064038407e10a) c2bZ)
 (c2bU 0xad00eca6acd082eae86ac2468846241314cea68420e5e4222699d50c481cb480d44bb2a091838f502a897654130270ca0350ed2a84260d7110aa1e5950c481808c4543cb298a102d5184897a65312406d43058094051210c0c109406405822a007e10a) (c2bN c2bZ
 (c2bU 0x60546747675145776415432322130a89765321409d2a054f2d0a68241339122a1da54c850268a2143d4b2a19084e719087a965324109883098094412031050a0c209406105822c007e0ab) c2bZ)))
 (c2bU 0x630563782625047167234365142543109a67853240127ac0936cf0a460824fd80a69da150c804a0ac454bb429a08113e584a896753402120ea11730eca46802341412e61d948c4106aa80dcbc329a108105488b978653241019c90972f0ca6428035120a5ea1950c840778c84bd4329a1080a1188a897654321011a3098214112851408c064058207e1a8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe2c0426ee6c2ace684aca8248618034092210c0c40a108a068250434019007e00c) c2bZ)
 (c2bU 0xe6704ac06c82c8ca624a88a4261350eca826410be80a6a1d9504c0a18500cbc5329a100bd5188a789654213079a3058112211090c0c20a4098268854007e08a) c2bZ)
 (c2bU 0xc2aa082cac062f0ac8ca6e468648241512cea68420c9a422269d950c84192480dc4b3a99208321504b896753214063aa05712cea86420c69406e5e194c85018c241543b4aa09902ea144a97685312406282858214051090c0c4089062058234007e10a) (c2bN c2bZ
 (c2bU 0x196019551d5605d1d185c8cd0848c29e25950c84267440dbc4b29a1084b9481a7869435210992191805441211088c10a208c068252034007e06b) c2bZ))
 (c2bU 0x141c5995804e1de051551994c8d10c4882de25914c409385825bc4b229809270b02b78964531024df603350ce8a46209ba8126a19d1484c1375014d433a29081a6da0198a765423104dd209314eca842609ba40a629d950840d36c80dd4bb2a190826c308ba9765432104d6609752eca862409acc0aea5d950c40935180c5bb4aa19082692488b76954231036248916ed2a842606c490a5ea1950c841348c44bd432a19081b118497a865431203623058111410a0c40a209825202c007e269) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xa81bab3421b2a21b1092a11884dbc322989051ea01b9876543102a348838092111410a0c10a409206205044c038807e04c) c2bZ)
 (c2bU 0x57065517665746564143243223109a8675341208f1403811241121088c20a049406104c038207e02b) c2bZ)
 (c2bU 0x735036765636871437541452241320a78965431207b51052f14ca68402f622062a5d950c805eaa624c53b29a100bd14c2b798654312076a9056f30ca86204ebd206e25d950c4818c221544bb2299083a40d0a89765432105ba1858114092210c0c20a4068254031007e12a) (c2bN c2bZ
 (c2bU 0x18818551d9cc9dd8d0c5511488c42a25d950c80648420dd3c32a1900cfa601b978653421091a483805411241120a109088c062054038407e06b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRRLLR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x2eca04e6aa8e86aec84a62648c2174f0ca684212a8a22e9e194c5082431424d3b429a1084882489a7685314209584894032111410a0c04a089208c064038207e08b) c2bZ)
 (c2bU 0x5680714503478475636451243632210a967854312080980552d0ea8640300f006e19e550c842012214d433a9a0903233029a6875342105c4505421209141090c10a409204c038207e0aa) c2bZ)
 (c2bU 0x31ac383a8b829b2b2439bb228922191084dc3b2a19009d3c429b8765432103a7883530eca86420ad700aa61d950c8055ae00d4bc32a1188208842a978654230141108372f0ca86420a59122e5e1950c8410ba215cbc32a1900a17441ab9765431203ae605572eca8620475cc06ade1950c8414094455bcb2a18901db282ab7965431023b6503421211140c08a409204c038807e1c9) (c2bN (c2bN c2bZ
 (c2bU 0x81b82b3aa31b2a321298a119085cbc32a188151f4819b768453012a3c4838054092111210c0c10a408a062054038407e04c) c2bZ)
 (c2bU 0x5d2180d1d855cdd91548c9590c8421ee99508c424f700d3cc32a109849dc02a7986543210939802f6d30a82641276811eda615084c24e500dd434aa190849d608ba869541320938c032211110c0a089408a064052048438207e0eb) c2bZ))
 (c2bU 0xcecae0a2ca08c30d02e68ea6286464841530eca8642077ce062e5d94d0480ef18445d3b29a0901d4301ab7965432103bc52136f4ca86420750a06ea1d950c480e68e24d3c329a1081cd1c2a798652143037a3096f12ca246806f460a9e6194850c0db0c0d5cbb29209817a148ab87651342028c289572cea6428053450a2de59508c40bd06845b4ba91a0814d0c49b78653124028c185883405241110c08a209404c007e209) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc406a2cc6488ca28a684ca64218052091110c0c02a2094064052049038207e00c) c2bZ)
 (c2bU 0x185d590119cce1dd59195508c48c842a59e150c40a2be00dcb3c299208451444a96785423017e8883152cea62841108c126a1d950c805d0180c5bcb2291884392909a6875420317165034052411090a0c10a209404c038407e0ea) c2bZ)
 (c2bU 0x2420ce64acf0a8a6ca8eac86846241314eca86240e0a40a629d950c409c1480d4c3b29a10837d502a98765342016faa0352f0ca68240bd120aa5e194d04097a240c4bb529a1082fe1428976a5342015fc2838094111210c0c4089062058834007e10a) (c2bN c2bZ
 (c2bU 0x1c41581951c9d8d09c915850cc84269e194d008662c40dd433a9a010cde5019b7685432109ac4838094052210c0c2094089064051038807e06b) c2bZ)))
 (c2bU 0x60ace0ce8aec8aac6e9302d08a6248642414f12ca486204c6222a1e59450c808f441543cb292180913881a97685342101f509150ed2a486202c210ae1e59508c4098a485bc4b2a099011e482b78965423012269036f2d0a864203e9142de1a5508c40582215d3c32921880ee288ba78652341011850974f0ca2846022ca0a5ea19508c40770c84bd4329920808c18497a86541230116305809421240c40a106821c007e208) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x68656370564185463715324432210b8976543201a30a034f30ca68421430622a5e1950c40a6a0c0d44b3a2990850c150a97685431029a22838094112051210c0c2094089064058407e0ab) c2bZ)
 (c2bU 0x2c0c40ace6a8ee6aec48a846268421530eca8624109e40aa61d950c40a13c80dcbc32a1890403442b978654310280688334f0ca86240f18a0a69e1950c409e3140cdc3b29a10833f2429b87653420167e4838094111210c0c20a1094064038807e10a) c2bZ)
 (c2bU 0x701460671436615475634352254132089b76543210613211136eca80426c2240629da54d048179c24545bb2a0990307501b8796532410602909805421140c108c064058232028807e0aa) (c2bN c2bZ
 (c2bU 0x1441d99d5195cc950cc918514c8426a19d4d008663500dc3b4a9a010c75441a98765430129865038092051210c0c20a1094064049038807e06b) c2bZ))
 (c2bU 0x1909d909c54098d8d115944cc55082a5e195080c53160154bc32a1009a62c019a8765423104c3409350eca8406298280a6a1d950804d30500bc55b2a18901d218278ab65431023a43032111210c0c20a8894064059007e0e9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x61047646756645524313253210ba687453102a3a8a18052211110c0c08a0294064052049038407e02c) c2bZ)
 (c2bU 0x2ce0c248ca4ceca8eaa8646e248610f34ca820651a620aa1ed94d040a342445cb3c29a010c62448a98765420138cc8838094412110a0c04a406885023201c007e08b) c2bZ)
 (c2bU 0x4762602747517464653125541330ab9765423107a8609174eca84620f48c0a2e9d9504c09e5180d5bcb2992083d52849b7a654130279a503809421291140c10a409844c032007e0aa) (c2bN c2bZ
 (c2bU 0x13a0ab3933ab2a30a19299a0844bd329a0904f7888a87965432109eb1038054212090c0c88a4092061054038407e04b) c2bZ))))
 (c2bU 0x184e121945d5d88061d98910e15094c84c2a25d9508c407ee02544bb2a10980fdc02a89765421031fb80352ed0a846203de112a5da15084c07bc2154bb42a10818f784198b765423101f8a09316eca842603f140a62dd950840c7e280cc3db2a11880fb484987b65421301f690530f6ca842063ed2062a5d9508c4076982454bb2a10980ed3028a9765421031da6032f6d0a8642038c5421eda5508c40410a243db4aa109808214287b69542103104283441211120c208c059034007e268) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1c581c4d08dc9585914950d9450c8261e9950c482864414c3d32a188150c881987b6543120a1690530f6ca8620542d206a1a5cd5084283a245c3b4a298904c8442b87694531029908838094112210c0c20a406885403101a007e0eb) c2bZ)
 (c2bU 0xe21046af0c88aec8ae4ca4682c6421530eca8624106e80aa61d950c40a0dd00dc3cb29a09041d482b879653410283a903730cea68420cd4c0ae619d4d08059a980dcb3c29a10830c242b96785342016184838092211110c0c10a408a054038807e10a) c2bZ)
 (c2bU 0xe280ec40ce8ad08ea6c64aea6482642134f0ca84260b0220a69e1950840d60440d4bc32a1908252488b97865431204a090572f0ca86204941206a5da14d0841632245cbb42a18902bb442b9768543102576883350cea82460ae4c0a6a19d50480d5c980cdbb42a091823d2429b76854120347a4838094112210c0c20a4054038807e189) (c2bN c2bZ
 (c2bU 0x188139b232bb9333ab2a120990985cc3b29900a4ad481a7b685430129542918094211110c0c40a048a060258834007e04b) c2bZ))
 (c2bU 0x703460615537672686428745251432130a987654321045d805530eca864028b70069e1a5504c81164215c3cb2a189022b482b879654310245490330d6ea84620798a1225e995048c0a914153c5b2a118818f184a78b65431202cc305421241110c40a208886821c007e129) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x206c0acae8a6c8aa86c428446218034052111410a0c20a409106084c038207e00c) c2bZ)
 (c2bU 0xc0e4c2caeca906b0906a4a62488642134f0ca824610b151269e195048c216aa0d44bb2a1188460504a98765412038bca03530cea68421041122a619d4c90422aa2254c3b2a0901c0f441a798653241088e309530eca84206f64606a25d950c8421e8a8544bb2a1188381144a98765421036ee2838054092111210c0c2094064058407e18a) c2bZ)
 (c2bU 0x184061765675815465745432233120a896753421074f211134eca86204e8a406a259d4c5081d2a82544bb2a0901ba0501b869754321075292152f0ca86204d5920661da950c841af8a444bb5298a10367144a97685413206262838054411090a0c108c062058434007e12a) (c2bN c2bZ
 (c2bU 0x1604237647574745254231365210a98675341209af091350eca642812a210ae5e194c104a76a4255c33a9a10849a2489b8765423109ca489821403209140c04a108c064052038207e0ab) c2bZ)))
 (c2bU 0x24aa628a6a4882cc648e64c2a1885441320d10a406881c007e008) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x420a8cae64a86c6c8a24c864218052211110c0c20a1094064050848238407e00c) c2bZ)
 (c2bU 0x1881d459951dd891cd8d4c55108c842a61d950c8421f48154bc3228990440602a968754320187ec0350ed28a46210f1112a1da51448c21d221453cb2a190843c2888a7965421308745058114091410a0a409206204c038207e0ea) c2bZ)
 (c2bU 0x20c09d851d594e19d595d44910c8c42a25d950c04992c80d5b3c29892033f6029a78654120367ac0372cf0a86420cdd122e59e1508c4191220c5bcb2990a03302829a687542031634503809421141084a409206104c038807e0ea) (c2bN c2bZ
 (c2bU 0x7607257646572456352341463210a98765342109af4038212051110c0c08a109406404a038207e02b) c2bZ))
 (c2bU 0xa6caa0e26e026d0d028a6a8e2c8484641530eca86042a34e12a61d950c805469c154c3b2a190828c3818ba765342104f8609174eca682409f0c0a2e9d94d04093c980cdbd32a190827c2849b7a65431204f850536f4ca862049e4a06a61d950c085458e254c3b2a1900a8b1c2a79865432105143094f30ca86240a2860a9e61950c409448c0cd5bb29a108269148ab9765432102f8289572eca862405f050a29ed950c8413486845bcb29a10817c0c48b7965341202f8185883421241110c10a209404c007e289) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1637056455647535463212432109b786543201a3c4a18034052111210c0c10a2094064050838207e02c) c2bZ)
 (c2bU 0x1c59c91c1c495945591490c4d18c825e29950c08645440c3d4b2a1810c8818189b765430128fa2838114212090c0c88a2094064050419007e06b) c2bZ)
 (c2bU 0x27065736271566458473154342312098a67534210707091712eca86420fb9406e61d950c841ef224544b3a9892030d44297a865423107da309809421205140c409206105822c007e0aa) (c2bN c2bZ
 (c2bU 0x65345263156476142365213408a7965421039fb1038054112090c0c40a2099068252034007e02b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRRLL : E19B.Tree :=
  c2bN c2bTRRLLL (c2bU 0x706131406872045858936475363287524312098a765432100db209314eca862401b640a629d950c40836c80cc3d32a190806b884987a65431200d710530f4ca862041ae206a61d950c84031aa84d3c329a10805c5449a7865341200b8a8534f0ca68204171506a25d950c84026288544bb2a1908046504a897654312008ca05512eca86204119406a1e5950c8401ba48543cb2a190802a484a879654312005490550f2ca862040a9206e5da150c8402b2285c3b4a99208051444b87695321400a288570ed2a642081451062a5d94d084020182454bb29a0900403028a9765341020806030f4d2a864200c85421e9a54c9040110a243d34a990a002214287a695321040442838114210c0c4059034007e3a7) c2bTRRLLR

set_option maxRecDepth 100000 in
private def c2bTRRLRL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x1765067326432575442631342510a9876543102a098034212051110c0c10a089408a064038207e02b) c2bZ)
 (c2bU 0x7160651527843536782144523324160a97685431027f180350ed2a84620fd9112a19e5504c09fa220bd434aa190835f14879a68531420684288f12d4a80642c4c505e1a69504c81cc0683cb452a19083000c87869a5403215a8183421241109084c10a209407044c007e12a) c2bZ)
 (c2bU 0x1d9595815060194d60c9d9c90904cc508269e19504c8159d014d3c32a1180ab2a01a97865432104b659152f0ca86420968b0a29e5950c84153944453cb2a09182a32828a79654120353e503350cea86420a449226a19d508c41101224d433aa109821f242978a65432104f83114f12ca8246076060a61e99148c41370684c3d32a19081930c8987a65412303161858112211090c0c20a8294064007e1e9) (c2bN (c2bN c2bZ
 (c2bU 0x50caaee4c8ac26ca48628641889421211140c40a209107044902c01a007e00c) c2bZ)
 (c2bU 0x1840555c511dcd9d4cd491890c8426a19d4d00864d500dcbb429a010c91441ab876543102900503809241121090c20a049406104c038807e06b) c2bZ))
 (c2bU 0xc0ea2ca2f08c0af08c6e8ac6864462a41350eca468206ee412269d9450c08dd480cd433a921881578489a867523410359089530cea2860452a1066e1d950c840dc98845cbb2a18811b83019b8675432103464a1370cea684206289226e19d50c408b0920dc3d3291a081b7184b87a652310436c303841405120c08a109845402c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xce6c8c0c2ae8ca6268a4a4842618054112031210c0c4090889062058234007e00c) c2bZ)
 (c2bU 0xace8e0ca80d0e6c2aae8626484a624114f6ca68421128a0a29ed94d080623140cdd3b21a908433248ab9765431206c04852f56ca8642112860a5ead950c806230c0c55bb22990843315089b765341206c0285883441211120c20a409106081c007e10a) c2bZ)
 (c2bU 0xc220eca6cce708ae668e648a84a241512cea68420de6422269d950c841bc480dc4b3a99208373504b89675431026e0a0372f0ca84620d85212e5e1950840d6fa40c53b4aa0990367144a87695413205a42838054091210c0c4089062058434007e10a) (c2bN c2bZ
 (c2bU 0x7306757466574663551422343210b98675432109bcc03811409241120a049408a06104c038207e02b) c2bZ)))
 (c2bU 0x38341c29b3812b8b32a43a1b9b28a1121884c533a9a10812e902a8967534210219091512cea4862036a10aa259d50c804683415d43b2a190812c602ba876543201250c03730eca86420495242e61d9508c4091a414d43b2921881012889a876523410182509350eca46820300a0ae9da14d08408f9245d433a91a0811c244ba768523140236485809421140a108c064038207e1c8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x15c191d19515d95cd8d90948448c25e2994d08428b440dbc4b22989050f450978a6534210a1a1918054112210c0c40a1090868252034007e06b) c2bZ)
 (c2bU 0x7610564037265756264755342123410a987654310284b803530cea64820fd9112e619d50084dfaa20cdbc329a1083e42888b97653241078050916f2ca84206ee4a066e19d50c481a81244dc33aa09903352449b8675401236404834052091210c0c20a1094064038407e12a) c2bZ)
 (c2bU 0x61d941d851d5219519195148cc848c26a19d4d084172c84454b3a80a192e33048a9675012435c260534f0ca82640b7ca4269e19484d016b141453b4a82118ada1489a7685014325a4289841403109084c10a209824c034007e0ea) (c2bN c2bZ
 (c2bU 0x39b022b9131ab0abb28aa11b0a11844bd329a0904c0881a87b654321097e903821441209090c10a406825203041c007e04b) c2bZ))
 (c2bU 0x56724617260735263457143325410a97865413204ad80552f0ca824069570066a1d950840d2a500c3dd32a19081ed19087ba65143023963032091110c0c20a9094064058407e0a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xd24eec30e2c4864a26aa88618114413050a0c84a209406105202c018807e00c) c2bZ)
 (c2bU 0x18194c1855499915cd050c9490c42a1e594c904217a42454bb29a10842d3088a9765312408566058114092211050c0ca0a4054038207e06a) c2bZ)
 (c2bU 0x1909c8159d9d5855d1544c904cd02ae5d950c841e698145bd32a1900bcc2889b7a6543201796503841421211184c08a829204c034007e06a) (c2bN c2bZ
 (c2bU 0x62466772256654154325334109a8765341209e91118094212050c0c84a4092061054038207e02b) c2bZ))))
 (c2bU 0x4861021766455683679138875452334120a98765314201bd405530eca6280437a806a5e194c90406e44254bc3290a180d9882a97865214031b3103530eca8462034d342a61d9508c0466a6154c3b2a11880cd4c1b789654231019092170f2ca8246030920ae1e5950480c61240dbcb42a11880b7450b976854132015e88572ed0a826042bd106dea194c90404e0c25bd43290a1808f182b7a8652140311e30372d0ea8462020834299e254c90403f8625bc34a90a180770c2b78695214030ee1838112210c0c08a4069054007e2a8) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x66126046356375445213352140a98765432109fa3218094112031050c0c20a4099068854007e02b) c2bZ)
 (c2bU 0x30abb20132bba1c3ab9b1aa1091a0854b3c2a1810c16c01a9768541032824883152cea62480f74c0a6a1d95080c583980cd343a9892037f2829a687541230668503409241121084c10a209404c038807e0ca) c2bZ)
 (c2bU 0x302a3bc0a02b9331b212b9a30919a92085cc33aa11882c5c02b9867542301589803530cea84620932112a619d504c811fc215cc3b29a1082a7488b9876543210484905370eca864207f8a22ae5d950c840e39414dc33aa1908284248ab967543210382485421211140c08a208c064038207e149) (c2bN c2bZ
 (c2bU 0x38b03389a39b30aba2a129a909a104c3d329a0904af881a78965342109549038054092210c0c40a106825103401a007e04b) c2bZ))
 (c2bU 0x38c31830ab2a1c331abac39ca2919209054c3b2a19081dfc41a987652143043b803530eca8264086a142a5e194c904109c2254bc3299208209841b9786514230434891730eca4628084d10ae61d948c50104a20dd433a9a09017a148ab87651342028e289572cea6428053c50a69a1d50c840bd06845b4ba91a0814f0c49b78653124028e185405241110c08a209407024c007e1c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xac06a2cc6a8c8a284684ca64218052111090c0c02a2094064052049038207e00c) c2bZ)
 (c2bU 0xc2ad060cea8aeec4e48c48a6268421530eca8624117e422a25d950c04a2ec80dcc33aa09904534419a78653214089c50552f0ca82047130a06e5e195084c21f92855b3c2990a0388242ba68754312070e4838054091210c0c10a2094064038807e10a) c2bZ)
 (c2bU 0x2660715074862534665331544232109a86754321072f205730cea86420e4d80ae619d50c805c4300d4b3c2a19083514429b6875432106e45058094211110c0a2094064049038207e0aa) (c2bN c2bZ
 (c2bU 0x1d481d5599551c9852050d890c4c829e1a5508c4275c2253cb42289904e3841b87694532109d689172ed0a8624138d106e61d950c84264864544bb2291884c90c4a986754213093a185805421211140c08a409207024c02a007e0eb) c2bZ)))
 (c2bU 0x2b23b283a402b39bb212929b118a0990544bb2a1810910510a89765423101c2a0914f2ca68042440a2229e59490c40709423c534aa19080a415079a685342101e2290f34d0a846202605125daa150c8407886843b54a9a1080a40c8976a85243101301898114213050c0c8294064007e148) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc20c2eaeacea8ca486864c64218052211110c0c20a0294064050849038407e00c) c2bZ)
 (c2bU 0x318833a0328bb9b3a92142a10919a285c533aa1908438502b8a67543201870a0374ed28a64210c9122e9da51448c1cc2215d3b4a28901b984418ba76453210870605174ec8a64030e0c06ade5950c8421914455bcb2a0918398282ab796541203730503841421211188c089204c03402a007e14a) c2bZ)
 (c2bU 0xc4419c8e11d61895dd9559090c84c2a619d50c8059dc80dc4b3a98a10335504a9876540321664a0372f0ca68420cad222e1e5950840d76a40c4bb52a0990327144a87695413205f02838054211090c0c408a061058434007e0ea) (c2bN c2bZ
 (c2bU 0x1d91d1941951d855d15484c48cd08261e9950c4826ac40bc54b2a1900cd018189b675431209922a18114212090c0c82a4092060454019007e06b) c2bZ))
 (c2bU 0x19609d9541d901d061951909d04c8c4c82a5e1950c40942ca254bc32a18092859428a976534210509209152eca68240a1240a2a5d94d040941c80cd43b29a1081b08449a876534120361085174eca68420a08c122e9d94d04814118145d3b29a0812813018b7965432103c450916f2ca86240788a0ae61d950c841360a845d3b2a19081781448ba765431202f0285841411120c20a109824c034007e1e9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x3030abb22bbab2428a19121990854bc32a1900d1f601a9867543210a344838054112411090a0a109208c062054038407e04c) c2bZ)
 (c2bU 0x39a821bb2b9b8b1a30a129309a103c4d329a010c83881a87b6543201904903821441209090c04a406825103201c007e04b) c2bZ)
 (c2bU 0x1bb10312321822b232a0a928999045d33a9a08132e301876ab54310265c183841489221110c10b048a05402c007e04a) (c2bN c2bZ
 (c2bU 0x60642757166362438713452532410897a65421039f8c91134eca824073f5912a61d950c8427d30454c3b2a09904fb604a978654312092c89152f0ca826412b91126a1d950c482579244d43b2a09904972449a8765421309224858054032091110c0a4092062054038207e12b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRRLRR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x815815cc5891915d8c594d10c8842e5e1950c80682a40d4c33a9a0814b3301a97685431029344838094052211110c0c10a408a054038407e06b) c2bZ)
 (c2bU 0x7460615453746276557482531324160a976854321081b80372ed0a82641009112a19e55084c2052215433caa1018bf54417a8695432105b6290f12d4a62840be8511e25a95048c1a50a13cb452a18902fc0c87968a5314205bc1894092411050a0c10a209407024c007e12a) c2bZ)
 (c2bU 0x8ec50aec8e0c62b0a8648eca24668241350eca86240ac62426a1d95080c532c40d4c3b2a1908263342a98765432104c8683152cea62480ae4c0a2a59d4c05095c180cd433a989202a02429b867520134476483134eca862407d8642629d94d0480eb8c44c53b2990a027a18289a765320143ac303134cea86240a1c5426299d4d0480dc8a44c533a990a01f114289a675320143702838054112090c0c20a4098854007e209) (c2bN (c2bN c2bZ
 (c2bU 0xe02ccae6a6c862ac448a84621805411241121088a109408a06205024c038407e00d) c2bZ)
 (c2bU 0xce0cacea308ae4c8a28a66844621512cea6248128210ae61d94d004a52b044dbc32a0190c822849b786541032942505821403241110a049408886204c038207e08b) c2bZ))
 (c2bU 0xf02a20ec44e8b0ecc70d0a6684a86241512eca842607c240aa25d950840cf8480d43cb2a18901ef882a87965431023df10374f0ca846207b9522ade19508c40f6aa155bc32a11809ed541b89765342103d8a11734eca862407ad40ae69d950c408f5a80dd43b2a1908190448b98765431202d0885730eca862045a1106a259d50c840f28a45cc3b2a1890151142b98765431022a22838094110c0c2094064058832007e209) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc06402cc68a4c8a28a64a8c4621805403241121090c10a209406084c038207e00c) c2bZ)
 (c2bU 0xbb030abab41b3a2c3c9a29a121189054bb42a1890455842a97685431028ab08372cf0a6824115510ae59e14d040a2aa20dcc3b29a108434148a89675341206d6285512cea68204dac506a5e1950c8421a0685c34baa189036b0c2b86975431026d6183809421241110c10a209407084c007e14a) c2bZ)
 (c2bU 0x3829b030aab23b2b9aa3b0a112199085cc33aa1081b8bc01798a65312406b5105570eca84620e29812ea19d5080c5c4b00bdd34a992082ff2447b96a5421306d04854112090c0a049408a064052038207e0ca) (c2bN c2bZ
 (c2bU 0xce610cec0e2ac68c8a28a4684426170ed2a86205351122de5a150840e5ca20dc4bb2a09904e1190a8b765324019863098094411110a0c20a049406025842c007e08b) c2bZ)))
 (c2bU 0xd064084e6eca08eccea8ea86a8226441134cea8206429210a2699d50408c52420dd4bb2a00990a4482ba976540123148903570eca80264290a0aae1d950048c52140cc5b3aa08190a414298b67541023148283821441310c88a406201c007e108) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0c2c0ae6a8eea8c6aa2648864421530cea860433fd406a5e1950c8428914854b43a9a0814df281a96785341029ca4838054092211110c0c109408a064038407e08b) c2bZ)
 (c2bU 0x1331b12831220b39a89aa22909854bc32a1081c2da01978a65342107983118112091210c0c20a4098268454007e04a) c2bZ)
 (c2bU 0x1bb28322822b2a31b220929099904d33daa1900af724886ab75423105ee3098415052110a0c08a829206401c007e04a) (c2bN c2bZ
 (c2bU 0x1c58c81c84d19855915508d8514c8225e994d048266c40c53cb2a19084b62818a9674532109924a18214052090c0c10a8294064032019007e06b) c2bZ))
 (c2bU 0x32a81b3a328343892b139aa0a191218854bc32a1908255542b89765213404a2a05512eca204868f1406d9e254c50810e222533cc2909a022e442a79865423103ee3210f52ca68240770622a25d950c840d00a84c533a9a108174148a89765321403522858112091050c0c2094064058207e149) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x40ca02c6c8a6c8428ac66844a21805403221141090c08a409206104c038807e00c) c2bZ)
 (c2bU 0xe2c048a2c66ec2b0ea64a8ec284614f16ca680251c52229e2d9504c0a382425343ca9a100c65448a98765312048de883805411241088c40a206845203021c007e08b) c2bZ)
 (c2bU 0xcaac6f0ca02ceac8ae8626848442612f50ca68240f6a222a25d950c481e52a24c53b2992083c750498b76542310764a03712cea86240e99122a25d9504c8186a224c5b3aa099037214498b675312406462858054092210c0c4092061058234007e10a) (c2bN c2bZ
 (c2bU 0x1dc18552159cd9594dcc5509088c42a5e1950c4827a32154c3b2a18814ed6019a7865431209d64a18114092211050c0a4092061054038207e06b) c2bZ))))
 (c2bU 0x4754680527065356734724612331240a9876542130221805530eca84206443005ee1a55040c8789213dc34aa08118f1241a8b965401321e23055172ca802463c46069ee19508c407306854c3b2a10980880c2a98765421031101835112210c0c20a8894064007e128) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x640caeca2ecca6e482a8c48662414f30c8a624143e222e25d9508c4288a80dc533a2990850d14897b684512309cc2858054412090a0c109208c062058234007e08b) c2bZ)
 (c2bU 0x656571706432656273541342243510a897654321083f803530cea6284104d112e619d4c4901fea2154c33aa01893f34418b97653214075e505350eca80462eb4a066e19d4c5081c2922454bb2989203302429b8675402136344834212051090c0c10a2094064039007e12a) c2bZ)
 (c2bU 0x23029bb22ab393b0a21b091aa109853c4b28a1902ca88287a96523104599103530eca6428099180a1ea5950c8412d8c843d4b29920825918487a965321404ae3058094212110c0a4099068254007e0c9) (c2bN c2bZ
 (c2bU 0x814dc595d099d1618d854d108c842a619d50c40a58b00d44b3aa188148e4418a9765431029085038054212111090c0a2094064049038407e06b) c2bZ))
 (c2bU 0x33a18138b23b29ac32bac3a289219188544bb2918a01f1902a9876523041371203350cea4826065e1226a19d48c500d442154c3b2918a0171841ab786524310478c0374ed0a8642085d142ea19d4d0841152245d3b42a188120c441ab786512340472503809421140a409046104c038807e149) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x38b039312330aa2a2919ab0a1904bc532a1810d1c881b87a6453021a389038054212110c0c10a408a068254032018807e04c) c2bZ)
 (c2bU 0x30a3b2823b1b42a3bab1a9a109190854b3c2a1188401850a96785324108b108972ed0a48261005122e5da148c5022c2214d43b2891a044d302ba78652143089a509803411241104c20a089404c038207e0ca) c2bZ)
 (c2bU 0x1d5941d1811c595d0d950c4d08c89842a259d50c84187c28454bb29a09039c848ab876532140764c05530eca28046ec12226a1d95048c1b81284d43b280a193202449b867503241712485809403241104a208c061054038207e0ea) (c2bN c2bZ
 (c2bU 0x6701635574365364752144326120b7a865342109dea03811409221140c209048c064058231007e02b) c2bZ)))
 (c2bU 0x20b81b8b1203933190b291aaa09a0454bb291a0816da048a9765342012c740372f50a684205b5222e5ea1508c04b1a40bb5c52a190816d15076b8a5243012c6283885241120c40a087044901c007e0c9) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe2c0a2c8e8c2aae8a644c6264818034412090a0c04a408906825203101c007e00c) c2bZ)
 (c2bU 0x686075163587454774363512422130a897653421088f1114f12ca86402f66206a25d950c841e82a0dc4bb2a1890448501b9867543120884891530eca82640e79112e619d50048dcea20c4d3b22989043815098b6754021368a2838054212090c0c4092061058434007e12a) c2bZ)
 (c2bU 0x38c3132830aab323ac3a121a909a1905c4bb2a1188357a818b9765431206ad4030f52ca64820d562121e69950c085aa440c5cd329a10834a2888b9a653124069e5051734ca80624d04a062de5950c8416806444bd32a11882d90c47b8965412305d01858052110c0c08a829406404a032007e14a) (c2bN c2bZ
 (c2bU 0x660713054765467635512344232109a8675341029acc038114092051210c0a2094064049038207e02b) c2bZ))
 (c2bU 0x56067454587456586393718123432120a768954132053d0854ed12a84602a721069e61950c8414da84544bb2a1098222502a876954321053289170f2ca84260a5510ae1e5950840d48220d4bb422918826e250a976854231034a48952ed0a8246069090a9da614d08413b064533cc2992081b00c4a679854123035c185809411221140c409207022c007e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20c8a6ee6ecec484c8a62a648218054032091110c0c10a4092062054038207e00c) c2bZ)
 (c2bU 0x3a302bb1b1bab0aa338a99120a11844bd32a1890490881a87b653402191e903811441221088c20a406825103041c007e04b) c2bZ)
 (c2bU 0xd1c809d59585d1558d4498d050c26e9d950c481f498145cbb2a18813e73019b7865431027e4503841409291120c10a209844c034007e06a) (c2bN c2bZ
 (c2bU 0xa32a0433b21ba9ab9ab1099210854c3b2a18814ffc019a7684531209cc4a1405221141090c10a089208c064038207e04b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRRLR : E19B.Tree :=
  c2bN c2bTRRLRL (c2bU 0x8057345068175793863746746285232143210a98765423100df209530eca842601be40a69e19490c4037c424d3c329209806f882a98765431020bec89530eca8602417d90aa5a1d4c904038b0254b43a990a0071602a98765431020e0c03530cea86420141442a619d508c402528254c33aa109804a502b976854321009a8a172ed0a4682011d112e5da148c50023a214d343a9a1080502889a68752431009450934d0ea48260128a0a6d9e14d0840269244db3c2992080472449b67853214008e4858114210c094064038207e2a7) c2bTRRLRR

set_option maxRecDepth 100000 in
private def c2bTRRL : E19B.Tree :=
  c2bN c2bTRRLL (c2bU 0x43831a4832a0b9943b2b29a2c3ba328911a0854c3b2a190804ac04a9876543120095805530eca862041270066299d508c40244824c533aa1098048902a896753421006d091512cea684200a2112a259d4d0480144215d433a9a090025684ba86753421004ad05750eca4862011d812ea1d94904c023b015d43b292081846601ba78654321008a921730eca84620111212e61d95084c02224155cbb29a108033288ab976534210046509572eca6824008ca0aae5a14d08402192455c34a92188042244ab869524130084485421140a108c064038207e2c7) c2bTRRLR

set_option maxRecDepth 100000 in
private def c2bTRRRLL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc0c2eaace906c6eea8a6284846421712eca68421409406a5e1950c40a510c0d44b3a1a9084ea148a97685431028da283805411221141088c209108c064058407e08b) c2bZ)
 (c2bU 0xe4acca68ec0c4e8ace28a6648241750eca86420bdc522ea19d508c41970a24d343aa190832e0c89a7865423105ee189885409241120c10a209407024c007e08a) c2bZ)
 (c2bU 0xc20ce240e8cc4aca6486e648aa8621714cea86420ab5412e299d50c08557a815c533aa18092af501b79685432104c28896f2d0a8604296d10ade5a150c0492da20dd3b42a10189d3242ba7685420133a64838115092210c0c2094064039007e109) (c2bN (c2bN c2bZ
 (c2bU 0xe4068eccaea4ce8ca684286a4218094112051410a0c02a109208c064038807e00c) c2bZ)
 (c2bU 0x1d9418cd8194591dd5050c950884c2a25d950c0864c480dcc33a9a100c84441a8b7653401291e303811441121088c20a049406105842c007e06b) c2bZ))
 (c2bU 0xa6ecc0e4aac70ca8e4a28ce24886246152cf0a86420696812a59e150c480d2d014c33d29a1081aa8449867a53412035508530cf4a6820469e106dda614d0840c4a425bb4c29a090189482b768a53421033c8896ed14a6824067910adda294d0408cc220db43d2a1908179144b687a5431202f2285811241120c40a207024901c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x4c0ea2c4cc8ca828a6864a64218092111210c0c02a2094064050449038207e00c) c2bZ)
 (c2bU 0x5676057105736574673644123324210a986754321087b0a1350eca84206d96106e61d94c9042273025d43b2a098144c601b879654321077c9116f12ca84621119212a5e1950c805db240c5cbb2992084412449b867543102732483805411209140a208c064052038407e12a) c2bZ)
 (c2bU 0x380aa030aa89babab239b31911a21085cc33a9a090376c02b98675341026eb802f530ca86240b5620aae1d950c841ba30155c3b2a1900b736017b86a5431205b64854212110c0a2094089064050838207e0ca) (c2bN c2bZ
 (c2bU 0x26064675173237546154332542109a8675402319bb40572ed0a82047331106a61d94d040a3414454c3b298821492282a98765321049a05038112031210c0c08a049406404a038807e0ab) c2bZ)))
 (c2bU 0x8ec2046ecad0e68d06c6aef08aa4628421530eca628404a280aa61d94c500894500d4bc3299208126884a978652143024510552f0ca4280648a206e61d9508c40812485cbc32a09900c2482b9786541302184903730cea84620481142e5da1504c808ea215cbb42a098111d4419a86754123022e605350cea8240645cc06e5da1508c407e1285cbb42892180ba242b97685124031744838112210c0c08a4054039007e208) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x7105637655764764335424211230a8796543201a2d1036f12c8a6421439142de25950c80667a20cbc5b29a10850b0c8a78965432109701838054112210c0c40a1090868452034007e0ab) c2bZ)
 (c2bU 0x1c4158099d515cd59d8d0d094490c42a61d94900c610c845cc33aa0990414450ab7865320417c650574f0ca62048eeca06e9a1d50c409c81285d343a818a1391242a976850321467a4838034091210c0c10a0494064038807e0ea) c2bZ)
 (c2bU 0x172562656517084733544361354220b98765432105b1303136eca86240b5e42226dd95084c16b480cc3d32989202d5882897a65413025a91031374ca82640b4c61226e995040c9690c0c3d5b2992082d10c4789b65321405a01858214090c0c82a049406405102a007e12a) (c2bN c2bZ
 (c2bU 0x1c589914145c9855d914d084d188c25e2994d04825e440c3d5b29a1084bb18186b795341209742918414112090a0c82a209106405041c007e06b) c2bZ))
 (c2bU 0x6052706845761424765347351343252109a8765423103e7209152eca8264071240a6a19d508c40d54224d433aa1188173842ba7865432104a2c0574f0ca86402941806e9da14d08410ca245d433aa189020d442ab786542310496505821411140a409086204c038207e129) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20ca0a8ae68cc6a6c4a82846421805403209141090c10a409206204c038207e00c) c2bZ)
 (c2bU 0xc28ed00c8eca6b08ce6aa684246421530eca8624102e10aa61d950c40a05c20dcbc329a09040b442b9786534102816883750eca86240eccc0aea1d950c409d9980cd3c329a0903b32829a786534102766503809421241110c10a209404c038807e10a) c2bZ)
 (c2bU 0xc60e2c8b0a8cec8a8e6ca824644261512cea86420e9e122a619d50c80572c20dc53b2a11883c6504b8976543210788a03730eca68420ef9222a61d9508c05dba40cc53b29920838514498a76541302634283805441221108c208c061058434007e10a) (c2bN c2bZ
 (c2bU 0x1841955d8dd951d90d0d4848d084269e194d080677c40dd43b29a0904a54419b8675432018f04838114052210c0c20a0894064051038407e06b) c2bZ))))
 (c2bU 0xca202c8c502ea46ee8aca6c4866a821172eca684203568122e5d94d04806ad015cc3b2a19080a2490b978653241011c90972f0ca6428023920a2e9d9490c406a18245d3b2920980d43028ba765341021a6603172eca86204348a41eea1950c804651423dd432a18108ca2828ba765431021a2503883221140c10a404c039007e188) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x82982b94232933b1a3229909218854c3b298a01504444a98675310429fe885350eca682413e8a2269e194c8502789414d433a9a0904c62489a8675421309664858034092051210c0c20a1094064038207e0cb) c2bZ)
 (c2bU 0x6064756578148538647431342523210a9786542310818c0952ed0a8426101180aa59e150840dfbb00d43b4aa0990411444a98675431205cc611350eca82640ea0c126a19d5048c18898154bc32a18903262889a6875321406f4505811421241109084a209404c038207e12a) c2bZ)
 (c2bU 0x617012656781365464775325324432109a876542130583405350eca84206b06806a25d94d08415428453cc32a1098244502a7986542103488a0352f0ca684208c9122dda255084c10aa215bb44aa1081a154419a78654213049450534f0ca84206928a066a19d50c8414b1244d433aa09182172429a86754120342e4838092211110c0c2094064038807e1a9) (c2bN c2bZ
 (c2bU 0x55046701735675346516243324210a987654301294ac03811421205141088a409206104c038207e02b) c2bZ))
 (c2bU 0x1c0518194559cc919e1c50d1494d0c8582a61d950c84105e00d3c34a9218820a848a876952340141308370f2ca84260821242de2594c810503a40c4bdb29a1081ab288896b75324102a250930f6ca26804520a069e2d95084c0bb0c853c5b290a18184184a78b65310422b8303421241104c40a108886841c007e169) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20ac0aca66c8ac868ca42844621803411221141084c20a409106084c038207e00c) c2bZ)
 (c2bU 0x616754076352667358422543132410a98765431208bf805530eca8620517f006a61d950c481fea2154c3b2a18813fd4418a97654312077c505152eca86204ef8a062e5d950c8421d9284dc33a9a0903732429b8675341026e64834092111210c0c10a2094064038807e12a) c2bZ)
 (c2bU 0x39a833903b0b1aa132ba0a29219188544bb2a1881394901b9867540312722c0372cf0a86420df1122e59e1508c41b7220c5bcb29920834b2849a68754230168e5038094051410a0a409206104c038407e0ca) (c2bN c2bZ
 (c2bU 0x3ab039830ab2a9a2a30a11a1319084d433aa18904e5a01b98675341209d68918092411110a0c20a049406104c038207e04b) c2bZ)))
 (c2bU 0xc20e4a30c4ca02c8ac68eea6684a862134ed0a684024fd81269da14d00849fb014d33c292081942601a9768534210286b21530cea86240505612a619d50c840a0ac1544b3aa1881106510b987653241019ea09730eca6428033d40ae5e1950c840822485cbc32992080cd484b978653214019a90572f0ca6420834d2065ea1950c840510c84c53b2a118808e18498a7654213011c3058114212831408c064059007e208) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe2c062c8a8c2ae6846aac4264818034412090a0c04a408906825103201c007e00c) c2bZ)
 (c2bU 0xc0c62ecaea8c50a4c6f08a826448621350eca842070a9522a5e19504c0a14aa2544bb29a090422508a897653142084ca09530cea68240ff1122a619d4c50820ca2254c33a990a040d44298a765423107d43210f52ca68240f5c6226299d504c81b28a844d33a9a09033914889a675324107282898034112051090c0c2094064058207e18a) c2bZ)
 (c2bU 0x7065306155734577547361244326210b9867541032669802f530ca62480caa20aea59d504c8199b025d4b3aa08193326017ba695324106504894112090c0a2094088464052038207e0aa) (c2bN c2bZ
 (c2bU 0x230398822bb2aa1ab228931a119084d433aa19084c56089a876541230982c05530cea8462131d112a619d5048c266a214d43b2a19084872889a87654213099c505803409205141090a409206204c038207e0cb) c2bZ))
 (c2bU 0x41b82b93932b18322b2a0a12189904c53b22909827090298a764521034e1203750eca842609c180aea1d950840d38300c4b5d2289182700c2896ba4512034e0183891421140a409207084c02a007e0c9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x170426523355463642156423109b786453120a3f4038092111410a0c10a409206205044c038207e02c) c2bZ)
 (c2bU 0x66057401476547665415432233210a98765341028ecc03811421241109084a208c061054038207e02b) c2bZ)
 (c2bU 0x3821b0339230a933a2b1a0a91aa190845cbb29a0903dea028b9765341027bb4034f0d2a68240caa10aae59d50c481ef30155cb3aa18813dd601b7896543120654905809211140a208c06405104a038207e0ca) (c2bN c2bZ
 (c2bU 0x253452231566541463652134087a965421039f91038054092110c0c40a2099068252034007e02b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRRRLR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc04aa0e2cc8b0e84c62864a6c842134d0ea84621370a1269a1d4c8502589414d33c2a11884f92449a6785321409324858054032091210c0c109408a064038207e08b) c2bZ)
 (c2bU 0x1cc19558dd9cd204dd194495108c4829da25504c8203c225bb4c29a090404488b67985431207fc90370f2ca82640e98a12e1e595048c17214153c4b2a1890351188a7896542130642305805411241120c40a088a06821c007e0ea) c2bZ)
 (c2bU 0x856706530675416252875374143224310a987654301256f403712eca42680a8140aa25d944090d1da80db3c4a98a10290444b76895213404528856ed12a2046882d10669e194d08411d1444d3c329920829f2849a78653120447250334ed0a6842082092269da14c9041139224d3b42990a028f2429a86754120340e4838112091050c0c209406403a007e1a9) (c2bN (c2bN c2bZ
 (c2bU 0x381bb2bb2a33a29b21a90a1118854c3b2a19085234509b786534201a444918034052111210c0c08a4091062054038207e04c) c2bZ)
 (c2bU 0x1d1819d0d8d198551d4548c9450c81e26994d008652440d43cb2a1900c9f481a987654321093a8a18114212090c0c04a4068254032019007e06b) c2bZ))
 (c2bU 0x1419cc1cd595991c6194dd4d049108c4826a1d9508c04e94a24dbc32a11809cc94298a7654231038b209134eca846206fe40a269d9508c04dcc80d4c3b2a1188189844a98675413202c1085714eca86420775422e69d950c840ed2815cd3b2a19009d7501b97865342103c491170f4ca8624077920aa619d4d0840d78a45cc33a99208153144b8967541230292285821411140c088c064058232007e1e9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe0c6ce82a48c6ea2ac688a464218094032111050c0a2094089064052038207e00c) c2bZ)
 (c2bU 0x616715701366546735475243432210a97685341208b380552ed0a68205167006a59e14d0481fb22154b3c29a0813f64418b976435210876611350cea68420e38c0a6a19d4d0805c7180cd343aa19083a52829a68754320174a503409221141090c20a409104c038807e12a) c2bZ)
 (c2bU 0xe0c2a0ac2a2c6a8a6e8ec864486e421730cea84206e1b005e62994c4901acc413d44b2a0901b54881ab87654132070ac09750cea84062e11805ee9a54c90417f1223dcb52a10983672427b9685421035a44834112090c0a049408a064052039007e10a) (c2bN c2bZ
 (c2bU 0x70716365457635752653164422130a89765324109bea094f2d0a6824125d122a1da54c90426aa22543b4a990a046d44287a9653241096e3098034092051410a0c409206105822c007e0ab) c2bZ)))
 (c2bU 0x83918228bc9b2a3411ac3b349c32291890543cb2a1188120884a879654213024110550f2ca84206482206a619d508c405bc2254c33aa10980b7842a986754210316f0836f12ca84620481212de2595084c0902415bc4b2a1081920481b896754231016e889712cea842602dd10ae259d50840c5ba20cdbc32a118809e2849b78654213013c50536f0ca84206278a069ee19508c404f0c253dc32a109809e182a7b8654210313c303811441220c20a406901c007e248) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc1960cd605d9d1519c5518908c842a25d950c8428c280d44bb21a90850f188a7968543210a1e2a1809421205141090c109208c064058207e06b) c2bZ)
 (c2bU 0x1490499408d994d15d904cd48502a61d95008c614d00d3cc32a09183e8190a798654012379c3038092051110c0c20a4098468854007e06a) c2bZ)
 (c2bU 0x3928233c2a438b2b23b10a1a919890544b3aa1908311902a8967534201621203530cea68420c2540aa619d4d080583280d43cb29a1082ee482a97685342105f4285821441109090c108c062058234007e0ca) (c2bN c2bZ
 (c2bU 0x3b08c3b2ab822b42922a119a3091854bc32a19084c0888a798653241098910970f2ca8246131d20aa59e150c482318645cb3c298a1047e0c4b96785312408de1858034412050a0c10a088c068252034007e0cb) c2bZ))
 (c2bU 0x617354817675280168273655432214309a7865413024cb40352f0ca8462097cb22a5e1950c8412b16254bc32a11882552c18a79653421049451114f2ca64820904a1229e5950840d1f140cd3b429a1082282489a768532410414489350cea842068249065e29950c840f78c843d4b298a101e0184978a65412033a830330f4ca864205fc34261e994d0840d18644c3d329920816a0c4987a65321042c21838092111050c0c20a8494064007e229) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x40ca0c2a6a86c4828ce66844a21805421203141090c08a409206104c038807e00c) c2bZ)
 (c2bU 0xce20c2caaca290eec8a8466842461512eca604831ae20ae25d94d084236a445cc3b2a18904620c8a89765421308ca1858034412110a0c04a208c068250834007e08b) c2bZ)
 (c2bU 0x8c06ec2ca8eca8eb0a8ea264844621152eca68420f5e222a25d950c085e732154c3b291820bc4602b9876524310740891730cea40826b85112e259d48050d842214dc33aa01893862509b8675203416dc4858034092050c0a4092061054038207e10a) (c2bN c2bZ
 (c2bU 0x67036156654857743554132243120a98765432019e6a89530eca860433d550aa25d9508c4278282544bb2a10984ef502a798653421098e89152f0ca846211b5112a5e194c810642a2144d3b2a118848414489a765421308d82858034092211050c0c2094064058231007e12b) c2bZ))))
 (c2bU 0x2833a301c0baa303c122b29321a8991218854c3b2a190810cc04a9876543120219805530eca8620442f00669e19508c40855024d3c32a109810aa029a786543102198a8934f0ca8602433150a9ee1950c84080a8253dc32a1890101502a7b865431021f8a034cf30a684203d5122dda25508c407a2225bb44aa10980f444287b965423101d83090f72ca842603b060a5ea1950c840720a844db3aa118808014489b675421301002852111210c0c2094064058207e248) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x219e09d841c55948d4905510cc2ea1d94d08428486454c3b2a18904ca0c2a98765431029941838114413090a0c88a209406105202c007e06b) c2bZ)
 (c2bU 0x2407565087133676246451645323210a9687542310834c0952cf0a82407059806a1da550480e0aa20d4c3b2a19083103089a8675324107be609512eca84206c3cc0669a1d4d08419d1444d343a99208381284a8796542103672503811405241121088a209404c038407e12a) c2bZ)
 (c2bU 0x876507651658742753483262314431209a8765413204cf105350eca8260499e206a61d950c841569a254c3b2a1900aaf342a987654321055e683152eca84620b20c122e5d95048c16218145cbb2a0901ac43019b86753241055048936ed0a8264091090a6dda1504c0922120c54bb2a11882811849a8765412303b6305350eca8240676c6062a59d508c40f60a24d433aa09181c31429a8675412033862838094112210c0c20a4099054007e229) (c2bN c2bZ
 (c2bU 0x6251404673547324531456272310b9876543120966c03809421241110a109408a06044c038207e02b) c2bZ))
 (c2bU 0x999d20551cd8189614dd951504c8c482a1e59504c811c601543cb2a1180a37c01a789654321046091150f2ca824608ad20aa1e5950480d13a40d3c34aa1188231444a876954213045888512f4ca864207a0a2225e995048c0ac14143d4b2a1908191188879a65412302d2305441221109090c20a406821c007e169) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x12071612756574564343253210ba768543021a368a18052211090c0c02a1094064052049038207e02c) c2bZ)
 (c2bU 0x19c8196019c551898dcd5050d4c90842a59e1504c0a0a420dcc33aa189041a448b976854301282c883750eca64280f94c0ae61d950408df1980dcbc32a10983f0282b97865410237dc503805411241120c08a209404c038807e0ea) c2bZ)
 (c2bU 0x46eae0c280a24ec2aec862ac8486640f536ca46280eb4a0a2e9d9500c496912845d3b2821892e92488ba765103426824851356ca64820eb46126add95004c9748a84d5bb2820992d21489ab76501432682289883441205110c08a409206021c007e10a) (c2bN c2bZ
 (c2bU 0x3606154765675637451423422310a87965421309cf0a152f0ca8426122610ae5e194c9042773025cbc32a11884bb244b97865420319a4485803411241108a049208c062054038207e0ab) c2bZ)))
 (c2bU 0x18b3b23b0c2a0420b1abba1aa119092854bc32a190816eb02a86975423012db603350eca648205b28126a19d508c40b5d014d433aa118096aa0198a765413202d3205314eca846025a240626dd950c840b398444dbb2a091816630289b765412032ca60312ed4a84620590912259e95048c0a692153dc329a108164188b7a9654213029e305821141090c40a089825202c007e1c9) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xa0a204aec4a8ac8c28648466c21821411241105082c08a108c062054038807e00c) c2bZ)
 (c2bU 0x1046c0e8aca0a82e84c8a628ac466241512cea6824111640a6299d4d080622480d4c3b29a108443502a9876534201882a0370cf2a864210d5142a5da150c481ae221543cb21a9084331888a79653421068c305809441121090c109406205822c007e10a) c2bZ)
 (c2bU 0x1c1854194585d18895951c90cd094c42e619d5040c9a2e00bc4d32a1188344884789a65421305e5104f530ca84026b72206ae1d950048da1b00bdd34aa11883422447b9685420136824834112210c0a0894088464052039007e0ea) (c2bN c2bZ
 (c2bU 0x1606356477576456352341423210a98765431209b14038092111210c0c10a2094064048438207e02b) c2bZ))
 (c2bU 0x38c31830a9bbb29b23c49a2c2a121189054c3b2a189028dc44a987654321051b885530eca86420a33106a61d950c8414de0254c3b2a189029bc02a987654310253580352f0ca68420a46112a5e194d048148c2154bc329a08128e841b9876543210522889730eca86240a4510ae61d950c40947220d4c33a9a108269148ba867543210306289750cea8624060c50ae5a1d50c841348684d343a9a1081830c49a687534120306185421241110c10a209407024c007e249) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe2cca4e8cca882a4646a86218114212091050c0c88a2094064051038207e00c) c2bZ)
 (c2bU 0x172641520624165524331465309a6b85341208fe185811483221140c08b028c064052029007e02b) c2bZ)
 (c2bU 0x2c01b8b2b3913c22c33a20992921884d3c32a09813ea881a89765413207d0c89314eca84260fc9906ea1d9508c41f83025d43b2a09813ee601b9867534120614891712cea62840f75112e61d950840d83a20cdc33a9920837c2449b8675420136624838054112090c0a4092062054038407e14a) (c2bN c2bZ
 (c2bU 0xc2acc1086c88ea6aeea642648421530eca862053fb006e9e1950c8424f940cd3b42298904e22509a7685342108d4483405221141090c10a089208c064038407e08b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRRRL : E19B.Tree :=
  c2bN c2bTRRRLL (c2bU 0x2549d9d41a0919500d1c5a091e1c9944d0c842a619d50c480314c254c33aa1908062982a89765234100df209512eca462801be40aa25d949040c36c80cd3c32a118806c8849a7865421300d9105530eca468201a1812a61d948c5003430154c3b29a08105e548a97865341020baa8952f0ca6802417550ae25d94d0840282845c4bb291a0804a504b8976523140094a05712eca48206105406e5da14d08401c2245cbb429920802b444b97685321400568850f52ca864200a46421ea594d08401b0c443d4b29920802818487a96532140050304f34d0a8642012c541e29a54d0840218a43cd34291a0804214479a685231400842858214110c094064058207e367) c2bTRRRLR

set_option maxRecDepth 100000 in
private def c2bTRRRRL : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x18195618e1c5515dd184d0950c8842a25d9504c828028253cc329a1084cc188a8976542310972309512eca8426128c60aa619d50c482718a854c33aa1188493144a98675421308d22858054092031210c0c2094089064058207e0eb) c2bZ)
 (c2bU 0x1c5018555115d8d61e185d8c94c90482a5da150c481fe600d43b4aa11883fa444a86795423017f2882f50d2a86420d80521e69a14c5081a30a23cb4522899039f0d07968a543210602191421241109084c10a209407024c007e0ea) c2bZ)
 (c2bU 0xcaee0c4aac0ac8b28630ce4626488624152f0ca82460ace20aa5e19508c0558c40d4c3b2a19082af4c8a987654321056098552f0ca86420aa5222e5e1950c48152a415cbc32a18812a0481a976853421053689172ed0a8624088910aa25d94d08413e0c454c3b2a11881e21849a8765412303c230552d0ea846209b834269a1d4d0840c886454b43a992081890c4a97865412303101858094112210c0c20a4068254007e209) (c2bN (c2bN c2bZ
 (c2bU 0x181855d915dd59214490d0c8c842a61d950c40a91b00d4bc3229908520248a9786543210a364838054092111210c0a409108a062054038407e06c) c2bZ)
 (c2bU 0x60ae28ca8caece6e8cc82a4644261512eca8462126d4129e5a14d048244a24543b4aa1018c8344287a96532410926309803441205121088c209406105822c007e08b) c2bZ))
 (c2bU 0xc202caace2504ce4e8ca8486a8662156f0ca8642074d8426a1d950c480e6b013cdc32921809d230879b86521430396604f350ca42806744c0625ed950c840e81483cc5b29a1081c9282798a653420139e503883409221140a409104c038807e109) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe8e2c80aceca6c8ca28446a6241803411221141084c209088c064058231007e00c) c2bZ)
 (c2bU 0x38b02b0b9bb2a329bc0a2a921a1909054bb42a1890452c02a97685431028a580370ed2a8624114510ae1da550c40a28a20bc4b529a1084321487a9685432106d2284f52d0a86402da4505e5a2914c842190683d34c2a19083670c27a6985432016ce183411221141088c20a409107084c007e14a) c2bZ)
 (c2bU 0xce282e4c0ecae6a8ec6464aa688421730cea68240df300ae619d4d0409be600bd4c329a0903008827a986534102601103752cea86240ded80aea59d50c409bdb00bdc352a18902f02427b86a5431025e04834092110c0a2094089064052038807e10a) (c2bN c2bZ
 (c2bU 0x1a0418c21d15915d8d548d0508c8426a19d4d008670500dcbb42a1810cc7441a98765341028d45038092111210c0c10a049406404a038807e06b) c2bZ)))
 (c2bU 0x7546655471680638275643852721334120a987654231026f409530eca842604de80aa61d950840c9b500d4bc32a11880db884a97865421301b7105530eca86420410d22a61d950c084829a254c3b2a19009053428a976543210266611152cea864204a8c122a59d50c4809518145cbb2a1881118301b97685342101fe49172ed0a846202f8912e5da15084c05f121545bb29a1080ea188a7b865423101223094f70ca8426024460aa2d9d4d0840500a4545b3aa118808c144a8b675421301182858112210c0c20a4098254007e2a8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc20cecea6cae8e8a686a42468421530eca864033ba206e61d90d4842892245d43b29a100cc24419b8765341209c84838054212110c0c08a2094064051038407e08b) c2bZ)
 (c2bU 0x160656556483772672342435314210a8976543120851211512eca86241096406e61d9508c4208a225bcc329a1083ed188a789653241077e3096f12ca84260ee060aa25d950c481a98a4544bb2a0990338144a89765421306462858054091210c0c10a2094064058207e12a) c2bZ)
 (c2bU 0x651765173646053778454322135420a98765432105ef485530eca86420bda9062a59d50c8417ad01454b3aa1900af4a0197a685341205e70852f4d0a68204bca106ae1a550c8417892155c34aa1900af02418a67b5341205d0185811221140c08b028c064052029007e12a) (c2bN c2bZ
 (c2bU 0x1205656472563743636451423210a98675431209834038052111090c0c10a209406404a038207e02b) c2bZ))
 (c2bU 0x67151662504364517365324452130a98765314204bd405530eca4680296a212a61d944d0092a440dc53b2921881ca188b8a765324013fe3098112210c0c08a4098468254007e0a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x606567155746754142534323210a9786435210a3a491805403211141088a209108c064052038207e02c) c2bZ)
 (c2bU 0x488664ac2e8a84c2a6cc4a821809421291140c10b208c064058407e00a) c2bZ)
 (c2bU 0x181d48599549d8911d504c8d50c422a5d94c9041e8c82544bb2a09903cf902a97865423107951058114210c0c84a2094064050838207e06a) (c2bN c2bZ
 (c2bU 0x52142665562465641352331407a9865341209eb1118054092030c0c40a8892061058434007e02b) c2bZ))))
 (c2bU 0xe30caaea0c2900ac512c46e6e8a68442861530eca86420386a0aa259d4d080470540cd43b29a1080dfa029a8765342011bd403530eca6842036e222a61d9490c406c44154c3b29a1008d6881a98765432101aa5a1530eca8642033cb12a61d950c840681615d43b2a11880c4290ba87653241017c509750eca648202f4a0aea1d94c90045c940cd3b42a19080b42509a86753241015648934ed0a642802a890adea194d0840528c45c53b291a08093184b7a8652314012430570d2ea864202043429a1e54d08403e0645434ba992080760c4a76985431200ea1858092210c0c10a8294064007e308) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x19919408d858dd144914cd485021ea59508c067e8c843cd32990a04f318278a965312049e63038054032111090c0c20a4099068854007e06b) c2bZ)
 (c2bU 0x420656827457381577461563423120b679854321082c90372f0ca82640f78a12e5e195048c1849415b4c3aa099037e184b6987541230666305805421241110c40a208886821c007e0aa) c2bZ)
 (c2bU 0xcaca0ea2cca4e708e6b084c482668241350eca86420ace242a61d950c8412e9a1454b3a918a02c53028b976542031570603370cea482609389226a19d4c85015292144d3b2a11881f719098a765314203b4309314eca642809f860a2699d508c41440a84c533a98a101bf14498a675321403e42858054092110c0c20a4098254007e189) (c2bN c2bZ
 (c2bU 0xcaea6c8c0ca8ac64268826a4418095052210c0c10a829406404a031007e00b) c2bZ))
 (c2bU 0x816601475746506533148746245332120a789654213044d8054f12ca86402897006a1e594d08410ca44543cb2a1188212484a789654213041a9054f12ca84206821206a1da54d08411022453c34aa091821a442897a654231031250912d4ea82460580a0a1e69950c840d80c443cd32a1188156184879a6542130296305411241121088c40a206821c007e1a9) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xcc6e0e82cac8a6c2a4688a464218094032051110c0a2094089064052038207e00c) c2bZ)
 (c2bU 0x189885994dd09d58d0d0555048c26a1d9508c4216c41544bb29a100bd41889a87654123079e3058094112210c0c20a4098268854007e06a) c2bZ)
 (c2bU 0x189411d995a105e0911d4514cc884c2a619d50c841d1480dcc3b2a09183a3502a9867540231734a0352f0ca68240d89222a5e194c8501b624154bb42a091839f150a976853142069e289809441121084c208c061058234007e0ea) (c2bN c2bZ
 (c2bU 0x46767464071537573615323522140a987654032196f08950f2ca6048334610aa25d914804e708a85bcc32a0099486142b79865401238e0283803441211120c209048c060859034007e0ab) c2bZ)))
 (c2bU 0x65605418750784265484367623312423109a876542130289105350eca84206512206629d9508c409e3244c53b29920093964298a76532410272c83350eca486204d18226a1d944c90095b014d43b28990212b60198a7654231026ca21314eca624804b540a629d94c481096a80d4bb42a19080c8450a9768534210204891530cea6428030910aa619d4c841061220c53cb29a1081092888a7965321401ae50514f2ca6420835ca0669da14d08408a9244d433a990a01132429a8675321042264838094212110c094064038807e2a8) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe2c062a8e8c2ace846aca426481803441221090c10a408a06825043081c007e00c) c2bZ)
 (c2bU 0x43282b9c32ba28b41bab20921a118904c53b2a109843e90298a7645320187b203730ec8a46210f1412e61d9144c821d2815cc3b228981438501b968754231086a90972d0ea82460ea920aa1da514c841d20a454bb42a1188433144a876945231073e2858114091410a0c208c064058232007e14a) c2bZ)
 (c2bU 0x39a3032282b1a1b31a28a118912844b3d2a118832e244a78b653421065c311821505241090c40a829086201c007e04a) (c2bN c2bZ
 (c2bU 0x1d1819c0595cd1598d048d4d490842de5a14c48126a220d4c3b29a009471288a987653201497a5038112031210c0c04a2094064048838407e06b) c2bZ))
 (c2bU 0xe0c6aca070e908a2ca68ae8c824462c41134eca64820a12412629d9504c81404814c53b2a1180a7b9019a8765423104ed089350cea826406ce10a2e5d95084c14418145d3b2a1900a863019b8674532104dc4a1370eca8624060090aa1ed950c840e10c45c3d32a118828a184a97b6541230378305841411120c08a209825402c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x703556747657634645321243210a9786435120a3e8918034212111050c0c08a2094064051038207e02c) c2bZ)
 (c2bU 0x2b381b32b1b3c0a3a28921a29099053cc32a1890481881b79865342109089038114092410a0c04a208c068254031007e04b) c2bZ)
 (c2bU 0x62e6e02c4c48c2aa8cc8a4a28661570eca86420fa4c0aae1d950c805f4980cdbc32a11883e92829b7865423017d2503821411241188c08a909404c032007e08a) (c2bN c2bZ
 (c2bU 0x2ca4e0cae4e8ae8c668a428c6421350eca862413e6122a61d95084c24d4215cc3b2a18814da448ab7865413209f6509809403241120c04a209406104c038207e08b) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRRRRR : E19B.Tree :=
 (c2bN (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x20655646317875327513564423210a8976534120a0aa03805409221141090c209108c064058207e02b) c2bZ)
 (c2bU 0x7160651577654674383153254432120a976854320181d80350ed2a84620ff5112e19e550c841fca20bc534aa190835914879a68531420688288f12d4a80642c54505e5a29144c81cc0683cb54298a102fe0c47869a5403215a4183409221141084c20a409107044c007e12a) c2bZ)
 (c2bU 0x672506477084164623565743135432210a978654321053d0a172f0ca42680af180aa61d944108d5a300d3cc3290a18216444a698752134052a885530eca84620a20c422a5d94d0480e2184453cb29a1081c72888a796531240500505811409205140a409204c038207e129) (c2bN (c2bN c2bZ
 (c2bU 0xa2084caece686248cc84a6a218034112091410a0c04a209108c064052038407e00d) c2bZ)
 (c2bU 0x4818d91d49551cd5958d0508c842a61d94c409253d00dbcb429a090485448a987654210391e5038092211110c0c20a0294064048438807e06b) c2bZ))
 (c2bU 0x50062ec20e84cf0a890a8ace8c62a4641750eca862407f140aea1d950c408fe280dd433a9a1081e7448ba8675431202a8885750cea86204551106ae1d950c480f898155c3b2a18811f1301ab867534210324491570cea862405a890aae19d50c408b5120cc3d32a1098200182987a6542103400303841421211188c089205402c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xe22ee44c4cc246a886a2a861883421211140c08a409207024c02a018407e00c) c2bZ)
 (c2bU 0xc0ec8acb0e286aec8ec862684a4642152cf0a8246116d80aa59e150840e29b00d433ca99208407444a87695421308ac885530cea68240ea0c22a619d5048c22298154bc32a190843e290a978653421072e5118114092411050a0a209404c038207e10a) c2bZ)
 (c2bU 0x8506812456737576382731244523109a8675342106f520574d0ea86240e4d80ae9a1d50c409c9300dcb3c2a19083534429a687534210714505809421141090a409206104c038207e0aa) (c2bN c2bZ
 (c2bU 0x280c2b082ea8aeaeca6c4846426150f2ca68241292206e259d4d008672a80dbcb42a19084e215098b675340129682838094212110c0c4092089060458834007e08b) c2bZ)))
 (c2bU 0xce6406ca4aca8ce30e4668e28a4862134f0ca6820450660a69e194d0480a0cc0cd43b291a081409049a876523041277205350eca460284ee406a5e195080c49cc4154bc32a1009939881ab67854213027ec0556cf0a842064fd805e26994d0840690c443d4b2990a00ca18287a965321041943038114210c0aa094064058807e188) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x70253606547674753265324413210a8976541302a32889712eca802653fd10a9e6194c90428b0c24c53b2a1908511150a89675324109b82898034092051210c0c20a1094064058207e0ab) c2bZ)
 (c2bU 0x2ce2cc406c8aec8e6a6a488a426152f0ca826410b624269e1950084e14c40d44bb2a11883e619089a7653214079a3058054092110c0c20a4098868254007e08a) c2bZ)
 (c2bU 0x1c05181854d85dd5915d594c88d10842e619d50c84191e045cc33aa1081b22c017a89653124062d105570eca84620c85812ae1d950c04990300bdcb42992082f92447b8695321406284854212090c0a049408a064051038207e0ea) (c2bN c2bZ
 (c2bU 0x7257563505644264165213432079ba85342019961918095052110c0c10a829406404a032007e02b) c2bZ))
 (c2bU 0xbb030b932bab1ab41ca23942a119a09054bc32a1188267890a97865423014cd103530eca8462098d322a61d950c8412e26254c3b2a190825d4c1a978653421049a911530eca64820911212a5e194d080520240d4c33a9a108234448a986753241044288952ed0a82604875106a25d9508c40f78c84c53b2992081d5184a89765321043a830352f0ca864205f4342a5a1d4d0840d086454b43a992081680c4a96875301242be1838054092110c0c20a4068454007e249) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xc08c02ccee8aca62a4686a484218114032051210c0c08a408a061054038207e00c) c2bZ)
 (c2bU 0x3ab03213bb2b30aaba0a11a989a1043cd32a1890475881a78965432108e09038114212090c0c40a2068250434019007e04b) c2bZ)
 (c2bU 0xcae8c0e86cca90e2b06ca6284a2446114f2ca68240f6e22261e9950c841eb440d44bb2a18903d02c4a897654321079a58536f0ca64820ee0a11ee6194c8501dd141453cb2a09903ad2818b9765324105dc489370eca64280b5c90a269d950c481aa8644d43b2a09902d50c48a9765412305d81858094212050c0c40a8292061034007e18a) (c2bN c2bZ
 (c2bU 0x730627241675866531524453312098a765431209f3203809441121090c20a049406105822c007e02b) c2bZ))))
 (c2bU 0x382b0b02c09ab40ba12bb9339a2a191218854c3b2a0918116c02a987654120322d80334f0ca8426045a80a69e1950840c8b500d3dc32921880fb508a7b86513420172a054f70ca268042e5406dda25490c4058a24533cc291a080f3444b768951324014c8856ed12a26408299105ea2d948d0407d9423d45b28a1900b92827a8b6514302172502d52f0a486203cc921ee1a548d040589223dc34a891a00a62427b86951230414c4832091110c0c209406403a007e248) (c2bN (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x203b0aa2bb32bc1a1b18932a1190854c3b2a1098513602a9876542103a20c03530cea826413ad112a619d5084c287a214d43b2298904eb2889a876451230a1e5058114092051410a0a409206204c038207e0cb) c2bZ)
 (c2bU 0x59159c19cc95949e0dd54d0848d042a619d4850c20922254c3b2891a03f44428a9765412307c2521172eca46280ed0a0a6e19d50c841a39284d43b281218b892448a9765013426644854032051090c0c10a2094064038207e0ea) c2bZ)
 (c2bU 0x540634356426156345123652140ba76853210459ac038114213030c0a4098468854007e029) (c2bN c2bZ
 (c2bU 0x1d405819558d5918d0c5090948c42a5a1d50c08653c4454bc32a1018cb1882b9867541023964a03809421241082c109208c060454038807e06b) c2bZ))
 (c2bU 0xac0ac4eae2c0ca6c68f10e48682482461570eca8462091580aae1d9508c0522300dd3b429a108231448ba76854312042688556f2ca6482090ca12ade59504c812114155bcb2a1180a4128197a865423104043092f70ca864206f460ae9a5d50c840cd8645d34ba992081780c4ba6975412302ba185809421283140a409206104c007e189) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x601657435735674514233422610a9876543021a384a18034052111210c0a2094088864051038207e02c) c2bZ)
 (c2bU 0x4cce8802ceec4ca6e68a26a8a64421530cea86421072122e5a1d508c420e2224d43b2989203f1302ba7865321407e2505805409221140c10a409204c038207e08a) c2bZ)
 (c2bU 0x194161c5159de1d8cd95cc49108c842a259d50c841bbc28454bb29a0903948489b876532140776c0550f2ca24860edd212a1e59448d01da2414dc33aa11883042508b976503241734485803409205140a208c064051038207e0ea) (c2bN c2bZ
 (c2bU 0xc206eeccae8caea86a6848244261314eca864033c6406e25d950c842752285bcc32a1881473441a79865341209422838054111210c0c40a1090862058434007e08b) c2bZ)))
 (c2bU 0xe042cc4c102a8ea6c2a70ce8a86628441530eca86402656a12a61d950c084cad41544b3aa1881194a819a68754321032740934d0ea8624064e80a69a1d50c408c9500d43cb29a108191884a879653412032310550f2ca6820464220625ed94d0840c794244bdb29a09018f282897b653410231c50312ed4a6842053891225da94d0480a71215bcd329a108150184b79a65341202a03058112410a0c40a829206101c007e209) (c2bN (c2bN (c2bN (c2bN c2bZ
 (c2bU 0xec2026a868c2aac84a6ce4264818034052410a0c40a108886825103201c007e00c) c2bZ)
 (c2bU 0x32829bb32b0aba3b43a189a1211098544bb2a190844b888b897654321089aa03730cea8642110d122a61d95048c1d1a2144d3b22990843a15098b675314206a62898094212050c0c4092061058234007e0ca) c2bZ)
 (c2bU 0x10a80ac6ecae82ac68eca824c6846241314eca84620d9a406a259d4c9041a9a82544b3aa091834e502a896754230168aa0370f2ca62840bd5212a1e595048c1b12414d3b429a0903551489a7685312406b4285811405141088c208c064058232007e10a) (c2bN c2bZ
 (c2bU 0x650236751767537421243546312098a675431209b92038094211110c0c40a048a061058234007e02b) c2bZ))
 (c2bU 0xddc194c1855d499920c9cd50905504c82e9e1950c84152b015d3c32a1900aa4601ba768534210522891750cea8624083910aade59504c815194155bcb2a1180aa228187a965342105143110f52ca862406f060a61a9d50c841358685d34ba9a10818f0c8ba69754132030a185821411283140a409086204c007e169) (c2bN (c2bN (c2bN c2bZ
 (c2bU 0x160574656374637534621324210b9867543021a3c4a1809403221141090c10a049208c064038207e02c) c2bZ)
 (c2bU 0x1c54de18185cd945d518d0854890c1e62994d008649c40c3d5b2a1810c9218196b785430128f8283841421209090c88a209046405101c007e06b) c2bZ)
 (c2bU 0x350641854676272443752146533210a9876543120623085750eca86240fc580aea1d950c805f2b00dc4b3a9a0903334429a8765341207da505821409241110a109406204c038207e0aa) (c2bN c2bZ
 (c2bU 0x60565076134764735613524432210a9876531240a00a0552d0ea68241318a2269e19508c42549424d3b42a11884772449a7685421309ca4858094032211050c0c2094089064038207e0ab) c2bZ)))))

set_option maxRecDepth 100000 in
private def c2bTRRRR : E19B.Tree :=
  c2bN c2bTRRRRL (c2bU 0x56876460417587081354516635712433220b78965342101269114f12ca8624024920aa61d94d08044c1c154c3b29a108097381a879653421011c68930f4ca46802234d09e6e194c9040461823cdc32a099008b30279b86542301114602f714ca86420258a41ee259448d004a9413dc4b2892018942817a9865423101024a1172eca648201f49122e5d9484d003a92143dcb29a10809118878b96543120120304f172ca8640223c605a2e5d490c40448a43cdc3291a0807414478b965134200e6285883411241108c40a201c007e2a8) c2bTRRRRR

set_option maxRecDepth 100000 in
private def c2bTRRR : E19B.Tree :=
  c2bN c2bTRRRL (c2bU 0xe86046d0aec6a8ace30ac8f04c24a82614d12ea8206418a20a9a25d50408c31440dbcb42a1098061542b79685421030c2a836d2f0a64820181412da61d4c49002fa815b4c3a9890205f501b68975342100bc9116cf30a6248017520ad9e614c48102ea40db43ca9a10805c448b68795421300b68856d0f2a8420616d1065ade15040c81a0a84b5bc29882102514296b7853102404a2838216110c0c4058834007e207) c2bTRRRR

set_option maxRecDepth 100000 in
private def c2bTRR : E19B.Tree :=
  c2bN c2bTRRL (c2bU 0x1029bc0321439ab9303a32c2a1bb2a0a18904c533a9920801890498a67532140031205314cea64208062405e1aa54c90400c4423c354a990a0018882786a9532104031103750cea64820061812ea19d4c85000c3015d433a99082018601b68a95324100309096d152a6428006120ada2a54c84100c240bd345a992080182447a68b532140030484f4d16a642080609065aa2d4c90400c0a24b545a990a001814296a8b5321040302838a1440a407101c007e246) c2bTRRR

set_option maxRecDepth 100000 in
private def c2bTR : E19B.Tree :=
  c2bN c2bTRL (c2bU 0xaec6302090eca730eca92b0484ecb07248642150d2ea8642003ea22a1a5d508c4007d425434baa109800fa82a869754210301f50352d0ea68420066822a5a1d4c90400cd0254b43a990a0019a02a968753210403340350d2ea6842004a222a1a5d4c9040094425434ba990a0012882a869753210402510350cf2a68420056122a19e54c90400ac225433ca990a0015842a867953210402b083712cea8642003dc22e259d508c4007b825c4b3aa109800f702b896754210301ee03730cea68420065822e619d4c90400cb025cc33a990a0019602b9867532104032c03712cea68420049422e259d4c9040092825c4b3a990a0012502b8967532104024a0370ed2a68420055122e1da54c90400aa225c3b4a990a0015442b876953210402a883750eca68420024c22ea1d94c9040049825d43b2990a0009302ba87653210401260334f0ca68420024a2269e194c9040049424d3c32990a00092829a7865321040125038212409404c03a007e506) c2bTRR

set_option maxRecDepth 100000 in
private def c2bT : E19B.Tree :=
  c2bN c2bTL (c2bU 0x102c12a46e80a42f2c610ecb2eca4850e708c864210f74ca6420801b8421ee9948c4100370443dd3290982006e0487ba652103400dc050f74ca642080178065a9ed4c8410026284b53da91882004c4896a7b5213040098892d4f6a4206801310aa61d950c84001e0854c3b29a108003c08a9876532410007809530eca6428000f00aa61d94c841001600b4d5ba99082004a9069ab7523104009510d356ea42608012a11a6add4840d0025414d433aa1908003a109a867534210007411350cea6482000e8126a19d4c850001d014d433a99082002a01896a754321000312112d4ea6842000622225a9d4c904000c4244b53a990a00018829867a5432100030a130cf4a68420006122619e94c904000c224c33d2990a000184289ba7532104008e211374ea46208011c2226e9d484c100238244dd3a9081a004702ba687543210006c2174d0ea6842000d822e9a1d4c904001b025d343a990a0003602ba687532104004c03734cea86420005442e699d4d084000a845cd33a99208001504b9a67532140002a0570ed4a86420005142e1da94d084000a245c3b5299208001444b876a532140002885374eca86420004c426e9d94d0840009844dd3b2992080013049ba7653214000260516f4ca86420004a422de994d08400094445bd32992080012848b7a65321400025052409404c038207e705) c2bTR

set_option maxRecDepth 100000 in
private def c2bpre : List E19Cert.Row :=
  [⟨[63],[],[(449,1,205163983024656),(450,1,205163983024641),(452,1,205163983024161),(456,1,205163983012641),(464,1,205163982766881),(480,1,205163977851681),(705,1,205099558515216),(706,1,205099558515201),(708,1,205099558514721),(712,1,205099558503201),(720,1,205099558257441),(736,1,205099553342241),(833,1,205091505451536),(834,1,205091505451521),(836,1,205091505451041),(840,1,205091505439521),(848,1,205091505193761),(864,1,205091500278561),(897,1,205090750476816),(898,1,205090750476801),(900,1,205090750476321),(904,1,205090750464801),(912,1,205090750219041),(928,1,205090745303841),(960,2,205163983024656),(1217,1,203037974213136),(1218,1,203037974213121),(1220,1,203037974212641),(1224,1,203037974201121),(1232,1,203037973955361),(1248,1,203037969040161),(1345,1,203029921149456),(1346,1,203029921149441),(1348,1,203029921148961),(1352,1,203029921137441),(1360,1,203029920891681),(1376,1,203029915976481),(1409,1,203029166174736),(1410,1,203029166174721),(1412,1,203029166174241),(1416,1,203029166162721),(1424,1,203029165916961),(1440,1,203029161001761),(1472,2,204133190873616),(1601,1,202836647621136),(1602,1,202836647621121),(1604,1,202836647620641),(1608,1,202836647609121),(1616,1,202836647363361),(1632,1,202836642448161),(1665,1,202835892646416),(1666,1,202835892646401),(1668,1,202835892645921),(1672,1,202835892634401),(1680,1,202835892388641),(1696,1,202835887473441),(1728,2,204004341854736),(1793,1,202819786519056),(1794,1,202819786519041),(1796,1,202819786518561),(1800,1,202819786507041),(1808,1,202819786261281),(1824,1,202819781346081),(1856,2,203992262259216),(1920,2,203991255626256),(2241,1,153559950963216),(2242,1,153559950963201),(2244,1,153559950962721),(2248,1,153559950951201),(2256,1,153559950705441),(2272,1,153559945790241),(2369,1,153551897899536),(2370,1,153551897899521),(2372,1,153551897899041),(2376,1,153551897887521),(2384,1,153551897641761),(2400,1,153551892726561),(2433,1,153551142924816),(2434,1,153551142924801),(2436,1,153551142924321),(2440,1,153551142912801),(2448,1,153551142667041),(2464,1,153551137751841),(2496,2,171147842040336),(2625,1,153358624371216),(2626,1,153358624371201),(2628,1,153358624370721),(2632,1,153358624359201),(2640,1,153358624113441),(2656,1,153358619198241),(2689,1,153357869396496),(2690,1,153357869396481),(2692,1,153357869396001),(2696,1,153357869384481),(2704,1,153357869138721),(2720,1,153357864223521),(2752,2,171018993021456),(2817,1,153341763269136),(2818,1,153341763269121),(2820,1,153341763268641),(2824,1,153341763257121),(2832,1,153341763011361),(2848,1,153341758096161),(2880,2,171006913425936),(2944,2,171005906792976),(3137,1,149235455767056),(3138,1,149235455767041),(3140,1,149235455766561),(3144,1,149235455755041),(3152,1,149235455509281),(3168,1,149235450594081),(3201,1,149234700792336),(3202,1,149234700792321),(3204,1,149234700791841),(3208,1,149234700780321),(3216,1,149234700534561),(3232,1,149234695619361),(3264,2,167926616568336),(3329,1,149218594664976),(3330,1,149218594664961),(3332,1,149218594664481),(3336,1,149218594652961),(3344,1,149218594407201),(3360,1,149218589492001),(3392,2,167914536972816),(3456,2,167913530339856),(3585,1,148896472117776),(3586,1,148896472117761),(3588,1,148896472117281),(3592,1,148896472105761),(3600,1,148896471860001),(3616,1,148896466944801),(3648,2,167656838935056),(3712,2,167655832302096),(3840,2,167635699642896)]⟩,
   ⟨[63,449],[],[(578,3,205163983024656),(580,3,205163983024416),(584,3,205163983016736),(592,3,205163982832416),(608,3,205163978900256),(642,3,205163731366416),(644,3,205163731366176),(648,3,205163731358496),(656,3,205163731174176),(672,3,205163727242016),(770,3,205155678302736),(772,3,205155678302496),(776,3,205155678294816),(784,3,205155678110496),(800,3,205155674178336),(1090,3,204133190873616),(1092,3,204133190873376),(1096,3,204133190865696),(1104,3,204133190681376),(1120,3,204133186749216),(1154,3,204132939215376),(1156,3,204132939215136),(1160,3,204132939207456),(1168,3,204132939023136),(1184,3,204132935090976),(1282,3,204124886151696),(1284,3,204124886151456),(1288,3,204124886143776),(1296,3,204124885959456),(1312,3,204124882027296),(1537,4,205163983024656),(1538,5,205163983024656),(1540,5,205163983024416),(1544,5,205163983016736),(1552,5,205163982832416),(1568,5,205163978900256),(2114,3,171147842040336),(2116,3,171147842040096),(2120,3,171147842032416),(2128,3,171147841848096),(2144,3,171147837915936),(2178,3,171147590382096),(2180,3,171147590381856),(2184,3,171147590374176),(2192,3,171147590189856),(2208,3,171147586257696),(2306,3,171139537318416),(2308,3,171139537318176),(2312,3,171139537310496),(2320,3,171139537126176),(2336,3,171139533194016),(2561,4,188671308608016),(2562,5,188671308608016),(2564,5,188671308607776),(2568,5,188671308600096),(2576,5,188671308415776),(2592,5,188671304483616),(3073,4,186609724305936),(3074,5,186609724305936),(3076,5,186609724305696),(3080,5,186609724298016),(3088,5,186609724113696),(3104,5,186609720181536)]⟩,
   ⟨[63,960],[],[(1089,6,205163983024656),(1090,6,205163983024641),(1092,6,205163983024161),(1096,6,205163983012641),(1104,6,205163982766881),(1120,6,205163977851681),(1153,6,205163731366416),(1154,6,205163731366401),(1156,6,205163731365921),(1160,6,205163731354401),(1168,6,205163731108641),(1184,6,205163726193441),(1281,6,205155678302736),(1282,6,205155678302721),(1284,6,205155678302241),(1288,6,205155678290721),(1296,6,205155678044961),(1312,6,205155673129761),(1537,6,204962404774416),(1538,6,204962404774401),(1540,6,204962404773921),(1544,6,204962404762401),(1552,6,204962404516641),(1568,6,204962399601441),(2113,6,188671308608016),(2114,6,188671308608001),(2116,6,188671308607521),(2120,6,188671308596001),(2128,6,188671308350241),(2144,6,188671303435041),(2177,6,188671056949776),(2178,6,188671056949761),(2180,6,188671056949281),(2184,6,188671056937761),(2192,6,188671056692001),(2208,6,188671051776801),(2305,6,188663003886096),(2306,6,188663003886081),(2308,6,188663003885601),(2312,6,188663003874081),(2320,6,188663003628321),(2336,6,188662998713121),(2561,6,188469730357776),(2562,6,188469730357761),(2564,6,188469730357281),(2568,6,188469730345761),(2576,6,188469730100001),(2592,6,188469725184801),(3073,7,205163983024656),(3074,7,205163983024641),(3076,7,205163983024161),(3080,7,205163983012641),(3088,7,205163982766881),(3104,7,205163977851681)]⟩,
   ⟨[63,449,578],[],[(1154,8,205163983024656),(1282,8,205159956492816),(2178,8,188671308608016),(2306,8,188667282076176),(3074,9,205163983024656)]⟩,
   ⟨[63,449,1537],[],[]⟩,
   ⟨[63,449,1538],[],[(2114,10,205163983024656),(2178,10,205163731366416),(2306,10,205155678302736)]⟩,
   ⟨[63,960,1089],[],[(2177,11,205163983024656),(2305,11,205159956492816),(2561,11,205031107473936)]⟩,
   ⟨[63,960,3073],[],[]⟩,
   ⟨[63,449,578,1154],[],[(2306,0,205163981906256)]⟩,
   ⟨[63,449,578,3074],[],[]⟩,
   ⟨[63,449,1538,2114],[],[]⟩,
   ⟨[63,960,1089,2177],[],[]⟩]

set_option maxRecDepth 100000 in
private def c2bstart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c2bT : c2bT.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
  have hc2bTLLLLL : c2bTLLLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLLLLR : c2bTLLLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLLLL : c2bTLLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLLLL
    exact E19B.Tree.all_node_of hc2bTLLLLL (by decide +kernel) hc2bTLLLLR
  have hc2bTLLLRL : c2bTLLLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLLLRR : c2bTLLLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLLLR : c2bTLLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLLLR
    exact E19B.Tree.all_node_of hc2bTLLLRL (by decide +kernel) hc2bTLLLRR
  have hc2bTLLL : c2bTLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLLL
    exact E19B.Tree.all_node_of hc2bTLLLL (by decide +kernel) hc2bTLLLR
  have hc2bTLLRLL : c2bTLLRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLLRLR : c2bTLLRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLLRL : c2bTLLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLLRL
    exact E19B.Tree.all_node_of hc2bTLLRLL (by decide +kernel) hc2bTLLRLR
  have hc2bTLLRRL : c2bTLLRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLLRRR : c2bTLLRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLLRR : c2bTLLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLLRR
    exact E19B.Tree.all_node_of hc2bTLLRRL (by decide +kernel) hc2bTLLRRR
  have hc2bTLLR : c2bTLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLLR
    exact E19B.Tree.all_node_of hc2bTLLRL (by decide +kernel) hc2bTLLRR
  have hc2bTLL : c2bTLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLL
    exact E19B.Tree.all_node_of hc2bTLLL (by decide +kernel) hc2bTLLR
  have hc2bTLRLLL : c2bTLRLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLRLLR : c2bTLRLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLRLL : c2bTLRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLRLL
    exact E19B.Tree.all_node_of hc2bTLRLLL (by decide +kernel) hc2bTLRLLR
  have hc2bTLRLRL : c2bTLRLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLRLRR : c2bTLRLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLRLR : c2bTLRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLRLR
    exact E19B.Tree.all_node_of hc2bTLRLRL (by decide +kernel) hc2bTLRLRR
  have hc2bTLRL : c2bTLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLRL
    exact E19B.Tree.all_node_of hc2bTLRLL (by decide +kernel) hc2bTLRLR
  have hc2bTLRRLL : c2bTLRRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLRRLR : c2bTLRRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLRRL : c2bTLRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLRRL
    exact E19B.Tree.all_node_of hc2bTLRRLL (by decide +kernel) hc2bTLRRLR
  have hc2bTLRRRL : c2bTLRRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLRRRR : c2bTLRRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTLRRR : c2bTLRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLRRR
    exact E19B.Tree.all_node_of hc2bTLRRRL (by decide +kernel) hc2bTLRRRR
  have hc2bTLRR : c2bTLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLRR
    exact E19B.Tree.all_node_of hc2bTLRRL (by decide +kernel) hc2bTLRRR
  have hc2bTLR : c2bTLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTLR
    exact E19B.Tree.all_node_of hc2bTLRL (by decide +kernel) hc2bTLRR
  have hc2bTL : c2bTL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTL
    exact E19B.Tree.all_node_of hc2bTLL (by decide +kernel) hc2bTLR
  have hc2bTRLLLL : c2bTRLLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRLLLR : c2bTRLLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRLLL : c2bTRLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRLLL
    exact E19B.Tree.all_node_of hc2bTRLLLL (by decide +kernel) hc2bTRLLLR
  have hc2bTRLLRL : c2bTRLLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRLLRR : c2bTRLLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRLLR : c2bTRLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRLLR
    exact E19B.Tree.all_node_of hc2bTRLLRL (by decide +kernel) hc2bTRLLRR
  have hc2bTRLL : c2bTRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRLL
    exact E19B.Tree.all_node_of hc2bTRLLL (by decide +kernel) hc2bTRLLR
  have hc2bTRLRLL : c2bTRLRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRLRLR : c2bTRLRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRLRL : c2bTRLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRLRL
    exact E19B.Tree.all_node_of hc2bTRLRLL (by decide +kernel) hc2bTRLRLR
  have hc2bTRLRRL : c2bTRLRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRLRRR : c2bTRLRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRLRR : c2bTRLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRLRR
    exact E19B.Tree.all_node_of hc2bTRLRRL (by decide +kernel) hc2bTRLRRR
  have hc2bTRLR : c2bTRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRLR
    exact E19B.Tree.all_node_of hc2bTRLRL (by decide +kernel) hc2bTRLRR
  have hc2bTRL : c2bTRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRL
    exact E19B.Tree.all_node_of hc2bTRLL (by decide +kernel) hc2bTRLR
  have hc2bTRRLLL : c2bTRRLLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRRLLR : c2bTRRLLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRRLL : c2bTRRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRRLL
    exact E19B.Tree.all_node_of hc2bTRRLLL (by decide +kernel) hc2bTRRLLR
  have hc2bTRRLRL : c2bTRRLRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRRLRR : c2bTRRLRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRRLR : c2bTRRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRRLR
    exact E19B.Tree.all_node_of hc2bTRRLRL (by decide +kernel) hc2bTRRLRR
  have hc2bTRRL : c2bTRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRRL
    exact E19B.Tree.all_node_of hc2bTRRLL (by decide +kernel) hc2bTRRLR
  have hc2bTRRRLL : c2bTRRRLL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRRRLR : c2bTRRRLR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRRRL : c2bTRRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRRRL
    exact E19B.Tree.all_node_of hc2bTRRRLL (by decide +kernel) hc2bTRRRLR
  have hc2bTRRRRL : c2bTRRRRL.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRRRRR : c2bTRRRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by decide +kernel
  have hc2bTRRRR : c2bTRRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRRRR
    exact E19B.Tree.all_node_of hc2bTRRRRL (by decide +kernel) hc2bTRRRRR
  have hc2bTRRR : c2bTRRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRRR
    exact E19B.Tree.all_node_of hc2bTRRRL (by decide +kernel) hc2bTRRRR
  have hc2bTRR : c2bTRR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTRR
    exact E19B.Tree.all_node_of hc2bTRRL (by decide +kernel) hc2bTRRR
  have hc2bTR : c2bTR.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bTR
    exact E19B.Tree.all_node_of hc2bTRL (by decide +kernel) hc2bTRR
  have hc2bT : c2bT.all (E19C.rowD 12 6 4 4096 0 3 2 c2bT) = true := by
    unfold c2bT
    exact E19B.Tree.all_node_of hc2bTL (by decide +kernel) hc2bTR
  exact hc2bT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c2bpre : c2bpre.all (E19C.preQ 12 4 4 [4,0,12,12] c2bpre c2bT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c2bstart : E19C.startP 12 6 c2bpre c2bstart = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hA hf ht
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 4096 0 3 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun _ _ S _ => E19C.card_le_big (by norm_num) S)
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T hT => le_trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
        ⟨(hT x hx).1, let ⟨S, h2, hS⟩ := (hT x hx).2
          le_trans h2 (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))⟩)
        (ht))
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  obtain ⟨x0, bx0, hx0⟩ := hA
  obtain ⟨l1, hl1, l2, hl2, l3, hl3, ne_l1_l2, ne_l1_l3, ne_l2_l3⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < (L.filter fun a => x0 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨hLl3, xl3, cl3⟩ := Finset.mem_filter.mp hl3
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx0
  have ql1 : q ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx0
  have ql2 : q ≠ l2 := fun h => by subst h; omega
  have bl3 : b ≠ l3 := fun h => by subst h; omega
  have il3 := inter_single hlin hLl3 hb (Ne.symm bl3) xl3 bx0
  have ql3 : q ≠ l3 := fun h => by subst h; omega
  have wsnd : [b, q, l1, l2, l3].Nodup := by
    simp [List.nodup_cons, ne_l1_l2, ne_l1_l3, ne_l2_l3, bl1, bl2, bl3, qb, ql1, ql2, ql3, Ne.symm ne_l1_l2, Ne.symm ne_l1_l3, Ne.symm ne_l2_l3, Ne.symm bl1, Ne.symm bl2, Ne.symm bl3, Ne.symm qb, Ne.symm ql1, Ne.symm ql2, Ne.symm ql3]
  refine E19C.solveW (by norm_num) (by norm_num) chk_c2bpre chk_c2bstart chk_c2bT L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2, l3] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> omega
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
    | 3, _ =>
      show l3.card = 3 ∧ l3 ∩ b = l1 ∩ b
      rw [il1, il3]; exact ⟨cl3, rfl⟩
