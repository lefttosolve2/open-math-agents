import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1


/-!
Step H3 of reduction Erdos19.erdos_19.R1.H1.R1.H1.R1.H1.R1: a complete linear space on 10 points
with maximum line size 4 and a unique 4-point line has a proper colouring of its intersecting
lines with 10 colours.

Proof by exhaustive Braun-tree certificates verified by the Lean kernel (`decide +kernel`), reusing
the catalog/colouring machinery (`E19Catalog`, `E19Mask`, `E19Cert`, `E19B`) from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, PR #1617) and accepted steps
of Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.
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

private abbrev N := E19B.Tree.node

private abbrev Z := E19B.Tree.leaf

private abbrev U := E19B.unpack 10 12

set_option maxRecDepth 100000 in
private def aTLLLLLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x129b09a9300aa1a219087811226086150490c22a0940c80e00b) Z)
 (U 0x3b20b22baa231b1a119a8109084bb2992082efc0d2ce864a02bed02b439aa10831d2312cea64802c7c42c3b2a10983230c5e046092150490a2260160a8) Z)
 (U 0x23390aa3228b8219a318a9a901084c39a8a1021642912e864a2082702c4b9a0928208c06d0ea624808589134ba18a90208a0ad2e6842a082681c33a1a8811be9130ec86a2047de24c3b21298818681b2ec48a26061a05f8114230430c829062147) (N Z
 (U 0xb12a132023319a9a0a8110843b29a0903cd414f2ca62840ee703781182488c1444a0d02181a049) Z))
 (U 0x4a62e00a2e70e48a82ca846c8604212cea8426052f114bb2a1881148c432ec8a462052f0a4b3a29809148c232ec86a420537064b39a289014dc152ec86a20453504cbb2a190814440d2eca864204d102cb3a29890134406f0ca68420532863b41aa09014ca14d0ea8642053084b43aa1908142a0cd0ea864204ae82b3c22989012ba070ce8a624047441c3b2a190811d08b0cea8624033a11c3b2299080ce82b0eca864204080743b2a19080e101b0ce8a624038405c3b2a19080c980fe026052130340a4306) (N (N Z
 (U 0x12b8a332292a21a80991908043b2881923824430ec2a6084e090943b192a08381c18f0c64a820e048678098112430c82c0861502a089) Z)
 (U 0x39b2b2a09a2b232009811929084c31a90a02b942530c4860a2ae301bc32a18812b7a42f0c8260a4a5681c33aa18812b3943e04508c10c310a21a01a0a8) (N Z
 (U 0xc2ba8b2b29201a2119881083c4a891a03f3c06d2ea48260fce84cb4298a103f390b0eca86420fce28c4b2a10983cf026ed0a46820f3c06f811243091228581143408c0c9) Z)))
 (U 0x2a309931a3b2ba2a312180ab01118843b2992080b94490ec6a84202e30c3b4aa10818b84232d0a482062c704b3ca90a018b6c0aed2a420862d301b3c2289018a6a22cf0a4280629082b3c2908218b32070cea4820627644bb42908218ab9070ec6a84202a42c433aa1881097833e02504a0c21901c1a6) (N (N (N Z
 (U 0x4ca22ac4ac6e6a2068688044212ec8a6240d6b08cbb1a0a9035e40d2eca64820d3102cc31a90a034e406f0ca64280d7c913c329a100b4a242f0c6a4280d4481cbb2a118834510b0eca86240c8611c3b2a19082cf80fe04508a160450c829092148) Z)
 (U 0x1242bb33b132a99982920981208843b2a1908277460ed0a842069db10bc3228918276c250ec64a8209d90643b21a890271c14ed068a2049a504bc3218a9026940d0ce682a049c702c3b2a1908266406d0ea846208e681bb41a288123a912f0c862a408ea2343b2921881b201d0ce4a68026c806c33a299009b80170eca846206e003f809223051128340a2207) (N Z
 (U 0xa932290abb01a90218a19083cc228901bca4230eca86240e2609f81052448c1424a0e022858049) Z))
 (U 0x298bb210aba91b20c0299022190844b2a190819e44330c8a462067908cc3192a0819e41312c468a2067902cc32a19081a3406d0ea8462063290b4399228818ca0ad0ea6482068881c33a2990818c9230ce46a82063244c339aa1081a21070eca8642068621f808c148340a81901c187) (N (N Z
 (U 0xca26c64aca640a80428864210ec6a8420e824c78118250430c2290980a816029) Z)
 (U 0xa338ba93282319a191aa081084b39a290830241930ca84620b890343b2298902ffa250ce8a6204b6e88bc32a11882fb20de0460941444a0b0228160a8) (N Z
 (U 0x31032a22999a98a2100908343aa1908407213e04490c2448a160450d02880e02a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLLLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xa6c88a2ca862ce480a0264642130ca68402cdf04c4b2a118833640d12ca64802b3502cc32a1018b39406f2ca64820ce2833cb299200acda0af0ca84062cd281c3b2298812cb1232ec86a402ce844c3b2a1018b339070eca86420a080abc32a19082c080fe04608c148308a426054188) Z)
 (U 0xca2ece08a8e08ca864c6a602442130ca684208f3054c31aa100a4041312ca648209010344b1a9200a3cc0b30ca8206492701bc322891823e224f2c864a20924833cb1a8a0123d20af0c8a02468e281c3b2a1081a3e1432eca682408f4454bb1a2900a491130eca820648e241bc32a1180a1f84b0ec8a642087e0d43b2a19081f8016f0c8a46027e003f81182504a0c428898227) (N Z
 (U 0x2993a2b121ab2020099099084bb192a083d2c192ec84a260ecf054c32990a03d1c06f0ca64280eaa81c33a298813d09230ec8a6240e5009f81182305410c310a82484a0c9) Z))
 (U 0x6ca48a864eccaac8a28626440212eca684205e9144bb1928209714152ce64a0285e704cbb210a9817940d2ce842a065e302c3b29a10817a2510ec64a0825c48543399280a179a130ec842a605e483433a10a81978a0b0ce842a065e042f8051130308981a026167) (N (N Z
 (U 0xcae6ae8cc26aa480864624212eca86240e5f054bc2a1018b924070cea84062e5441f811824452130340a20b01a069) Z)
 (U 0xa60ea68ce8ca8c2a842406642130ca42860ab1034c3290a01ab340b12ca62084b1301bc32988212b3a072cea42806a9442c3b2a099029300fe04609212430898150320c8) (N Z
 (U 0xa4c26a64c80a0648826421e041294228511303808c1282600a) Z)))
 (U 0xae2c8c4eac6486e260ca86a80422412f084a6203cb054bc2129808f2c130f2846a203d90343ca11a808f640ad0e8a46203ca89343a291808f2a22d2e864a203d88334ba192808f620b2d084a620358454b42129808d6112f0c8a4620358293c32291808d60a30ec6a84202e60d43b1aa1008b9833e046094128260461c6) (N (N (N Z
 (U 0x32b9b2a21b132a19090aa18084c31aa100b6e42312c68a402db904cc31aa10836940b0eca64820d983243b2a190830104be044494228581182c0860a8) Z)
 (U 0x29321a93a132a1b229818890804c322988128f42330ca84620a15034c3291a00a8940ad0e8a6024a3a88bc321a89028d2150cea48602a2c42cbb2a118828288de04509212438092118380e8) (N Z
 (U 0xa28e2cea8a64c6060a82442130c86a420fd30544b1a2900bf4c1312c864a20fd3034c31a1280bf4c0b30ca86420fb501b43aa11883e0a070cea86420f8241c3b2a19083b4016f0ca84620ed003f81182488c1504a0c428898129) Z))
 (U 0x2339ab9222b11ba9903288118a084c32921881f0c1930ea682407af054c329a1009e6c1312ca6482077f034c3aa18901ddc06d0ea862407be89343aa11881d020cd0ea8624073e81c33aa18901dc1252cea68240734454bb29a1009b49130cea8624070c41cbb29a10818501d0eca864205de05f8118250520c42c02a1c7) (N (N Z
 (U 0xa2c28caa864866680a2442130c6a8240f010c4bb2299083bbc230eca64280ed8317811225089160450a82480e069) Z)
 (U 0xa8cec84668a42460ca06a428212eca48260c67054b3a8921830dc0d2f0a46820b6302cc3a990a0305406f0ca48260c6c85343a990a02dea072cea46820b4c42c33aa11882a900fe046092150490c426032108) (N Z
 (U 0x40ac04ecaa6668280424210ce8a4261047094b3aa19084114230eca4286103b03433a9a09040ca13e04509122858114428c82c08608a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLLLL : E19B.Tree :=
  N aTLLLLLLL (U 0x28923833a2a1342a0b1a319ba89190804c32a189006444530ea8640218710cb42a1188063c2930ea8640217908b4c292188063c1912ea6840217904c3ca9920806340d0f2a6480217b02cc3aa189005d406d0ea4862018a86343a9a100858a12cf0a468201888333c291a00850a0ad0ea6824015e81c33aa11880629290cea8640216248bb429920806210ced0a6480214242c33aa18900579070eca8640213c28bc329a10084f0930eca8624013821c3b2a18900448470eca8642010a0abc329a10804281b0eca8642010803f809815032034345) aTLLLLLLR

set_option maxRecDepth 100000 in
private def aTLLLLLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xab0b12999822a081108781124229821451130428d02a08600b) Z)
 (U 0x22939a28a939832b1a009219084bc2299082f9422d0ea86420be490cb3a290983241070eca84260c9021c3b2a19082c6863e0444891484c0d02a01a0a8) Z)
 (U 0xec8a6ac46e488cec8a660042242130c8a460288d08c4b1a0a9022440d12c684a026f902bc32a1900a2e242f2c862a408a8833cb2192809d220b2ec8a64028a448c3b21a89022d9150ec86a4026be44c3b29a1081a381d0eca6842056c06f8114230520a821864167) (N Z
 (U 0x229bb2ab1ab1901008a1a1084c32128983c2c152f0a68240f1101bb42298813a99230ce8a6420e4409f810a2448c150430e02484a089) Z))
 (U 0x1ab92321b122919a29b2280890803c32a090195fc430ec8a426057f093c3192a0815b4192ec68a20457b04bcb218a9015ec0cf0ca8240657690bc3290a1815c20d0ec8a42605764943b12a08195c1130eca68420554267808c148380861502a147) (N (N Z
 (U 0x322b8a9b0aa9a090192190804bc1a128838940b30e6842a0e2501b43a1928838920acf08642a0e2481cb39a29083851130ec86a420e1424f811423051128320a41881c0c9) Z)
 (U 0xec46a2ae6ca4c60a88042864212eca84260b09113cb292081ac24432ec8a6204b0108bcb21a8902c0414f0c86a240aa68543b2298812a9923e0260540c82c0860b01a0c8) (N Z
 (U 0x8eac84a80a2624a66048212ec684a20ffd034c39a12883fe40be04509223051128290981881604a) Z)))
 (U 0x2b09b911abb08bb2a38223298190904b3a918a00e1c452ec6a84203850c4bb2290980e0c252ec8a240638108cbb192a080dcc192eca6820433f04cbb218a900d940d2cea6804233d01c33a918a00e1a450ec6a84203848c43b2290980e0a250ec8a240638088c3b192a080dca190eca6820433e84c3b218a900d920d0cea6804233c81c33a9a0900c21070ec8a64022a00cc3b2a190809c027e01504a0e02504a266) (N (N (N Z
 (U 0x6c28caa0864cc484a64a0862210eca48260d9d0543b229881369c130eca82640da70343b128a01b6740b0eca82604cec12c3b22989033b035e04609422851122260860c8) Z)
 (U 0x1bb2902bb011a3aa1b09220099084bc11aa00a6c4192f068a20497904cc39a0a8125e40ad0e64a8209b086343a1a89025e214cf0862a4097883433aa11882489070eca8642092221c3b29218820a01d2ce4a860282806c3b2a19081e88170cea846207a203f811122252130340a8187) (N Z
 (U 0x394310abb21a81a18aa011084c32a1180beac4330c6a4802f9d08f81052488c160428d02a086049) Z))
 (U 0x2b210b93ab20b3a2a18298099090433aa10819e74430ec6a842079b0c43b1a90a01e64250ec64a820797064339aa0811e54132ce6a280478d02c3b2288191e4c06ed0a8420674290b3c1a28091b8212d0e8a40626f081c33a289811a590b0ce8a64205ac06f808a160450d02884c187) (N (N Z
 (U 0x62caca26a8a40c408826642130c8a6240ec708bc32990a03b32450eca68402e8a90f811422858114320a42480e069) Z)
 (U 0xace6c0a86ca8a68c44482026212eca48620c27064bb2920983044152eca68204c3304cbb290a182dec0cf0ca84620bd88a3c329218830a218f0ca68204bd084c3b2921882a781de0460911484c0d022826108) (N Z
 (U 0x6ce8eca60aa204824664212ce8a420702708cbb212898409c15e04488c1604490c340a42284604a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLLLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x329a32289b23a99a30009291084bc11a80a340c132d02640a8b7d01b43992882340a12f0c624a08b7c82cb3a990a03369450ec6a4820cda2a43b2a099028c80fe044889122460c2250700e8) Z)
 (U 0x322bbb22a32a3b0a9201998109084c3192a0825a41930c40a26895504cc3809229a5dc0ced06a4280968893b412818a255222cf0042a8697683433a90a1822984d0ec4a820689e0cf81182504510a2a086107) (N Z
 (U 0xa24e84acc8aa06808266442112ca68420ee504cc32992083ccc0b0cea64820f5442f81182508a1444c0c82181c069) Z))
 (U 0x2b2139a89b33a93a2230a811990843b2a109819d444f0c8a46206750a4c321a90819bc1912c68a24066f054c321a88119a412d0e8a46206368a433aa109818d9450ec86a20464024f8094130320a41880e107) (N (N Z
 (U 0x804ac66ec8a8ca2248066420f0c8a2406e7b08c33a0a901b95c12f0c824a06e7902f809223050928340861901c069) Z)
 (U 0x1b2a1a93293222b201810989084bb2128982e54152eca24860ba5034bb11a280ae740b0ec8a4260bb8893c3290a182eda0d0ec486a02bb282c3b299200aac84be0460941444a098218320e8) (N Z
 (U 0xb292b2a318282121899084c3190aa040640d30c864a2100502bc31a2908408213e04509122849118320b02186206a) Z)))
 (U 0xa84e90a68a64a84cc6c02ea806422130e8a46204670a4bc2298900da40d30ea8640243102cbc229810914406cf0a8426046691343aa19080da20cd0ea8640245082b3c22981090c2072ce68a24036e454b39a280910d9132ce8a604243c41c3b21a9080db8990ec86a20443624c3b2a190090f08b0ec86a42024e0743b29a1008b881b2ce6a80422e205c3b2a19080b800fe04508c14829062246) (N (N (N Z
 (U 0x3b2a329aa1932909219021880843b29a10837bc190ec4a8206ded04c33a90a1837b40cd0e6420a8dbb01b4399082a35b2070cea62804d805243b1aa0903600b1e046094228489143108a0e8) Z)
 (U 0x12b220392b219b0aa2899901084c32298902a2c24d0ea68402a7c90b43a1a89029d215e04508a144380980c80e068) (N Z
 (U 0xe4ae2aa48c6ac0886204462130ea68420f9f01b3c229900be8a22ed0a68402fca44bc32a19083be0272eca68420f2c05f8114428912185810c308b00a9) Z))
 (U 0xa2ce4ea8a8c4086cca664680242130ca4860278f064c32128189af414f0c8a462074e8a3c32290099d32232cea4620883050cb3a92180a031190eca864206540e78118250490c82480e0e7) (N (N Z
 (U 0x8ace86cac68408606a224420f2c64a820f1d06433a298813ae1230eca64280eda317811825089148450a82480e069) Z)
 (U 0xc84e864c68ea40a2c6062a482130ea86420c73064bb2a189031b41530ea86420c6b04cb3aa099031b40d2f0a84620c6b02b43aa190830ea18d0ea86420ba884b3c2a11882ea20b0eca86420ae80743b2a19082a101be0460911484c0d02a026148) (N Z
 (U 0x424c2c886aa66a82004420f0c6a480304682c3b29a108411915e0461062448c148488d02a08604a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLLLR : E19B.Tree :=
  N aTLLLLLRL (U 0xea850ea6ca4ea8642802ea8c26c2640130ea486201e3064c3a8a118082c1530ea2840620b04c4ba89218082c0d12ea2480620b02b43aa1188078a28d0ea8246020a89343aa0901882a22d2ea4286020a8334ba90a01882a0b0cea864201e24c433aa10980829250cea8420620a48cb3a920980829152cea4820620a44c3b2a190807b8b0f0ca846201ee2a4c329218807b8990eca8642017c0e43b2a189005d0350eca862041740cbc32a099005d02cf0ca826041740acc328a19005d01d30ca2860417406f811825052086325) aTLLLLLRR

set_option maxRecDepth 100000 in
private def aTLLLLL : E19B.Tree :=
  N aTLLLLLL (U 0x230092a3c02a3c210ba9b980a9b31219084c3aa1908031c4530ea864020c710cc32a19080314312d0a846200c50a4c3aa190803042530ea864020c108b4c29218803141912ea684200c10544ba9a1008304130f2a648200c10343ca9920083040b30ea864200bf01b43a9218802d218d0ea486200ae85343a9218082ba12cf0a468200ae8333c291a0082ba0ad0ea486200ac81c33aa118802d1290cea846200ae49433aa118082b922ed0a648200ae433b429920082b90b0cea846200ac41c3b2a190802d0b10eca864200ae2943b2a190082b8a2f0ca684200ae253c329a10082b8930eca864200ac21c3b2a19080250470eca864200920e43b2a190801f8350eca8640207e0cc33aa118801f82d0cea8460207e0ac3b2a190801d826d0ea4862007e07343a9218081f81af0ca6842007605bb429920801d80fe0260540c8524) aTLLLLLR

set_option maxRecDepth 100000 in
private def aTLLLLRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x1b29aa12a028a1099908781144289821851130320a42480e00b) Z)
 (U 0x1ab08aa1aa29baa103021189084bc1a90a0313424d0e64a820cb28643b218a8132688be0448819504a0e025032068) Z)
 (U 0x229b10b1b918a3233a82280919084c32a19081fcc312eca8426087f094c32a10819fa422f2ca4862087f0644b2920099fa41330ca4280688102c4b289021a20406f0ca48620872863c32920099a7212f0ca4280687882bc3289021a1d2070eca842608724943b2a10819a71230eca4280687442c3b289021a1e1070eca862045560cc3b2a1098190826f0ca4862064206f8098150308a82504c247) (N Z
 (U 0x4c8a84c8ca6c02406a624820f12a64280f351178104a508a148490e02500e029) Z))
 (U 0x10ec0a6302aecc684a886e42a86402130ca68420537064c39aa09015141530ea8642053504cc3aa190814ac0d30ea864204b302cc3a29890147406f0ca86240548913c32a1900948a42d0ea8642051283343aa1908129a0ad0e8a62404ca81c33a298109421232ce6a824052c45433a2989012d1130ce8a62404e041c3b2a190812108b0eca8624040611c3b2299080dc02b0eca8642040a0743b2a19080e301b0ec8a62403e405c3b2a19080d780fe04608c148340a42c6) (N (N Z
 (U 0x3b2989228ab22b08219190804c318a821388414ed06a2048e2088f81182504490c2908a11838049) Z)
 (U 0xc82aace6a6c8ac0a460684422130ca86420a6d064c3a298902bc41530c8a6204ad904c4b2a09902bbc0cd0e8a2640a5883433a298902a61150cea86204ac644c3b2a190829201de046094128310b012826108) (N Z
 (U 0x22b192a3298a009a1910804c31a12883fcc0b30ca64280ff701b3c29a010bfaa07e04609422849118308941303206a) Z)))
 (U 0xac862e8ac668a2a62860ec8a044420f0c6a4280305093b42290818b4c230ec64a8203050633c2128098b4c12ed0820a462d302b3c2009298b4c06cf084a02628684b3c2009298a1a06ed08a420628648bb42082918a190af0c6a42803022943b192a080c0898f0ca8426026e09c3b29218809b81be0228450c21c04c1c6) (N (N (N Z
 (U 0x90302b8939ab1992a1a2009084c32a190836244530ca84602d9110cc3219288357c0d30ca84602d2501bc3229908364224f0c8a4602d8888bc31a2900b57a12f0c8a6420d2481c33aa19083459072eca86420b5611c3b229180ad5827e0430921504a0e02508a168) Z)
 (U 0xca84a2ec2e84c88aca66260440212ec8a46209f30a4b3a2988127542330ca846209cd034c3a299082724070eca8624099491433aa1881271242f0ca846209c683343aa19082522070ce86a2048f644cbb2298902430950eca8642081c11c3b2a19081d901d0eca8642072205f8114230521243808a1a7) (N Z
 (U 0x2a313a1321ab29a1808109084bb28a1813dec432ce682a40f7b034b3a98a103e3c070ce2a6804f7a88c3b21a8903dea150ec6a8240f8e81c3b2a1900bd70632ec64a820f5c077810c24851128448d02908a109) Z))
 (U 0xca462e28c68ca46a6c048042a8210eca64280715114b3aa10819c34432ec8a64207130c43b2921881c44192cea6820470504cb3a98a011be40b2cea820646f501c3b2921881c3a190cea682046b684c33a98a011bca0b0cea820646f081c33aa101897c0470cea864205ec06f8098148450d02882c1a7) (N (N Z
 (U 0x24ca6ea4a20c8a80824664210eca64820e9b123c329018a3a64430ec8a0426e9708c3b102a09ba54130ec624a80e9303780942285110a38098218340a9) Z)
 (U 0x2b090b022b2a319a1a9a1009084bb229188308c2930ca62840c03034c3299200b07c0acf0a84206c0e90b43a99200aec20be045089160460c8288160a8) (N Z
 (U 0xae8c8ca6024608642a4280f128a206501101b4c2a0819404207e04490c2508a142490c42881c04a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLLRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x1aa31b0aabab23129800a119084c31a90a033ec2530e24608ac0101bb429908233ea42cf04260a8c0081c3b21928828780fe04488a122450c4248700a8) Z)
 (U 0x4c2e84e28cc8a66caa86460042212ec8a2460981094b3a29180a5b42330c842a6097d034bb219280a50c0acf0a2806496090bc320a918253214f0ca2864093c84c33aa08192499230eca6482088c12c3b2a18902240350eca864206f80cf81142285111838086167) (N Z
 (U 0xea6cca86caa260808424642130ca84260e8901bc32298813d4222f0c84a620f4a864b3aa18903cf9070ec8a6240e6809f810c24454128380922304a0a9) Z))
 (U 0x8a06c4c84e8a6cca2e6a826404212ec8a240661f08c4b29218818d41930ca6820463104c4b298a01170c0b30ca8206460d01bc329218818ca18d0ea6820462c84bc3298a0116ca0af0ca820645f881c33aa10819861230cea6820462a44c33aa081917c1070eca8640259406f8098148308b01502c1a7) (N (N Z
 (U 0xa6ca8c6caa828628404642130ca86402e4108bc32a1900b97222f0ca48620e64867811224454128380920d00e069) Z)
 (U 0xa9b23a9a332329a81020991083c32918a02d8c450cea64208b6110c339a90a02d7c250ec64a820b5d0643b210a982d6c0d0ce862a04b5902c3b192a082d1899e02508a148450e0218320e8) (N Z
 (U 0xca866aa802a804842664212eca8460301b0a3cb292009c05c13e04449821850930320a22500e04a) Z)))
 (U 0x3a2b1c31a293a9230b3a901a0189084bb2a1908112c432ec6a84204090c4b39a90a01124252eca864203a908cbb192a081124192cea682403a904cbb29920810ac0b2cea4628042b01c3b2a1908112a430ec6a84204088c4339a90a01122250eca864203a888c3b192a081122190cea682403a884c3b29920810aa0b0cea4628042a81c33a918a01051070eca6482041422c3b2a190808e8330cea8426028209c3b2921880a081be01504a0e02504c2a6) (N (N (N Z
 (U 0xae4cf00e4a6c82ca8486064220f30a64280ddf1143c9a8a1036f40cd0e84a062d3881c33aa1180b4e90ad0ea68240c4c11c33aa190830780fe04129422858114320a40c8) Z)
 (U 0xae864cc4e64ac8c08a2068642130ca84260a510944b298821293406f0ca64082a4081bc3299020a92887e0260510c82c0520a81c088) (N Z
 (U 0x4c8a0ec4a2c8c6660a4284212ce6a8240faa4978112430982145410a2a086029) Z))
 (U 0x21b10aab2138b1ab02a21809190843b2990a01fb444f0ca462087ed10cc32a19081fac312eca846207e70a4bb2290099f8422f2ca486027e7063cb2128189f8414f0ca4860269a863c32128189a52150eca8462069a4a43b2290099a51230eca864206400e78098150320a42480e187) (N (N Z
 (U 0x2291a1229b2b00a00a99190843b2128983c24150ec842a60ee3033cb2990a03c4406cf08a6204e9288f811824486150490a82484a089) Z)
 (U 0x9b2a29bb0aa032228811190984c31a900a2e042330e64a082c7105343a9180a309242d0ea26804bea82c33aa09902c910de044889160448d0218380a8) (N Z
 (U 0xceeca802a6466a8842042112c86a20503504bcb229881413a23e04450a250831424c0e02608604a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLLRL : E19B.Tree :=
  N aTLLLLRLL (U 0x21b2b89b8a329ba1b2929391832100884bb2a190807dc612eca642801f5114b3a9890207d4432ec6a80421f50c4b39a820907d4292ec64a8201f1064bb1928a00794152ce64a2081f304cbb190aa007cc0d2ce642a081e502cbb11882a07c4070eca864201f69843b2990a007d2450cea624081f490c3b1aa01087d2310ce6a08241f48a43b192a0807c2190ec64a2801e48543399288207ca130ec642a801f283433990a8207920b0ec4620a81f081c33990a8207110b0ec64a2801c42543b2a08190670470ec8a642019c0e43b28a19004901d0cea2680412406c3b0a90218490170ce2a046812403f8054124320a23c5) aTLLLLRLR

set_option maxRecDepth 100000 in
private def aTLLLLRRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xc2a40a08a684266421e046092224849444c10a340a82181c00c) Z)
 (U 0x291b0a93a8aa2b301900a1a1084b42a10983164252f0a46280b6f01bc3292188316218d0ea64820b6e82cb3a918a03231070eca64820c8c22c3b290a182a800fe0448911504a0e0250320e8) Z)
 (U 0xa8d0a48e8a466ac82ca04066242130e8a64208cb08cc3a98a1023140d30ea864207a502c4baa1890225c06d0ea6842079890b43a1a90822aa12d0ea6824088881c33a299082271230ce86a4208b444c33aa19081b990af0ca8624087c21c3b2a190816104b0eca8642061003f8114228510e0260341a7) (N Z
 (U 0x6c8a6cc8c80a224048a64260f3086a204f1904cc3aa1900bc240b0cea86420eac43781112508a1424c0e026026069) Z))
 (U 0x2029b3baa32129ba328920981908433a990a0169c44d2e842a605a50344b219280968c0ad0e842a6059283343a1928096820af0ca6480259a22f8094148290620e0160c7) (N (N Z
 (U 0x8c6a40b08ea82ac2684604210ec6a4820e4b0a43b229081b924230ec86a204e4504f8092230541243808a1181c069) Z)
 (U 0xc4aeca64a68cc2a6e80824642130ca48260ad50544baa10982a6c06d0ea86420a7e88b43aa10982a72070cea86420a9248bc32a10982c2087e046094144320b00b01a0c8) (N Z
 (U 0x2ba329b0a9aa01a1118908433aa1180c0010be04489821851130340a20b01602a) Z)))
 (U 0x2131ac2b1232139c283a89a300990843b2992080fd4490eca642083f310cc32a10980f0c252ec8a42063b308bcb2920980fb4150ec84a2063e104bcb290a180f5c0d12ca420863b501bc32920980fa214f0c84a2063a884bc3290a180f4a0cf0ca4208631481c33a290818c39230ce84a20633e44c3b2a10980e88a50eca8406227809c3b29a0900ac817e0260510d022838226) (N (N (N Z
 (U 0xd0e66e0886424aa48c40a86220f0c68a240dd90543b21a900b70c1330ca68420dbd034c329a108367c0b0cea68420d2442c3b2299082d702be04609223054124260860c8) Z)
 (U 0xec8a26a2844cac884a062642010cea64208a2510c3b1a8920288c250ec64a820a21064b3892029a87c06cf0a84206a0e90c3390a821a7f907e0214541283808a130320c8) (N Z
 (U 0x30a028839919a2b1a82091083c321a8903f3c152ec86a402fc704cc3211a883f040b30ca68420f9301b43a9a1083dd2070ec8a6402f7c48c3b2a19083a7026f0ca68420ec005f81182508a144460c22c08c109) Z))
 (U 0x3a31b12bab211b1ab22908118a084c329a1081cf41930e6a82407b5054c3aa19081cec12d0ea842607ae913c32a19009c9a430ce8a60426ec48cb39aa0901db9150ce8a624070844f8118230520d02900e107) (N (N Z
 (U 0x2312a19b122832081a9090983c321a8813ba4132cea24860ee3033c3291820bb74070cea26840ec8437811824486150488a82504a089) Z)
 (U 0xae4ca8c66ea4c2608a0642482130ca68240c5d054bb290a1830c40d30ca64820b5f02cc32a1098301c06f0c8a6240bc288bc329a090315214d0ea84260b9481c33aa11882cd90b0eca84620a580ac3b2a19082a580fe0460921444c0a426052148) (N Z
 (U 0x291b29b22a0280a10999083cb1a0a8140340af0c8a206502f01c3b21a9083fa81be04309221450928340a22306406a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLLRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x8caece8aa8a8c6e246600244212eca48260d41054bb21a881350c132ec682a40d43034bb128a01b5040af0ca82046d2e90bc322809934ba250eca82604cd012c3b229890334035e046086144488d02a086108) Z)
 (U 0x1b2baa0b30a1a9132229190818084bb2920982534152ec86a20493d04cbb28921825f40d30ca4682094302c3b2a109826ea24f0ca864209b888bc3290a1826820cf0ca6482099c82cb3a8a0192389130eca648208b812c3b2a189022d8350eca864206be0cf81182505112826086187) (N Z
 (U 0x22b1239332a281a0189099084c32a09903afc0d2ec8a4602f5f02cc32a1018bd9c06f0c86a240eb0853c32a1018bd8a070cea86402f5c42c3b21a90838301d0ec8a6420e6e03f810c24854124310a824862109) Z))
 (U 0x8a4ec8a4a68c8c6082ca6260442130ea68420629064bc29a0901a04152f0a6820462304c4baa118099cc0acf08a640261e88b43aa1180970a0aed08a640267048cb3a9a0901969152cea682045ca44bc32a118097308b0eca864205a806f8118250520b01182c167) (N (N Z
 (U 0x229bab0993228288122199084b3a29081ba04232d0a42806e7f02f811420652130308a81901c049) Z)
 (U 0x2a3122933222b28219818909084bb29a1082f7c192eca68240b69054b3a9a0812e541330ca82640b870343b2291882f62290ec8a4206bc288bc32a09902e3a0d2cea68204b2844c3b2a19082a381de046094148490b022846128) (N Z
 (U 0x322b28821b199a90a0110843b2291884050a9e04610624889150488c42480e02a) Z)))
 (U 0x8d00c2e8ca24aae66a8826c64402130e6a48204cd094c39a920093342330e486a204cd034c3921a8093340ad0ea684204cc91343a9a100933242d0e84a6204cc85343a129809332132cea648204bc524339aa10812f1312eca64820434134bb29920090d04b0ec6a84204340d43b1aa10090d033e04508a106380981c6) (N (N (N Z
 (U 0x2bb232a1211b8a99b0192100884c3aa099037f42330ca42860dc5034c3298209373c0b12ca60284dcf01b3c29a010b56212ed0a68402d5844c3b290a1835c88d0eca86420bd407433aa19082f101ad0ea86240bc405c3b2a09902f900fe04509122852124308b0168) Z)
 (U 0x2a092391aa1b33ab1a818921084c329218829a41912ea46820aa503343aa18902a1224d0ea84620aa083433aa189029a125e046094148310b00a8160a8) (N Z
 (U 0xaec2c66cc0aa88480664422130ea68420f9b01c33aa1180bec9230eca86420f3409f811442891230521143808a069) Z))
 (U 0x309ac12923a8ba02a313180a190843b2992082154490eca8640285310c3b2298902134250ce86a24084d054bb29920820fc0d0ce486a0282902cbb2a190820dc06cf0486a026e282c33a9a1081f69070eca864207da21c3b29920099d84b0eca864205b803f80911504a0e026032187) (N (N Z
 (U 0x293313222a2a1998a8109084bb192a083c94190ce86a402f1d04cbb2192883bec0d0ce8a4602ea448f81182508a148450b022846089) Z)
 (U 0x6eca6ca8cea80ec8240246642130c64a082c87054c3298a10323c0d30ca28604c7902bc31a900a321a22f0ca82640c78833c3289a01323a0be046094106320a4248380c8) (N Z
 (U 0x4c4eca8264866a80a20420f0ca8462104682c3b229908411913e04490c250891444a0e02608604a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLLRR : E19B.Tree :=
  N aTLLLLRRL (U 0xed08a48ad02e4ac8408a68666024212eca6420826510cc3aa1908098c3130ca84260261094b42921880984190eca6420826490b43aa1908098a30f0ca84260260893b42921880982190cea4862025a4643b2a10980968a5e01603404c0a816146) aTLLLLRRR

set_option maxRecDepth 100000 in
private def aTLLLLR : E19B.Tree :=
  N aTLLLLRL (U 0xb08ce28e26ca62906ca88ca60e4044212ce8a46201110a4c3229881048c232ce84a602111064c321a890048c152d0a428600fb034b428920183ec0b30ca8406211f01c33a29188044228f0c8a620412288c33a12980844218f0c86a240122853b4290a1803ea0ced0a248060fa82bc32a1018847a070cea428600e843433a8920183a10b0cea8406211641c3b2298810470a30ec86a24011c2543b2a18108468870eca864020e40ac3b29a10803901d0cea864200dc03f804c0c8190522e5) aTLLLLRR

set_option maxRecDepth 100000 in
private def aTLLLL : E19B.Tree :=
  N aTLLLLL (U 0x6ec30a4cae868a7042ad0a80642ec8024130ca68420069144c329920801a44930c6a84200670c4c31a9208019c2930c6a2084065094c31a881201942330c62a480063054c318a902018c1330c624a80063034c3189282018c0af0ca68420068943c329920801a248f0c6a84200668c3c31a9208019a28f0c6a2084064893c31a8812019222f0c62a480062853c318a902018a12f0c624a80062833c3189282018a0b0eca684200685443b29920801a1490ec6a84200664c43b1a92080199290ec6a20840644943b1a88120191230ec62a4800624543b18a9020189130ec624a800624343b18928201890b0ec6a824004c0d43b1aa0810130330ec6a284004c0b43b1a8a0101302be00e026046444) aTLLLLR

set_option maxRecDepth 100000 in
private def aTLLLRLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x1b290b02982a0a211908781144289221450924380982183200b) Z)
 (U 0x2a39a29331319280a30099a1084bb29a108310c192eca68240cb3054b3a9a08132d41330ca82640ca9033c32a09902e320d0cea68204c9244c3b2a19082c301de04608c148490d0228460e8) Z)
 (U 0xc8a4eac64a8e70a8460c2068242130ca48620869064c3a9a09021ac1530ea864207cb04c4baa1188216c0b30ea8426085d01b43aa19081da222d0ea8462071482b43aa10981de2070cea8624084a48cb3a9a09021a1150cea862406ee44c33aa109820c906f0ca846207f422c3b2a190818501b0eca8624065e05f8118250520c42c02c1e7) (N Z
 (U 0x48acc42686aa0c80626844212eca84260f17094bb2920983cd41530ea84260f2701f81122448c160430d02881a069) Z))
 (U 0x3822a32ba3012129a9990ba31900884c32a190812c41930ca8624051b054c322988114a41312ca826405290344b228981146c0b30ea8206453d01b43a28118948a24d0e8a064249a83343a2818913ba0ad0e8a02464c481c33aa10099489430cea860424ee45433aa18091269130cea820644c441c3b2a190811f898f0ca8260445212c3b2298901148350eca8642034c073c32291808d301b0eca860423b605bc32281890ed80fe046094128310a22a6) (N (N Z
 (U 0x23a90b290aa29a20099910803c3228091b88c230ce80a246e2104bc3190aa0387c0d0ce82a604e0444f8098214521243408a11838089) Z)
 (U 0xaec85040aeca8c2486268604210eca64820ae9124bb2a19082a0c432ec8a6420ae108cb3a1a9082b8412d0e8a6420aac88b3c21a9082ab213e024454128380980d00e0c8) (N Z
 (U 0xe8ca266a8a860844264200f0ca86204fef04c3b2a09903fbc0cf0ca68204fe684c3b298a103f990de02448a1424c0e02508a1602608a) Z)))
 (U 0x2c1a33a1a9032312ba13a0a98819084c32a18810bcc4330c84a6202eb064c321a8900adc1530c86a2042b504cc32992080b3c0d30ca862402cd01bc32a18810bca42f0c84a6202ea863c321a8900ada14f0c86a2042b484bc32992080b3a0cf0ca862402cc81c33a992080a090d0cea8624028041c3b2a18900aa8870eca684202660743b29a108096817e0150320b01902a226) (N (N (N Z
 (U 0x313aab122b1821992b1a0809084bb2a09813604292eca84260d87094bb28921834bc0d2eca40286d6101c3b2a1890363a310eca84260d8a8943b292009b542130eca42086d6a81c33a8a1903469190eca86420b4a0e4bb2a099032282de045092144488e02508a168) Z)
 (U 0x8caeaec2e2486c68c80a6624042130ea462809e5114c3a8a011a7241330ea2408694301b439aa108260230d0e6a24809c68933c192a082702192cea628048ee42cbb2a1081a3c0a32eca8620479e0cc3b2a09181d58270cea4862079206f810a242581143408c167) (N Z
 (U 0xc4e80ae468a66ac6280244210eca84260f7f11433a92081bdfc430ce6a4820f7d0a433a29081bdec230ec64a802f7d0643b2128983dec150ec0426a8f7901bb42a19083dc2070eca86420eb211f809223058112430d02908a129) Z))
 (U 0xe8ac628a2c6e8caca604804242612cea842066c310c3b1aa1081b4c310ec6a42806d10943b2129881b3c192ce68a0246cd04cb39a8a011a940b2ce8a20646cb01c3b2129881b2218ed06a82046c684c339a8a011a7a0b0ce8a20646c481c33aa10819a71430ce8a64205e606f8098128450d02884c1a7) (N (N Z
 (U 0x309bbab12b3a30a029a119084b3a1a88139ec130cea68402e8644f811823052124308981500e049) Z)
 (U 0xc48ae6c88e462a60c40426a820f0ca84260c1b11433aa1900b054430ec6a4820c190a43b229900b04c230ec86a402c0704bc3229890300406d0ea86420b1c81c3b2a1908297847e02488c150490e02281c108) (N Z
 (U 0xc6a24cc808ac0a48626421e04490c2428a160450c42480e00a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLRLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x8ca42ea42a8ea0688c026644210eca64280cbf1133c291a00b2dc42f0c8a4602cf508c33a12980b3ec12f0c642a80cf70343b2a189032bc070ce84a602ccc44c3b2a1908283847e026085148490d022838108) Z)
 (U 0x22bb092b8b1229a319a82190810843b299208254448f0ca4628094f1143b1aa108253430f0c6a248094b0943b228901a524230ec62a840947063b4212809a51412f0c840a2694302b3c2010a9a50406cf0a260848e881bb4292009a361130cea862046b40cbc32a09181bc0270eca486206b206f80942285810c308941c7) (N Z
 (U 0x23b2ba8b2b281198122099084c32289813d4c2330c40a826f4d04f811120a541283809821834049) Z))
 (U 0x86eac46248ae8ccac02660a448212eca86420619184bb192a08174c192ce46a2805d3054bb21a8811814132ec642a806170343b2a19081862610ec64a8205d28643391a8a0174a150ec86a20460484c3b190aa0185a0d0ec86a42058e0778054128310b012826167) (N (N Z
 (U 0x33a1a29b28228aa0811919084b3a1a88138e4130ec6a4820e648a43b229081b98a232cea68204e5044f8118250521242c08a1181c089) Z)
 (U 0xca8282a6286ea80ca80644642130c84a620ac304c4b121a882b0c0af0ca68420ab290bcb1a12882b3a0b0ec6a4820ab248cbb21a9082b3913e04608c148260861502c0c8) (N Z
 (U 0x343a2b22881902a091990843b292188402419e04609422851112320a22500e02a) Z)))
 (U 0x232c22bb2a13a9201a19b2909900884c3a9a108104c1930ea6842040b054c3a9a1008e34130f2a846023f102cc3aa19080fb406d0e8a640237088b3c2a11808dba0ad0ea8642035481c33aa19081039450cea8640237e50bb42a11808f690b0cea864203c841bc32299008f70a32eca6842040c254bb29a1008dd8930eca864203c221c33aa19080b78470eca864202ec06c3b2a19080b7017e0460941303202c266) (N (N (N Z
 (U 0x312bb2ab292218b210201891883b4aa188137a4232eca86240dbf05434a9a08137741330ea84260daf01b43a99200b4a20aed0a86204d8644c33aa118831102aed0a86420c0a06c33aa1890304817e0448942245810c308b0128) Z)
 (U 0x130ac8eea802ccaa864406264212eca86420a4510cbb1aa108290c310eca86420a4490c3b1aa108290a31e0160460d02904c0a816088) (N Z
 (U 0xac24ec4c6686a4868a0024210eca84620fdd0a4bb2a18903f64252eca48620fa1033cb2a1900be640af0ca86402f8882c3b29a0903e29150eca86420f500b781142448c148488e0260860e9) Z))
 (U 0x33a4289b1ba8aa201b28901210984c32a11881eac2930ca846207c708cc3290a181d740d30ea4680275102bc32a19081eaa30f0ca864207c688bc32920981d7214d0ea4860275084c33a921809b09132cea468026c242c3b2a19081890332eca846206240af8114248490e026046187) (N (N Z
 (U 0x86ca8cc6a8a80a4046224620f0c84a260efb0543b218a903bc40d30ca84260edd01b43a9a0903aaa070ce8a6204eb448f81182508a144460a42484a0a9) Z)
 (U 0x2bb0b28a2b2a1a8121021899084c3212980b13c1930ea84620c1f0333c2a10982ffa45e0460829484c0d029016068) (N Z
 (U 0xca48eaac8c6660822404212ce06a42904104cb39812a0c1040d0eca4820702c14c3b128a1840b02de04608520a51122460c82c08608a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLRLL : E19B.Tree :=
  N aTLLLRLLL (U 0x8c4ae64ec886aeb08c6e6c8a02402420ed0a642801c1114bb2a190806fc30f2ca846201bf0a4c329218805cc192cea4826016f054bb29208186dc12d2ea4286016f033cb290a0186dc0aed2a620841b901b43a2899006b228d0ea4286013283343a90a01865a0acf0a602841a081c33a2989006b1310cea4826013245433a92081865912ed0a620841a041c3b29218804d8990eca4820619a24bc3290a0186688b0eca864201220e43b28a19003481d0eca2860410206c33aa181083f816d0ea806420fe03f809414829062325) aTLLLRLLR

set_option maxRecDepth 100000 in
private def aTLLLRLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xc2c4666a868a082044210ce86a42106486781144289122252130418e02508a02b) Z)
 (U 0x2a3b320b9ab1aa28190190a1084b3a1a900b0fc1330ea86420b5901c3b229900ae5a230ce86a402cbc84b43a2989032c2070eca84260ca43143b2a19082a5047e046092150490b02281c0e8) Z)
 (U 0xa8c66a8cc86ee6a6ca804024242130c6a48208cb0a4c3a192809d540b30c6a42808bf01bc32a188122b242d0e864a0275682bcb298920221a070cea862048a450cb39a28811ab1130ec64a28087c2543b21298815e81b0eca862405fe05f8114230430c828864167) (N Z
 (U 0xac484ccac82604a066a2842130e8a4602ee708f81052488c1504a0e022846029) Z))
 (U 0x2a43a3b2aa192291891b201908804c3992a0816141930ea8642056302cbc21a89015ec06cf06a428058489343a2990815ea0acf0a6824056281cb3a9a0091599432d0a4826056a41c3b2a18811598c2f0ca8462056a22f81182504a09413032147) (N (N Z
 (U 0x8aecc826a2c624406a8864210eca86420e304c78118250508a42604c0a816029) Z)
 (U 0x211ba9b22329030b22881199084c32a09902b2c0d12ca82604ad302b43a29081a9fa22d0ea82604b0e82c3b2a09902c088de046091128308b0160160a8) (N Z
 (U 0x8a2c68ca864a06a4862421e04489821851130340a40a81600a) Z)))
 (U 0x8c6a4ea4e22c68ca0a4e2c8606428130ca8462039b0a4c32a18900dc42530ca8620437108c4b2921880e6c1912ca682403710544b29a0810dc41330ca6482038f034c32992008e3c0ad0ea68420396863c329a0900cea14f0ca6820433a84b43a9a1080e1a0cd0ea6840238682c33aa19080e59290eca8624033a4943b2a18810ce9230cea8642038643433aa19008e190b0eca864202960b43b2a19008a582af0ca68420296073c329a1008a581be0260540c82c0462c6) (N (N (N Z
 (U 0xa2c4ce2c4a8c8826a086044620f0ca48620dc70643b29a09036fc14ed2a68204db904c33aa098137040b2cea84062db301b3c2a188134ba12ed0a86204d5a48c33aa11882fc82aed0a86420ba006c33aa18902e5817e0460922245410c308b0148) Z)
 (U 0xa1ab3b2b9a0aa2921810990804bb2a0901a80c432ec8a4260a03094bb192a082804192ec2064a89ff01c3b2a0901a80a430ec8a4260a028943b192a082802190ec2064a89fe81c3b29209827f107e01484c0e02488c1502a128) (N Z
 (U 0xca424c2ac66a6886802044210ec64a820fbf063c321a900bef4130ec684a20fbd033439a8a013dfa230cea68240f7e517811824885130428d02a0860a9) Z))
 (U 0x93a21b0a2b1aa2839b2281908904c32a18901b9c1530ca864206d904c4b2a09901e940d30ca8462079f02bc32288191ac222f0ca82640796833c32a11881e1a0b0eca8204672450c3b2a19081be9130eca8462074a42f8118250490c821838147) (N (N Z
 (U 0xeca862e6caa860c084426420f0c8a4260edb0943b2298813b5c230ec84a620eb1063c321a8903b3c14f0ca84062ec501b43aa18903aca070eca86420e6609f809422851130380922304a0e9) Z)
 (U 0x28d08caea408c66c646a2804212ec68a420c4f064bb2a09902dc40cd0e8a6204b6288bc31a2908310a19e0460911504a0b022816088) (N Z
 (U 0xca466cc8a40a0882266420f0c684a2102682c3b21a908409913e04189123052124340a82186204a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLRLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x322b892893baa318320190990843b2a1908330c18f0c8a6240cc30543b229908342412ed0a82640cc303433aa118834240ad0e8a4260d0901b43a290983372070cea84620cdc42c3b2299083370930eca86420a360743b2a19082bd01af0c8a6240af405bb42a09902bd00fe02488c150490c42a0621a8) Z)
 (U 0x338ab2a3a8a2aa031a19319081084bb212988261c192ec84a2609a5054bb21a900a5141330ca468209a702bc32909a0264a450eca8620497290b43a99208254a0b0ce8a62048e448c3b2a11881e302b0eca4862081206f81182305410c32086147) (N Z
 (U 0x32a3bab22a031928099099084bb21a8813d94132eca42860f63034bb2980a13b14070ec86a204f5e84bc32988213a22070ec8a6240e0809f811822850914310b0228580c9) Z))
 (U 0x2a3b01aa3b21ac23909a288119084bb2a19081a0c430ec6a48206810a43b190aa019640d2ec864a2064b02c4b2190a819f406d0e8642a05ea81c33aa19081981430ce864a205c442bc32990a018e8870eca6284059203f80921243809815032147) (N (N Z
 (U 0x8ca6ea8ca608a282460464212ec8a4206e7708cc3290a01b9f40ad0ea24806e4482f811423050928320861901c069) Z)
 (U 0x3229229b1b92282a30819108984b39a9200ae7c232ec864a20bd5034c3aa19082ecc070eca46802bc490c3b212980ad7a12d0ea68420bbc81cb39a9200acd123e04508a144460e0228340e8) (N Z
 (U 0x2b209329282a01218999084c321a900c06c130cea6480302242c3b29218840001be04489422858114308b02302606a) Z)))
 (U 0x2cea84af0c482e6a0a6648c268042130ca8624048b114c32a1881122c4330c8a64204870a4c322989012142530c8a620448508c4b21a908121c1912c86a2404850544b21a88112141330ca64820481034c329920092040af0c86a420478863c321a89011d214f0c86a20447484bc3291a0811c20cf0ca4680247082c3b22990811e1290ec8a62404744943b22988111d1230eca648204704343b29920091c10b0eca864203a20b43b2a19008e882af0ca684203a2073c329a1008e881be0260540c82c086306) (N (N (N Z
 (U 0xa8ece6ca868aa4c684460202210ec86a420dd1064339a2890374414d0e86a204db104cbb2a099037bc0cd0e64a208d6884c33a990a03639450ec6a4820d8e2a43b2a190832a81de0460922244c10a34086108) Z)
 (U 0x1229b0a12b21b2022981a909084bb2a10982a74450eca48206a9b10cbb2298812a54230ec86a240a890543b21a890297a15e026052130340860b01a0a8) (N Z
 (U 0x48acca4866a8c62602844020f30a42806faf02b4c2a09813f120b0ec8a4260fa42943b2a1810bba026f0ca86420eee03f81114309821450928320920a9) Z))
 (U 0x3013b2a10ab232a99a18b1a011084c32921881dbc1930c86a240841054c329a100a0341312ca648027ff02bc32291881f3228f2ca648026ae82cbb21a8901ed9152eca684026dc44c3b2a19009fb0c330ca4862066e06f8118250520b023026147) (N (N Z
 (U 0xca6ec86cc80aa420864422612d08a6402f1904cbb229180bc0c0b30ea84620f2101b43aa11883aea070ce8a6402ec244f81182488c1444a0d02881c0a9) Z)
 (U 0x6c4ec8262c84aa2ae8084642612cea48620c69064b4298a1030dc0d2f0a84620c0d02b43aa189030ba24cf0a86420be288c33aa11882d110be0460921444c0d02a0160c8) (N Z
 (U 0x4eaca4aa6086628840242112ca8426104301bc329a09040ea132cea8462103a42c3b2a190840601be04490c2448a160450d02888c08a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLRLR : E19B.Tree :=
  N aTLLLRLRL (U 0x4393218a32b92a109baa9a0b0190804c32a090189144330c8a4260245094c321a90809241930c6a820424104cc3298a1009040d30ca8642023501bc32a0901891242f0c8a4260244893c321a908092218f0c6a820424084bc3298a1009020cf0ca8642023481c33a9a1080919190ce8a640223a44c33aa118808e90d0cea8642023241c3b2a190808c087e0160320b01502a226) aTLLLRLRR

set_option maxRecDepth 100000 in
private def aTLLLRL : E19B.Tree :=
  N aTLLLRLL (U 0xeac684c8a462eac8a8ce066c2ea044212eca64280105114c328a101840c432ec6a84201010c4bb22908183fc232ec64a2800fd054b3918aa003ec0d2d04820a60f901c3b2990a0041244f0ca2840610290c3b1aa1080402310ec8a42060fe88c3b1928a003f2150ce462a800fa833b412082983e2070ce8a42060f648c33918aa003d10d0ce6820a40e641c3b28a10183c0c30eca842600dc11f80540a41a01a265) aTLLLRLR

set_option maxRecDepth 100000 in
private def aTLLLRRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xc68c2c8a00a4428664210eca8642105603f811141890a2848914320a42487002b) Z)
 (U 0x291bbb28931ab2a01a021189084bb21a9083304192ce86a024c4704cc32a1900b2d40b2d0a68042cbd01bc32a1900ae520acf0a68042bfa81c33a9a010b251070ec8a6042ac609c3b29a1082c501be04608c1504a0c22504c128) Z)
 (U 0xa2b143932b2a39b03a1900a190843b2a1900a2c4430ce8a64028b108c3b192a08218c190ec86a2408af0543b21a900a0dc130ce862a408af03433a19280a0dc0ad0e64a8207168643b2a19081a281d0eca8642056006f80819484c0d02a064147) (N Z
 (U 0x9338b21218abaa0219299083cb2a18903cec14ed28a2640f3b033cc2290983cdc06d0e8a4260eca81f81182488c150490c42a01a089) Z))
 (U 0x2b0429c0883b1ba02a2318a92191084c3aa190815341930ea86420537054c3aa190094dc1312e8a46205370344ba2918094dc0b30ea864204bd01b43aa118814ba44d0ea8460252e90b43aa118814b20cd0ea8460252c82b43aa118812aa070ce8a642052e49433a2990094b9230ce8a642052c45433a2990094b1130ce8a64204aa41c3b2a1908121886f0ca8642039a11c3b2291880e68270eca864204120743b2a190090481b0eca8642039805bc32291880e600fe04608c148340a82e6) (N (N Z
 (U 0x3a31a91b122a219028899080343a9908238bc430ce6a4280e2f0943b192a0838bc18d0ea64208e0e90c339a90a03839250ec64a820e0e267808a21452112310a21c00e0c9) Z)
 (U 0x4c88ae68a648aa28c2640462130ca86240afb0944ba99208296c0d12ca64802abb02b4ba992082a5a0cf2ca64802ac482c3b2a18902be125e04508c148310a8188160c8) (N Z
 (U 0xca862c82688602a4464200f2ca68204ff504cbb298a103fd40cd0e64a208fee84c33990aa03fb90de046091228509302508a1602608a) Z)))
 (U 0xa648ce8eac4c6a8a6e8a4064022c20f0ca648203551243b2990a00d4c450eca8420635110c3b1aa1080d5430f0c6a2480353093c32289018d44232ec84a20634704bcb120a818d1c0af0c6a2480334893c32289018ca222f0c480a2631082c3b2990a00cd1450eca8420632850c3b2128098c4112f0ca6280428612c3b1aa0810a1833e02504a0e02181c206) (N (N (N Z
 (U 0x48e80aca46a6246c86a2804212eca86420d99124bb2a1908360c4330ca86420d71034c31aa10834fc0af0c8a6402d9688bc31a2900b4da12f0c6a8420d4a82c3b2a190832704be0430911504a0e026086108) Z)
 (U 0x12bc2b9333b2a2122998821810884c329a10827e41930ca682409e7054c3aa19082644132f0a846209f7034c3aa118827cc0b30ea8642099501bc32a190827d224d0ea864209dc88b3c2a1188279a0cd0ea846209d682b43aa118825d2070cea8462091a41c3b2a19082408930eca8642077009c3b2a190821a01d0eca864207c206c3b2a19081cd0170cea846207ce03f811825052130310a8247) (N Z
 (U 0x28a30aa319b1a2918210810843b2920983e9c150ec86a204fa304c3b289a103e840d2eca48602f9702c33aa19083e09290eca86420e900b781182488c150418c4288980c9) Z))
 (U 0x8a642e8ca2ac64e60c8a604242810eca6428075f1143b1a92081d74290ce64a82075b0643391a8a01d64152ec86a20474b04cbb2192881d5c0b2ec6842a075501bc31a8a101d4a28d0e862a406b282b439a09281b12070ce86a20469244c3b29a10818581b0ec68a2405aa05f8094148490b0230621a7) (N (N Z
 (U 0x33a2991b1283a2a01089990843b2992083aec48f0ca40628eb910c3b228109baac22f0c40a826eb704c3b1892a03ad40cd0e42a806eb284f80912285410a38098218340c9) Z)
 (U 0xa0c8a8c44aa8866ca6642022412ce8a4206c3308cc31a8a102e140d30ea64802c2b02b43a99200b0a248d0ea64802bb682c3b2a11882b904de045089160460c22a0160c8) (N Z
 (U 0x322b32aa281881909219084c3aa1908401406cf0a4680300a82c3b29a1083fe00fe04610625089148450c22a03206a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLRRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x2b13aa1bac1b018ab2009219084bb229180b3fc232ce84a602cff04cc3aa19082ebc06d0ea64280c1c9143b2a1908289847e044882950490e0250380a8) Z)
 (U 0x28133c03a2ba32298ab1899201083c32a10982654450cea8620499310c3b2291882644290ce8a620498f08c33a12980a60c18f0c68a24098705433a1a8812604130eca8264097b033c322989025dc06d0ea864208d881bc32298902418950eca8642074211c3b2a19081c381d0eca8642070205f8092230541243808a1c7) (N Z
 (U 0x8ac4a42c6ea08ac062864420ed042a608f4c44f8102a60861444a0d021834029) Z))
 (U 0x8c4ae64ca88a0cc8a8c2620464210eca6420865710cbb2129881954192ec84a260653054bb212809994412f2ca42860649033c3290a18178a0d0ec84a6205ee4643b21288197b1130eca2864059a07780941442c08a1a026127) (N (N Z
 (U 0xeca6c28a4caca0808462642130c86a402e7504bc31a920839ca290ec8a4206e3c88f8118250521302908a1181c069) Z)
 (U 0x4c8a0a2ec2ac6c68466280a4212eca64820b7f034b3a99200ae140b0ec8a4620b748a43b2992082d6a0d0cea64802b6682c3b2a10982d30c5e046094148490a2260160c8) (N Z
 (U 0xca844c8aa02802864664212ec64a82101f064bb21a900c054132eca6480300702c3b2921883ff81be04609422852114308b02302608a) Z)))
 (U 0x328a392093ab18b1a1baa02b0191084bb2a1890119444f2c8a64204650a4c321a9080f6c1912c68a2403db054c321a88111041330ca864203ff034c32a1900913c0b12c8a604244f01bc3229908118228d0e8a624032e833c32a190090820af0c8a604244481c3b2a18901181450cea8642032e4343b2a190091110b0ec8a604242041c3b21a8811070930ec86a4202420743b29a1008a701af0c6a804229c05c3b2a19080af80fe02504c0c8290622a6) (N (N (N Z
 (U 0xeac8ae8ca8c66026a26448042112ea84260dd7114c3a29188375c28d0e6a8042d4081c33a9a100b5010af0ca86240c5011c3b22990831402be041292230541243808c0c8) Z)
 (U 0x3022b91a3293ab0a228901990843b29920829a4492eca86402a6310cbb2298902974250ce86a240a6705433a1a890295215e026054128310980c80e0a8) (N Z
 (U 0x30b222b932318299a281108843ca89021be4c06d2ea82604fb082cb42a1810bc1826f0ca86420f0e03f8112430982145092831092089) Z))
 (U 0x8c508a46ae6c6e208ac8a062442130c84a6208290644b1a28091e541312c6a280481f02c4b229018a09c06d0ea8420680e90b43a289811fea0b0ce84a6207a4463c32290189f7086f0c8a642064a06f8118214488d02a04c127) (N (N Z
 (U 0x824c42866aa0c860a684224130ea64280f151178102a5089160450c821838029) Z)
 (U 0xae8228c66eac8ca624064a428130ca68420c73064b3a98a1030e40d2f0a84620c2702b43aa19082f1a22d0ea68420c688633c2a11882eb20be0460911484c0d02a0160c8) (N Z
 (U 0xc02ca068668a6a40482420d0e840a2703e82c3b29218840301be04510a26085148418c22c08c04a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLRRL : E19B.Tree :=
  N aTLLLRRLL (U 0x82ca508c2f0ec4aca668a4e2608640212eca8426022b114c32a188108a44330ca864202250c4bb2a1188087c2930ca8620420f08c4b292188088c1912ca682402190544b29a1008784132eca6284021d034c329920088440b30ca8426020b01bc3292188080a18f0ca682401fc853c329a100875212d0ea8264021483343aa118808020ad0ea842601fa81c3b2a118807f9290cea846201f648c33aa099007f10d0cea846201d442c33aa091807d1070eca864201cc24c3b2a109806c0470eca864201a80e43b2a190804f0330eca846201620ac3b2a190806201d0eca8642014206c3b2a189004e8170eca8264016003f8098150320a43e5) aTLLLRRLR

set_option maxRecDepth 100000 in
private def aTLLLRRRL : E19B.Tree :=
 (N (N (N (N Z
 (U 0x32a1b921b2aa38b2820099190843b29180a334c430ec6a4280cd10943b11aa00b33c190ec642a80c7b0343b09928232140b0ec4260a8c9b01bc31a90a0333224f0c4260a8b1c81c3b298a1027f80fe024848914310a824870128) Z)
 (U 0xa8c2044c2ee06c6ca88a660244210eca64820903124bb2a1081a3ec430ec6a84029030c4bb22891823ec252eca682408ff054bb1a28812404132ec862a40901034bb1a8a0123fc0b2eca820648df01c3b29a09023aa14f0c68a4028fc84bc321928823f20d0ec6a28048ea82bc32a0819236a070cea864208d641c3b2a1180a1c84b0ec8a64208720d43b2a19081a50170ec8a460269403f80981504a0c428898267) (N Z
 (U 0x2aceeac8a8048a606846242130c84a260f2d0544ba9a0903cc406d0ea86240ebc81f810a26086150490c42484a069) Z))
 (U 0x130e8ac82cac4a8eac80240666420f0c642a805a3033b4118a82168c0acf04260a85a301b3c10982a164206ed0462a0859042bc3190aa016408d0eca8642058a03f808612430868150320e7) (N (N Z
 (U 0xec642aa2c6a40a80468864210eca68240e551443b290a18394c490ec6a4280e510978098144460c22a0940c80e069) Z)
 (U 0xcea6a42cca64e8ca880462642130c64a820af3063c322990829d2250ec8a6420a764943b2a1900ac20c3e0460941482a0940c80e088) (N Z
 (U 0x28b228a19ab281912219083c31a2890400215e04508a1444c0c8290921880e02a) Z)))
 (U 0x309bab9322b0a2991b3982228109084bc2128980db41530e86a40240104bc4a092980f540d0f2a862403bd01b3ca90a180da20ccf0a8426034681bb42290980d89250ce8a62043fa48bb42a10188ec1070ec6a48203f02a43b2298810f00a32ec86a4023d624c3b2291880b502d0ce8a62402c409c3b29a1080b6817e04608c1183104a1e6) (N (N (N Z
 (U 0x20310323929ab19a8a18a101084bb2291883764290ce6a8024ddd08cc32a190836740b2f08a6240dad01b3c1aa09034c2070eca86240bf811c3b22990832d02be0450922305810c290920e8) Z)
 (U 0xac8662cec82aa886a40246420130ca68240a210544b299208285c0d12ca46802a2d02bc32a1881288222f2ca64820a2c833cb291a00a85a0b0eca86204a1248cbb29a090284915e0460941482909211838108) (N Z
 (U 0x48ca422886c0ca662a80442112c8a6204fc708cbb2921883efc1930ca64802fc502c33a98a103e110d0eca68420ea607781112508a160448c82c0860a9) Z))
 (U 0xa4e86cae684cc4ca86026024a82130c64a8207830644b2992081cc40d12ca6480271102cc3aa19081a9406f0c8a64207ba893c32992081ea20cf0ca6480276482b43aa19081e32070eca864207405143b2a19009c51430cea864206aa41c3b2a19081708470eca864205d803f81182504a0c8250321a7) (N (N Z
 (U 0x2ae4caa8c8c6086082464a210eca48260ef5054c3aa10983bb406d0ea82460e8a81f81182488c150430c42881a069) Z)
 (U 0x2a1330aba082319a9918a281084c3192a0831a41930c86a402b7504c3b22990830da24f0c8a6402bdc88c3b2a1900ad10c3e0460941484c0a82500e0a8) (N Z
 (U 0x231a92ab3200829920990843b2a19083fd81be04490523083150488c22a06402a) Z))))

set_option maxRecDepth 100000 in
private def aTLLLRRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x2b23ba32a31a3a9891980091084c31a89203584252ec84a062d23054bb21a881353412f0ca64208d6090c3b1a0a9035320d0ec480a26d2282c3b192a083459190eca48620b24074bb129a00ac901be04488c144488d02a086128) Z)
 (U 0xb3a218b23a19012b1a1291a88084bb29a1082744152cea6840294704cbb299208272c0d2cea648029c702cc32a1908254c070ec8a46209c28a3c329920825720d0cea6480295682b43aa099026fa072cea684028f444c3b2a10982440c50eca864206b011c3b2a19081ab8170eca846207fe03f811825052124288981c7) (N Z
 (U 0x8a242aecacc8a60066428420f0c862a40f6f0343ca9009a3bac070ec8a6420e2009f810c2428a160450c422858069) Z))
 (U 0x33a912399aa30233aab190a0118844ba89a10177c190f2a264805df0534ba98a10177a28cf2a624805de893b42a10981779252d0a482605de453c32a11881778a930ca486205de2678118250520c40c80e107) (N (N Z
 (U 0xa2e6ae8ca48a0c80468642212f0682a40e59034bc2a109839e4072cea84260e6841f810c24458118320a41482a069) Z)
 (U 0xca42426ec6c80a6ac80684224130ca68420be7064bb2920982f3c1530ca68402bd702cc3a9a010ae84070eca86204b7688bc329a100af6a0ad0ea68042baa81cb3a9a010ace907e0460941484c0c42482c108) (N Z
 (U 0xb30aa3281918229a091083c32290984020a5e04450c2428a160450c82480e02a) Z)))
 (U 0xd080e828ae6864e46c8c42a4a602130ca486204ab064c321a890132c1530c86a2044cb04cc329218813740d30ca486024dd02bc32a118812aa28f0c8a62404ca893c3229881132a22f0ca846204dc833c32a118093720b0ec8a62404a04943b2298811281232ec86a2404a0454bb21a8811281130eca864203c80b43b2a19008f202b2eca684203c8074bb29a1008f201be0460941482c086246) (N (N (N Z
 (U 0x1933b9329aa0a23101a01a908843ca29881379422f1286a204de504cc3aa1900b7140acf0a68420d8281bb42a19083609070eca86420d7223433aa1908317826d0ea68420c5e05c3b2a190830880fe04449422858118308b0128) Z)
 (U 0x102a33b129aa320b298a0119084bb2a18902b24452cea68204a9b10cb3a298812b14230ec86a240acb0543b21a8902ab215e026054124320920e00e0a8) (N Z
 (U 0x2332a9a192291299009a00883cc209029bf2406d0ea86420fc281c33a992083f61490ec6a8420fd82c7811442898218491123108a089) Z))
 (U 0x8c4e8aecc48a086268c646a2042112c8a46207d10a44ba992081aa40af0ca8426085e913c32a1900a0c242d2ea648207fe82c3b21a8901d69150ec86a4026fe44c3b29a1009f9892f0ca486205d806f8114230520e023026127) (N (N Z
 (U 0x8a4c84c88c8660a026a42420f0c64a820f2f064bb2128983c4c1530ca64280f2b01bb42298813a31230eca86240e3809f81182448c150430a82484a0a9) Z)
 (U 0x2ae8c44a266cae60a8084264212eca86240ca3114bb2a1900b234430ec6a4820ca10a4bb229900b204232ec86a402c9f04cbb229890326c06f0c86a402b4e84bc32298902c72070cea86420c7641c3b2a19082a9847e026052130340a42281c148) (N Z
 (U 0x1232aa2a181b089190804c32918a0415c06d0e62a84105481f81062488c142490e02488c1502a04b) Z))))

set_option maxRecDepth 100000 in
private def aTLLLRRR : E19B.Tree :=
  N aTLLLRRRL (U 0x22811c123c29ab239b28b2390981084c32a18810a7c4330c8a4260297094c321a8900a9c1530c68a2042a504cc32a09900a240d30ca8406227301bc32a18810a7a42f0c8a4260296893c321a8900a9a14f0c68a2042a484bc32a09900a220cf0ca8406227281c33a9a0900a89150ec68a2042a044c3b2a09900a090d0cea8406227041c3b2a1890096817e0160310b01602a226) aTLLLRRRR

set_option maxRecDepth 100000 in
private def aTLLLRR : E19B.Tree :=
  N aTLLLRRL (U 0x30c39928c1a32ba9921a03b3212810884c32a190805f4490eca6408217b1143b29900a05ec432ec8a4062171094bb22900985c422f2c84a062171053cb21280985c41330ca86420169034c32a190085a40ad0e84a06215a85343a12809856a12d0ea6842015283343a9a100854a0b0ce8a406215a49433a290098569230cea8642015243433aa190085490b0eca864201443243b2a190804084d0eca8640210212f809815021838285) aTLLLRRR

set_option maxRecDepth 100000 in
private def aTLLLR : E19B.Tree :=
  N aTLLLRL (U 0x308d2e0f30acec0a2908caa0824664642130ca68420097144c3299208025c4930ca62084097114c3298812025c4330c6a84200970c4c31a9208025c2930c6a2084097094c31a8812025c2330c20a684097054c3082992025c1330c206a84097034c3081a92025c0af0ca68420096943c3299208025a48f0ca62084096913c3298812025a42f0c6a84200968c3c31a9208025a28f0c6a2084096893c31a8812025a22f0c20a684096853c3082992025a12f0c206a84096833c3081a92025a0b0eca684200965443b2992080259490eca620840965143b2988120259430ec6a84200964c43b1a92080259290ec6a20840964943b1a88120259230ec20a6840964543b0829920259130ec206a840964343b081a9202590b0eca482600801543b2920818200530eca428600801343b290a0182004b0ec4a82600800d43b12a0818200330ec4a28600800b43b128a0182002be00e026086584) aTLLLRR

set_option maxRecDepth 100000 in
private def aTLLL : E19B.Tree :=
  N aTLLLL (U 0x3b1a8a31c0c980ab4219342aa193a1381084c329a10800d45130ca64820035124c32990a000cc4530ca6420803310cc31aa10800d43130c6a48200350a4c31a90a000cc2530c6a420803308cc310a9a000cc1530c42a60803304cc3109aa000cc0d30c426a0803302cc319082a00c406f0ca68420034943c329920800d248f0ca64280032913c329908200ca42f0c6a84200348c3c31a920800d228f0c6a4280032893c31a908200ca22f0c42a680032853c310a98200ca12f0c426a80032833c3109a8200ca0af0c6420a803081c3b29a10800d1510eca648200345243b2990a000c9450eca6420803250c3b1aa10800d1310ec6a48200344a43b1a90a000c9250ec6a420803248c3b10a9a000c9150ec42a60803244c3b109aa000c90d0ec426a0803242c3b19082a00c1070eca8642002e21c3b29a1080098550eca6840202614c3b29920800984d0eca6480202612c3b2a19080078470ec6a84200260d43b1aa1008098330ec6a48200260b43b1a920080982b0ec8a642001e09c3b192a080078170ec648a2001e03f8038098683) aTLLLR

set_option maxRecDepth 100000 in
private def aTLLRLLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xb28a2a810219209990878112430942245810a310a22601600b) Z)
 (U 0x291b2930b0b18222a2809991084b3a18a902fdc0d2ec6a2804b9302bc32a1081ae8a430cea64820c904343b2a1180ac384be04608a150488c4260160a8) Z)
 (U 0x32b92b1b92a329b29809201a09084c3aa1908219c1930ca682407d1054c3aa1900a1941312ea846208590344baa1890215c06d0ea8264075e83343aa18901c02070ce8a640284a48c33aa19082141190cea8640282e44bc32a18901fa0870ec8a624061e09c3b2a19081a001d0eca8642062205f8118230510d02a04a1c7) (N Z
 (U 0x31299a23132898102091aa084c32298813bcc232ce84a620f2f06343a92018ba22070eca86240e4409f81112508a160448b02304a089) Z))
 (U 0x3202a2b3a821a1b1093b1a921180884c3192a08146c1930c64a28049d054c321a881131c1330e82a6404e701bc31a9208146a28f0c6a428049c893c3229881131a22d0e8a26404e681c33aa18811291430ce8a62044ce48cb3a1a8811339130eca642804803143b2a19080d10470ec8a64203aa09cbb21a9080ea817e04609410c2c08a1e6) (N (N Z
 (U 0xca84c28a48a28a602466420130c6a2480e17093cb289812385a430ec26a804e164678112214488c42a0921c00e069) Z)
 (U 0xe0a6c8e8a68ea82ac6240464210eca86240a9f11433a9a0812a7c430ce8a6204ae508c3b21a8902b9414ed08a6204ab688bc321a8902ada15e024854124380920e00e0c8) (N Z
 (U 0x6a8cc8a6a88402246642012ec48a206fed04cbb210a983fb40de046086142490c82c0861502a04a) Z)))
 (U 0x22b190a2b3a13b3229a9b8120118884c32a18810b7c432d08a62402df093cc21a9080bb418f3086a2402dd053c49a28810b741330ea860422c701b43a1a9080baa18d0e86a2402948533c1a28810a5212d0ea860422bc81c33a298900a59250ce8a602427641c3b2a18810a58c30eca8604227621c3b2a1908098817e0260540b01302a1e6) (N (N (N Z
 (U 0x2e48ca42c88e06ac646a802420f0ca86240d891143b2a1900b61c430ec8a4620d850a3c3229900b60c22f0c68a240d7d0543b21a900b5bc130ec648a20d710343b212980b4fc0b0eca68420d1042c3b2299082d182be02488c150490e026086148) Z)
 (U 0xca4ecea88a4e6a602684c68402212eca482609d3054b3a92081a5441330ca468209df034b4289a01276c0b2cea2804696101c3b2a10982542250cea842069d288bc3298a10276a0ced0a648029de82c3b2a08192582072cea482068f844c3b2a109823e0a50eca864206d00d4b3a9a1009b40330eca864206ea09cb3a9a1009ba8170eca6482084803f81182505112830898227) (N Z
 (U 0xc8a28e2cc8a80a606246442130e86a240ef704c4ba918a03dac06d0ea64280f6481c33a91a083d890b0eca86420e280cf810a26086150490c22504c0a9) Z))
 (U 0x2a1b232c20b3b2a1a8209011990843ca2918818d422f12468a2063502bc49a92081a3c06d2ea8462063490b4c19228818d20ad30a6482068e81cb422990818d1232ce46a82063444cb39aa1081a3906f0ca8642063430c3b192a0818d0930eca6842068e21f8114230520a81901c187) (N (N Z
 (U 0x21ab2a30ab218290118a19084c321a89039ac1512c68a204e6b04cc32a1810ba0c06f0c8a6024e5081c3b2a1810b941070eca86420e3605f81182504c0c2290981302a0c9) Z)
 (U 0xeca8d0eaacc826846442086a212eca86240c17114b3aa188130544330ca84620b67033c32298812eaa23e043092150490e022816088) (N Z
 (U 0xba32b31a81281a09a11083c4aa0819409407e046106248851424c0c42882c02a) Z))))

set_option maxRecDepth 100000 in
private def aTLLRLLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x8a6cc8a4c88eaa6c08022644212d0a46028cf510cc390982a2d6406ed046a802cf0863b4118a822e0a0b2ec6a4280ce62943b298a1028400fe042891122450c8248700c8) Z)
 (U 0xace4a82c428e62a66c84a680042130ca68420937064c329a108242c1530ca6840290b04c4b1a9208242c0d12c6a480290b02bc32a1908246a44f0ca8640291a90bc31a920824320cf0c6a480290c82c3b2291882469250ec8a460291a48c3b29a1082431150eca6840290c44c3b2a19081fe01d0eca864027f806f8118230520d02a0861e7) (N Z
 (U 0x1a32bb29aa2b0090120999084bb229900bd142330c862a40f4f034bb2990a03d34070eca84260f3e41f811422458118310a82484a089) Z))
 (U 0x2392b19a28a1b29a300a183129083c32990821834430ec84a62060b063c31928209754150ec84a02660904bcb290a1817fc0cf0ca642085f890bc3290a1817920d0ec84a62060646433a128819811130eca48620590077808c1443408a1a026147) (N (N Z
 (U 0xc62ae6c8c4a80aa084266420d0ea42680e60917811821852114308a40c80e029) Z)
 (U 0x6ae28cca6282aea0680448642112ca86420b0510cc32291882c142330c64a820b0504c4b11a2882c140af0ca86420aaa90bc311a2882aaa0b0ec8a4620aaa48c3b192a082aa913e0230520d02a0861901c108) (N Z
 (U 0xac4842cac6a2068a486421e04508c1444a0c8290921880e00a) Z)))
 (U 0x338c203a892b32921a99a309190a004c3a921880fdc192f0a482603f7053cc2892180e4c0d12ea468023f302c3ca918208fcc06d0ea846203f68a33c2a10980fda24d30a428603928334ba992008fca0acf2a640823f281bb42a10980df9252d0a4826037e453b4a990208de906f0ca8462037e2a4c32921880df898f2ca6480237a22b43aa09900bc02d30ea286402f00743b2a19080bb80fe04609414831032266) (N (N (N Z
 (U 0x202b0bb8ab3932a99a18a1010844b1aa090377c2530c8a6402ddd08c4b1a2908372c130cea84602d2442c3b21a90831001be044894228581142c0860a8) Z)
 (U 0xa4c26828a4c68c6a240ca86421e00c2290981a0540c80e008) (N Z
 (U 0xa40c24ca66c6a4868a8024212eca86420fdd0a44b29a0813f2c1330ca86402fb102c3b2921883e190d0eca86420ed20b781112488c150488e0260860a9) Z))
 (U 0xb391a9b38941b8292a3202189084bb2a11881f34292eca842607b9094bb2a19009e44230eca486207d106433a920981f04152eca6840279d04cb3a992009f1c0b0eca4862077a86433a920981d4a14f0ca6840274284bb4291a081f120b0eca8640269c28c3b2a118816c82b0eca4862062006f80981484c0d0230461c7) (N (N Z
 (U 0x32090b32a2a981a029a091084c31aa1083c143130c8a6402ee908b43a92018ba5a070cea84062e9441f81112508a160460a42484a089) Z)
 (U 0x2930b18bb8ab02b22a021190984b3992820b1bc152cea82640b9b034c3291a00af240ad0ea46028c0a90b43a8a1812fd20be046089148448d0218380a8) (N Z
 (U 0x102b091b2b219a2a0109084b3aa1908413c232eca4862104d06433a9a09040fc13e04449422858114428c82c08606a) Z))))

set_option maxRecDepth 100000 in
private def aTLLRLLL : E19B.Tree :=
  N aTLLRLLLL (U 0x1b2ba13a9b12229bc1b11a3b00a809084bb2990a006c44530ca864201af0c4bb2a118806b42930ca4862015d064c329209805641530ca4820619904cbb290a18059c0d2eca428061a302cbb2908218684070eca642801b0913c32a190806ba310eca846201ac8a3c3292188057218f0ca48260158853c32920818662130eca428601668343b290a01868a0b0eca420861a081c3b2a118806a9290cea4286012a4343b290a0186510b0eca4208619c41c3b2920818648930eca8642011c0e43b28a19003301d0eca286040f006c3b2a181083b0170eca806420f603f80540c829062385) aTLLRLLLR

set_option maxRecDepth 100000 in
private def aTLLRLLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x424e6c6ca6a880024420f0c8a642106282f81144289123052124448e02608602b) Z)
 (U 0xa8ce86ec8ac6a8a064062424212ce86a402bef04cc32a19082df4070ec6a4820cc68a43b229900af0222d0ea86420caa81cb3a1a900b1f9130eca84260ca23143b2a19082a3847e046094148490b02281c108) Z)
 (U 0xa8c7022ae88e6ca08a4c606244212ec8a426084b094b3a28901a12c232eca862408b5054b3aa18812304132eca826408c1034b3aa098122d40b2eca8206480101bc32a1890226a150cea862048bc84c3b2a099022f20ced0a8260489a82b43aa08191f12070cea8260487242c3b2a189021c8950eca8642057209c3b2a190817a0170cea846025e803f80981444c0c22a058227) (N Z
 (U 0x290b2a292a2813182099a1084c32a11883cd40d2d0a86402f0b02c3b2a11883b508d0eca68420e4a07781142488c1444a0e024826089) Z))
 (U 0x190abb0a29b10c2a3aa1182190804bb2921809604432ce4a860258108cbb21a9081604152ce864a20581034bb2a19081584070eca4860258090c3392a1809602230ec86a42058085433a1928816020d0eca8642056081c33a299081541070eca8642055021f8052130340a81901a187) (N (N Z
 (U 0xea8cc82a8c0ac84426606420d0e8a6420e348c781142424a0e02504c0981a029) Z)
 (U 0xa8c68ac2c86a8ca0280464642130c6a4280ad3094c32188292ae4070ce64a280a7a453c32a1081ac10c3e0450911222c08c1a01a088) (N Z
 (U 0x2b11b10a9a1b02299210884c39a12883fec0be04449223054128290981881602a) Z)))
 (U 0xac6e28842ca6ec64608eca4204a2812eca64820397124bb1aa1080e54312ec8a4620357094bb2291808d5c232ce84a620357054b3a129808d5c132ce864a20367034b3a192808d9c0b0eca648203969243b1aa1080e52310ec8a46203568943b2291808d5a230ce84a62035685433a129808d5a130ce864a2036683433a192808d9a0b0ec6a84202a20d43b1aa1008a8833e01504a0e026046246) (N (N (N Z
 (U 0x8c500e8aaea662a68c60484220f0c84a620dbf063c3128a1836f40d0cea64802dad02cc31a90a036ec06cf0a68420d5682c33aa188134a1430eca86240b8c11c3b2299082fb00fe0460942244a11432092108) Z)
 (U 0x6aceac26e2ca880c24a68840642130ea864029ef0c4c3aa1081a62c232f0a4820698b04cc3a90a01a77c0ad0ea864209ee8c343aa1098262a24cf0a4826098a85343a90a18277a0d0cea2806493041c3b2a081924c0870eca864208520d4bb2a1900a148330eca864207ac09c33a9a1081eb0170eca648207bc03f811124254128380981e7) (N Z
 (U 0xa32aa23a9a9b211930009084bb2a0901be64432ec8a4260f99094c329a0903eb406d0e64a820f8e81c3b29a100bd88530ec6a4820f620b781062488c144488e02508a0c9) Z))
 (U 0xcea8e82686aec8684c064024ca2130c64a82072f064c31828a11b641530c624a0875502bc31a89201a9a24f0c8a420678a88bc3190a821e4a0b0ce6a84027224c433a290819d21230ec6a82405fe0d78118250430a824846127) (N (N Z
 (U 0xe462c864c60a8ca0a8426420f0c8a6240ed50943b229900bb4c22f0c86a240ecd0543b21a900ba9c130ec846a20ec9037809422851130380982184a0a9) Z)
 (U 0xa4c22a8c6846ac860a064428212ec84a620c49064bb210a98307c0d2ec862a04c0102b43a12988310219e0460819504a0c825032088) (N Z
 (U 0x48cac6c6a08806a2246420d0e62a40902684c339892a040990de04189222454122380942284604a) Z))))

set_option maxRecDepth 100000 in
private def aTLLRLLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x231aa31aa323a81ba1010989084c3aa118834040d30ea64802b8102cbc2a1018b3d406d0e8a4620c628a343aa1188341a0d0cea86042cda41c3b29a0813378930eca86402a3a0ac3b2a19082b480fe043090960460c829054128) Z)
 (U 0x4aeca2c82e4860ca668a268440212eca486209a9064b3a12898267c152ec86a20497704cb3a08291a69c0ad0e8a46209708a343a92188261a190ec8a62048dc28c3b2a11881d182b0eca4862081e06f8118206521303408c127) (N Z
 (U 0x229b8b0a9b42819009a211084b42a1180bcbc0b12ea86420ef301b43aa19083d42070cea84602f4a42c3b29a1083d60950eca86420e6405f8114260861444c0c82882c0c9) Z))
 (U 0x32ba2a0b231ab229a982101189084c3a1298818741912e48a26061d054c3a1a88119ec12d0e6a48206248a433a990a018914530c86a20465224f81182504c08c128260c7) (N (N Z
 (U 0x8c4648ac6c820a80a64264212ce86a240e4b054bb1a288139cc1330ca86042e7901bc32a180938e2070eca86420e3005f811825050930290981302a0a9) Z)
 (U 0x2c33a2332aa2199891a90810843b2a19082f1c610cea84206bc510b43a290982f14250ec64a820bbb063c3218a902dfc0d0ec682a04b7f02c3b192a082d5099e02488c1504a0c4288160e8) (N Z
 (U 0xca866cca02a802844664212eca846210150a3cb229009c01c23e04449821850930320a42480e04a) Z)))
 (U 0x10c48eca0e48eaa6262ca4c66804212eca64820479124bb2a190811dc452eca8640247710cbb1aa10811e4312ec8a4620477094bb22918091dc232ec64a820477054bb192a0091dc132ec468a20477034bb11a28091dc0b0eca648204789243b2a190811da450eca8640247690c3b1aa10811e2310ec8a46204768943b22918091da230ec64a8204768543b192a0091da130ec468a204768343b11a28091da0b0eca648204161343b29920090584b0ec6a84204160d43b1aa100905833e01504a0e026086306) (N (N (N Z
 (U 0x48c22ea4a868a664ca6040822130c6a8240df50c4b4229900b6cc2330e6a8240ded01b3c292180b5320aed0a86204d6450c3b218a9035708d0cea86240b8011c3b2a19082e100fe0448942244a11438092108) Z)
 (U 0x2bb2292320a9322029811989084c3aa1809295c06f0ca84260a6291343aa081929c2070ec8a4206a9448c33aa1810a9e107e04608c148308940b01a0a8) (N Z
 (U 0xc4caaea4a864c8086246022112ea64820f9901b3c299200bf1a0aed0a86402fa648c3b2a19083c2826f0ca46820f2e06f8112430982145410c308a80a9) Z))
 (U 0x46ce8a4c6c8acea8a8026026442130ca4862083b064c329a0811d341312ca6280480b02cc32a1018a0d406f2ca628046be82bc32a10189e12070ec8a642082e4c4bb29a0811bf1130cea8406280241c3b2a10189958470eca8642066406f8118250520a22502c167) (N (N Z
 (U 0x433aa32a2a199891a29081084c32a19083c6c1912ca84620f01034c3229180bc040b0eca86420ed026781182488c1504a0c428816089) Z)
 (U 0xae4c4ca22c8a0ca628086642412ec8a4620c5f0a4b3aa099030f40d30ca82604c4d02b43a9a0812e7a12d0ea62804bb482c33a9a0902cd115e045089148488e0260460c8) (N Z
 (U 0x3ab2b1998929aa20091084c3aa189040e4072ec86a2410464543b2a1908404817e0461062448c148488d02908a06a) Z))))

set_option maxRecDepth 100000 in
private def aTLLRLLR : E19B.Tree :=
  N aTLLRLLRL (U 0x3a8c033a901b8a91a23ab1b0a01219084c3a8a19008ac192f0a2846022b054c3a8a19008a412f30a2486022b0344ba89a1008a40b0f2a2648022901b43aa099008aa28cf0a8246022a89343aa099008a222d30a4286022a8334ba98a1008a20acf2a6248022881c33aa189008a930ed0a8426022a49433aa189008a1232d0a4826022a454b3a9a09008a112ed2a6428022841c3b2a190808a8b0f0ca8462022a2a43b2a190808a0a330ca4862022a264bb29a10808a092f2ca6482022822c3b2a19080640390cea862401900d43b2a1908061832d0ea826401900b3c32a118806182aed0a8426018609cc3a8a19006401d30ca4862018606cb4292098061816d30a4286018603f8118250520c4445) aTLLRLLRR

set_option maxRecDepth 100000 in
private def aTLLRLL : E19B.Tree :=
  N aTLLRLLL (U 0x4942bb081bb2832909b28099222219084c3a9908203644330e6a42800d9094c3992a08036418d0ea642080d890b439a90a0036224d0e64a8200d886433a990820361430ce6a42800d849433992a080361190eca642080d830c3b1a90a00360a50ec64a8200d8267801a0540c80e185) aTLLRLLR

set_option maxRecDepth 100000 in
private def aTLLRLRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xeac668a0a082442664210eca6480305e82f8112250891424a114380982183202b) Z)
 (U 0x2312a92330aba032a1809991084b4118a822fd40af0c6a4280cb489343a90821b29a072ce462a08c8e42c3b2891a02b000fe044486160450c22a0320a8) Z)
 (U 0x2329c1123aab9b28220b180991084bb2a189020cc452cea6820485b10cb3a29881222c232ec86a24089d054bb29920822440d2cea4680289702cbb2a19082014070ec86a24089a8543b2a1188223a0ced0a4680288e82b43aa19081ad2070cea4860287642c3b2a19081570470eca864205ee03f8098150490c8248381c7) (N Z
 (U 0x2a3319ab22291910aa0098844ba29900bc042330ca48620f2506781112488c1504a0e02480e049) Z))
 (U 0x32a431ba2a3021a921391ab09180884c329218814b41930ca68420513054c329a100929c1312ca468024ef02cc3a9218813b406f0ca8462052c8a3c32a1908144a24f0ca864024a688bcb29920093ba0ad0ea846204ec81c3b2a19081451250eca864024fc48cbb29a1081451152eca684024fc44c33aa19081291070eca8640248a30c3b2a19080de046f0ca846203da0ac3b2a19080f382730ca486203da06cbb29a1080f3817e0460941482c08c2a6) (N (N Z
 (U 0x21ab28b110aa292009a190804bb228981389c232ce82a604e2704f811220a541243809411838049) Z)
 (U 0x8eac64248caeca40680a6842212ce8a6420ae9094b3a29900aa14232ec86a402af104cb3a19280abc40ad0e86a402a6a84b3c219280a9aa0be026052130340a81181c0c8) (N Z
 (U 0x28ca84a2c86a0462864201e04189223050924380861502a00a) Z)))
 (U 0xc8426e62a84c8a8cae8ca0640264212eca64820321124bb2990a00c7c452cea6402831d10cbb1aa1080c84312ec6a248031f094b39a810a0c74232ec64a02831b04cbb11828a0c6c0b0eca648203209243b2990a00c7a450cea6402831c90c3b1aa1080c82310ec6a248031e894339a810a0c72230ec64a02831a84c3b11828a0c6a0b0eca6280428012c3b1aa0810a0033e01504a0e02181c246) (N (N (N Z
 (U 0xca8028ca26aa6864c6248042130c6a8402d6f0c4c321a88136541330c4a0826d5502bc329920835ba48f0ca48062d54853c31a0a9036520d2eca82604ce412c3b229890339035e044488960460d02a086108) Z)
 (U 0x8a04ac80d04e6a88a662c62404212f0a826409db10cbc190aa0278c0d2f0a8264096702cbc2a0918268406d0e8a62409da88b4391a8a0278a14d0e8a624096684b43a290982682072ce8a462090042c3b2a19082400930eca864208d018c3b2a190823101d0eca8642072c06c3b2a18901ec0172ce8a26407b003f810c24854124310a81e7) (N Z
 (U 0x280b8ab22b312999a210090843b1aa1083e6c24f0c8a4602fa108c3b2192883e7c0cd0ea62804f8690f811422885160428c82c086089) Z))
 (U 0xba93438aa21399b22b108129a084b3aa10981cd4452eca8620472710cbb2291881cd4292ce8a602472708cbb21a9081cf4192ce68a24073d054bb21a8811cec12f0ca68420738863b41aa0901ce214d0ea8642073684f80981484c0d02900e147) (N (N Z
 (U 0xaec4ac688e0c2a808426642130c46a280ead053c32a19083a6242f0c8a6042e8e88f811821851130320a42480e069) Z)
 (U 0xe86c8cea48646eca24042a68212eca68420c29064c329a090309c152d0a86204c2304bc32a10982f8a24f0ca68240c0c8533c2a18092dd213e0460921444c0d02880e0c8) (N Z
 (U 0xc6c8a268a08408a2664421e04510a26085148488c42480e00a) Z))))

set_option maxRecDepth 100000 in
private def aTLLRLRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x22b3b23aaa230992a0019099084b41a90a033bc252d04260a8b6501bc3192a0833ba18f0c462a08b6482c33a8821928780fe044891128448a2250700a8) Z)
 (U 0xce26608ec286c48cae84a4a260212cea48602983064c32a189025fc152cea6840298104cbb2a118825740d30ca8642095b01c33a29881253a22f0c8a624095885433a9a100a5aa12d0e8a624093a81c3b2a109824c8c50eca8642070011c3b2a190821381d0eca8642080c05f8118248541242c08a1a7) (N Z
 (U 0x23298a2a219320280a9991083439928823cc412d0e64a208f5284f811824889150428b02181c049) Z))
 (U 0x8a470ace448aec68c28a266402130ca8640263910cbb22990098c4230ec64a8206290644b1a128818440d12c684a025bf02bc32a190098da42d0e864a205f483343a1928096ba0b0ce8a640262a48f808c148340a819016127) (N (N Z
 (U 0x2bc31228a332a018118a190843b1a920839ac292ec8a4206e5508cbb29a08139a412f0c86a402e6684f80981484c0d02908a1181c089) Z)
 (U 0xa28c82aec88cc4680606424a212ec8a4260b87094bb210a982e140d2ce862a04b8302bc32918a02dea450eca68204b6090cb3a18a812c890be04508a160450c8218320c8) (N Z
 (U 0x862c64488a0a04a826642112c86a20501304cc3299200c03c0be04449821854122320b02182c04a) Z)))
 (U 0x68ac4e8ac468acb08cea602602442130ca8642044310c3b1aa1081034312ec8a426045d094c32a19080ecc22f2c84a62045d0644b29a0900ecc1330ca6482045102c4b2918a0114406f0c84a62044886343a9a0900c3a12d0ea6482042282b43a918a01112070ec8a426044849433aa19080c39230cea6482044442c33a918a01089070eca8642041e30c3b2a19080908330eca842602b009bc32921880ac01be0260540a82504c286) (N (N (N Z
 (U 0x4ac6c2c2648c804aa8820664212f0a62084dcb113cc298092372c42d0e642a08d3882c339928a034e115e0418942245212238086088) Z)
 (U 0xea6cc28eaec8a8464a086624210f2a84062a4701b3c2a1098292224cf0a84062a4c81bb4a99020a93907e046092130310520a81c088) (N Z
 (U 0xc82a8acc6a68ca68440242130ea68420fad01bc329a100bda8530ec6a4820f6a0b7811841891230521222508a069) Z))
 (U 0x28a3390b2baa3b22a30198118908433a99200a03c490ec6a842080d0c43b1a90a0202c250ce6a240880908c33992a08201c190ce60a24880504c3b190aa0200c0ccf060a2486b484c3b1a90a01f68a50ce6a82046440cf808a160450d022846147) (N (N Z
 (U 0xab20b2129182a1812909a08433a290983c5c24f0c8a6204f1508bcb2a1018bbb4070eca84260e6009f81142448a1424c0e02301a089) Z)
 (U 0xab912318bb282311881aa90a04b42299082f14232f0482a60c5b034c3a290982e9406f0ca86420bc490b43a10a98316a0ccf0a84260ba481c3b2a19082be063e04508c1444a0c82901a0e8) (N Z
 (U 0x302a31a31a918aa1009084c3aa19084104072ce8a26410464343b2a190840281de04490c2448a160448d02908a06a) Z))))

set_option maxRecDepth 100000 in
private def aTLLRLRL : E19B.Tree :=
  N aTLLRLRLL (U 0x130ba3b2022892b1ac1b2a09399900843b299208088c492eca48260221114bb2a18810844430ec6a842021f0c43b22909808742530c8a640221b08c3b192a080864192ec86a02420b04bcb120a98085c0d12c8a46021dd02cc329a090081406f0c8a4260214893c322990087ea22f0c6a28401f8833c322918087420ad0ea682401d881c33a920980809450cea680241d450c33a1a81087d1130cea682401e441c3b2a190807208b0eca864201a41343b2a190805004b0eca6824015a11c3b1aa10806b0330ec8a624016609c3b21a90804c81b0eca8642013003f809412838094385) aTLLRLRLR

set_option maxRecDepth 100000 in
private def aTLLRLRRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x19998820122109087811142904a5088a0c58114428c82c08600d) Z)
 (U 0x684ec648eaac8204c60a28642130ea64820c5d034c3aa1908301406d0e8a6402cc088b3c21a900b302130cea68420c9c41c3b2a19083270870eca86420af009c33a9a1082bc017e0430911504a0e02604a108) Z)
 (U 0x4acece8aa8466cec02a84066242130ea862408d1094c3a9a0901f041530ea684028c704c4baa1908226406d0ea628407ba83343a99200a28a0ad0ea8462089481c33a921881e09192cea6840289c44c33a99200a2d10af0ca8642088021c3b29218816101d0eca8640267806cbb2a190818e016f0ca8462063003f8112230510d02a0621e7) (N Z
 (U 0x2313b2299b082a101a990a084c3a9a1083c1412cf0a86240ecc81bb42a18903b5106ed0a68240e4e05f81112488c160460d02902a089) Z))
 (U 0x4129b39ba12b33a2810a188219084c32a1900967c4330c8a460259f08cc32a1098168406f0ca8640259e90bc3229180967a22f0ca842605a081c33aa10981631070eca8426059821f80580c82c0540b01a107) (N (N Z
 (U 0x3229b2a1031a0ab0919a01084bc229098393c2530c8a6420e4908f811223051128380941480e049) Z)
 (U 0xea6cc4a6a4c2c80a880426642130c86a240adb053c32298812b6a230ec8a6204b0c48cbb21a8902c3115e0460941482c0860b01a088) (N Z
 (U 0xaec824caa80804662864210ec84a621001063c3122898400415e02508a1444c0e02488c1282604a) Z)))
 (U 0x231382aa3b2a313219a0ab9198090843b29a108101c510ec6a48204050a3c32290980fbc252ec8a620440308bc32128980f64152ec86a20440104bcb290a180ffc0d12ca640823f901b43a90a180cba0cd0ea6408231a81c339a92080fa9290ce8a62043ba48c33a1a9008f4912f0ca8406239c21c3b2291880b382d0ec8a624029209c3b21a8900a4017e0230510e02604a226) (N (N (N Z
 (U 0x8ca40e8ca4c6aac628628440210ce6a8204daf08bcb190aa036f40d30ca64820da702cc3aa1890376c06cf068a240d3281c3b2a190833c8630ec86a420cf60743b2a19082fd80fe0450922305112829092108) Z)
 (U 0x22932b0a210aa312a1809990804c321a89028ac1530ca84620a19034c3a92180a8940af0c8a4026a2088bc32a1188288a0cd0ea48602a2682cb3a92180a8590be04609412432092118380e8) (N Z
 (U 0xca2ea2acac864866084204210ec84a620fd3064c321a9083eec130eca42860fcf0344b29a0903e8406f0ca68240f7e81c3b2a19083dd9230eca86420ea409f81182508a148450c42c08a0e9) Z))
 (U 0x328921a1b3b0929902b1a00a920843b2a19081efc612eca864207bd10c3b192a081ed4190ec84a2607a90543b21a9009e84130ce842a607a903433a192809e840ad0e64a82073886343a1a9009ada12cf0864a026b682c3b29218818381d0eca486205b806f80911484c0d02a026187) (N (N Z
 (U 0x39323133aa0982982a189108433a29900bbbc22ed0a68204e8e50f811424889128450e02480e049) Z)
 (U 0xeca2ce8ac8086a6c46682044212cea42860bd1034b4290a01b0cc0af0ca48620b74863c3292081ae5a12ed0a42806c1282c3b2920982ca8950eca48620a620743b292180a9f01be0450911484c0c22a026108) (N Z
 (U 0x2a11b1aa2b0280a09919084c3192a08402c18f0ca8206502c81c3b292180bfb01be0442922304a114340a22306406a) Z))))

set_option maxRecDepth 100000 in
private def aTLLRLRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x28ce4a4c82a666e2a8680044210eca86420d53183c329900a3544430ec6a0482d510943b192a08353c190ec84a062d490543b212809b53412f0c480a62d4d033c3120289b5240ad0e482a06d0e82c33a128983439150eca48620b2e073c3129a00acb81be02448c148488d02a086188) Z)
 (U 0x322a83b31a1b0912a29191a00884c30829a1254c152d0026a84953034c3881922a69c06f0ca6204895290bb41a8092254a22d0e6420a89a681c339a92082421290eca684209083478118218511122908a107) (N Z
 (U 0x48acc864a68a6c00228464212eca62840f61034c32a08193a5c06f0c8a2406ed288bc329a0813d7a130eca86240e1809f810c2445092838094228580a9) Z))
 (U 0x32a123a9a29baa10b28b201911884bc22990099d422f12684a20659033c49a128097240ad0ea8640267490b4c21928819620cd30864a025c882cb3a2990098b9230eca8640262e30f8114230520a819016107) (N (N Z
 (U 0xa8eca862ca6a0680648442212ec86a240e4d054b39a288139341330ea86042e7f01b43aa1810b9d2070ec86a420e3405f811821854124308b01302a0a9) Z)
 (U 0x2310a12bb22a2832a1819908904c31a9200ae3c2330c864a20bcb034c3aa19082e6c06f0ca46802be090bc3212980adaa12d0ea68420b9081c33aa19082c9107e04508a160460c4228340e8) (N Z
 (U 0xa486ca86c08608ca462421e04490c2508a160450c42282600a) Z)))
 (U 0xeb06c80aa0ce86c428a44c6840622130c64a8204b1064c3212881925c1312c482a60497034c3aa1908125406f0c8a42604a2893cb1a8a01137222f2c482a604c083343a2918092fa072eca682404dc5143b2a09019289432ec84a2064c044c33aa190812f906f0ca6482043c1343b2a19080ec0470ec6a840243c0cbc32291808ec027e0460941282508a206) (N (N (N Z
 (U 0x328c312893b32a1902201891883c321a9083804192f0a68240df504c4b2a118837fc0d12ea86420ddf02cbc29a090375c06d0ea86420d6682c33a9a090364106f0ca86420d6228c3b2a189030d026f0ca68420c5806c3b2a190830d80fe0460912305412832094168) Z)
 (U 0x482c0ee48c8cc88a46a02664210eca68402abd14433a990a02a44452ec8a4206aaf08cbb2a08192ae406f0ca64028ab481c3b229081aa98a3e026050930320940b01a0c8) (N Z
 (U 0xec4ec486a624a86c8a2402130ea84620fb701b43aa19083eda070cea86420fe441c3b2a19083c68172eca84620f1a03f81124309422858118310a20a9) Z))
 (U 0x2c1b2313a132b1ba9020a00999084c32921881df41930ca48260859054c329a100a15c1330ea4682080102bc32a1098210a24f0ca8640280e88bc3292098213214f0ca6840281c84cb3a992081ac10b0eca864027e828c3b2a118817082b2eca4862067206f81182484c0d023046187) (N (N Z
 (U 0xc4ae4cc668062a8086a4224112c8a6402f0504cc3229180bc140b30ea86420f1501b43aa11883a6a070cea86420e9a41f81182488c1504a0c42881c0a9) Z)
 (U 0x46acca84ca682a068c0824642130c84a602b570644b2a11882cfc0cf0ca86240c98913c32a1881323242f0ca84620c7c8343b2298812ce923e04608c148340a4228160c8) (N Z
 (U 0x3aa1319aa0208991908043399082a415406d0ea8426105281f809223050928450d02888c1901a04b) Z))))

set_option maxRecDepth 100000 in
private def aTLLRLRR : E19B.Tree :=
  N aTLLRLRRL (U 0x4ba9431b43a92289aa022a198109084bb29a10809f4512eca4268027b114bb29890209e4432ec6a48202770a4bb1a90a009d4252ec628a402730643b29a10809f2510eca4268027a9143b29890209e2430ec6a48202768a43b1a90a009d2250ec628a402728643398a29009c119e0160320940c80e1a6) aTLLRLRRR

set_option maxRecDepth 100000 in
private def aTLLRLR : E19B.Tree :=
  N aTLLRLRL (U 0x6ac304c2a6488e62a608e6ec4ca0428130ca8462014d124c32a1098050c4530ca8420614310cbb1aa108052c3130c8a426013b094c322908184ec232ec84a620149064c31a8a1004c40d30c6a280413102bc32a1188053248f0ca84260142913c32a1081850a430ec6a842014a8c3c322909804ea24f0c8a420613a88c3b212988052218f0c6a2840130833c31a8a0104c20b0ec84a62014646433a2918804a10d0ce8a460212842c3b2a118803c84d0eca846020f212f80580d02a0162e5) aTLLRLRR

set_option maxRecDepth 100000 in
private def aTLLRL : E19B.Tree :=
  N aTLLRLL (U 0xabb2143b290a3291c319b1a20843a81084c329920802244930ca8420608710cc31aa10802243130c8a240608708cc3192a0801e41930c64a280085054c321a88101ac1330c462a80085034c31a0a8101ac0b30c8620a408301bc3299208022248f0ca8420608690bc31aa108022230f0c8a240608688bc3192a0801e218f0c64a280084853c321a88101aa12f0c462a80084833c31a0a8101aa0af0c8620a408281c3b2992080221490eca8420608650c3b1aa1080221310ec8a240608648c3b192a0801e1190ec64a2800844543b21a88101a9130ec462a800844343b1a0a8101a90b0ec8620a408241c3b2a10980200870eca8462005a12c3b2299080168330eca864200580743b2a190801001b0eca8624004c05c3b22899001300fe00d02a0644a4) aTLLRLR

set_option maxRecDepth 100000 in
private def aTLLRRLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xc4caa806808a26426420f0c684a0305c82f81144289123052122308a42601602b) Z)
 (U 0x229c3a2b2a1b832920809991084c3192a00b2b41330c846a20cb9034c3a9a10832bc070cea86420c7841c3b1a9200b218a3e0460829504a0c4260340a8) Z)
 (U 0xa1329a9b8a1133aab21802099084bb2a1900a1e4432ec8a460287908cbb192a081fdc192ec86a240877054bb21a9009f6c132ec682a40877034bb1a12809f6c0b0eca8640287890c3b229180a1e2230ec64a8207f68643b21a89021da150ec86a4027da84c3b1a0a9021da0d0ec684a027da82c3b2a19081a101d0eca8642055006f8052130340a821864207) (N Z
 (U 0xca2ecaa88c684644082c6a2112c8a6402f1508f81112488c1504a0e02181a029) Z))
 (U 0xeca80a840ad0ae8c686c6a0264242112e42a86052b064c398a92013641312e264a8049702c4b90a1a813e406d2e4a268052a893439a8a10136222d2e482a604f882b4b891a28125a070cea8642049850c339aa1081509310ce8a46204c048cb3a128981301130eca8642047c30c3b2992080da04b2eca4628036811c3b1aa1080ff832f2c4a26803d409c4b10aa180f501be04609410c2a094246) (N (N Z
 (U 0xa2b29a3a9aa1298192090804bb292180b88c132ec842a60e1f033c32299083872230eca68420e2084f8118248541242508a11838089) Z)
 (U 0x2eac4ac4eaccaa866864042210eca46280a97114339289a02a5c250ec64a820aed064b3a190a82b8c070ec64a820aea8634390a1a82ad207e0260521142c08c1482a0c8) (N Z
 (U 0x2c4a26ca4688064826420130c4a8206ff104bc3290a183fc20de042490960460c82c0861502a04a) Z)))
 (U 0x104a2ce6ec4a8a6c2828c80a60464212ec6a42802fb094bb2290818ae4232ec64a8202fb064bb2128098ae4132ec820a462b902cbb2009298ae4070ec6a42802fa8943b2290818ae2230ec64a8202fa8643b2128098ae2130ec820a462b882c3b2009298ae2070ce6a42802f849433992a080be1190eca8206426c09c3b28a18109b01be01422a0941c04c206) (N (N (N Z
 (U 0x213b2b1222a9b19922980809084c32a0109b62c4330ca80642d4d034c32a0091b50c06f0c8a4062d8a893c3229809353212f0c8a2064d4281c3b29a1083479190eca86204cda14cbb22899033682de043092144488e02508a128) Z)
 (U 0x8ce4ac822e486cc6a80a6624042130ca846029ed10cc3218a9027340d2f0682a0499f02cc3aa1188259406d0e46a802982863439a2881251a12d0e684a0299a82c33aa190823b1070ec86a2408fe2543b2921881e901d0ec4a860281606c3b2a19081c68170eca8462079403f810c24454128320a21a7) (N Z
 (U 0x83aa830ab932999a20091084bb2a19083e14452eca84602f7f10cbb1a12883dd40d0ec8a6420f7e8943b229180be12230ec86a402f7484f810c24858114428d02a0860c9) Z))
 (U 0x2b2413b923282b1a1a09a981089043b2990a01bbc452cea824066ed10cbb2298901ba4312ec8a26406d30a4bb2a18811b6c132cea826046bd02cbb2288191aa4070eca862046d684bb42a09811ada0b0ec8a20646a281c33aa09811a510b0eca820645e811f8098150490c82881c187) (N (N Z
 (U 0x309aa29090a302a011aa190878110a0652130340a81901c009) Z)
 (U 0xc6a28eac6a8c48c06406428a210eca86420c1d1143b2a1900b05c42f0c8a6420c1d093c3229900b05c230ec86a402c0504bc3219280b0140be02488c1504a0e02181c0c8) (N Z
 (U 0x482aa4c8ca860a66482421e04510a2448c160450c82880e00a) Z))))

set_option maxRecDepth 100000 in
private def aTLLRRLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xa82e82ac848ea06ac8064264212ec8a6420cfb08cc321a90833fc1330ca86240b9b01b3c291a00aff242d0e84a602cee84c3b2a1908286047e044889160450d0228380c8) Z)
 (U 0xac248c2ace48a68a66c08604422130c62a840979064b420a811a5dc132ec860a2496502cb42010a9a59406f0c6a842096e8c343aa1081a4e222cf0a4802695484c33a898212489070eca862048040cc3b2a09181bd0270eca2864082606f811820c5412830894167) (N Z
 (U 0x939a1b28a8331a028a119084bb2a10983d5c252eca24860f55034bb290821ba6406f0ca48206e9284f8114244521223809422838089) Z))
 (U 0x2a10b1b392329ba291a8301a10884c32a1881187c2312ca486206290644b29a090184c1512ca682045c104cc329920098940ad0ea68420626863c329a09017da14d0ea682045b084b43aa118098820b0ce8a640261848c33aa118096c90b0eca8642059606f8098150320b01182c187) (N (N Z
 (U 0x6e8ca0c8a68a24a2064864212eca48260e47053c3229890398a22f0ca48260e5a857811824851130290981480e069) Z)
 (U 0x1389b20ba92982a9a30209190843b2990a02d34452eca86204b4b10c3b2291882d24292ec84a260b370543b2092982cfc0d2eca46802b2302c3b2291882d1a290ec824a60b208343b291a00ac720be0250521243809821832128) (N Z
 (U 0x4a6c2aa4c0a808482664210ec6a48030150a3c31892a040340de04509222249118380942284604a) Z)))
 (U 0x2a3930b22b892a2a333a990801990843b29890210e4430ec6a48024370a4bb2290980ff4252ec8a42063c108cbb21a89010d4152ec86a20443304c3b290a1810c40d2eca402863bd01b43a9a09010ba14f0c86a20442c84bc3290a1810aa0cf0ca6028433c81c33a290980c81250cea682404244543b2a11880be82d0eca8624023409c3b29a1080b3017e0260428c42c058226) (N (N (N Z
 (U 0x4083892b12ab232198992281084c32a1908378c2330ca86420de1064c32a190836e41312ca84620db902c3b2a19083660990eca86420c1c0743b2a190830581be04449223054128380860e8) Z)
 (U 0xa70ec8a4e2ca86aca60826442130ca86204a4908c4b29a090292414d0e86a420a4285433a29900a90923e0260540c82c0460b01a088) (N Z
 (U 0xe2cca0a66a64486a08824212eca86420fe50a43b2a18903f6c252eca48620fab034bb2a1900bf140b0eca86420f560b781142488c144488e0260860a9) Z))
 (U 0x2310c2a28bba29108319b01928a04b3a299081efc252ce8a64027bf08cbb2921881f54192eca684207ab054bb29a1009eac132cea648207ab034b3a992009eac0ad0ea864207d286343aa19081dea14d0ea8640277a84b3c2a11881dea0ccf0a8460277a82c3b2a190818981d0eca8640262606f80981484c0d02a0461c7) (N (N Z
 (U 0x29b0a32a1a302990229189083b42920983c2c14f0ca82064edf01bc3229081ba68a30eca84260e3a09f81182448a1424c0d02301a089) Z)
 (U 0x328ba9a330a2a02a31010990984b3992a00b1c4132ec862a40bcb034c3aa19082e74070eca64802bd290c33a12980b0f212d0ea86420bea81cb39a9200acd923e04608a144460d0228340e8) (N Z
 (U 0x32ab2b1a19821a109009083c3229081c102230ce64a8210464643b29218840081be04510a24885160418c22c08c06a) Z))))

set_option maxRecDepth 100000 in
private def aTLLRRLL : E19B.Tree :=
  N aTLLRRLLL (U 0x8af0c428c4aeac30ae664c082686042130ca846201cf124c32a109807344530ca842061cd10cc3229908073c3130c8a24601cd094c322890187342330ca684201cb064c329a09007241530ca682041c904cc31a8a1007240d30c6a28041c902bc32a1188073a48f0ca842601cc913c32a1081873242f0c8a64201ce8c3c3228918073224f0c8a24061cc88bc329a108072a18f0ca682401c8853c329a081072212f0c6a28401c8833c31a8a0107220b0eca684201c64643b29a0900711150eca682041c444c3b1a8a1007110d0ec6a28041c442c3b2a099006484d0eca8260419212c3b2298900648350ec8a62041920cc3b2a190805401d0eca8640215006f80580d02a086425) aTLLRRLLR

set_option maxRecDepth 100000 in
private def aTLLRRLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xa6a8a4028428664201e0445062428a122450c8290921c00e00c) Z)
 (U 0x24ac8c24a6a60aec84066284212ec8a4206cc508cc32a189032cc152cea68204cbd04b43a98a102d7a0d2eca86240c9c2543b2a19082a201de04488c150490e0228460c8) Z)
 (U 0x32412a1b22939ba81932a01889084c322988123242330ca84620891034c3291a00a2840b30ea8642079f01b43a29881231a22f0c86a2408c085343aa19081b62070cea6820477850c33a92180a2d90b2eca8462087c2343b2a190815f8470eca8642060a03f8114248490e024838187) (N Z
 (U 0x2ecae28aacc40640868264212f0a68420f2f0644baa09903bec0ccf0a84062ea881c3b2a09813b588b0eca86420e4003f8110a508a148490e0250320a9) Z))
 (U 0x30a9b8843ab39b2a980a12219084c3a190a8162c06d0e8642a058a81c33a90a181621070ec4a826058821f804c0c8188540b01a087) (N (N Z
 (U 0x1b2a33aa2289a0181109a9084bc298920390444ed06a4820e448a7810c242521143808c0981a049) Z)
 (U 0x29a329b10a292a300a812199084c3290a182b440d30ca42806aaf02c4b290821ac4406f2ca42086ab281c3b2a11882b19292cea42860ac44343b2a118829380fe04609214229098150320e8) (N Z
 (U 0xc82ac4a6a60a0686482421e045091228581122c08c1282600a) Z)))
 (U 0x40c2aeae8ca842caa688c6646204210eca648203cf123c32918a00f3c4530ca862043c510c3b1aa1080f34310ec6a42803cb094bb2298810ed422f0c64a8203cb063cb21a8090ed412d0e64a820382863c321a8090c52130ce6a42803824943b2298810c51230eca8620439e30c3b1aa1080af833e0260540a82500e1c6) (N (N (N Z
 (U 0xcae8ca44ec66aa62864048220ed08a6402dcf08cc3120a9836f40d2cea84602dab02cc3a2909836d406ed0a68204d2c50c3b2a099035c08d0cea68240b5e11c3b2a19082d980fe0450922244a11438092108) Z)
 (U 0x8a6c24a46c82ca68a80246420130c8a6204a0908c4b21a89028241530ca64820a0b0344b291a00a82c0af0c86a240a00853c329920828120cf0ca46802a0282c3b2298812801230eca64820a024343b291a00a8110be0260540c82909211838148) (N Z
 (U 0x82c4a42aacca6686082044210ec6a4802fcb0a3c310a2983ebc0cf2c84a260fc901c3b2909823e19430eca86420e9611f811424888924460e02508a0a9) Z))
 (U 0xcae2688c6e82ac06624ca04a42810eca648207af124bb2a19081eb4430ec8a64207ab0c4b3a920981ea4152cea684207a104cbb290a181e9c0d2eca648207a302b439aa1081dea30cf0a684206b684b43a992081b1a0b0eca6482062c12f80911504a0e026026167) (N (N Z
 (U 0x329911ab3a0a81b0220919084c32299083b6c2530c8a4602ed508cbb21a900bb0412f0c864a20e9c8378112230541283809422846089) Z)
 (U 0x4a2848ce8eac60ca4606a2482130ea68240c57144c3a90821adf406f0c6a4280c068933c190aa02dca0d0ce462a08b2442c33aa099029580fe042890960450c4260320c8) (N Z
 (U 0xb122989b182828a2119084bb2a1180c03c0be04509223051122380982182c02a) Z))))

set_option maxRecDepth 100000 in
private def aTLLRRLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xa8ce42248c866ca86a602404210eca64820d1b12433a98812346c430ec6a8402d1b0c4339a80a1346c250cea48260d15054bb1a2881347c132ec862a40d1f03433928a01b4540b0cea48260d0e8543b1a28813472130ec862a40d1c83433928a01b43a0b0eca82604cca12c3b229890332835e026051122460d02a0861c8) Z)
 (U 0x32a203aa2baa8b39a31919100884b402918a2514232d0460a82945034bc09812a261406f0ca0642894490bc3192820a51214d0e6240a898481c3b2a1081a2c8630ec42a8608b20778114228511122908a107) (N Z
 (U 0x423a9b229ba81b200910990843b2290983d4424f0c8a2406f5108bc329a0813d8c130eca62840f63033c32a08193d1c06f0ca68204f5a84c3b298a103d690d0eca86420e0e09f8091228509303809422858109) Z))
 (U 0xeac88c2ee8acca808a646604242112ea8462060902c3caa109816f406d0e8a46206808a343aa118819420acf0a8426064c81bb42a10189719070eca862045da30bcb29920819908b0cea842605a611f8118250520a40c81c127) (N (N Z
 (U 0xa8c462ec6a8a06806a844220f0c86a240e5f053b41a2881397c12d0ea86042e7d01b43aa1810b99a070eca86420e3205f809821854124308b01302a0a9) Z)
 (U 0xb0ec844c0ca8866a6a602422410cea64820bdd123c32a1081af6c430ec6a8402bd90c33c2290982f4424ed0862a40bb70343b1a0a812e2c0b0cea64820b3c4343b2a1180aad84be026086150488c42a016108) (N Z
 (U 0xa9b0aaa3b0182120919084bb29a090402c1512ca6820501b04bc32a1180c0820be04489123054122380982182c06a) Z)))
 (U 0x2ae6cc0e82e86c4c4a486a24680212eca862404b7114bb2a188112dc432ec8a46204ab0a4bb229890129c252ec8a62044a708cbb21a90812f4192ec86a2404b3054bb21a88112cc132eca6482049d034bb29920092740af0ca684204ba8643b21a89012ba150ec86a2044ae84bc32a190812420cf0ca8640249082c3b2a190811e0a90eca864203200b43b2a19008c802b0eca684203e80743b29a1008fa01be02605213034086286) (N (N (N Z
 (U 0x21342bb12ba93298189812208843b29218837e418f2ca68240df7054c32a1188375c0d2cea84602dc702c4baa1908375406d0ea68420d8e81c33aa1900b5d90b0eca86420d7a2943b2a19082f60270eca68420cc60743b2a19082f700fe0460942285113032092168) Z)
 (U 0xca2e8ca66ae88cc4660824a42112c8a6420a81093cb229908299a250eca48620aa45143b2a1900aa6943e045092128380940c80e088) (N Z
 (U 0x3813212b32a9989922081084c3aa19083e8406d0ea68420fa284c3b2a18903f50a50eca86420ef409f811243091228581143408a089) Z))
 (U 0x8a2eae8c68cae6c8ca046064242112ca648026cb02cc3a990209e4c06f0ca8620476690bcb299200a00a0ad0ea6408283481c3b2128982139150ec86a2046ae44c33a99020a04106f0c84a6207f02643b29a10097181b0eca6824064c05f8114230520c42882c167) (N (N Z
 (U 0x1ab11331b2012aa02189089843b29a0903bec150d2a84062eef01b3c2a09183ae2070cea86204eba48f81182488c150430c22901a089) Z)
 (U 0x3a9320a28b292318228109990843b29a108320c510eca64280c811143b1a920831fc290ec624a80c7d034bb209281b1ec0b0ec4620a8c7901bc3120829acba070cea42806c7642c3b28921829b80fe024858114308a426032128) (N Z
 (U 0x311332999a9218802209084c32a1908411406f2c8a640303a84cbb2a118840e90de04490c2448a150488e02508a06a) Z))))

set_option maxRecDepth 100000 in
private def aTLLRRLR : E19B.Tree :=
  N aTLLRRLRL (U 0x8c246ec8ea8a2ca68442a8c606420130ea86420251094c3aa190089442312ea684202510544ba9a1008944130f2a648202510343ca9920089440ad0ea4862024485343a92180891212cf0a468202448333c291a0089120b0cea8462024449433aa1180891122ed0a64820244433b429920089110b0eca864202442943b2a19008910a2f0ca68420244253c329a100891093e0260540c811838246) aTLLRRLRR

set_option maxRecDepth 100000 in
private def aTLLRRL : E19B.Tree :=
  N aTLLRRLL (U 0x28a139a290b39b2a32a0b21b829011884c32a1081844c4330ea846201070a4c32a10980404252d0a48620111064bc290a1804140d2f0a628040fd02cc329882103fc06f0ca8420611290b43aa1188041a28f0ca84260100893b4292188044218cf0a428601048333c298a0103f20af0ca620840fe81c33a921880439190cea428600f243433a98a0103a90b0cea620840f641c3b2a109803b8a50eca620840ec21c3b2a099003802d0eca846200de03f80580c8150322c5) aTLLRRLR

set_option maxRecDepth 100000 in
private def aTLLRRRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x3b3b018919a2aa0901084bc192882418412cf0462a81060837811242490a3051122460d02a08604b) Z)
 (U 0x29a13092a8ba02a313009a19084bc0a1a812ebc0ad0ea64820c169243b299200ac584be0444819504a0e026032068) Z)
 (U 0x12ba2a41231a9b283a0b180991084c321a89022d41530ca84620897034c3a92180a2840b30ea864206bb01bc3229881228a22f0ca846208a883343a92180a2ba0ad0ea8642078681cb3a9a0811c51432cea4860288842c3b2a19081598470eca8642065403f8118250490c824838187) (N Z
 (U 0xc8a42e42acac8a6026486420d0e84a620f3b064bc29a0903bfc12f0ca86420ea028f81182448c1504a0c82500e069) Z))
 (U 0x13a329baa12a1323320a980990804bb2a109815bc452ec8a240656708c4b21a90815b418f2ca4820656b04cbb1a8a10158c0cf0c86a42055a863c329208195a212f0c6a284055e8343b2289019571230ec6a084255843780981502a08612834147) (N (N Z
 (U 0x2a310ba8a1231aa01909908043b1a290838ac130ce864a20e2b02b439a10a838ac06d0e6842a0e0a81c33a1928838290b0ec68a420e0a24f809223054124310a81881c0c9) Z)
 (U 0xac84e6a2c8e46c4c2a068648210eca84260afb094b3a921882bcc192cea62840a75034b3a99200ab740ad0ea86240af489433a99200aaa10be024851130340a8188160c8) (N Z
 (U 0x8ca4a86c8a260624a86421e046094130308a42604c0a81600a) Z)))
 (U 0x842af0e4ca68a2c66e8c6084024a2130ca86240379114bb2291880dbc2930c8a6240363094c32298810d5422f2c84a62036f0644b21a8900d8c1512c86a20435504cc32a18108d1406f0c84a620338863c321a8900caa14f0c86a20432084bc329a0108c2a070ec8a46203384a43b2298900ca9250ec8a620432048c3b2a18108c29070eca8642027609bc329a10809d817e0260540b02304a246) (N (N (N Z
 (U 0x8e220c8ac308e64466aa8042130ca84620d85114c32a1180b6144330c648a20d85034c3192280b6140af0c8a6420d84893c3229900b61222f0c46a820d84853c311aa00b61213e0430921504a0e026086108) Z)
 (U 0xa2d0ac2eeaec804882a4686640212eca864209f7114c32a1900a7cc4330ca846209e3034c32a1180a60c0b30ea8642098701b439aa090279a24f0c8a640299088b439a2908270a12d0e6a842095e81c33a9a1082429070eca8642091e22c3b2a19081f40470ec8a642077c09c3b21a9081e081b0eca8642073c03f810c24854128380941e7) (N Z
 (U 0xc8eacc8648ac626a80244210eca48620fb7063c321a8903ecc152eca64820f9d034bb299200bec40b0eca68420f4807781182508a144448c82c0860a9) Z))
 (U 0xeac4688ca44ca6c2608ea06824210cea6428077f114bb2a19009ddc430ec8a462077d0a4bb2129881dbc192ec86a240759054bb21a9009d3c132eca6480276102bc32291881dea28d0ea648206a282c3b29a1009a68930eca486205d206f80941484c0e023026167) (N (N Z
 (U 0x28b99a32aa032290210999084bb2128983a74152eca42860ec9034bb291820ba24070ec8a6402eb488c3b298a103afa0d0eca64280e9481f811825049118310a82484a0c9) Z)
 (U 0xc0a8e66ca8ca844a6442802620f0ca86240c29113b429a08130a4430ec8a6420c290a33c1aa00930a4230ce86a402c29063439a2810b0a415e02488c150490e02480e0c8) (N Z
 (U 0x2ec8a68cc46448aa028621e04510a2448c148490e02480e00a) Z))))

set_option maxRecDepth 100000 in
private def aTLLRRRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xca8448ac8ea8c8a660062424212ec86a420ceb04cbb20929833f40d30ca68240beb01bc3229908342a22f0c842a60d06833c32a18902ef2072ce84a602cce44c3b2a190828b047e0460941484909422838108) Z)
 (U 0x2ea0c2eacac6c626a88468404212eca48620991064c329a090265c152cea6840298f04cbb290a18258c0d30ea4682096101bc32a109825d2250cea8640294e88bc329a0902652150cea6840298a84b43aa189025ca070eca862409322943b2a11881c502d0eca8642070a09cbb29218821681d0eca6842083005f8118248511303408a1e7) (N Z
 (U 0x1b29231329aa28802190990834c2a0901bc1c230cea48260f48457811125089160428c824838049) Z))
 (U 0x48c0aea68cc46aa8e26c420864212eca8426065f114c32a19009974432ec8a640264f08c4b298a1019640d12ca6480265502bc3298a1017d20cf0ca648025ee82c33a2990817a1230eca8462064022f8098148340a40e016127) (N (N Z
 (U 0x2382b19ba3228a288119118843b229188399428cf08a6204e5d08bb421a88139dc130cea68402e6c44f809821852124308b01500e089) Z)
 (U 0x393022a93223a9a98b18a0110843b2992082eb448ed0a84206bab10c3b1aa100aea4310ce8a4260ba7093c3218a902e940cf0c682a04b8902c3b2a1180aab04be02508a160460c4288160e8) (N Z
 (U 0xc42ac82a8a0608a24664212ec6a48030090a43b229098409425e0450922304890c380942284604a) Z)))
 (U 0x23419aa3a9a33229a1b039128108884c3a9a09010d4152f086a20444d04c4ba90a1811340d12ea8206434101b3c298902116242d2ea428604508334ba980a10d1a070ce6a48024564a433a290818d49232ce86a20444e44bc32290980d50a50eca6824043e2543b2a11880c102d0eca8624024a09c3b29a1080b4817e04608c144228581e6) (N (N (N Z
 (U 0xc82a060a864c4a68c440a862210eca68240d9b053c32a188136ec130eca82640dbb033c3298a01366c0ad0e642a08d4482c339928a0351115e04609422452122260860c8) Z)
 (U 0x1229b81233932b0aaa09a1810843b29a10829fc510cea64208a7d10c3b22909829ec252cea24086a7901c33a8982129b907e024452130380920a81c0a8) (N Z
 (U 0xe4c22c46cca80a88620446210f2a28064f9501b4baa09813e520b0eca86420f2603f8114428982145212231092069) Z))
 (U 0xca8ec8a4cae4806a4662c602842130ca8620470504c4b2a09811dac0b12c8a206476101b43a28990206a28d0ea8260480682b43a280991ffa070cea642807ca5143b2a18811f80930eca8206464e11f8118250488c82901c127) (N (N Z
 (U 0xec8aa4c808ac6a66482204212f06a8024ee108bcb1928a03c2c150eca86420e7618f81122508a1444c0a42480e069) Z)
 (U 0x291bbb2930b18222a3009991084b392289830b41530e8a4260b8501bc32a109830da450eca86420ba090b43aa10982fb2070ec8a6420b2a28c3b2a109829d047e04608c148490d02301a0e8) (N Z
 (U 0x48ecc8a682a66ca8024421e04490c26086144488d02a08600a) Z))))

set_option maxRecDepth 100000 in
private def aTLLRRRL : E19B.Tree :=
  N aTLLRRRLL (U 0x2ba1a9bb1b92aa1930a09ba3128890004c3aa1908077c1930ea68240205054c3a9a08108141312e6a28402050344b9a8a0108140ad0e6a0482210893439a810a084222d2e4a08622088334b92820988220b0cea6408221051433a9900a0841432cea48062208454b3a92009882112f0ca846202123243b2299080848b10eca864201e8263c32a099006d84cf0ca826041b612c3b22989006d8350ec8a62041b60cc3b2a190805a81d0eca8640216a06f81182504a0862c5) aTLLRRRLR

set_option maxRecDepth 100000 in
private def aTLLRRRRL : E19B.Tree :=
 (N (N (N (N Z
 (U 0x2ac8e482caaea0c668048264210eca64280ca5114bb2a1180b25c432ec8a4602ce708cbb21a9083394132ec842a60ce3034bb2a1890323c06f0c8a6420ce088c3b21a908333212f0ca86240b1e81c3b2a1908281047e0248541243809422838148) Z)
 (U 0x288233ab1210b19a3291a98a010843b29920824cc492eca8206493110c3b2a190824bc312eca8426092d094bb2a081924ac232eca48260929054bb29a108249c132eca42860925034bb299208248c0af0c8a64209068c3c32a19082482230eca684208da84bc329920823a20b0eca6482087812c3b2a189021d8350eca864207da0cf80911504a0e026086207) (N Z
 (U 0x309baa28b192a83020991908433a990a03d0c452cea84206f4110c3b1a92083d0c292ec8a4026f4108c3b21a8813cfc130ec86a204eb284f80981504910a320b02181c0c9) Z))
 (U 0x8a4ce6e86c8a24c8a608a04624212eca842605cd114bb229188170c28f2c84a6205d9063c3122898175c1512c86a2045d504bc3212988174a18f0c48a2605d0853c321a881173a130ec8a46205b24a780981502c08c12826127) (N (N Z
 (U 0x3289b3a92b3a32a011a099084b3a12988396c190ec8a6420e5428f811823051128320941480e049) Z)
 (U 0x8a4c6e6a2c468c028a04a864212eca86402b1b08cbb29a100ac64132cea64802b1902cbb2a19082c5c070cea84620afc41c3b2a19082bf087e024252130340a81901c0c8) (N Z
 (U 0x3b22b1aa020a89a110190844b21a8903fe415e04489422851130290921880e02a) Z)))
 (U 0x2c6e6ae2c6a8ce866aa0484c0842212f0a48260361053c4a98a100db40d0f2a8426035101b3c2289180d7a24d0e8a26043b688b43a98a100f620ccf0a842603be81c33aa18810fc9432d0a482603ce453b42a10980f11070ec8a642038c2c3c32291808d30a30cea862402d80d3b42a10980b2827e0460941283101a1c6) (N (N (N Z
 (U 0x8a4caec8ca6c0662a862480420f30a84260ddd1144b9aa090367c150ec84a602d3e2643b2a190830001de040a922305412438086088) Z)
 (U 0x8e46ca8a4cc88668a4026242010cea84206a3b08c3b29209828ec152eca64820a23034b3a91a00a88c0aed08a6204a3088bc321a89028c2150cea48602a0242c3b2a118828088de0248541243809211838108) (N Z
 (U 0x2a33ab2a1a198289821091084bb192a083f4c192ec86a402fcb04cbb299200be8c0b30ca86420f9701b43a9a1083e22070ec8a6402f8a48c3b2a19083ab8270eca48620f4a06f81182508a148450c22c08c109) Z))
 (U 0x2133ba2b2b812a21b2b98981089044b1a28901ccc1530ea864207a90344ba298901c8c06f0c8a64207c28a3c32298811ba222d0ea864207b683343a298901b72070eca86240734514bb29a0811bb9430cea8642075a43433aa18901bf9070eca862405ca11f81182504c0c82901a187) (N (N Z
 (U 0xce2a6ca6a80a4c8068442260f0c86a240f050543b21a8813c0c1330ca86420efb034b3aa1900bbe40b0cea86402e9c42f81182508a1444c0c2260260a9) Z)
 (U 0x292322b131b1a98122818a09084bb2a118831ac292eca42860b79033c32a1188319228f0ca48620bdc863c329a0812f02130eca68240b522543b2921882a881de0450911484c0e0228260e8) (N Z
 (U 0x3a8b28ab192198210a010843b21a90840f4192ec6a820503b04cb3a98a1040ec0d2eca8642103501b43aa190840ca07e04609422852122450c42c08a0aa) Z))))

set_option maxRecDepth 100000 in
private def aTLLRRRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x2a33bb22a3299a3989180901084bb21298835dc192ec48a260d75054bb291a00b5340b30c6a4280d6901c3b229188359a290ec8a6024d2e88c3b299208355a0af0c6a4280d4c81cb3a9a0813469430eca86240b2811c3b22990831f82be046094130430c829092168) Z)
 (U 0x2a31ab1a21a19b1132a1290080884c302918a2724232d0460a829c9034bc09812a26ac06ed0a064289c890bc3192820a72214d0e6240a89aa81cb3a992082459490ec6a84209162c43b2a1081a2f8630ce42a8608be0778114228491123108a147) (N Z
 (U 0x8ca64e8ca6c0a2802686442130c86a420f0704cc32192883dac0b30ca64280f6f01b43a918a03d82070eca86420e1e0cf81182508a124460c22504c0a9) Z))
 (U 0x28c3399ba2b09a0bb210281219084c32a1881190c4330c8a602464308cc3218a901a1c0d30c864a0263b02cc31a102898ec06f0ca8620464290bc3229809190a22f0c862a40686833c321928098ea0af0c6840a263a81c3b218a901a110d0ec864a025e042c3b1a10289781070eca8642059803f80580c42a092160341c7) (N (N Z
 (U 0x32918321229a28b0a19181084bc2a099038fc0d2f0a82460e7701b43a2989038fa14d0e8a4260e7681f810c24854124310a81881a089) Z)
 (U 0x18b2a8b229a2a329810110a1884bb2291883014292ec842a60c03034c3291a00b0040af0ca68204bfc90b43a91a00afa20be045089160460c8218320a8) (N Z
 (U 0xc26c8aa8a0a8046842462112ea6280500302b3c2a0819401207e04450c26086148488c22502c04a) Z)))
 (U 0xa8ec04c08eea84e6a6462a8c6402212eca84260509114b3aa09019424432ec8a60425090c4b3a281891424292eca864204eb064bb2a1890136c152cea862044fb04cbb2a099013ec0d2cea826044db02cbb22881913ac070eca864204e4863c32a189012b2150cea862044f484c3b2a099013d20ced0a826044ac82c3b2288191392070cea8260446e42c3b2a189011b8950eca8206444611c3b2299081118390eca8642031607433aa11808c581b0ec8a206431605c33a280918c580fe026054124320a2306) (N (N (N Z
 (U 0xc8302ec28c048caa46a68640212f0a86240e010944baa19083794232f0a68240df704cbc29a090376406d0ea86420d7c82c33a9a090363106f0ca86420d8822c33aa1890319826f0ca68420c6c06bc32a190830e00fe0448912305412838094148) Z)
 (U 0xa6c82446ca8eaca086086442212ce8a4260ad5094bb229900a9fc232ec86a402ad904cb3aa18902b3406d0e86a420ad684b3c2a1890297a070cea86240aa641c3b2a1908290827e026054128310b01281c108) (N Z
 (U 0x13baab121998b12182a0900844ba298903f2c06d2ea86240fc681c33aa19083f610b0ec86a420fd22643b2a19083c101b0eca86420f0003f81124309422858114310a20c9) Z))
 (U 0xa24e4ce2ac866cac604a8068242130ea68420855064c3a9a0901f3c1530ea6840281b04cc3aa1188217c0d30ea8624083101bc32a10981dc224d0ea8264077e83343aa18901c2a072cea684207c2464b3a9a1009ba1130eca862407ec21cbb29a10819781d2eca682405de05f8118250510c82c02a1a7) (N (N Z
 (U 0x30a92312aa01a318212899083b41aa0813c3c230eca86420e7a18f81142488c1444a0a42480e049) Z)
 (U 0x2c8ae4428cae4068a60a8264212eca86420ca5114bb2a1900b264432ec8a4620ca5094bb229180b264232ec86a402c9d04cbb1a1280b2740af0c86a402b4684bc31a1280ad1a0be026052130340a82181c108) (N Z
 (U 0x231ab122882992099080781124148c20c54122308a81901a00b) Z))))

set_option maxRecDepth 100000 in
private def aTLLRRRR : E19B.Tree :=
  N aTLLRRRRL (U 0x32b9942990b230a9a0a2033a8119084bb2992080b0c492ec6a84202c10c4c32a10818afc2330ca482062bd04cc3290a018aec0b30ca420862b901c3b2992080b0a490ec6a84202c08c3c32a10818afa22f0ca482062bc84bc3290a018aea0af0ca420862b881c339aa1080a81310eca420862aa21c3b2a1881097033e0142340a81901c1e6) aTLLRRRRR

set_option maxRecDepth 100000 in
private def aTLLRRR : E19B.Tree :=
  N aTLLRRRL (U 0x8ca2e68e64ac8e8e42ca6402ca8024612eca84260187114bb2a1081861c4330ca864201810c4b42a1188060428f30a486201830644b29a09005dc1512ca6820417704c34a98a1005dc0d0d2a6280417702b43a92188053218d0ea6824016085343a9a081058212cf0a628401608333c298a0105820b0cea8462014a4a3b4298a1004e90ced0a6280413a42c3b2a19080528b0f0ca6824013a253c329a08104e8930eca8642010c0e343a9218804201cd0ea4860210806f8098150320262e5) aTLLRRRR

set_option maxRecDepth 100000 in
private def aTLLRR : E19B.Tree :=
  N aTLLRRL (U 0x6e8ac4f0484c8ea864c8e242a62a6c20010eca684200b71443b29920802dc490cea620840b711433a9881202dc430ec6a84200b70c43b1a920802dc290ce6a20840b7094339a881202dc22d0e20a6840b70534388299202dc12d0e206a840b703343881a9202dc0ad0e20a6840a485343882992029212d0e206a840a483343881a9202920b0cea620840a451433a988120291430ce6a20840a4494339a88120291230eca684200a43443b2992080290c90ec6a84200a42c43b1a92080290a90eca4826008a1543b2920818228530eca4286008a1343b290a0182284b0ec4a826008a0d43b12a0818228330ec4a286008a0b43b128a0182282be026046086404) aTLLRRR

set_option maxRecDepth 100000 in
private def aTLLR : E19B.Tree :=
  N aTLLRL (U 0x2a339c21ab139c22b9389229b3180a01084c3a99082012c4330e6a428004b094c3992a08012c1930e642a80049034c3918a8201240b30e4260a804901b43a99082012a42d0e6a428004a89343992a08012a18d0e642a8004883343918a8201220ad0e4260a804881c33a990820129430ce6a428004a49433992a080129190ce642a8004843433918a8201210b0ce4260a804841c3b2990820128c30ec6a428004a2943b192a080128990ec642a800482343b118a8201208b0ec4260a804821c3b2a190801180fe006815032324) aTLLRR

set_option maxRecDepth 100000 in
private def aTLL : E19B.Tree :=
  N aTLLL (U 0x123c3299322bb8a92332a09928a3399908004c3a9920800544930ea64280015114c3a9908200544330e6a48200150a4c39a90a000542530e6a420801508cc3992a0800541930e64a280015054c3992882005412d0ea6482001492343a990a0005244d0ea6420801490b439a9208005228d0e6a4280014893439a9082005222d0e64a820014863439928a0005214d0e64a20801484c33a992080051490cea6428001451433a990820051430ce6a48200144a4339a90a00051250ce6a420801448c33992a080051190ce64a280014454339928820051130eca648200143243b2990a00050c50eca6420801430c3b1a92080050a90ec6a42800142943b1a90820050a30ec64a8200142643b1928a00050950ec64a20801424f801c00e483) aTLLR

set_option maxRecDepth 100000 in
private def aTLRLLLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xacc2a808a08646246420f0c842a0705a82f81184189422452106308a82503202b) Z)
 (U 0xe4caa48ca28e80ca860624642130c624a80b5b034b3a90a01b2c40b2ce4620a8caf01bb4120829ae72070ec6a4820c942a43b2a11882c280fe046092124460c2250320c8) Z)
 (U 0x2b1ba3291aa12b329901a02089084c32a09811be40b12ea8206475701bc3229908219230d0ea682046da84b43aa1018a08a070cea6428085c51433a9218821191930ca826047e422c3b2a10189a08470eca8640260806f8114248488e02502c147) (N Z
 (U 0x300a312b231aa199902a09084bc2a1810bc9c4330e8a6042f0f08f8106250891444a0e02480e049) Z))
 (U 0xa308ecca24d04e60ca664a286840212eca8426053b114bb2a190094e4432ec8a462052d0a4bb229890144c252eca864024cb08c3b29218814dc192ec86a24052b054bb29a1009474132eca6480251b02cbb2a1908131c070eca48620532863c329a108142a14f0ca684024ae84b43a91a0813920ad0ea6842049081c33a9920811c1070eca8640247428c3b2a19080e18470eca846203380ac3b2a19080ca8270eca486203ea06c3b29a1080cd817e0260521303408c2c6) (N (N Z
 (U 0x23b29911ab22a1a0090990804bb2298813844232ec84a062e0904c3b20929838340cf0c8a6420e0e88bc3210a98382a0d0ec86a420e0244f8094148490e02508a118380c9) Z)
 (U 0x6aec8ec6c80aa8a2482046462112ca82640ae5034c3aa09812b840af0ca82640ac483343aa09812b420b0ce8a4206a6448c33aa09812b710be04608c144308a8160160c8) (N Z
 (U 0xa8ce4664ca8802462642012ec86a204fe904cb3a18a903fa40d0ec86a204fe684c33a18a903f9a0de026050928450c42c08a1602608a) Z)))
 (U 0x82c4a6a8eceac8ac8608a62e0644210eca420682e910cbb2a10980b8c252ec8a40262c508bcb2920980b8c14f2c84a0262c504c3b2882118b440ad0ea482602c085343a1280989ca12d0ea028462ac82c33aa10980b01250ce8a402627248c33a882118ab10be02605408613038186) (N (N (N Z
 (U 0xa4020ce42ecca86a686820442130ca68420d7f064bb29a090358c1530ca84620d7d034c32a1180b5d40b30ca68420d2f01bc322990835ea24f0c8a6402d6288bc32a1188359a0cf0ca84602d7682bc32a190834d2070cea86420d1a41c3b2a19082d08272eca68420ca00743b2a19082d100fe0460941484c0c42a0921c8) Z)
 (U 0x243aa28303b2a999b221098110884bb229908277c252ec86a240957054b41a2881252c132f08a640299d01c33aa1180a77a42f0c862a4094a834339a0a81255a0ad0ea8462099c81cb39a2900a3c9130ec864a208f22343b2921881b381d2ce4a68026ce06cb3aa19081b90170ec8a46026e403f811223051128340a21c7) (N Z
 (U 0x2a311323a3282920189989083cc228901bbcc22d0e84a206f6684c33a10a983d910d0eca86240e2c09f81052448a1424c0e022858089) Z))
 (U 0x10c68ae0a8ca8c6aca86022446420f0ca8620468310c3b2298091a0c22f0c642a8068f034bb219280991c0af2c6840a264701b43aa188117e242d0e6840a25e481c33a2980917e1230ce864a025e442c3b298a101a188d0eca8642059003f808a1443809216034167) (N (N Z
 (U 0xc28a2ac4ac42ac604688642112c86a402e6f04bc3229881395222f2c86a402e8684f81182484c0c2290981500e069) Z)
 (U 0xa02c8e68a6cac48c6440a82620f0ca84260c1111433aa1881303c430ec8a4620c0d0a3c3229881302c230ec84a602c090643b2a0990300c0de02488c150490e0228160c8) (N Z
 (U 0xaca66ca8a082046842462130e8a624101b01bb42a190840610de04490c26085150488c42a01a04a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLLLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x82aec6288a68a842c00a664420d0ea64208ced10c33929820b3ac250ec46a802ceb0643b190aa0329c0cf0c462a08cb102bb410982a32c406d0ea64208ce090c3b2a190828300fe022885148488c424870108) Z)
 (U 0x2b23b122a293299b8b21918081084c322891824642512ca8264091708cc3210a9824040d12ca648208ed02bc3229908242a30f0ca8642092a88bc329a108237a12f0ca648208ee82cbb2a1018a439430eca482608f64543b29a1082389130eca6482088012c3b2a189021f034f0ca864207e40cf81142444a0e0260861c7) (N Z
 (U 0xac42ac84acc608a0824664212eca86420f4b064c32a09903b040d2eca82604f4902cc32a08193d1406f0ca82064eb481c3b2a09813d090b0eca86420e5203f811824854124308a8250320e9) Z))
 (U 0x2291841232b9ab9b28b1209a01084bb2a190817e4432ec6a48205f70a4b3990aa017d40d2ec864a025b702cb3a190a817cc070eca864205f890c3b1a920817da290ce642a805f48343b21928096da0b0ce8642a05f281c33a990a01781070eca8462058e03f8058118320a415032187) (N (N Z
 (U 0x132bb02292a30a18992181084c32a18813984232d0a68204e6104f811124254128380980d00e049) Z)
 (U 0xa68ce8c08c6ac88a262044642130ca62084ac301b43a291882b6228d0ea42860aba83433a90a01aa390b30ca62084b0421c3b2a099029180fe04489092438098150320c8) (N Z
 (U 0x482a4a68860a062a486421e04508c160430c42a0921282600a) Z)))
 (U 0x8c2eea42ce64a8e68c6a84ca04622130e84a620399064bc29a1080d7c152f0a6840235f04b43a291880e6228cf0a8642035e8933c2a19008d7a230cea864203cc49433aa19008f31232cea684203cc454b3a9a1008f31130eca864203923143b2a19008e48c3e0460941482c00e186) (N (N (N Z
 (U 0xace2ceacca08868a24846046212ec8a6420ddf094b3a29180b75c232ec684a20dbf034bc229180b67c06d0ea86420d2681c33aa1180b5f1430cea86420c0811c3b229908310827e0450922304a1143808a108) Z)
 (U 0x2b192133a12b31aa20809990804c3a1a90828d41312ca64820a39034c3aa1890285406f0c8a4602a1288b43a9920828fa0cd0ea86240a2281cb3a9a1082849132cea68240a2c41c3b2299082820a3e0460941283109812834128) (N Z
 (U 0x83b320a9b199121a8aa01084c32298813f6c232eca68204fb304c4b2a1900be540af0ca86420f8083781112428c1504a0e026086089) Z))
 (U 0x8ae246682ec8840c8a2ca04642610eca648207cf124bb2a19009f24430ce6a84207cd0c4b3a920981edc152cea6840278904c3b290a181ec40d2ce864a0279502b43a98a101ca20ccf0a648206e082c33a9a1081a51130eca6482063612f80941444a0e026026167) (N (N Z
 (U 0xa2842ca48aca8080646264212ec6a4820ee50a33c1a900a3b7c22cf064a208e9684f811424889160428b02181c069) Z)
 (U 0xca8e8a4ce84aa204c60664228130c8a6420c6d094c3229900b18c2330c864a20c55034c3aa1908310406d0e86a420c34853c321a900b06212d0ea68420b5c81c33aa19082d21070eca86420a6c09c3b29a1082a3017e04508a160460c42c04a148) (N Z
 (U 0x24c842ca6a8660a82404212ec86a421047054bb1a2900c134132ec864a2104d034bb1a1280c11c0be04609223051122460d02a08608a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLLLL : E19B.Tree :=
  N aTLRLLLLL (U 0x2ac6e46248cec8a6d08ae8a62c0044212eca6428019b114bb291882066c432ec6a48201990a4bb12980a065c232ec64a802199064bb11a820865c152ec642a80155034bb18928205540b2ec2640a816501c3b2990a0066a450eca4620819a90c3b1a92080662290ec4a602819688c3b192a008662190ec46a0821968543b190aa005520d0ec624a0815482c3b09902a0592070ce4a602819448c3391a8208651150ce2640a812641c3b2a18108458470ec8a460211a0ac3b21298804681d0eca648200ca03f80520a424870325) aTLRLLLLR

set_option maxRecDepth 100000 in
private def aTLRLLLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xac80666a8682a42044212cea6428106101c3b291a0841820b0eca8642105c03f81184189422451128448c82889406b) Z)
 (U 0x1b3922908ba1ab202a009991084bb21a908330c192eca62840c53034c3aa118832f40b30ea84260cad01b43aa10982e3a070cea84620c7e42c3b2299083208a30ec8a4260a7209c3b2a190829d00fe04608a1444c0c825052128) Z)
 (U 0x23191ab232a1240239b0a80919084c3292188228c1930ca480266c304c4b290a01a2540b12ca240868b901bc32a1098228a24f0ca842066c288bcb290a01a2e20af2ca2408689481c33aa19081c49310cea8426088a494b3a921882229190eca8620456e0cc3b2a10981958272eca4862065606f8118250508a82504c1c7) (N Z
 (U 0x2b1231b1298a832818a1a1084c32192883be40d0ce8a4602ecc48f810c2508a148450e022846049) Z))
 (U 0x30aa13a0a92b1a218a1ab01910804c32a188115bc432ec8a4260583093cb212988160c1930ca8460257b02c4b29201895ec06f0c84a62057486343aa190095620ad0ea4826057081c3b22909815d1250cea8462057042c33a9a0109561070eca8620455630f80981502a09413032187) (N (N Z
 (U 0x32a0919bab23aa28209991084bb21a88138d412d0e86a420e3284f80981504a0c42c04a0981c049) Z)
 (U 0x2b98a32bb1b228a029011a19084c32a11882c1c2912ca42860b030344b290a01ac040b2eca42086b0501bc3290a182aa20cf0ca42806aa682bc3290821abf2070eca42086aaa41c3b2a118829280fe0260520c22909815032128) (N Z
 (U 0x23b18b1a229282a18919084b42a11883ff40de04609223054124310980a81602a) Z)))
 (U 0xa82ce484ae280aa8866acc626042412eca84260393113cb28a1018e444330ca864203770c4bb2a11880e342930ca8620434d08c4b29a0900d64152eca6284038b034c32a10980d2c06f0ca68240324853c3298a100d5a0cd0ea8426032281c3b2a11880e11290eca8640231648c3b298a100e090d0cea8246031441c3b2a10980aa047e0260540c82901a206) (N (N (N Z
 (U 0x238b30bb23299922aa181009084b39a882136cc252ec840a62da3033cb120a81b6c40acf046a208d2284bb41928a03551150eca48620bea073c312a180ae701be045091228521222c0860e8) Z)
 (U 0x1ab42b0ba8b1a02309a12a1019084c322918827dc2930e8a624098b08cc3aa118825e40b30e8a42609cb01bc32a109827da44d0ea8642098a90b43aa1188272a0ad0e8a426097881c33aa190824a1130eca8642092c24c3b2a10982130472ec8a462084c0ac3b2a19081ea01b2ec8a62407a805f8114230521243808c1c7) (N Z
 (U 0xa8244eac6c68aa660802442130c6a4802fa70a44b0929823e5c12f0ca46280f8e81c3b29a100bd98530ec6a4820f640b781112488c122460e02508a0a9) Z))
 (U 0x321ba2bb1b2a322a2981081090984c3192a081e941930e6a82047a304cc31a8a011d1c0b12c8a406275501b43aa10819d4242d0e68a02471a84b43a290189bd2070cea8420679050cb39a8a011aa90b0ec8a642060006f8118228450d02884c147) (N (N Z
 (U 0xaec4a82c48a08a608426642130ca68420ed1064bb29a0903b0c1530ca84620ecd034c32a1180bb3c0af0ca84620ea4833c32a1180baba0b2eca68420e6a077811825052130310a8248260e9) Z)
 (U 0xc2e4a824acac0ac468068264210ec8a4620c470a43b229081b114230cea48602c43063c329a0903104150cea68204c3f04bc3298a1030f40cf0ca86240b462543b2a190829781de02488c150490e022846108) (N Z
 (U 0xac84c4a6c60a02848264212ec86a241029054bb21a881408c132eca6480302702c3b299200c0820be04609414448918320b02182c08a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLLLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x68aec22ab08eac0648084264210eca86420cc918433aa190832e4430ec8a4620cb908c3b1a29083404130ce864a20d0102b439a10a8340406d0e6842a0cd481c33a1928833510b0ec68a420cd424c3b2a190828d863e02488c150490c42a01c148) Z)
 (U 0x4c8ee8ac8ca886ca66a02604242130c62a84099f064bb28a011a514132eca4280694102cbb289021a67406cf06a842096a8c33c1a8920255a24d0e64a82097a86433aa1081a391230cea8620474a0cc3b2a10981e10270eca4862083406f81182425410c2a094167) (N Z
 (U 0x2a0ba8ab21b281201a1099084c3aa19083bc406d0e8a6420f4e81c33a192883d290b0ec68a420f4a24c3b2299083960170cea84620e5803f81062488c150490c42a0620c9) Z))
 (U 0x2899323293b289a09a03282119084c32a108199c4232eca48620679064c329a08119d41330ca6280467302cc32a081919ac06d0ea6842067686343a9a08118da12f0ca6280462082bc32a08191982070cea684206324643b2a08191908870eca8640259e06f8098142320b01502c187) (N (N Z
 (U 0x8c6a8ac6a808c8224406642130c8a4206e7108cb3a12881b91412f0c842a06e3882f811223050928340861901c069) Z)
 (U 0xeac8c8ae8ca806c2460264a42130ca68420bbb064bb29a0902d74152eca68204bb904cbb2a09902ed40cf0c8a4620ba88a43b229081ae62230eca82640b9e8343b2a19082ab81de0460941484c0a422846108) (N Z
 (U 0x123b32b2082982a09199084c32a118840640d12ca8624100701b43aa1890408a07e04609422851130320a22501a06a) Z)))
 (U 0xec848ae26e286c50ea8a660c0244210f28a460246508bc49a128811740cf12684a0237502bc4a2918810fc06d2ea8460246490b4c21928811720cd30864a0237482b4c2a118810fa072d08a640246448cb39a29081171152ce68a40237444cb3a2990810f906f0ca8640246430c3b21a9081170950ec86a40237424c3b2a190810f8870eca864203060743b2a190809481b0eca864202e605b4c2a11880b980fe04508c1482a064286) (N (N (N Z
 (U 0x2b092bbb13ab29a118181220883c321a89037dc14ed086a204df504cc32a190837c40d2d0a86402dbf02c4baa1908372c06d0ea68420d8081c33aa1900b5790af0c8a6240d622943b2a19082dd826d0ea68420c7405c3b2a19082dd00fe0460942285113030898168) Z)
 (U 0xa86cc4a8a804a682ca2466042130c84a620a8d064c3290a182a2c0d30ca64802a8902bc322989029ca24f0ca42860a80833c3299200a9ea0be04609412832094118320c8) (N Z
 (U 0xe8c2c28aca6068a64284042130ea86402faf02cb3aa09903e690d0eca68420ee40778111430942285811232086069) Z))
 (U 0x23293a93321a9aa3a0b0180991084c321a90820f41930c86a24083b054c321a8811b041330ca8460281302bc32298811b0a22f0ca8460278c82c3b2a109820c9450eca8620470c50c3b2a1180a0210b0eca8642065206f81182504c0c82182c147) (N (N Z
 (U 0x4a8ca4ac8ac60860682244210cea68420f0d064b3aa09903c740d2eca82604ef302bcb2a08193ba406d0ea84062eb481c33a9a1083ac1190eca86420e6203f81182508a142490c8250320e9) Z)
 (U 0x291baa39231a281b28820991084c329a10830d41530ea64820c6d034c3aa1908304406f0ca86420c2e893c3229180af3a22d0ea64820c5883343aa19082ffa070cea84620b5241c3b2a190829a027e0460941484c0c42a01a128) (N Z
 (U 0xc2a00a6c6a4a6082884420d0ea64821038924339aa10840e131e04510a22484944428e02608604a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLLLR : E19B.Tree :=
  N aTLRLLLRL (U 0x2b20a2c31a3aa18c133b29119a01008843c992a080864150f264a80221904bc491a28808640cf12468a0221902c3c992a0807a406d2e6a48202188934b9a9200886222d30486a202188334c121a8088620ad2e6a48201e881cb3a9a1080861452cea6840221850cb42129880861152d084a60221844cb3a9a10807a1070eca864202183143b2a19008860c2f0c8a4620218293c32291808860a30eca864201e821bc329920807084cf0ca648021c212c3b2a190805f8470ec6a84201c20d43b1aa100870832f0c8a462017e09cb421298805f816d30486a2017e03f81182504a098385) aTLRLLLRR

set_option maxRecDepth 100000 in
private def aTLRLLL : E19B.Tree :=
  N aTLRLLLL (U 0x291b0b91b2b8b21931299a3aa13008804b3a9920803544930ca284060d310cbb1aa1080354312d02a48060d308cc3212898034c152d0482a600d3034c3aa10980344070cea648200d4923c328a101834a430ec6a84200d48c3b40a9201834a22f0c84a2600d2853b4120a98034a0cd0ea842600d081c338a92018331230ce482a600cc434339a8a100329070eca284060cc30c3b2128980330950eca682400ca21f80540a81901a285) aTLRLLLR

set_option maxRecDepth 100000 in
private def aTLRLLRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xe6c86a40a0a8226464212eca6482105d03781182488c14448918340a42281602b) Z)
 (U 0x2a8c268aa86e80ac26064c44212d04820a6beb01b43a9a10832ea50f0ca42806caa82cb3920829b1e1070ec6a4820c9e2a43b290a182ae00fe044889160460c2250320c8) Z)
 (U 0xa4ce688ac48ec8ca8206a02644210cea8420689510c3b1a9208224c290ec64a82082d0643b2128982244150ce86a20482104cb3a18a81200c0b2ce8604a288701c3b1928a0223a14ed068a20469e84b43aa1098220a070cea8420687850c3b29218095601b0eca8624064405f8092130430d0288641a7) (N Z
 (U 0x8320b31229a19a99228089043ca298813c5c22f1286a204f1704f81112508a160460c22c00e049) Z))
 (U 0xe2c8a0908a208ea66e286ac460442130c84a6205370644b29a10814ac1512ca684024b304cc3a91a0813ac0b30ea684204e901bc3229890145224f0ca864024a088bc329a108150a14f0ca6840251e84b43aa1908133a070eca8462053a5143b2a190092d9432cea648204ee42c33aa1188137106f0ca8640248428c3b2a19080f98470eca8462036e0abc32a19080d88272eca486203f006bc329a1080fb817e0460921303408c286) (N (N Z
 (U 0x23b12312932a21a8099890804c321a89038b4132ec642a80e2903343a9a108388a130ce8a0426e0848f8118224521143408a11838089) Z)
 (U 0x31a3a032aa31298b29081992084c329a1082bc41912ea84620a8b03343aa09902a5a0d0ce8a6204abc48c33a9a1082bc919e04608c144340a8128160a8) (N Z
 (U 0x824aa24a8a8806462642012ec862a40ff30333c19280a3faa13e0450922245810a288941183804a) Z)))
 (U 0x8ace2482ea68d0a2860ae6c80644210eca842602f5114b3a1a8900b541530c86a40230504b4ba18a900b540d12c864a0230502c3caa08190b4406d0e862a4028883343a192808bea0acf0a8026428481c33a1a8900a21150ce86a4022fa44bb42a08190a11070eca6840230024bc32992008c008b0eca8642025e05bc32a118809780fe0250520a418838206) (N (N (N Z
 (U 0x4ecaa20c42c6668ca46288042130c468a02d3f064c321a881364c1330c480a26d3102bc3192a0834fa18f0c84a062d30853c31a0a90364a0d0eca48620c8e074bb129a00b2381be0444889484c0d02a086108) Z)
 (U 0xa02e20ec6aa68caec682486404212eca684209f3064c329a09027c4152d0a862049ef04cc32a1908264c0d2d0a8640298f02cc3aa1810a79406f0ca862409dc893c329a090264214cf0a860249c284b43aa1810a542070cea864028f842c3b2a190824408d0eca864207680b43b29a1081f281d0cea8640279a06c3b2a1810a068170eca8642072603f811824851130340a2227) (N Z
 (U 0xeca4acac06866a8628204420f0c8a6240f99094bb1a28813e5c132eca82406f9101c3b2989023e11430eca84602e8811f811225088930430e02508a0a9) Z))
 (U 0x3b21aa2b1b22a2110b1910a818843b29a1081c9c510cea6420872510c3b2291881c8c290eca8426072109433a290819c7c232eca4862071d0643b2920981c6c14f0c8a4260702893b42290819a8a22f0ca482606e085780921444c0e02480e147) (N (N Z
 (U 0x309290a32a282a18218919084bb1a92083a9c292ec6a4028ea308bc32a0901ba8a430ec68a204e9484f81142245810a320b02181c089) Z)
 (U 0xc6aca86c8ac248c644820a6212ec8a4620c290a4b3a298812f6c2330c8a4620b8b0343b2a18903042450cea86204b7a90bc32a11882e120de04508c148490e0228160c8) (N Z
 (U 0x4ec2ea860ca80a864264210f28a206501701b4baa0981405a0be04510a2448c148488c22901c04a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLLRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x232c23ab23a30291a0809919084bb29a08134141330ca64820d01034c3299200aed40b30ca84062cfb01b43a29188306228d0ea84620cf683433aa18903349070eca84602a200ac3b2a19082b400fe0460909484c0a426054128) Z)
 (U 0xe8c680ec8e86c4c42a86a4a260212eca4826096f054bb28a01925b4132eca42860967034c329920825940af0c8a642095e8c3c32a190824fa230eca6842096884bc329920825020b0eca6482089412c3b2a18902220350eca8642080a0cf81182445412826086167) (N Z
 (U 0x3b292923a3298218209099084c329a1083b5c1330ca64820e8d02bc32a10983d6224f0ca86420eba88bc329a1083d42132eca64820f4242f811824851130340a82181c0c9) Z))
 (U 0x3229c3129a392ab1a0b10a190084bb2a190098b4432ce8a640262d08cbb192a08189c192ce864a2060f034b3a1928096e40b0eca8640262c90c33a2990098b2230ec64a82062686433a19288183a0d0ce864a025b882f8052130340a819016147) (N (N Z
 (U 0xca82ca86aca6a860648424212eca48620e4d063c32a1900b98a22f0ca48620e5e867811824454128320920d00e069) Z)
 (U 0x322b899b32a321182a029091883c32a10982dec44ed0a84206b7910c3b1aa1082ddc310ce6a4802b750a43b218a902dcc0ced0862a04b7102c33a99200ac810be026086150490c8288160e8) (N Z
 (U 0x864c642880ac0a284664210eca8624101d0c4bb2a1188404c29e04449821854122320a42480e04a) Z)))
 (U 0xe84ca68a6ea68490c6c0ea480224210eca8420645910c3b229188115c28f0c8a42603ed0943b229081900c22f0c84a26043f054bb21a881114412f2ca4286044f033cb2988210eb406f0ca8420644a90bc3290a1811120cd0ea6208431081c3b2291881151290ce8a420633448c33a1a8811111130eca6824041a2543b2a11880c082d0eca8624023e09c3b29a1080a1817e0230510e022858246) (N (N (N Z
 (U 0x23b2bb2b22b1a9a00992110884c3aa190837ac610f26428a0dd303343a12818b50a070ce48a602d4242c3b2a19083420630ec86a420d000743b2a190830a80fe04129422851130320a40e8) Z)
 (U 0x8eac8ac440a8ac842a20666420d0ea64208a4690c339a900a291923e04608a144248580d00e048) (N Z
 (U 0xa480c8a48cac6a66284204212f028a046f9101cb391a8823f11130eca86420f1011f8112430942225810c2508a069) Z))
 (U 0x10ab23b89b1a92282a31902099084bb2a10981fd44530ca862047ed10cbb2298811fa42312c86a4207f90644b21a8901fc41512c86a2047e704cc32992009f8c0af0c86a4207f6863c321a8901fba14f0c86a20469a84bc32992009f620b0ec8a620469c48c3b2992009a590b0eca8642063e06f8098150320b02182c1c7) (N (N Z
 (U 0xa4e6ac8ac60a2c80864264210eca68240f090544b2a1018bc3c06d0ea82460e9881f81182488c150490c22301a069) Z)
 (U 0x2ae448c28cca08a642066a42812f046a802c4f064c39a8a012e240ad0e64a820c4e8633c298a102e220de0444889484c0d02a016088) (N Z
 (U 0x32ab32999a081a10a011084c3aa189040d4072cea6824104c4543b2a1908401817e04490c25089160428c42889806a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLLRL : E19B.Tree :=
  N aTLRLLRLL (U 0x1a8ba31b28b1c3a1a293113a8219008843b2a1908083c60f0ca6482020d1243b29900a082c430ec6a840220d0c3c31a8120882c250ec64a8201e7064bb212898081c150ec46a20820904bc3190aa008240cf2c482a0620702c3b19082a081406d0e6a04821fa893439182a087420cf0c482a061f082b439180a28762070cea640281fa50c3b21289807c1150ce64a0281d044c3399082a0761070ec64a8201c8263c32a098106804b0ec8a62401a00d43b28a19004b01cf0c2a680412c06c3b28a019054816f0c2a084615203f8094128310a2345) aTLRLLRLR

set_option maxRecDepth 100000 in
private def aTLRLLRRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x42a66a68a208084421e04490c2448a21254124428e02608600c) Z)
 (U 0xc684c8242ec662408c0aa8642130e86a402c4904cbc219280b1240be0460819484c0d02a01c048) Z)
 (U 0x1bb292129b33c2a820b9180a19084bb2a1098234c250eca48620867064bb29a0902134150eca684028c904cb3a98a1021340d0cea648028c902cbb2a190822c406d0ea4862078086343a9a100a26a12cf0a6480289a82c33aa118821e1070eca8642087821c3b29218816001d0eca8640267606c3b2a190818b0170cea8462062c03f80911484c0d02a062207) (N Z
 (U 0x2329a3ab1b298210118892084c329a1083ce4152f086a402f0304c4baa19083b9406d0ea86420ed681c33aa1180bac10b0eca86420e5e05f8112260861444c0d02882c0c9) Z))
 (U 0x322b99228b2b23aa39a3181891084c32a188116a4432d08a62405a90934c21a90816a418d0e86a42059686433a298901659250eca8620459630f80981502c04c0a8160c7) (N (N Z
 (U 0xca8e0a844cca2a62460684212cea68204e4104bc32a188138ea22ed0a68204e4884f811824454128308980d00e069) Z)
 (U 0x313998ab2b10a0a032821199084c32a18812c5c4330c8620a4a7101c33aa18812c4943e04309110c340a21a01a068) (N Z
 (U 0x6ca8c6088a2a20844664210cea68420ffb06433a9a108400119e04609422850924320940c80e04a) Z)))
 (U 0x2b0923a43091bb21823b29a90189084bb2a10980fdc452eca842063f510cbb2291880f742930ca684203f1064bb29a0900f8c1530ca826403cb034c32a11808f040b2ec8a40623af01bc329a1080faa18d0ea862403de85343aa09900e0a0cf0ca846023ba82b43a290188ea2070cea8624037245433a290188c49070eca846023a022c3b2a10188b08470eca864202b40743b2a190809e80fe0260520d029032266) (N (N (N Z
 (U 0x382b03a2a29b19b10a1920810843b2921883764190eca48260dd7054b3a9a081372c132eca64820dc102bb4aa1098373406cf0a82460d2881c3b29218835f0990eca86420b6e06c3b2a18902d8817e0460922305410c310a2128) Z)
 (U 0x22b1aa0b30a2aa2291009990804c31a892028642530e264a80a2901bc32a1081a89a42f0c82a460a1e81c33aa1081a86143e04508a1143808a130320a8) (N Z
 (U 0x284ea4ac06eac686a80244210eca68420fd30644b29a0903f441330ca84620fcf034c32a1180becc0b12ca86240fa301b43aa18903df2070cea86420f7642c3b2a19083b081b0eca86420ea003f81182508a1444c0c828894129) Z))
 (U 0x32bbaa1b298aa329a131120818844b2129881cf41930c86a24076d054c329a1009c1c1312ca648026a902bc32a09181dfa44f0ca8640270a90b4ba992081aba0b2ec86a2407a84543b29a1009c8912f2ca486205d606f8118230520d023026147) (N (N Z
 (U 0x2ae486ca86c60c808a4624210eca48260ee7054c32990a03b7c070eca48260ecc25781182448c150430c82881a069) Z)
 (U 0x12a3b1219b2b0a982101a90a084c31a920831842930c8a6402c3308cc32298902d6406d0ea86402b7a90b43a1a900ae52130cea86420b2241c3b2a1908298047e0450891484c0e02281c0e8) (N Z
 (U 0x48ca8c8ec08606a22464212ec86a20500504cc32990a040bc06d0e8a246102c81c3b29a1083fb81be04289223050914340a22306408a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLLRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x4233b2ba2a1b229892980901084bb292018b524152eca48026d4304cbb1a0a90351c0d2ec4a0826d3b02c3b229900b4aa310eca68204d3284bc3128209b48a0b0eca82604cd212c3b229890333835e046091122460d02a086128) Z)
 (U 0x3aa00b32b9a1b2913229191a008843b29920826dc490cea624809bf11343a8990226fc430ec6a28409bf0a4339a90a026dc24cf02a60489bf08bc318aa0126fc18ed026a0849bf0534399288226dc12d0e64a20890484c339a90a02411250eca64820904327809820c5410a2c086187) (N Z
 (U 0xc86a6caeaca082402486642130c86a240e9304cc32192883da40b30c8462a0f5f01bc32299083a4a22f0c864a20f5e82bc32118a83da2070eca86420e140cf811825049118308a82504c0e9) Z))
 (U 0x23a90321a29b2b21209ab89910084c3a1298819e41930ea864025bb02cbc21a810991c06d0ea6820463090b43aa1900986a0acf0a6804267c81cb39aa0811709232ce86a04264841f8118230520921502c107) (N (N Z
 (U 0x132b80ab2b32a29a198901084bc190aa039fc0ccf0642a80e7c837810c24251118320a40a816049) Z)
 (U 0x82ac46c28e6ca0c86a068422410eca64820be71243b299200af9442f0c6a4802b8708c3b192a00ae1c12f0c842a60bd50343b2a18902ebc06d0ea68420b1e81c33aa19082c7907e02508a160460c422834108) (N Z
 (U 0x218b229b290200a9a119083439a128840320be04510a2448c124460c82186202a) Z)))
 (U 0x24e02ace0ace4ca8c8486a0686422130ea684204d5064c321a89013441530c86a2044d104cc3a9a108131c0d30ea684024c702b43aa1908135228f0c8a62404d0893c3229881134222d0ea864204c683343aa1900931a0b0cea864204aa4a4b3a9a10812a9190eca864203fc0b43b2a19008ff02b2eca684203fc074bb29a1008ff01be046094106320b0206) (N (N (N Z
 (U 0xac30caceec8068862484604a212ce8a4620dff094bc229188371c232f0684a20df102cbc22918836f406d0ea68420d5c81c33aa118835d1430ec86a420d5e24c33a9a10830c0470ec8a6420c5209c3b192a0831501be0450922304a1143808c148) Z)
 (U 0x48ca62a8246ec2808c06a464212eca86204ab310c3b1a90a02ac4250ec64a280aaf0543b10982a2a1c06f0c6a4280aac8943b209029a94a07e0250511302888c1a01a0c8) (N Z
 (U 0x3b0a80ab2223091a29901908433aa19083ed1190eca86420fe42643b2a19083c501d2ec8a6402f1406f8112430942285112238086089) Z))
 (U 0x2ce48ac2a8466eac8408a066242130c8a6240859094c3a992081ec40d30e486a0281702cc3aa190820ac06d0ea6840281890b43a1a890210a14d0ea6842080a81cb391a2809b990b0eca864207e421c3b29920099e04b0eca864205be03f8114228510e026032167) (N (N Z
 (U 0x30b9133222999a29a28091084bb2a19083c941930ca84620eff034b4229180bc5c0b0ce8a4602ea042f81182508a1444c0c828816089) Z)
 (U 0x2ecaca86a2680486ac0824642130c8a4620c9d0a4c3290a182c9c0d30ca46802c9b02bc32128982cd2150eca86204c9650cbb291a00b1e90be04509212438098218320c8) (N Z
 (U 0x424002ca6ca668028844210eca8420703018c3b10aa1840c01de04490c24484924428d02a08604a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLLRR : E19B.Tree :=
  N aTLRLLRRL (U 0x128b0ce630eacce826a42406808642130c64a820267064c321a88109741330c682a0425d02cc321882909b406f0c64a820266863c321a881097212f0c682a0425c82bc321882909b2070ec64a8202664643b21a8810971130ec682a0425c42c3b21882909b1070ec8642a026a21c3b2a190809501be00c82c0621502c1c6) aTLRLLRRR

set_option maxRecDepth 100000 in
private def aTLRLLR : E19B.Tree :=
  N aTLRLLRL (U 0xb042ece46ac2e6a88ac86c680e4024212eca6842013d144bb2990a004ec4530ca8420613910cc322918804dc292ec6a4280135094bb192a0804cc192ec842a60131034c3298a0104bc0b2ec2640a812d01c3b29a10804f2510eca6428013a913c32a108184e242f0c8a46201368a43b1a90a004d2250ec64a8201328643b210a9804c20cf0ca6280412e82c3b09902a04b2070ec64a82012a4643b210a9804a10d0eca6280412642c3b09182a0491070eca640820ec11c3b22899003a02d0eca864200e603f80580c825032325) aTLRLLRR

set_option maxRecDepth 100000 in
private def aTLRLL : E19B.Tree :=
  N aTLRLLL (U 0x20394343b2a12a319baa09ba30a99089004bb29920801dc492eca64280077114bb29908201dc4330ea864200750c4c322918801c42930c8a4260071094c322908181c4232d084a620071064b421289801c4152d084a20607104c3b29920801da490eca642800769143b29908201da42d0ea864200748c3c322918801c228f0c8a4260070893c322908181c222ed084a620070863b421289801c214ed084a20607084c33a129880199190ce84a26006645433a128818199130ec8a46200662a43b2290980198a50ec8a420606628c3b2a19080148390eca862400520d43b2a1881014833e01603400e3a4) aTLRLLR

set_option maxRecDepth 100000 in
private def aTLRLRLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x191aa8b0282a20919908781184189123052122340a42281600b) Z)
 (U 0x8a4ca8c6e46c08a28a0642642130c8a4260bb5093c32918a03052450eca84206cb690c33a18a8131e90be04488a160450d021832088) Z)
 (U 0x93b32092b243228902b982199084c3a1a9009e0c1312e684a0278302cc3aa19081c6406d0ea8462086891343aa11809f0a42d2e864a0285082b43aa118820f2070ce8a642086849433a299009f09232ce68a40285044c33a2990820f1070eca864207f821bc32a190818a0470ec8a462062809f8118230520d02a01c1c7) (N Z
 (U 0xe2acc88ac460a8604a42682112c8a6204f2108b43a99020ba2a070eca84260e4809f81112508a1424c0e02301a069) Z))
 (U 0xae290aec2e70868aca48c64246002130ca684204bd064c321a89014741530c86a20451d04c4b2a190813a40d12ca864024e902bc32a189014e244f0ca8620453890bc32a118813b20cf0ca846024ec82c3b22989013f1250ec8a62044fc48cbb21a8901479152ec86a20451e44c3b2a19081218a90eca864203540b43b2a19008d502b0eca684203ec0743b29a1008fb01be04608c14834086246) (N (N Z
 (U 0x129ba132ab22a208099190804b3a9a081387c1330c8a4620e25034c32a1890388c06f0c8a2640e1e83343a28918386a070cea86402e1444f81182505112828898128340c9) Z)
 (U 0x46ceac84a826a860ca0864422130e86a420ae704cc3aa1890298406f0c8a6240ae8893c3229900a99222d0ea86240ada81cb3a9a100ab19130cea86240aae41c3b2a1908292027e046094128310b01281c108) (N Z
 (U 0xce26a4caa6680288464200f0ca86204ff104c3b2a09903fc40de02448c1424a0e02508a1602604a) Z)))
 (U 0x8c6ae0ec4886aea84c24ca862640212f0a842602df094c32a10818b9422f30a482602df0544b2920818b94130f2a428602f50343ca908218ba406d0ea4826029685343a920818b0a12cf0a248602f28333c2890218aa2070cea8426029649433aa10818b0922ed0a428602f2433b42908218aa1070eca8420629e28bc32920818a78930eca8624026409bc329a090099017e0260540c412838246) (N (N (N Z
 (U 0x1084ecac4ca6ca68648620024210eca84620d8f123c32a0811b63c42f0c8a6402d8f0c43b228099363c250eca86240d69053c3229881351c130eca82640d47033c322898135a40af0c6a8204d1c84c3b298a1034710cf0ca82604cd612c3b229890335835e02448a150488e026086188) Z)
 (U 0xecb0ac848e4cc660468a268204212cea486209e3064c31aa09027a41530ea8642098104cc3aa1188255c0b30e8a24609c101b43a29890274a22f0c6a82409e285343a29890253212d0e8a426094a81c33aa118823d10b0eca864208f830c3b2a09181d78470ec8a46207b80ac3b2a19081d601b0ec8a624084005f8118248541242c08c1e7) (N Z
 (U 0x28930ab1299a01a9822109084bb2128983e04152ce482a60f81034bb10aa01bde4070eca28406f8090c338a9201be02230eca84260f7881f811821851128448d02908a0c9) Z))
 (U 0x2a8c46a4c26e8acc8608a06424212eca842066df10c3b1aa1081ba4312ec8a42606d10943b2129881b9c192ec68a0246e504cbb1a8a011a9c0b2ce8a20646b901c3b2129881b8a190ec6a82046e084c3b1a8a011a820b0ce8a20646b281c33a290189a41070ec8a64205c406f80981504a0a22504c1a7) (N (N Z
 (U 0x4a8c84c6a60aa2826084642130ea42806e5702f810c24254128320861901c029) Z)
 (U 0xa2ec268e8aa6a0c684064422812ec86a420c19064b3a1a8092ea4132d0a86402bf902cb429a010afbc070ec8a6240c1889433a298812ea222ed0a86402bee82bb429a010afe2070cea86240ac609cb3a9a1082b181be046094128450c22c04c148) (N Z
 (U 0xea8ca880682660ca4244212cea6480300842c3b2921883fe81be04490c2508a160450c22302604a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLRLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x4ac684ae8ca6c8a802026644212ce86a204cf304cc32a118833f40d2d0a84602c3d02cc32a189033c406f0ca82640cf68333c2a1180ad7a0af0ca84062cea81c33a9a100b3a1130ec8a6420a120ac3b2a19082c380fe04608c148490c226054148) Z)
 (U 0x8ac02ea20c8ca66c48a6860442210eca648209751233c28901a25cc430ec68a4209710c3c322891825bc24f0c8a024696d08c3b20a91825ac150ce80a24696904bc3210a98259c0d0ec864a0296502c33a8a0192369130eca6482088412c3b2a18902238350eca684206f20cf809821851128340861a7) (N Z
 (U 0x26ac2ac8a60ac840468264212ec8a4260ecd094bb2298813d542330ca64280f5301bc3291820ba5a070eca86420e8209f81142305810c310a82484a0a9) Z))
 (U 0x23931a8ab232a121aa031019908843b2a10981894450ec6a82406230c43b192a081724192ec86a20460104bcb1a0a90186c0cf0c682a4061683433a990a01881450ce86a2045e644f80941283809412826107) (N (N Z
 (U 0x29bb2a31a8a2a920209199084bb2a18903994152f0a84062e6101b3c2a1018b8ea070cea84062e5241f811825052130310a20b01a089) Z)
 (U 0x9aa31192b0b043a0a8211990843b299020acec450eca46028b3910c3b1a900a2cdc230ec64a082b35054bb298a102c940d0eca26804b3302c3b192820acc2150eca62840b1e8343b289a012cba0be026054106320a424838128) (N Z
 (U 0x109b0992a82a02120999083cb29a081404412f0ca6280500f02bc32a0819403407e04609121850930320a22502c06a) Z)))
 (U 0x1241bab9aa3132a3a3ab09900099084c32a1081907c4330c8a462041d0a4c32290980e8c2530c8a42063a108cc321a890106c1530c86a20441904cbb290a1810640d30ca6208439d01bc32a1081907a42f0c8a462041c8a3c32290980e8a24f0c8a42063a088bc321a890106a14f0c86a20441884c3b290a1810620cf0ca6208439c81c3b21a8901059150ec86a20441444c3b290a1810510d0eca6208430841c3b2a11880bd82d0eca8624023009c3b29a1080aa817e0160310b0228582e6) (N (N (N Z
 (U 0x2e4cc2ae4aaa80c486860642212eca84260de5094bb292098377c152d0a86024dcb04cc3aa109836dc06d0ea62840d2c82c33aa18813609130eca86420c0e06c3b2a1890305017e0448912305810c340a2108) Z)
 (U 0x42302bbaa3230ab219101899084bb29a108291c430ec6a8420a490c433aa1908290143e0260460d02904c0a816068) (N Z
 (U 0x8328b28299aa191902209084bb2918a03eac44f2ca42608fab10cc329a0903f84070eca86420f5211f810625089148488e02508a089) Z))
 (U 0xa93a8b902a3229b189b21a010904c32921881cd41930ca482607af054c3a9a1081c9c12f0ca846207348a3c32a10981eba24d0ea8642072688c3b2a10981f39250cea862406ec48cbb2920981f39152cea682406ec44f8118250520c42c00e147) (N (N Z
 (U 0x290b323132a982a0211899084c3192a083c24190ce8a6204e9848f81182508a148450a42480e049) Z)
 (U 0x8ac44ac8288cca80a60626442130ea64280c33114c391882a2e7406cf06a4820c3e8a33c1892a02e120d2cea42806b2242c3b291a0829580fe041890960450c8290320c8) (N Z
 (U 0x3b303289a1299aa21009083c3292009c0fa13e0461062448a150418c22c08c02a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLRLL : E19B.Tree :=
  N aTLRLRLLL (U 0x2109cb2b242a40a1b9280bb2129819084c3aa190806444530ea8640219110cc3aa190806f42530ea864021bd08c4ba9a10806f41512ea684021bd04c3ca9920806f40d0f2a648021bd02cc3aa190805f406d0ea486201a885343a9218086a212cf0a468201a88333c291a0086a20ad0ea4862014481c33aa118806a1250cea846021a848bb429920806a10ced0a648021a842c33aa11880511070eca864201a82943b2a190086a0a2f0ca684201a8253c329a10086a0930eca8642014421c3b2a19080358470eca8642010c09bc329a108043016ed0a6482010c03f809815032038385) aTLRLRLLR

set_option maxRecDepth 100000 in
private def aTLRLRLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xcea8240a8626464201e02428921852122450c42a0921c00e00c) Z)
 (U 0x933ab930b2c021a29018a19084c32a18813314232d0a68204cc504cc3a99200af940ad0ea42860bd483433a92018b259070eca84062c9621c3b2a19082a080fe0444909504a0e0260340e8) Z)
 (U 0x8d0a8a6e8aec6ea0c2468064242130ca8624089d054c32a1881231c1312ca826408cb034c3aa098123240b12ea820647c701bc32a0990222a0cd0ea826048a282b43aa00991ac2070ce8a420676848c33aa18812249130cea826048aa42c3b2a189021f8950eca8624057c09c3b2a1908180816f0ca8462064e03f8118230510c22a0581e7) (N Z
 (U 0x3aa31bb221a8829018a191084bc2192883bec0b0ce8a4620ece48bc321a9083b00930ec64a820e5a06f810c2508a148450e023046089) Z))
 (U 0x22b99a0b9b28a9b232a19009108043c929a00960c22f12684a20583033c49a920815b406d2ea4680258290b4c219288160a0cd30a6482056c81cb412a1809609232ce68a420582454b39aa10815b106f0ca4860258230c3b21a9081608950eca6842056c21f8114230520a81901a187) (N (N Z
 (U 0xeca284a8caa8a060248664210eca46820e3d12343a990a038ec450ec6a8420e390c780942285810c308940981a069) Z)
 (U 0xca8e64aca8068ac2a62084642130c86a240aaf053c32298812aba230eca84260ac8514bb292081ab2143e046094130320860b01a088) (N Z
 (U 0x3289b29912aa0109a219084bb2a19083ffc19e046092150490c22a0940c80e02a) Z)))
 (U 0x84cea6a48ea68cac610c862a0244210eca648203b91243b2990a00edc450eca420683b510c3b1a89200ecc250ec6a20483b108c3b18a9200ebc14f0c62a0483ad04bc310829a0eac0ad0e62a4803a8853c318a8120e9a12f0c420a683a482c33a992080e01490ec6a204839c28c3b2882190ab04be0260418d0230381c6) (N (N (N Z
 (U 0x3b19ab22193130a29128a18084b3a29188372c292eca42680da1033b4210a81b6d40acf064a208d2084c3b2988213608c5e04509222458106288980a8) Z)
 (U 0x2ae68ca8c68a6284ca02464200f0ca82406a0b10c3b229098282c24f0c64a820a090644b289920281c06f0ca82406a0490bc3290a1827fa070ec8a4260a044943b12a081a7f907e0230520e02488c1502a108) (N Z
 (U 0xeac2ec2a6668a486820044210eca86420fbf064bb2a18903e9414f0ca86204fbb04c3b2289903eec0cf2c8a2604fa502bc32289813df20b0eca86240f7c4543b2a19083ae81cf0c8a4602eba06f81182448c148488d02a086129) Z))
 (U 0xc68aa46ee8c44ea66a08c042282130ca48620763064c329a0811e841330ca6280478b02c4b2a10189e4c06f0c6a82407748c343a9a0091cba12d0ea840626ca81c33aa10819cf9430cea826046be42c3b2a10189830470eca6842060806f8118248450d02882c167) (N (N Z
 (U 0x4a6ca8c468a06a808242642130ca68240ed9054bb298a103a940cf0ca84260eca8943b229180baea22f0ca68240eda857811824851130340a82181a0a9) Z)
 (U 0x490caee4a88cca602608264240d0e8a4260c5909433a29908315c230ec84a620c550633c290a18314c0d0cea84620c5102bc32990a0313406d0ea84260b3081c33aa11882d390af0ca86240aea09c33aa190829500fe02488c160450c42a052148) (N Z
 (U 0x42ca46c2a08a0628846421e04189422452122380942284600a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLRLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x8eca68aeace6c68024024864212f08a2640c5d034bc22918833e40b30e8a4260cf901b43aa099031720cd0ea84620cf882b3c2a109833e2072ce8a6420ce844c3b2a190833a0930eca86420a3e0743b2a19082be01b0cea86240af805c3b2a09902c680fe04508c1444a0c829062188) Z)
 (U 0xae264ca6b0e48e8604cca802642130e6a84209a90c4bb2a08192614232cea2806498504cc3a9920826cc0ad0ea6482099692343aa190825fa310eca648208b012c3b2a189022b8350eca864208360cf81112065412838098127) (N Z
 (U 0x229333a2aa229b00091899084bb21a8813d8c132eca42860f67034bb2900a1badc06f0c8a4260e8c893c3290a183d820d0eca84062e0809f81182424a114310b0228580c9) Z))
 (U 0x8ac2c8aea8c6a6c8802a6064442112e842a605fd03343a990821a0a42d2ea4286064683433992a009829190ce64a20860844bc32128981750950eca486205a207781142305108a1a0260e7) (N (N Z
 (U 0x3a9b1822a2aa3098a1011908343a29188397a290ec86a204e6e24f810c24258118320a41500e049) Z)
 (U 0x1323a9302b2299a1a8982091084b429a0812ea4132d0a86402b7902cbc2a1810af44070ec8a6420bce8a3b42a18812f1a22ed0a86402b6282b3c2a1810af02072cea68204b4244c33aa1900aaf02be046094148490c22c01c128) (N Z
 (U 0xa62c46c60ca808a824642112ca6820501504cc32a1180c0940be04449223054122380982182c04a) Z)))
 (U 0xac8e20a6e2c86ca44c88a464260210eca648204ab124bb2a1908128c452eca864024a310c3b1aa10812ac312ec8a46204a3094bb229180928c230ec84a6204a90543b21298092a4130ec486a204a90343b121a8092a40af0c84a620492853c3212980924a12f0c486a20492833c3121a80924a0b0eca648204241343b29920090904b0ec6a84204240d43b1aa100909033e02605412826086246) (N (N (N Z
 (U 0x2b3a2c23a2b1a91b011920808843b2921883724190eca68240df1054b3a9a0813754132eca84602df302bb4aa1018b73c06cf0a82460d5081c33aa18813549230eca48620d7426433aa11882f082b0eca86420bd606c33aa18902f0017e0460922305410c308a4168) Z)
 (U 0x123289aa311b323aa981a109084b3aa10982a94452eca86402aa310cbb2298902a5c250ec64a820a8d063c3192a0829aa19e026054128320940c80e0a8) (N Z
 (U 0x31b21ba1a91310a922818088343aa11883e5a430ce8a6420f9648bc3192a083f7898f0c64a820ef006f81124308a2145410c38086089) Z))
 (U 0xa628ce8a2c8a86c8ca04606244210eca8642084b184bb2a18812124432ec84a62083b064bb212898211c152ec86a2047ff04cbb299200a08c0b2cea6208484501bc32992009b120aed0a620846f081c33a990209f59070ec84a6207ee2643b29a10097101b0eca680425e605f80941484c0c42882c1a7) (N (N Z
 (U 0x29b8abb092822a30210990983c3229081bc8c22ed0a42860f1d033b4a988213b84070cea48260e9c45781142448c1424a0c82901a089) Z)
 (U 0x84ec6a4ec8ec86a22406c4a280f0c8a6420c73093c3229900b1cc22ed086a420c73053b421a900b1cc12cf0864a20c730333c219280b1cc0be02488c1504a0e0260460c8) (N Z
 (U 0xceaca82a68646a0820442130ea8642104d01b43aa1908411a070ce8a642103c42c3b2a190840780fe04510a260861444c0c82909208a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLRLR : E19B.Tree :=
  N aTLRLRLRL (U 0x8eac626a8e684aa8466acc840422010eca64820251124bb229098093c2530c8a620424b08bcb212898093c1512c86a20424b04cc3a1928809340ad0e62a48024085343a1a88108d212d0e826a4023c82c339a89200901250ce8a620423448c33a18a9008f10b0eca8620423628bc329a08108d893e02605408c118381c6) aTLRLRLRR

set_option maxRecDepth 100000 in
private def aTLRLRL : E19B.Tree :=
  N aTLRLRLL (U 0x23b19298294223399a2bab0a319090084bb29920804344930ea86240109114c3aa188104244330c8a6240105094c32298810414232d086a240105054b421a8810414130eca6482010c92343aa1890042244d0ea8620410890bc3229890041224f0c8a620410488bb421a890041214ed086a20410484c33a1a89003c9150ce86a2040f244c3b22989003c8a50ec8a62040f228f80580d00e00e245) aTLRLRLR

set_option maxRecDepth 100000 in
private def aTLRLRRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xc842666aa6a0828044210ec86a4210630643392a081c18412d0ea42861061037811824888a1451130428d02a08606b) Z)
 (U 0x4c2eaec4accaa68608082644212eca48620cc1064bb298a1032fc0d30ca64802ba302cc32a189032dc06f0ca86402b9888b43aa18902ff2070cea68240c9641c3b2a19082b200fe0460921504a0c424834108) Z)
 (U 0x2b23a3391b2a39b2a081a81891084c32a188122c44330c862a0478502cc3298920227c06f0c64a280896853439a28811d1a12d0e6a42808b281cb3aa18812261430ce86a2046f644cbb29218815881b0eca8624066205f810c248430d028864147) (N Z
 (U 0x192b9b2199182b200a910a0844ba290983bfc2512ea68240f0b05343a99020ba8a06f0ca84260e4009f8110a508a1444c0e02301a089) Z))
 (U 0x2a6c84a8c246caa8c648a06242012cea6042855d10cb39a90209574252ec64a82055b064b39228819564132ce842a6055903433a9810a1572430ce6a408255c8943b192a08156a190ce48a20655884c33a10a9815620d0eca684205502678052130380861502a167) (N (N Z
 (U 0x31aa1b20b222a998092910804bc09812a38b406d0e6240a8e2c81cb3a992083841490ec6a8420e102c78114228489143088c1901a089) Z)
 (U 0xa82c64a68e4cac082a048664212ec8a6402afb08cbb212980a9cc132ec846a02aef02cbb2a19082b7c06f0ca86402af488b43a99200abaa0ad0ea86420abe81c33aa11882aa907e025052130308a81901c108) (N Z
 (U 0xcae824cac8a80862664421e026086150490c22c04c0a81600a) Z)))
 (U 0xae42c6286e8ce4ca66a20c4804a2810eca684203711443b1a92080dbc292ec8a4260361094bb2298810d4c230ec86a24036d054c321a9008dac12f0c824a60369034bb2990208d0406f0c86a240366853c321a9008cc212f0c824a6036483343aa10980cf2070ce8a426032a4943b2298810c79230cea8406230c41c3b2291880a202d0ec8a624027209c3b29a1080a4017e0260460c42c04a246) (N (N (N Z
 (U 0x30139232ab1b22b8991a8a01084c329a1083664192eca68240d89054c329a108361c132eca62840d7d034c32a118835bc0af0ca86420d5a88bc329a108361218f0ca68420d9684bc32a118834da0b0eca86420ca40743b2a190832601be0460911484c0d02a086168) Z)
 (U 0x3129b83429b91ba28a130a299008433a9a09027dc450eca864029f110b439aa09027dc24f0c8a64029f108c3b192a0827e4190ec86a4029ef04bc32a118827a40cf0ca846029b102c3b2a190826a406d0e6a842090681c33a9a1082419070eca8642091c22c3b2a19081de846f0c8a642077a09c3b21a9081e001b0eca8642073803f80922305412838094207) (N Z
 (U 0xcea2ac2ca68a6846082044212ec8a2406fb108bcb091aa03ebc0cf2c48a260fad01bc32992083d804d0ec6a8402f5e0cf81142428a124460e02508a0a9) Z))
 (U 0x42130b92a338821aa3199188290843b2a19081dc4612eca8640276710c3b192a081dbc192ec84a26075b054bb21a9009d34130ce842a6076d034bb2192809dac0aed0842a6072a83343a192809b5a0b0ec86a40269424c3b29218817d01d0eca486205ae06f80941484c0c42a026187) (N (N Z
 (U 0x2a1bb1aa228312a0090999084bb29018a3b1c4330c60a824ec504c3b2289813a5a22f0c62a804ebc84f810a2445410a3809821834089) Z)
 (U 0x2b13b03a212b28a19a9a1081084bb21a90830ec1930c86a402b7704cc329a10830c40d30ca86420c0902c3b22989030d224f0c8a6402bd888bc32a118830b20cf0ca84602bde82cbb21a9082a601be0460941484c0a825046128) (N Z
 (U 0xc42ac46aca080688426421e04490c24486150488e02182c00a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLRRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x3a31b13aa29b20b120029899084bc11a80a33fc132d02640a8be901b4399288233fa12f0c624a08be882c3b2a099028a00fe044889142460a2250700a8) Z)
 (U 0x23c0b083b1311aa99aa0b19102084bb2a1890265c452cea8640299310cc32a1188255c0d30ea8642095501c33a29881262a22f0c6a824097085433a1a88125aa12d0e8a642094481c3b2a189024b8952eca8642085611c3b2a19081c401d0eca8642070605f810c248541243808a187) (N Z
 (U 0x20b9118b2982b22818a191084c3291a083b8c0d0ce8a6402f5448f810c2508a144460e02184a049) Z))
 (U 0x12a43b3a3093a2b282119828990843b2990a0197444f0ca6240865d10cc3292188194c192eca4820664d04bcb290a1819340cf0ca408625e68343b2920099799130eca4862063e2678094148380860d02a107) (N (N Z
 (U 0x2b20a0a989b20320192919084bb2a0901b9c4232eca24806e3902bc32a1081b9da22f0ca48206e7484f8114248509302a0861901c089) Z)
 (U 0xae284cc24aae80ca68064264210eca68420b9914343a990a02e5c450ec6a4820b950a3c31892a02e4c0d0ec824a06b8302b3c11882a2e4406cf04620a8b1e81c3b29920829480fe026086148450c229032108) (N Z
 (U 0xa6d0e8a60aa204824664210ce6a48210230a433a29081c084230ec64a8030230643b212898408415e02488c1604490c340a42284608a) Z)))
 (U 0x6a8c42c42a9230c6e80ec64a0864212eca8640246310cb3a29900918c232ec64a820411064bb21a908116c152ec86a4023df04cb3a19288116c0d2ce864a023df02cbb2a190810bc070eca8640246290c33a29900918a230ec64a8204108643b21a908116a150ec86a4023de84c33a19288116a0d0ce864a023de82c3b2a190810ba070ce8a642041641c3b2a19081058870eca864202fc0743b2a190809181b0eca864202a205c33aa11880a880fe01484c0d02a0642c6) (N (N (N Z
 (U 0x2328b22893ab1b2182991082084c3aa1908378c6130e64a820da50643b192a0834f0990eca28640bae073c30aa1812eb81be04069223054128310a20a8) Z)
 (U 0x21ab01239b3aaa30a9891a01084bb2290982964250ec84a620a6d064bb290a18299c0d2eca64802a6102c3b21298829aa190eca42860a54833c3299200a97a0be02605412832094118320e8) (N Z
 (U 0xca0a8ca86c6a68264284042112ea42860f970333c2a09813e620b30c8a4260fc62943b2a1810bbd826f0ca86420ee003f8110c309821451128320920a9) Z))
 (U 0x2339229b32a11bab2980a00919084c3212988205c1930c6a82046cd04c4b22898120840b12c8a206482301bc3229098206224f0c8a26047fc82bc3228819200a072ce84a6207964643b2a10819fa0c30ec8a640264c06f8118250488a82504c147) (N (N Z
 (U 0x86ca84a46ca0c88046226420d30a20648eef10c3490298a3b7412d0e4a2608eb688f810a24486160428d021834069) Z)
 (U 0xa4c64c68ae8c0aa284082642612d046a280c5b054bc228918300c06d0ea86420ba290b43a299082fc2230cea82460b2641c33aa0918296847e0460831484c0d02901a0c8) (N Z
 (U 0x3a232b1998a118aa9201084c3a2990840fc07e04490c2428a160450d02908a02a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLRRL : E19B.Tree :=
  N aTLRLRRLL (U 0x23b29020ac028bb11c3182a0ba1991083c329920808bc4930ca8642021d114c32a19008874430ec6a842022f0c44b22918808742512c8a460221d08cc3192a0808741530c64a80221d04c4b11a28808740d12c468a0221d02cc32a1908077c06d0e6a48201fc893439a920087f222d0e486a201fc83343921a8087f20ad0e6a48201d281c33a9a10807f1450cea684021fc50c33a1298807f1150ce84a6021fc44c33a9a1080749070eca864201ca21bc329920806d04cf0ca648021b412c3b2a19080520470ec6a84201b40d43b1aa10086d032f0c8a462014809c3b192a08052016f0c468a2014803f8094128380983c5) aTLRLRRLR

set_option maxRecDepth 100000 in
private def aTLRLRRRL : E19B.Tree :=
 (N (N (N (N Z
 (U 0x2a3189121b20aba302809199084bb2291883284292ec8a6204c8308cbb21a881337c132eca62840cd9034bb299200b21c0b2eca84062cd101bc321a900b37212f0ca64820cd4833c3299200acc20af0ca84062ccc81c33aa18903329070eca86420a000ac3b2a19082aa00fe026052130308a4260541a8) Z)
 (U 0x8ec4a22c4eaca66ca846860204210eca6482091b1243b2a1009a43c430ec8a642090d0c43b2a10982464252ec8a620491708cbb20a91823dc152ec84a6028e304c3b28921824040d2ec846a028ed02c3b2a1098245224f0ca8642091288bc3290a1823f20cf0ca648208e682c3b29a1082359130eca6482087412c3b2a189021c0350eca864206980cf80941444a0e026086227) (N Z
 (U 0x2329aba332a09188131a90a04bc29a1083c6c12f30a64820f1b02f81112488c1504a0e026026049) Z))
 (U 0x229039a3931232b228aba099810843b2990a0170c450ec6a82405c10c43b21298816fc192ec86a0245bd04c3b128a1816ec0cf0c84a6205b8863c321a80916da12f0c4a28605b48378098114340a812826107) (N (N Z
 (U 0x21baa28b312982a011a189084bb29a090396c152ec6a2840e59034c32a1098395c070cea84260e5041f811824452130290981482a089) Z)
 (U 0x139ab8ab29b12a23018210990844b2298902c642530ca42860a75034c3299200ac340ad0e8a6240aee894bb299200ac008be04509212838094118320a8) (N Z
 (U 0x201332aa22898aa181190844b299200bfec0be04509223058118310a20b01602a) Z)))
 (U 0x68eae4d0c6a84ace6c86a02402842130e84a620405064c3a1a8900d841530e86a2043fd04cc3a9a0900eac06d0e8a46204048a343a298900d8224d0e8a62043fc88b43aa18900eaa070cea6428038e51433aa18900d1106f0c8a62043c228cc321a8810f08930eca864202c609cbb29a1080b1817e0460941302304a1c6) (N (N (N Z
 (U 0x12b8ab2892ab019b221a108108433a9218836e418f0ca48260ddd053c3292009b6bc12cf0a20864dcb03433aa118834d9290cea82640bfc0b43b28a19032d81de046092230541063108a0e8) Z)
 (U 0x28e6aca8c2ce86264a068442012eca86240a2b054b3aa188128d4132eca82640a35034b3aa098128ac0af0ca86240a1a85433aa188128c2130eca82640a30833b42a0981286a0b0cea82604a0042c3b2a1890280095e026051130308a816026148) (N Z
 (U 0x40a8408e66cc62a62a80442130c8a6402fa508c4b21a900be941312c864a20fcd02b43a9a1083e02070cea86420f8041c3b2a19083ab026f0ca68420eac05f81112508a160460c22c08c0e9) Z))
 (U 0x2329b892b38c1b32aa021809910843b2992081f0c492eca8640279910cbb2298901eec252ec86a2407c1054bb2192881ec40d2ec486a027a502cbb2a19081e2c070ec86a240752853c32992081ca20cf0c468a026c882b43aa19081bca070cea6842069841c3b29920098c84b0eca864205ae03f80981504a0c4260321c7) (N (N Z
 (U 0xca48840ca8866a662a0244212f08a6042efd08cc311a8a03bec14ed0a86204e9e50f81122448c124460e02480e069) Z)
 (U 0x8ca6e4ae86a46a40c806242280f0c8a6240c63093b42298813194230ec86a420c630633c21a8093194130cea86402c4b02b43a9a010b12c06d0ea68042b4e81c33aa1900ad390af0ca86240ad609c3b29a1082b581be02508a160450c22c04c148) (N Z
 (U 0xce4aca62866a60288404212ec20a46903504cb3881a2940d40de04608520a51122460d02a08604a) Z))))

set_option maxRecDepth 100000 in
private def aTLRLRRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xc0ae0a8ccaa664e682684204212ec84a260d73054bb120a9835c40d2ec486a02d2102cc32990a034ec06f0ca86042d2c90bc3229908356222f0ca64280d4881c33aa190834490b0eca86420b3412c3b2299082c980fe046086150490c42a092148) Z)
 (U 0x62ce8aacce86a4ac4408648602210eca648209d3123c32918a0274c450ec6a84209bb0c3c31a89202744250ec8a42069c908c3b18aa10274418f0c84a0269c904bb4210289a6740acf08042a699d01b43a89821239a070cea628048e642c3b1aa1082450b10eca862046d40cbc32a10981b10270eca486206c406f8094228581143088c1e7) (N Z
 (U 0x22b18b2a29b201281219890844b2289903b8c0d2eca84602f6b02bb4a29810bdbc06cf08a6042f5e81c3b21a90838781d0eca86420e7a03f81142488c1444a0a4248620c9) Z))
 (U 0x86ac4eca8486e08c2c86a204642130ca4862065b064bb2920981a041530ca6820464f04c4b29920099fc0b30ca6408268301bc329920097c20ad0ea640825f881c33a9209817d9150cea680245e844c33a99020998106f0ca6480264222c3b29a10816501b0eca6824059e05f8094148310b01882c1a7) (N (N Z
 (U 0x6c2aca46c4e8ac804286642130ea64820e5903343a99208396a0d0ec86a402e6a24f811423058118310a812826069) Z)
 (U 0x3a3092b10b20321aa198a8110843b2992082ffc48ed0a64028bfd10c33a290982fec24f0c84a260bf9053c32092982fdc0d0ec468a02bf502c3b299200aaf84be02508a144460e0218320e8) (N Z
 (U 0xa86acaa8c806042842462130ea8460300302c33a12898402915e04450c26086148488d02182c04a) Z)))
 (U 0x106cae886ce6a86ca4a4c46824020210cea648024fd1243b2990a013b4450cea624084df10c3b1aa10813f4310ec6a42804df094339a890213b4230ec64a8204fb06433a1288193e4130ec482a604f9034bb29882113dc070ec64a8204f486433a1288193ca130ec482a604f283343aa190813c2070cea6240847250c3b1a90a011c8a50eca6482044413433aa19080c40470ce6a84024440cc3b2291808c4027e02604a1143408a286) (N (N (N Z
 (U 0xac62ceec6e8868a2a48460042130ca86420deb094b3a29900b7d422f2ca68240df50544baa1908370c06d0ea68420d8a81c33aa1900b5d10b0eca84620d902343b2a19083190270eca68420c620743b2a190830a00fe0448942285113038092148) Z)
 (U 0x22b9b29321ab2293089a0190843b2990a02b44450ec8a4206acf08c3b11a8a02b34150ec6240a8a7901b4391a8a0297a15e0242541242c08c1a01a0a8) (N Z
 (U 0xeaa8caa8c684c646824002212f0a28064fbd01b43aa09813ef20b2ce8a4260fba4943b2129883ee8990eca86420efc03f81144289821452112310a20a9) Z))
 (U 0x2b23b2293b2920191a98b180a1084c32920819c341312ca4280677702c4b2908219d9c06f0ca8462081a8a3c32a10819bb222f2ca4280683082bcb290821a122070cea864206d24c433aa11881e692930ca482067ec24c3b2a1881177032f0ca8260465c0af8118250508c82901c187) (N (N Z
 (U 0x29a132931b2a009809922908433aa19083cbc192cea82640f2d033cb2a09813ca40b2eca82064ef701b43aa09813a420b0eca86420e3a03f8118250891424a0c8250320c9) Z)
 (U 0xa64e8c6a8ac4ac80280246642130c86a420ca1064c321a8092d0c1330ca86402c9302cc329a010b1fc06f0c8a6240ca0893c32298812d0a22f0ca86402c7e82bc329a010b24a070eca86402b2842cbb29a010aca1070eca86240b0609cbb29a1082c181be046094130308a82504c188) (N Z
 (U 0xac82846a808646a2420130ea4826105701f811841892224509302488c1502a02b) Z))))

set_option maxRecDepth 100000 in
private def aTLRLRRR : E19B.Tree :=
  N aTLRLRRRL (U 0x108ac6e048aecc84a868ea26426402130ca862042a910cc32291880a542930c8a426028d094c322988109ec232eca486202a7064c321a8810a6c12f0ca862042a890bc32291880a5228f0c8a426028c893c322988109ea230eca486202a6863c321a8810a6a130eca486202a246433a9a1008a6113e0160320b01500e1c6) aTLRLRRRR

set_option maxRecDepth 100000 in
private def aTLRLRR : E19B.Tree :=
  N aTLRLRRL (U 0x2ba118c20bab9221bb1b2182932810884b3aa11880614492ec8a64201810c4b3a2891805e4252ce8a240617908cc3aa190805fc1912ca682401710544b29a08105c4132d0a8264016f034b42a098105bc0ad0ea8642014886343a9a090056a14d0ea6820415a84b3c2a0990059a0ccf0a8260416682c33a289180589250ce8a240616248c33aa099005610d0cea8260415842bc329a09004d094f0ca6820413424c3b2298900400350ec8a62041000cc3b2a190803f01d0eca864020fc06f80981502a046305) aTLRLRRR

set_option maxRecDepth 100000 in
private def aTLRLR : E19B.Tree :=
  N aTLRLRL (U 0x1aba0c21b0abab1a2193b13b09a02910084bb29920802bc492eca642800af114c32a108182b44330c8a64200ab0c4c322918802a42930c8a42600a9094c32290818274232ec84a6200a7064bb212898029c1530ca682040a504cc3298a01028c0b30ca620840a301c3b29920802ba490eca642800ae913c32a108182b242f0c8a64200aa8c3c322918802a228f0c8a42600a8893c32290818272230ec84a6200a68643b212898029a14f0ca682040a484bc3298a01028a0af0ca620840a281c3b2129880281190ec84a2600a04543b29a0810261130cea4682009e42c33a918a00279070eca8620409628c3b29920802184b0eca6428008611c3b2a19080210390eca862400840d43b2a18810190330eca846200620ac3b2a10980188270eca4862006a06c3b29209801a817e01603408c4e4) aTLRLRR

set_option maxRecDepth 100000 in
private def aTLRL : E19B.Tree :=
  N aTLRLL (U 0x8e2d06ac8070f008682a4ce4a806ace2442130ea8642003f124c3aa189000fc4530ea8620403f10cc3aa190800f43130ea8642003b0a4c3aa189000ec2530ea8620403b08cbc29a10800ec192f0a6824003b054bc29a08100ec1330ea86420039034c3aa190080e40b30ea8604203901b43aa190800fa48d0ea8624003e91343aa188100fa42d0ea8642003c8c343aa190800ea28d0ea8624003a89343aa188100ea22cf0a6842003a8633c29a09000ea14cf0a6820403a84b43aa190800e20cd0ea8640203882b43aa181080e2070cea6842003446433a9a09000d1150cea6820403444c33a9a10800c90d0cea6840203242c33a9a01080c9070eca864200342a43b2a189000d0a50eca8620403428c3b2a190800c88d0eca8640203222c3b2a181080c8870eca8642002c1343b2a190080b04b0eca8604202c11c3b2a190800a8390eca8624002a0d43b2a188100a8330eca864200240b43b2a190080902b0eca8604202409c33a9a10800901d0cea6840202406c33a9a0108090170eca8642002203f80580d0663) aTLRLR

set_option maxRecDepth 100000 in
private def aTLRRLLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x2c2a8a08604a8624642130ea8642105b01f81124309122858112340a42281c02b) Z)
 (U 0x3ab138a32a3ab29a01821189084bb21289832d4152eca42860bf7034c3121a80b2bc0af0c486a02b9a82c3b299200ac404be0460911504a098218320a8) Z)
 (U 0xc6b0ac4ea8648cc6402a8086242130e86a42077504cc3aa19081c440b30e8a624076301bc32a189021aa44d0ea8642079a90b43aa1908213a0ad0e8a624083881c33a298901ba1232ce68a24082e44c33a2989020e9070eca864207f022c3b2a18901a00470ec8a64206120af8118230520d02901c1a7) (N Z
 (U 0xc8a2ac8cc406a680462a48212eca84206f2108b43a9a0903cb41512ea84260f0f01f81122428c150490e02301a069) Z))
 (U 0x8caece848a4c8ca626864ea064022130c84a602517064c3a9a09014fc1530ca428604c7034c3298a01125c0b12ea8406250d01b43a29098134224f0c8a42064ea88b43a1a810945a14d0ea8406249681c33a291881281290ce8a42604ca494b3a98a1013710d0eca8460247c22c3b2a09900ee02d0ec8a64023420abc32298108eb8270eca684204000743b2a19080d280fe046092112310b0246) (N (N Z
 (U 0x4a6c8ca68a64a8802426420130c8a2640e1108cc3190aa038340cf0c8a6240e1888bc321a890381a130eca68240e0844f8114248490e02508a118380a9) Z)
 (U 0xeac80a86c86a8a2ec62044642130c8a6204ae108b43a298812b4a22f0c86a240aba85433a9a0812a8943e045092124380920e00e088) (N Z
 (U 0xca8e42a42ca802646642010ec486a02fed02bc311a028bfb406d0ea64280fe681c3b2192883f990be026086150490c22a0941303208a) Z)))
 (U 0x3ab21c29b8a2939ba10312328118884c32a18900bc4452d0a826042f110b4c2921880bb41912ea684022d704c3ca992080b5c0d30ea864202c901b43a921880baa18d0ea684022b484b3c2992080ad20cd0ea864202b281bb42992080a290d0cea8460227841bc329a1008a28930eca8642027821c3b2a1908099047e0260540c80d02a1e6) (N (N (N Z
 (U 0x2813812b3238a9b2991a2009084bb2a18903634452eca86402d8b10cbb291a0835740d2eca48602d2702bc3229908360222f0c68a240d66853c31a2900b4aa130eca68420d1642c3b2299082d202be043092150490e026086128) Z)
 (U 0x3a93240ba8a91b180b1a29920108343a98920279c450eca864209e510c339a8a10279c28f0c8a62409e508c33a12988278c18d0e48a2609e30543b2a190826bc130cea8462099f02b43a29098267c06d0e8a42608ea81c33aa118823a90b0eca8642091424b43aa10981d48470ce8a46207520ac3b2a19081ca81af0c8a624072a05f8092230541243808c207) (N Z
 (U 0x32a18b209a32a1800a9119083cb29a0813db4132eca62840f6d033c32a08193cac06d0e84a206f6284c33a10a983d890d0eca86420e2e09f81182448a1424c094228580c9) Z))
 (U 0xa2e86cca26ea8c6ca808404246210eca648206b1124339a92009abc292ec8a42606ad094b3a290819aac230ec64a8206a90643b2128981a9c150ce84a2066a504c3b192a081a8a190ec84a2606a085433a128819a7a130ce6a420869648f8098150430b022846167) (N (N Z
 (U 0xca6860c44aa882420a8664210ec6a8420e842c78118250491183088c0a816029) Z)
 (U 0x329b98aaa3231a31112018a884bb29218830341930ca68240c17054bb29a081304c132eca42860b6f033c329a0903042150eca68204ba684cbb2921882a681de0460921444c0d0228260e8) (N Z
 (U 0x2cc2a8a6a06a0846824420cf0a6480301282bc32921883fe01be04490c26085150430c22a02604a) Z))))

set_option maxRecDepth 100000 in
private def aTLRRLLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xc48e84a68ce6a0ac82062464212d0a68402cf904cbb298a1033dc0d2d0a64802b9f02cb42a189033d406ed08a6204b9888bb429a08133ca12cf0a86240cea81c3b2a118833888d0cea84602a120ac3b2a19082b100fe046092124460c22c054148) Z)
 (U 0x104ceb0ecc4a86604c6a82680242130ca48620903064c329209824cc1530ca684028f904c4b28921824440d30ca2648090f01bc32a1188240a28f0ca84260932893c32a1900a3e222f2ca42860910833c3298920243a070eca8426091a4943b2a1900a3e9232eca4826091a454bb29a100a3e9130eca6428093041bc32a11881fd02d0eca864207ec09cc32921881fd01d2eca684207ec05f8118250520c42c08a267) (N Z
 (U 0xa6c8eca68aa46c00284264212eca82460f51094bb290a01bd140b2eca40286eb901bc3290a01baa20b0cea28460f4245781142445212238092230380a9) Z))
 (U 0xd08a2eaec8e8acc08a64660424210eca64280615114c32a18811774432ec8a46206130a4c329920098240b30ca8406260101b43a9920818120ad0ea840625ac81c3b22918817d9290cea846025ec42c33aa10189799070eca8426059411f8098150320a40c81c167) (N (N Z
 (U 0x2a313029a29a0b289a1181084c322990839742330ca48620e59067811122852130380941480e049) Z)
 (U 0x4a286ec642c48280c60aa864210eca86420b1710c33a299082c5c230ec64a820b1704c339922882c5c0be020652130340a81901c088) (N Z
 (U 0x291b292a280b020a11990843b292098401c15e04609121854122320a42480e02a) Z)))
 (U 0x30cae4a82e4cb08cca86402606842130ca8624040f114c32a19008fdc4330c8a640240708c4b21a908104c1912c86a24040b0544b29a1008f941330ca8460240502cc32a19080ff406d0ea6842041086343a9a108102214d0ea6840238484b43aa11808faa0ad0ea864203e881c33a299008ce9230cea8460233842c33aa19080c81070eca864203a221c3b2a19080a58470eca864202ea06c3b2a19080a5017e0260540c82c02c286) (N (N (N Z
 (U 0x28b3b28b32a21a92102180918843b229188379428ed2a86204de308cc3aa1180b7340b30ea84260dcf01b3c29a08134d212ed0a86204d9644c33aa118833102aed0a86420baa06c33aa18902e9817e0450922245810c308b0128) Z)
 (U 0xec2a4e4ca20ac0a4268886421e0218490c21a0540c80e008) (N Z
 (U 0x13281323a9ab119a0a009084bb2a18903f5c252eca68240fa7053cb29a0813eec12f0ca84602f7a82c3b2921883df90d0eca86420ed60b781122448c150488e0260860c9) Z))
 (U 0x8caeaec8c80a8c866246260442a130ea6284072d034c3a992081c6c0af0ca864207c890b43a920981d6a14d0ea6842074c84c339aa1081f41310cea684206bc44cb3a992081b310b2eca6482063812f8114228510e026026127) (N (N Z
 (U 0xeac88c0ac886646642024a2130c6a4280ef5093b4a298813b7c22ed0a86204ec650f81122448c128450e02480e069) Z)
 (U 0x29b132128b9a22aa03009991084b3a128983144152ce842a60c2b034c30a1a812f240ad0ea64820c109243b299200ab784be0460819504a0c4260320a8) (N Z
 (U 0xa2c448c6c86a68a00424212eca8642103d0643b2a18904134150ce8a264104d034bb2a1098410406d0e8a642105081c3b2a190840a01de04609223051128448d02908a0ca) Z))))

set_option maxRecDepth 100000 in
private def aTLRRLLL : E19B.Tree :=
  N aTLRRLLLL (U 0x2bb21922b432139932422999382808883c32990a006dc44ed0a462081b710c3b1a920806dc28cf04a60281b708c33992a0086dc18d0e46a0821b70543b190aa005ac0d0ce624a0816b02b4389902a05ac06cf04a60281a288b4391a820868a14d0e2640a812e81bb42918820689430ce64a8021a24643398928204b90af0ca642801a23143b1a92080688a90ec642a8012e23343aa18108478470ce8a640211e0ac3b21a90804781d0eca864200d003f8092124248702c5) aTLRRLLLR

set_option maxRecDepth 100000 in
private def aTLRRLLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x13100b2199a2aa009108781114309222254128418e02508a00b) Z)
 (U 0x30c3a31a89a2b1a812018a11084c32a19083304192eca86240cc7054c3aa188131d41330ea84602cbb02cbc2a1018b31406d0ea84602bc282b3c2a1018afca070cea84062c8241c3b2a19083280990eca86420a9206c3b2a18902af017e0460941484c0c42882c168) Z)
 (U 0x8a4e6c6a48aecace8806402624210eca864208650c433aa1098231c252eca8420681d08c3b292188231c192cea4802681d04cbb290a01a2940b2cea240868a501b43aa19081dca30cf0a842608bc89343a9218822f2190cea2608487441c3b298a0121d08b0eca862045760cc33aa109817e0270eca486205f806f80909504a0e02504c1e7) (N Z
 (U 0xc6a448ac6aca4060862284212f08a6204ee508b43a920983b12070eca86420e7c09f81032508a1444c0e02484a069) Z))
 (U 0x22b19a2b29a12a11a1b2901088804c3a9a10815941930e4a820657904c4ba90a1815e40cd0ea6042857e90b4ba9021895ea0d0ce6a408257e494b392a00995e9130eca8642056c2678118230520861502a107) (N (N Z
 (U 0x8e4a2c8ca448c6a062a8642130ca86420e370c78098150308a42604c0a816029) Z)
 (U 0x2a13aa303212bb0a9a081199084c32898122b04070ce8a4206b0c48cbb29900a2bf887e046090914320b00b01a068) (N Z
 (U 0x2b10a3aa22b182299909084b3aa1180bfe40be04609223051118340a20b01602a) Z)))
 (U 0x2ac4e8ae6c8c2446ca608ea204682130ca8624037f114c32a18810dfc432ec8a642039b0a44b21a9080e641912c86a24038d0544b21a8810e341330ca86420361034c32a19008d840ad0ea68420394863c321a8900e1214f0c86a20438484b43aa19080cda0cd0ea8640233682c3b2299080e59290cea8642032a43433aa19008ca90af0ca68420294073c329a1008a501be0260540c82c026246) (N (N (N Z
 (U 0x8caeca8cc864a660286024a4210ec84a620dc50643b1a0a9036f40d2eca64820da302cc32a189036d406d0ea68240d2081c33a29881356122f0ca86240b9e11c3b2a19082e480fe0460942285211429092108) Z)
 (U 0x190aa40841bbb300aa1932a190843b2a190827ec450eca864029fb10bc322990827ec24f0c8a64029fb08bb421a90827ec14ed086a4029fb04b3c21928827ec0ccf0864a029fb02c3b2a190826d406d0e6a842093481c33a9a10824d1070eca8642093421c3b2a19081f4846f0c8a64207d209bb421a9081f4816cf0864a207d203f80922305412838098207) (N Z
 (U 0xe08cca08624668a6a80244212ec64a820fb7064bb21a900be54132ec684a20f9503781182488c114428d02a086069) Z))
 (U 0xce84e0caac84ac862686a604224130c84a60271b064c32920981e8c14d0e8a426078e893c32290819aa222d0e84a06279485433aa11881bf9290cea8426074e4978118248448c42c00e0e7) (N (N Z
 (U 0x9baa09b2a029b20210919084bb2a10983b4c252eca24860e91034c32900a1ba7c070eca84260ed68943b292081bad212f0ca42086ec681f81142485112238094228380c9) Z)
 (U 0x2b119a329a1183b1a8821090a04bb212818b134152cea62840b91034b3a89a012ef40af0c8a4026b5e88b43a12818b0f215e046092124448d0218380a8) (N Z
 (U 0xa8c44c82a0a8028646642130ca8642100301b43aa1908409a070ec864a0302842c3b2a19083ff80fe04489821854124308a82503208a) Z))))

set_option maxRecDepth 100000 in
private def aTLRRLLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x21bb22b88bb1a8221a809191084b4229881315c2330ea68402d0904cbc2a1018b3c406d0ea68402d0484b43a99200ae3a0b2cea84260cda41c3b2a099033608d0ec8a4620a3a0ac3b2a19082b900fe044889160460c22c054128) Z)
 (U 0x2893ab213892019b39a329a090084c329a10826c4192ec6a8240987054c329a100a6bc132eca8264099b034c3229890255406d0ea8640296290bc329a108260a18d0ea6840296e84c33a299082381070eca8642079011c3b2a190820e01d0ec8a642074e05f8118224521303408a187) (N Z
 (U 0xa8ce4664caac8800246264212ec8a4260f43094b3a28901bd0c232ec86a204f5d04cb3a18a903d740d2cea42086f3f01c3b21a8813d6a130ce862a40f5a83433a90821baca070eca86420e0209f80981424a114310b022858129) Z))
 (U 0x33a91a3282a3aa318b2918a019084c3a9a1081874192f0a862405bf05343a29188188a290cea862405c84543b2a10819970c32eca6842066e2678118250520a40c80e0c7) (N (N Z
 (U 0x1b2a3299230230a8920199084b3a2988139242330c86a402e7b04f811223058118308a41500e049) Z)
 (U 0x1bab0b22b21a2b2809821191084c31892a02dfc0d2ce824a06b5902cb389902a2f2406d0ea64280bd09133c120829aeca070ec6a4820b502a43b2a19082ae00fe046086148490c2250320e8) (N Z
 (U 0xc4a66884caa808422664212eca8642101f063cb229890407c15e04609422851130320a42480e04a) Z)))
 (U 0x28c4aeeac28a4cce662a8468600420f0ca64820487124bb2a1908120c452eca8640248310c3b1aa108121c30f2c8a4620483093cb229180920c232ec64a820483054bb192a00920c12f2c468a20483033cb11a280920c0af0c8a4620472893c322918091ca22f0c468a20472833c311a28091ca0b0eca864204725143b2a190091c9430ec64a8204724543b192a0091c912f0ca6482041a133c329920090684b0ec6a842041a0d43b1aa100906833e02504a0e0260862c6) (N (N (N Z
 (U 0xc8060c6e8642a44c8a4a68022130c6a8240df70c4c3229908373c2330ea86240def01b43a92180b55a0b0cea84602d5442c3b2990a03630c50eca86240b8611c3b2a19082df80fe044894224581142a092108) Z)
 (U 0xc4e6ec84806ca82a8a2064462130ca68420a99064c3aa11882a040cf0c8a6240a68893c32298812a4a22d0ea84620a7483433aa118829710de046094130310a8128160c8) (N Z
 (U 0x8b02ab2322192a190190884c3a9a100be4c0b0ce8a4062fb24978111430942285091838086049) Z))
 (U 0x4c2ea86ca4828608ceaa4062642130ca48260841054c329a108201c1330ea6284083f034c3a9920820540ad0e862a407b083343a192809b920b0cea864206ea50cbb29a1081f80930eca6482067412f8118250460c42a026127) (N (N Z
 (U 0x8a4eacc28ca0a6802866442130ca84620f2308c4b2992083bdc0b12ea62480f0701b43a989203aa2070cea68240eb444f81142488c1444a0c22901c0a9) Z)
 (U 0x29b39b22b222832889021190984bb2a1881317c2330ea68402c0b02cc3a9a010b09406f0ca86024c7488bc329a0902f3a14d0ea68042ba281c33a9a100ace10be0450921444c0e02482c0e8) (N Z
 (U 0x3232a0199b291a8a0091084c3a29890413c072ec68a24104c4543b2a1908405017e0461062448c1424a0d02908a06a) Z))))

set_option maxRecDepth 100000 in
private def aTLRRLLR : E19B.Tree :=
  N aTLRRLLRL (U 0x6e2c8a46ca28a8c48aac84660242012eca64082237114bb29810a08dc432ec6a82402370c4bb1a8a0108dc292ec20a64823504cbb081aa108d40d0eca640822369143b29810a08da430ec6a82402368c43b1a8a0108da290ec20a64823484c3b081aa108d20d0ce20a64823244c33881aa108c90de01602508a160261c6) aTLRRLLRR

set_option maxRecDepth 100000 in
private def aTLRRLL : E19B.Tree :=
  N aTLRRLLL (U 0xc2a90eb02e8c8ec42aeac8a46600642130e8a42600e1094c3a2890183842330e86a2040e504cc3a18a9003940d30ea420860dd01b43a29098038224d0e8a24060e088b43a1a881039212d0e862a400e483343a908218372070ce8a42600e049433a289018381230ce86a2040e444c33a18a9003910d0cea420860dc41c3b21a8810388930ec862a400e22343b2908218368870eca864200d809f803805412838265) aTLRRLLR

set_option maxRecDepth 100000 in
private def aTLRRLRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x33aa092b002a1899190843b190a28417c0ced0642a0905f02b43990822c17c070eca8642105203f8090a248614848914310a82487008b) Z)
 (U 0x2ae628c44c8608c68a04a624212d0a46028cb710cc321289832f414f0c486a02b9082c3b299200ac484be042891160460d021832088) Z)
 (U 0x392a308a12a3a323b1829019890843b2a1081a294430ec6a48208a30a43b192a082184190ce64a2808a10543b1a2881204c130ec862a0481102cb39a8821227c06d0e64a82070e8633c212898223a150ce6a208486e41c3b21a90095781b0ec8a62405f205f80889484c0d023064187) (N Z
 (U 0x2a092920b2032aa0189991084c3aa19083cdc610eca86420e8018f8104a508a1444c0c82900e049) Z))
 (U 0xba809842b9b29a32123290ba190084c329218814bc1930ea68240549054c3a9a108148c1330ea4862053b034c3a9a10812dc0b30ea6824053901bc32a118814ba28d0ea8624054889343aa1908148a22d0ea8462053a83343aa190812da0ad0ea8624053881c33aa189014b9250cea8624050848cb3a9a09014b9152cea6824050844c33aa189012e1070eca8642048a22c3b2a190810382d0eca8642037e0ac3b2a18900fd8272eca6842040e074bb29a1080df81b2eca682403f605c3b2a19080e480fe046094148310b0326) (N (N Z
 (U 0xa28e28caac8a24606684420130c6a8402e2904cc329920838a40d30ea86420e2701b43aa18903872070cea86420e0641f811821852130308a41502a0a9) Z)
 (U 0x202b19313ab1a320aa098111884bb2298902bdc252eca48620a99064b3a98a102a2c0d2eca64802ae502c3b2298902bd224ed0a62840a54833c3299200aada0be025052130310a8188160e8) (N Z
 (U 0xa8c4a48c8a280626464200d0ea86042fec81c33a9a100bfb10be044298218541242a0941303204a) Z)))
 (U 0xac486e86cb04ecc66ea20a480422812eca6842033b144bb1a92080ce4292ce8a4260337094bb2298810cd4232ce84a260333054bb21a8810cc4132ec824a6032f034b3a990208cb4070eca6842033a9443b1a92080ce2290ce8a42603368943b2298810cd2230ce84a2603328543b21a8810cc2130ec824a6032e83433a990208cb2070cea8406230841c3b2291880a082d0ce8a624027009c3b29a1080a3817e0160460c42c04a286) (N (N (N Z
 (U 0xa8c4ac284c6c86a64a6008242130c8a0264d87094c322899034cc0d30c8a2604d5702bc32a0811b61a42f0ca86240d56853c32a188134ca132eca82604ce612c3b229890339835e04508a144488e026086108) Z)
 (U 0x2b0c28a323b231982990a9a101084c3a9892027dc4530ea8642098f10cbc2a118825740b2f08a246099b01b43a29890275222f0c6a82409ea85343a2989025ba12d0e8a42609a481cb3aa118823f90b0eca8642091824cbb2a10982160472ce8a46207c00ac3b2a19081cc01b0ec8a624076c05f810c248541243808c1c7) (N Z
 (U 0x2a308aaa332119a9821081083c321a8903e9c150ec86a204fa504bcb291a083e6c0d0eca46802f9902bc32921883e120cf0ca86420e8c0b7811825088944460c82c0860c9) Z))
 (U 0xa8323b298b1b22b1a12912009884bb2a10981d04452eca8640273f10cbb2291881ccc290eca4862073d064bb21a8901cc4152ec86a40272104cbb2992009c7c0b0eca486207388643b21a8901caa14f0ca6840270284bc32992009a8a0b0eca486205d006f80981484c0d023026187) (N (N Z
 (U 0x2930b229232829a0209199084bb29a0903abc152eca82064ea301c3b2290983a82250ec8a6204e9a88c3b2a08193a2a070eca84260e5209f811825051128308b02301a0c9) Z)
 (U 0x624acee286c40a6c6804a24820d0ea62480c371143b2a19083094430ce6a4820c350a43b22990830cc22f0c46a280c31053c3229098307c06d0e8a4260b2081bc32a1098295047e02488c150490e02301a108) (N Z
 (U 0xacc8a8a8a0660684224420d2e62a40900484cb39892a040110de04610624889150488942284604a) Z))))

set_option maxRecDepth 100000 in
private def aTLRRLRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x3213a2908b23329a82009991084c321a900b424132eca82640d07034c3aa1180b1340b30ca84062cef01b43a9a100b3ca12d0ea84602b6a82c33aa18903339070ec8a6420a200ac3b2a19082b700fe0460891484c0c226054128) Z)
 (U 0x8e3080e68286c46cc4aa84a2602130ca68420989064c329a108257c1530ca6840295f04cc32a1188261c0d30ca8460298702bc322990825d224f0c8a640297488bc322918825c20cf0c8a460297082c3b2a190820f01d0eca8640283c06f8118250521302a086167) (N Z
 (U 0x28b222a9a9a023181b1091083439928823cac12d0e64a208f4684c33a990a03d41450ec6a4820f502a7811824889130428d02181c089) Z))
 (U 0x320a93a93a30bb0a982a181219084bb299082190c4330c84a620641064c321289818fc1530c84a20663d04cbb290a1818ec0d0eca6420864290bc3212988190218f0c84a26063e853c321288198f2130eca4286063a8343b290a1817810d0eca4862059807780540c42c08a1a026187) (N (N Z
 (U 0xa8ec62a28c2a0a80464864210ec8a2406e6f08c3b20a901b9a4132ec824a06e5102bc32a1081b9b222f0ca48206e6684f80921424c0d02a0861901c0a9) Z)
 (U 0x2ce42ac88cca8aa806064264212ec84a620b5d064c32892182dc40d2eca64802b6502c3b2290982e32250eca42860b888343b299200ae0a0be046094148450a8218320c8) (N Z
 (U 0x329a31a2a02a009091990843b1a9200c06c290ec624a810030334398a902408213e04509222448918380942284606a) Z)))
 (U 0xeca864ca864f0d06a4c02ea80264212cea84260461114bb2291881184292ec86a4203eb064b39a28900fac152ec86a20445504cbb2a19080f440d2eca8640242d02cb3a2981090b4070cea842604609143b2291881182290ec86a4203ea864339a28900faa150ec86a20445484c3b2a19080f420d0eca8640242c82c33a2981090b2070ce8a604241441c3b2a190090508b0ec86a42023a0743b29a1008a801b0ce6a80422a005c3b2a19080a600fe01484c0d0290622c6) (N (N (N Z
 (U 0xc84ae2e24846a6c8ac62800420f30a62048dd510cbc1a80a1375424d0e46a208d4284c33990aa035090cf0ca82604d0212c3b229890340835e04189122854122380860c8) Z)
 (U 0xae8c484aca88a82a6266440210cea24680a5d1143b1298a0296c250ec64a820a59064b398a128295c06d0e2a6480a5489343891a28294a07e02504a1143808c128320c8) (N Z
 (U 0xca8eacc4626c468684a00220ed046a208fb044cc32918a03e68c530ca68420edc11f8114422922145810c2c08a069) Z))
 (U 0xc0a42aecc2a8c86e6a826680442130c64a820761064c31928a020841530c84a20681f04b43a992081f1a490ce8a420680848cb3a12881a049130ec6a42807e22978118230430d0228460e7) (N (N Z
 (U 0xca42868c46064c806a24a820d0e8a4620f190a4bb2a18813c542312ea84260eef01f81142428c148490e02301a069) Z)
 (U 0x20aba328ba3281891b019128a04bb22990831cc2930c8a6420c5f08cc3aa1908316c0d30ea68420c4f02b3c21a900aea212d0ea68420bba82c3b2299082bc02be0450891484c0e0260460e8) (N Z
 (U 0x2ccaa066468a6a80482421e04510a26085144428c82c08600a) Z))))

set_option maxRecDepth 100000 in
private def aTLRRLRL : E19B.Tree :=
  N aTLRRLRLL (U 0xb2b9a320c21baa1b292901238b118084c32a1908089c4930ca86240227114c32a188107bc432ec8a64202230a4bb229890088c2530c8a620421308bcb21a908088c18f2c86a2402230544b21a881084c1330ca8640220702cc32a1810881c06f0c86a420202863c321a890080a14f0c86a2041d684b43a1a90807c20ad0e86a2401f081c3b2299080809290ec8a62402024943b2298810759230ce8a64201f042c33a2989007c1070eca862041ce30c3b2a190804d84b0eca8624013611c3b22990805702b0ec8a624015c09bc321a90805701af0c86a24015c05f80981502c08c385) aTLRRLRLR

set_option maxRecDepth 100000 in
private def aTLRRLRRL : E19B.Tree :=
 (N (N (N (N Z
 (U 0x231c229b2bb2990092028a19084c3a9a1083184132f0a64820c6102cc3aa1908307406d0ea86420be688b43a9a108330212cf0a64820cc082c33aa11883291070eca86420ca421c3b2a19082ba027e0460911484c0d02a01c128) Z)
 (U 0x23042bb3c2aa318a919a2180910843b299200a394490eca260848e11143b289812238c430ec6a84208e50c43b0a81a1238c250ec2a06488e108c3b192a08237c190ec40a2688dd04c3b010aa1a3740cf0c64a8208da863c310289a236212f0c042a868d88343b290a1821b84d0ec4a820686e0cf8098114428d02a0861c7) (N Z
 (U 0x213b121a9b182a100a9a09084c3a1a900bc941930ea86402f1302bc32a11883b608d0eca68420e4c07781112488c1504a0e024826089) Z))
 (U 0x42a39b1c3ab230922980902a19084c3190aa016640d30c462a0859902cc310982a166406f0c642a80598833c3118a8216620af0c4260a859881c3b190aa016610d0ec462a0859842c3b10982a1661070eca8642058603f80308a42606815032147) (N (N Z
 (U 0xae6c842ca886ca608a644220cf068a240e4f053c321a900b93412f0c864a20e47037809422858118310b012826069) Z)
 (U 0x4e6a6eaca2c48ca0280846642130ca42860add034c3290a01ab6c0b30ea62084b1701b43a988212b7a070cea62084b1041cbb29920829300fe046092118308a4150320c8) (N Z
 (U 0x6ca2ca644ca8042688642130ca64802fff02bc3299200c0020be0460941484c0c4288980b01604a) Z)))
 (U 0xa86e6a4c68caea46ca8c80640422212f064a02834104bcc11828a0d040ad0e6a2480402893439a810a0d4222d2e480a263ac82c33a990a01009450cea6402835050cb3a128098eb112f0ca648203ec3243b1aa1080fb0b0f0ca628042d212c3b1aa0810b4833e0460941282181c186) (N (N (N Z
 (U 0x2833b082b1aa232a192190108843b229188377c28ed06a8024db908c34a9a100b6b40b0f26a8240dab01bb429a08134d9430cea86240bfa11c3b22990832f02be0450922244c10c380920e8) Z)
 (U 0xeac268ac6a8ecaa4660824420112c64a820a1d064c3aa1908284406f0ca82406a1690b43aa0981287a070ec8a4260a1649433a29890287907e04608c1482488c1502a0c8) (N Z
 (U 0xeac4acac66a4086682802420f2ca84620fcb0a4bb229009be8c2312ca24806f9f02bc3290a183e220d0cea82064f8841c3b2a1900bd102af0ca86420ec603f81112428c160460c8290920e9) Z))
 (U 0xaec8a68e8c6aca6ca2046042482130ca862047bd10cc3a992009e140b12ea6408278501bcb2128981c4214d0e86a02471e84b4ba990209ae2072ec84a62071046433a1a8811c79132cea648026b842c3b29a10816f01af0ca682405bc05f810c248510d02882c167) (N (N Z
 (U 0x123a89a112a833201a12889843b21a900bbdc1312ca26840ef10344b2920983bac06d0ea68240e8881f81182508a144460a22504a089) Z)
 (U 0x1ab2321911b1831aa2810a09084b42a1081b09442d0e6a8402c648c3439a8a012efa0b0ec862a40b402343b2a1180ab484be042891160460d0288160a8) (N Z
 (U 0x4c82a8cac08a086466242130ea8426102f01c3b29a1083fc81be04510a248851424c0a22306404a) Z))))

set_option maxRecDepth 100000 in
private def aTLRRLRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xa48c0ec4ac68a66e2a62804420f0ca64280d671143b29a100b59442f0c6a8240d630c43b229810b584230ec64a820d5f063c3118aa035740d0eca64802d4102bc3121828b4e406d0ea86240d0c81c3b2a118834390af0ca86240b3011c3b2a19082c800fe02508a160450c829092188) Z)
 (U 0xc0e8c80a8e8c86a662ac464402212eca68420979054b3a9a100a734132eca648209cd034b3a99200a5e40b30ea864209a701bc32a1098258a44ed0a8240696290b43aa190826da070cea648028fe42c3b29a10823f8950eca8642080011c3b2a19081aa0170cea846026a803f811821854124320a21a7) (N Z
 (U 0x846cca84a6c8a800264624210ec86a204f6d04b43a10a983dac0ced0a42068f1101b43a10a983da20d0cea86204e1a09f81182428c128450c4228580a9) Z))
 (U 0x4c68e2ac6ea48ca80a6c4082642130ca8642065f1144b29a100997c4330c8a640268108c4b21a9081a041530ca8642067b01b43a1a90817da14d0ea684025ce81c33a2990097d9230cea864205ce41c3b2a190818f8870eca8642059611f8098150320b00b01a167) (N (N Z
 (U 0x29a0932922a98320219910883c321a890396c14ed0682a40e5b03343aa109839fc06d0ea84260e6681f809821851130320a41482a089) Z)
 (U 0x3aa111ab32a18289b201a108904bb2920982f5c152cea48206ba304cc3298a102f940d2eca42806bcd02bc3298a102f820d0eca62804bc482cb3a92081ace113e0460941444a0c2260260e8) (N Z
 (U 0x4cc62ca408a208a4864621e04510926083148448b02284600a) Z)))
 (U 0xcf0aa02eac8686c44eca426846802130c86a4204ab064c321a89013841530c86a2044e104cc329a108133c0d30ca684024cf02bc322990812aa28f0c8a62404e0893c3229881138222f0ca864204ce833c32a1900933a0b0eca862404b85143b2a188112e1430eca864204a44343b2a190092910b0eca864203c20b43b2a19008f082b2eca684203c2074bb29a1008f081be04609413032086246) (N (N (N Z
 (U 0x8ad0acaea860866a42648024212ce64a820e01064c3a1a90836fc132f0684a20dbf02cc3aa1908374c06d0e8a6420d7881c33aa118835d9430ec8a6420d7628c33aa118830b0470ec8a6420c2c09c33992a0833081be0460922304a1143408c148) Z)
 (U 0xa84ce8a4c8aa8a628264640210eca64280ac511433a298812b0c230ec46a280a950543390982a2b04070ce8a6204abe88bb411882a294a07e02504c10c308a41a01a0c8) (N Z
 (U 0xec2ec2caa8a286486004462130ea86240fa701b43a299083e9a0af2c8a2640fde2343b2a19083ce01d0eca86420f3603f81144289123052124380920a9) Z))
 (U 0x2a8c6e6a42a4aceac406808624212eca8642085f114bb2a1900a174430ec8a64208590943b192a082144192eca64820841034bb299200a0e40b2eca8642081f01b43a299081d4a24d0ea864206a081c33a9a1081f61070eca648027ee22c3b2a19081880470eca864205d003f80921504a0e0250321a7) (N (N Z
 (U 0xa8e4caac08ac866628240420f2c82a604f2b04cb3990aa03bdc0ccf06a0428e8888f811824486150428a821834069) Z)
 (U 0xc46ec2a6ac24c88aa80246642130c86a402b450644b1a2810ad1414f0c8a6420b448a3cb1aa0092d12230eca86240b44514bb29a0812d1143e046094130320a42480e0c8) (N Z
 (U 0xca68a6a4a02842664200f2c82460b05701f81142448a122460e02488c1283402b) Z))))

set_option maxRecDepth 100000 in
private def aTLRRLRR : E19B.Tree :=
  N aTLRRLRRL (U 0x2921b3a38a9b3212aa32a0190190884bb2992080a5c492ec6a84202950c4c32289180a2c2530c8a240627d08cc329a0810a4c1330ca6280429102c3b2992080a5a490ec6a84202948c3c32289180a2a24f0c8a240627c88bc329a0810a4a12f0ca6280429082c3b29a08109c1130ce864a0228e42c3b229900896833e0160340a81181c1e6) aTLRRLRRR

set_option maxRecDepth 100000 in
private def aTLRRLR : E19B.Tree :=
  N aTLRRLRL (U 0x1b2938a8a1b3a129baba329b021009084bb29a108058c512eca64280161114bb299082057c432ec6a482015d0a4bb1a90a0056c252ec64a820159064c3210a98055c0d30c842a0615502cbb09182a054c070eca684201629443b2990a00582450eca6420815e90c3b1a92080572290ec6a428015a8943b192a08056218f0c842a60156833c3210a8185520b0ec2460a815281c339a90a004f9250ce2480a612441c3b298a0105408b0eca640820f611c3b22899003d02d0eca428600e603f80520e025032305) aTLRRLRR

set_option maxRecDepth 100000 in
private def aTLRRL : E19B.Tree :=
  N aTLRRLL (U 0xce8a50a2c52f0ea28d046806ae628c042130ea86420093124c3aa189001fc4530ea8620407f10cc3a2989002442530e8a620409108cbc21a8900244152f086a20409104cc3aa190802340d30ea8640208d02cc3aa190801bc06d0ea8642009292343aa189001fa44d0ea8620407e90b43a29890024224d0e8a620409088b3c21a890024214cf086a20409084b43aa190802320cd0ea8640208c82b43aa190801ba070ce86a24008845433a1a8810221130cea6842008443433a9a10082110b0cea6842006441c3b2298900220a50ec8a620408828c3b2a190802108d0eca8640208422c3b2a19080190870eca864200601343b2a190081804b0eca8642004411c3b2299080150270ce86a42005405c3b2a190801480fe016034038484) aTLRRLR

set_option maxRecDepth 100000 in
private def aTLRRRLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xa6a6a80a808442266420d0e8a462105c837811841890a3051128340a42281602b) Z)
 (U 0x291b922b229b2b00a1021899084bb29a08131941330ca86402c1502cbc2a1810b04c06d0e8a4620bce8a433aa1810b201070eca86402c8c22c3b2a1900a9f82be0460909484c0d02901c0e8) Z)
 (U 0xce4a86a8ce6e4c4aca8600226420f2ca8640288110cbb229180a20422f0c64a8207f9064bb21a89021f41530c86a4027e504bcb1a0a9021f40d12c684a027e502bc32a1900a1d242f0c682a40870833c31a12809a620b0ec8a460287448c3b21a89021c1150ec86a40269844c3b2a19081a181d0eca8642055406f808c148340a8218641e7) (N Z
 (U 0x1329a11b92a9832009a90a083c32290983ce42530ca84620f2108c4b2992083bcc0b0cea68420e9044f81142488c1444a0e02181c089) Z))
 (U 0x8d0ec8e2ac28e8ea80662a4c64042130ca8420654710cc3290a1812940d30ea628044c302c4ba98821130c06f2c8a42604b289343a29809146a22f2ca682405028534baa10189362072ec8a46204b24a433a298811469232eca68420502464b3aa118093610b30ca82640480234c32a09900e202d0ec8a64023e00abc32298108f80270eca6842036a074c32a19080d680fe04309214438092246) (N (N Z
 (U 0x28eac662ac86a48084624200f0c6a8204e2504bc3298a1038940ced0a82064e2701b3c2a19083812070cea86240e1241f809223058118308a41502a0a9) Z)
 (U 0xc8e4ce6882ce06a86ca640422130c64a820aef0644b98a1282ae406d0e2a4680a8a8934b9920a82b0207e0460921142c08c1482a088) (N Z
 (U 0x211aa92129aa00a1989080433a1a9083fd418cf06420a8ff301b3c19082a3fc207e0460922305090c290921502a06a) Z)))
 (U 0xa4c68e4e286c8ceac8a8a4020664212ec6a4280301094bb2289018abc232ec64a820301064bb20a8118abc132ec840a262cd02cbb2010a98b34070ec6a42803008943b2289018aba230ec64a8203008643b20a8118aba130ec840a262cc82c3b2010a98b32070ce840a2628042c33a010a98a01070ec8a426026c09c3b21298809b01be01303088c1a054206) (N (N (N Z
 (U 0xc4aea84cea6646e2c8680204212eca48620d85064c329a09036341530ca68420d8b04cbb298a10359c0d2eca64820d2b02bc32a109835ea24f0ca86420d5288bc329a090364214f0ca68420d8e84c3b2a118834690b0eca86420ca20743b2a19082d481be0460921444c0d02a086188) Z)
 (U 0x2933a9322b2b81b198a291a090084bb22918827bc2930ca6284097b034c3a99200a67c0b2f08a026495301b3c2a1081a64a42d0ea6840294a84b43a99200a6920b0cea8624090841c3b29a09023c8950cea864207c611c3b2a19081c78170eca8462076003f811422458118320a2187) (N Z
 (U 0xac4242ca66c68a86802044212eca48620f83064bb29a0903ddc152cea62840f87034bb291a00bdec0b0ec8a6240f8a8943b2298813df2230cea62840f7e8343b299200be220b2eca68420f42077811825051128448c82c086129) Z))
 (U 0xace862c2e8a88cc8064aa04242610eca46802701124339aa1081bfc310ce6a48206fd0a4bb2288119bec230ce84a2606f90543b20a9019bdc130ce642a806f503433a128981bca14f0c62a4086a084c33990aa01bc20d0ec6a82045ea0cf8098150428a426046167) (N (N Z
 (U 0x289b228909ba322811aa19084b3a290983a19070eca84260e8621f811122452130340a81881a049) Z)
 (U 0xa32b211222a199b2990a81084b3aa188130844330ca62840b8b034b41a0a81307c0af0c46a802c08863439a9200adc20be0430911504a0c8288160a8) (N Z
 (U 0x84acca8086266ca2804421e04490c2508a160460c42881600a) Z))))

set_option maxRecDepth 100000 in
private def aTLRRRLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xa8ce62ce8c6ca0846a084624210ec8a4620cc10a433a29881331422f0c86a204cf904bc3298a1033f40cf0ca64802ca902bb42a1018b3fc06cf0a86240ccc81c33aa18903381070eca86420a1a0ac3b2a19082ab00fe02488c160460c229054148) Z)
 (U 0x338aa2b923121ba991b20180a9084bb29a090252c152ce68a20496704cc329920825f40d2ce6a480297b02cc32a190825b406f0c8a2460950893c3298a10259a0ced06a280495682b43aa099024f2070ce6a840292444c33aa1180a2284b0ec8a64208920d43b2a19081bf0170ec8a460280603f811825051128288981c7) (N Z
 (U 0x3291929b312b0828220999084bb122881bb1412f0ca64280f54917811820a54124320b02181c049) Z))
 (U 0x2921bab2123a9ab398b208119083c32a109818c444f0c8a462062f0a4bb21a908175c192ec68a24061d054bb21a881182c12d0ea8426062c914339a28901749150ce68a0245ee44f808c148340a41880e107) (N (N Z
 (U 0x1b123029a32a0a98aa1901084bb2a1900b984230eca86402e4888f811424851128380920d00e049) Z)
 (U 0xca8e6446acc82a06a8084264212eca86240b53114bb2a18812d34432ec8a4620b450a4bb2298812ce4230ec86a420b57064bb2289902c9c0d0ec86a420b54863c32a11882c820de026052130340a422816108) (N Z
 (U 0xc6846c2a0ca80a284664210eca8620501504c3b228981404c0be04609223051122340a82181c04a) Z)))
 (U 0x46c8eaa6c8a8e48acc8e26400264212eca8420644310cbb22918810dc292ec8a42603c3094bb2290818fec22f2ca4826043f054bb21a88110c412f2ca4286043d0344b2988210ec406f0ca48260424853c321a88110aa12f0ca4286043a833c32988210c32070ec8a46204264a433a290818c79230ce86a20442044c3b2a09900c002d0eca8406223609c3b29a1080ab817e0260510b022858246) (N (N (N Z
 (U 0x3b2a3aabaa0318a3191920900844ba9a010b7044312c64a280dbf0544baa1098367406d0ea84260d4081c33a9a10835110b0eca86420c6e12c3b2299082dc00fe04289821854124310920e8) Z)
 (U 0xb39aa228b2b18b12901a219084bb2a1009a93c432ec8a2406a4d08c3b229081a90123e0260520a4248540e00e068) (N Z
 (U 0x3b12aa1218819aa1a92081084c3aa19083f8406d0ea86420fa881f811442898218511122908a049) Z))
 (U 0x10a4ec6e88c6ac4a208c26064428130ea864207d50644baa19081f441512ea864027d104cc3aa11881df40d30ea8460277d02b43a299081dc224d0e8a640277088b43aa19081f3214d0ea864027cc84c33aa11881cc90d0cea8460273242c3b2a190818a01d0eca8640262806f81182484c0d02a0461a7) (N (N Z
 (U 0x993ab0ab1829a202a09910834c2881923c3c430ce42a806eeb04f810a26086144428d021834049) Z)
 (U 0xa46e648cca8caa0862082644212d0a68204c6b04cb42a1900b03c0b30ea86042c3301b3c2298092f8a22ed0a68204c4684b43aa1810afc2070cea86402b4c42c33aa1900a9902be046092150490c22c01c108) (N Z
 (U 0x3bb2a0b19299aa20811083c3212980c0fa13e04450c24889150428e02608602a) Z))))

set_option maxRecDepth 100000 in
private def aTLRRRLL : E19B.Tree :=
  N aTLRRRLLL (U 0x82ec50c20a0ca8c4ae66a84806e642212eca846201e31243b2990208784450eca640281e110cbb229908078c310ec6a04821e10943b1a810a0784232eca684201df0643b2128188774150ec84a0261dd04c3b12029887740d0ec480a261dd02b43aa1908076a18f0c84a0621d8853c3212809876212f0c480a621d8833c312028987620b0cea846201d652433a299080759310cea864201d24643b2a099006584d0eca8260419612c3b2298900658350ec8a62041960cc3b2a190805901d0eca8640216406f8098106340a8325) aTLRRRLLR

set_option maxRecDepth 100000 in
private def aTLRRRLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xc8a40a0a2862646421e04450a260849504910a320b02181c00c) Z)
 (U 0xa2ce24ac84a8a8c406068264212eca86402cc508cc3290a1832fc0d30ca64802ba102cc3aa109832dc070eca86402c4488b43a9a0902d82072eca62840ca42343b2a19082a680fe0450921444a0e024834108) Z)
 (U 0x2b9a34b292141b81893b280a190843b29920821ac492eca8642085310cbb2299082324232ce86a4208c904cbb290a1823340d2eca8642082902cbb2a189022bc06d0e8a642089a88b3c21a908226a12d0ea864206e282c33a9a09021d9070eca8624087621c3b2a190816004b0eca8642060e03f80911504a0e0260341c7) (N Z
 (U 0x2329a32b9a82189011a8a1084c3a129883c4c12f30846a20f0902c3b2299083ab0a30ec6a4820e460af81092488c160460d023046089) Z))
 (U 0x10ac86ea8260cec8ac864a402642130ca8620459510cc3229188165c2930ca82640593033c32a1881165242f0c8a46205968a3c32a0990164a0d0cea6482058e43780580c82c0540981a0e7) (N (N Z
 (U 0x3291a9b10b1a32a8221910884c3212898391c14d0e8a6240e3c88f811821851130320a41480e049) Z)
 (U 0xc6a4a8c68a408e2ca82046642130c86a420ac704cc3aa189029ec06f0c8a6240ad4893c3229900aaf222d0ea86240b0c81c33aa18902a390730c86a420b0624c3b2a1908294027e046094130310a81281c108) (N Z
 (U 0x2a0b29b92a3281922190884339a128840010be04489422851130290981881602a) Z)))
 (U 0x2ac906ace28cae6cc084684a0624210eca462803e71143b1aa1080f94312ec8a42603cb094bb2289018ee4230ec84a6203e3064bb29a0810f84132ec862a403d5034c32920188ef406f0c84a6203de863c329a0810ea212d0ea648203d083343a9a0900e9a070ce8a260431848c3b29a0900e70870ec8a64022c00cc3b2a190809c827e0260450d02a04a206) (N (N (N Z
 (U 0xa0eccaa686c446e48a42680220f2c8a2046dc108cbb1aa0903744152ce68a204dab04bb4292180b499190eca64280d8631433aa19082d601de044894224581062c08a0c8) Z)
 (U 0x42ca86284ac468ea860c2642012eca82604a1710cbb229890285c250ec28a604a1904c3b209a9028640cf0c28a604a0e84bc3209a90283a0de026052130260861502a0c8) (N Z
 (U 0x3b20bb30199aa129aa0091084bb2a19083edc190eca86240fc70543b2a18813f2c130ec8a2640fcb0343b2289813f1c0b0eca86420f824643b2a19083a681d0ec8a4602e9a06f81182488c144488d02a086109) Z))
 (U 0x8cae2a8cca28c8844c6644260a2130c8a42607070944ba290099d842330c84a0626e5053c32291881c1a28d2e8a420676088bc32129809b92190cea642087ac50f81122444c0e02480e0e7) (N (N Z
 (U 0xa9ba9a33b29029820a1910843b2299083b8422f0ca64280ed4317811424889160450a82480e049) Z)
 (U 0x2133ba2b3a822198991a8b01084b3a1a89030c41530ea84260b8b01c3b1a9208316228f0c8a6420b9688b43a290982efa070eca86420b3a30c3b2a1098297047e046094148490b02301a0e8) (N Z
 (U 0xea84c66aac0808226464210ec64a8210290643b21a881409c130ce682a0502702c33a1882940b406d0ea8426102a81c3b2a19083f981be02488c1424a114340a2230640ca) Z))))

set_option maxRecDepth 100000 in
private def aTLRRRLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xe024acca426aa686c862480420f0ca64820d371243b29881234d442f0c6a8402d370c43b1a80a134d424f0ca48062d31053c3212809b4cc12f0c480a62d33033c3128209b4c40b0eca82604ccc12c3b229890333035e024488960460d02a086148) Z)
 (U 0x2ce8a8c2aec86ca6860a4644022130ca6842099b054c31a2900a6841330c864a209a1034c31a9200a66c0b30ea8642098501bc32a1081a53a42f0c8a246094e89343aa190824fa070cea864208de41c3b2a1180a2d04b0ec8a64208b40d43b2a19081af0170ec8a46026bc03f811821854128310a21a7) (N Z
 (U 0x239b22b19ba832a0090919084c3298a013d9c0b30ca80264eab01bc3229081bb5a22f0ca62804f6482c3b29a0903d71150eca86240e1009f810c2445092838092230580c9) Z))
 (U 0xeac6e8ac6c8a2ac8a02460864420f304628a05bb03344990aa016ea0d2ce46a2805d645433a1a8091941130ec64a8205d6264bb1a28811940930ec86a4205a407781142304a0c4128260e7) (N (N Z
 (U 0x39b2a90b11b2282011a099084c321a900b9fc12d0ea68204e7884f8118224521303408a1181c049) Z)
 (U 0xac84a84c0cc8866a6a602422412ce864a20ba5034bb1a1280adcc0af0ca84206bd690b3c2290982f02250cea64820b404343b2a1180aae84be046086150488c42a0160c8) (N Z
 (U 0xe6c86a8c406a0a82246420f2ca628410190343b29a108408913e04509223051128380942282604a) Z)))
 (U 0xe0ad044ceaec4e8ca8a630628064210eca648204d51243b2a1908134c450eca864024d310c3b1aa1081354310ec8a46204d30943b229180934c230ce84a6204d305433a12980934c130ce486a204d303433921a80934c0ad0ea648204ba923439aa10812ea310eca6482042e1343b29920090b84b0ec6a842042e0d43b1aa10090b833e02065412838098206) (N (N (N Z
 (U 0x3aa133aa211b309982982110884c32a118837ec22f2ca42860df10344b298a0136cc0ad12a60284daf01b3c2989203582070cea68042d5044c3b2921883578990eca86420bca0743b2a19082f801b0cea86240bd205b43aa09902f300fe04509223051128308a4168) Z)
 (U 0x4caece620eac6c884686a2042112ca62840a9f034c3aa09812a0c0af0ca84260a92893c3298a102a6a0cd0ea82604a7c82c33aa098129890be046094144320a20e0160c8) (N Z
 (U 0x233ab829321ab189a812090834c229900bdb8630ce64a820f6e0778111430922244a1123408a049) Z))
 (U 0xa8ceace2e86cc6a8860a4064242130c84a6208510644b2992081d640d12ca6480284f02cc3a9a1081ff406f0c8a6420842893cb2992081d6a0cf2ca6480284682b43aa19082022070ec8a64207b849433aa19081ab1070eca864027f430c3b2a19081730470eca8642066e03f8118250520a8250321a7) (N (N Z
 (U 0x32891b11b201aaa0190a30904bb2291883c14290cea86204f2108c3caa10983b8406d0ea82460ec681f81142488c160430c22901a089) Z)
 (U 0x24a8ecc2a8a40a86c6048264210eca64820c991243b2a1009b25c430ec8a4260c950943b212898324c152eca42860c910343b11a280b23c0af0c468a02b1e82c3b299200abf04be0244541283809821832108) (N Z
 (U 0x1309301b129a182aa209084c32a1908412c07e04510a2448c148488e02508a02a) Z))))

set_option maxRecDepth 100000 in
private def aTLRRRLR : E19B.Tree :=
  N aTLRRRLRL (U 0x92caf10ea8c6068ca48a284626042130c6a482025b0a4c322908189642330c64a80225b064c3212898096414f0c6a482025a8a3c3229081896222f0c64a80225a863c32128980962150ec6a482025a4a43b2290818961230ec64a80225a4643b212898096115e00c82c0641480e186) aTLRRRLRR

set_option maxRecDepth 100000 in
private def aTLRRRL : E19B.Tree :=
  N aTLRRRLL (U 0x8d0ea646ec8aa824ecc8ae860240642130c8a462010f0a4c322908184742330c84a60210f064c321289804741530ca428600f5034c328920183d40b30ca4208611b01bc3229188043a28f0c8a420611c88bc3212980843a18f0c84a26011c853c3290a1803d20cf0ca248060f482bc3290821846a070ec8a462010e4a43b2290818471230ec84a60210e4643b2128980471150eca428600f44343b28920183d10b0eca4208611a41c3b2a10188450870eca864020e20ac3b29a10803881d0eca864200da03f80320b019052325) aTLRRRLR

set_option maxRecDepth 100000 in
private def aTLRRRRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x32ab1999218a00a011084c32a118841840acf0a6824106081f81114309422852122450e02488c04b) Z)
 (U 0x2a0ba9a332b1aa3011818921084c321a900aee41330ca86420be901bc31a9208330228f0c8a6402bf088bc32a190832c2070cea86420c7a41c3b2a19082ab847e0460941484c0a42281c0e8) Z)
 (U 0x284cae264c8a6c8a8e2060a464212eca862048b910c3b1a920822d4290ec64a82083b064bb21289822dc152ec86a2047fb04c3b219280a1140b2eca640828b301bc31a9208226a28f0c864a026f082c3b229018a20a070cea8426086e41c3b29a10815a01b0eca862405e205f80941484c0a2230641a7) (N Z
 (U 0x302a13b1231a09a9922808904c321a9083cec1530c86a402f2504c4b2192883cec0d12c864a02f2502f81182488c1504a0c426026089) Z))
 (U 0x9ab23b2a190a9232312981890804bb2a188115dc432ce6a4280575094bb192a0815d4192ec8a460255f02cb3a12818957c070eca8620457690c339a90a015d2250ec64a8205748643b229180957a0b0ce84a06255e81c33a920981539070eca8462054e22f80541283809413032187) (N (N Z
 (U 0x8aec8a644a6a88604262420130ea84602e2b02cbc2a0118b88c06d0ea84602e2882cb3a290983841070ec8a6240e0c257810c24458118320a21482c0a9) Z)
 (U 0xc8e62aace8ac8240ac046864210eca86204b0510c3b1a90a02c0c250ec64a280b01053cb210829abfc06f0ca86204afc90bc3219028a9ba07e0230510d02888c1a01a0c8) (N Z
 (U 0x32892322aa318229990908433a9a1083fe419e04609422450928320940c80e02a) Z)))
 (U 0xaa31b9ab89a31119b302092812a0843b2992080dfc4930ca8620437b10cbb2299080ddc312eca8426035f094bb2290818d3422f2ca48260363054bb290a180db40d30ca6408235101bc32920980caa14d0ea6284036683343aa10980ca2070eca842603264943b2289018c59230cea6284033243433aa10980c71070eca8624028c0d43b2a109809e827e0260540c42a01a226) (N (N (N Z
 (U 0xe2c8a2a8c48ac6a0c6604824212cea68420da50643b1a2890367c150ec86a024da304c339a8a1036840d0ce6a4820d964a43b2a190832c01de046092230541062908a0c8) Z)
 (U 0x3ab0930aac3130ab92201a0191884b3a8a190279c192f0a2846096304cb3a891a027dc0d30ea6482099302cbc2899202714070eca824609e689343aa0990258a230eca428609f683343a98a1027120acf0a4628099281cb3a920982441130eca8462091028c3b2a19081d00330eca8426077e09cb3a921881df81b0eca4286085e03f81182505112832094207) (N Z
 (U 0x302903291a1b11a9a0a0090844b2a0901be6c4312c68a204faf04b43900aa1bde2070eca84620ec411f81032488c150488e02508a089) Z))
 (U 0x22b139aa339ab113180aa01908a04b3a290981dc4252ec8a620476908cbb29a1081e0c192cea6824077d054bb29a0811dd4132eca8264075d034b3aa18901d4406f0ca86420780863b429a0901dea14f0ca8640277284bc32a11881d4a0ccf0a8624074281c33aa18901a71070eca8642061809c3b2a190817d81d0cea864205b005f80981504a0c42c04a207) (N (N Z
 (U 0x6c4ac6a4a80a28c0824664212eca68240e9d054bb2a08193b1c070ec8a4620ec28a43b2a1081ba6a22f0ca82064eb881f811825052124308b02301a0a9) Z)
 (U 0xcae60a6cc88a844a64482026212eca86240c27114b3a9a081309c42cf06a8024bdc88b439a2810af7215e043092150490e02480e088) (N Z
 (U 0x13a92b218ab2029a099108433a2918840790be04510a260861444c0c82901602a) Z))))

set_option maxRecDepth 100000 in
private def aTLRRRRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xcae6846c8aae868ca004226420d0ea64208d0b10c339a90a0342c250ec64a820d0b06433990aa032ac0cd0e462a08cab02b3c10982a32ac06d0ea64208cd690c339a90a03359250ec64a820cd62643b2a190828b80fe022885148448c428870148) Z)
 (U 0x3402a39b2a21bab1b1089122980843b2a1908265c450eca8640299710bc3229908265c24f0c8a640299708c3b192a082624190ec86a42097f0543b21a900a5fc12f0c864a2097f033c3219280a5fc0b0eca864209342643b2a19081c581d0eca8640271606f80922305412838086187) (N Z
 (U 0x8ca44ca8c6c40a8068226420f30a84062ef701b43aa1018bd12070cea68420f4a4643b2a09813d408b0eca86420e5c03f81122508a142490e0250320a9) Z))
 (U 0xc68ae4ac26a64ee880ac804264210eca864206711843b192a0819bc18f0c46a28066f054c321a8811994130ec642a8066d03343918a2816d20d0ce642a805b44343b21a88118f0930ec86a42059c0778094130310a812826127) (N (N Z
 (U 0x8ac68c6a0e8a28c2046446212ce86a402e7104b3c229881398a230cea68402e6e44f811821852124308b01500e069) Z)
 (U 0x22b9231a9b1328320a019108984b39a900a2ed4232cea82640bb3034c3292180aebc0ad0ea46028baa90b43a8a1812e420be045089148448e0218380a8) (N Z
 (U 0x3a9b1aaa0292021089990843b2a1881406c12f2c8a260500902bc3228981408a0be04609123052122340a82181c06a) Z)))
 (U 0x342bba9b229429218a3298120190884c3992a08117c192f0a6824034304c4ba9920810cc0b2f0a4628044f01b3c1a90a0117a24d0ea8642034288b43a99208113a0acf2a4628043281cb3a9a09010e1432cea6824034844cb42918a010f1070eca8642043830c3b2a19080d20a2f0ca6482043c22c3b2a19080938330cea842602d409cbb2921880b501be0460941282504c226) (N (N (N Z
 (U 0xa86caea086c44ac468402862210ec86a420dc9063c31a289037241530ca86402da302c4b229810b68c06d0e6a8240d4881c33a9a10835210af0ca86240bb811c3b2299082ee02be046092230541242488c108) Z)
 (U 0xa4ecac8482a6a80c8a0664422130ea26480a671144b98a1282a1c06d0e2a4680a808934b91a0a829e207e0430921143808c1482a088) (N Z
 (U 0xac8a8cacc2a066868442042130ea68420fc901b4b8929823e7a132ce426a80f9e437811841891228541222508a069) Z))
 (U 0x29218ba2b10b1aa03b2a1809910843b2990a020cc450cea8420683110c3b1aa09020bc312eca4862082d064bb29a081201c130cea6280482b02cbb2a0819209c06ed0a826046f282bc32a10189aca070cea826047da42c3b2a10189980470eca684025ec06f8094160450c82882c187) (N (N Z
 (U 0xace8ca8ac24866684a2042130c64a820f1b064bb21a900bc2412f2c864a20f0903781182488c1504a09422846069) Z)
 (U 0x6caeac8628acc280a4084646212eca48620c55064bb298a1030b40d30ca84620bfb02cc32a10982e0406f0c8a4260c34893c32299082fca22d0ea84260b8c81c33aa11882ca10b0eca86240a7209c3b2a190829700fe0460921444c0a825052148) (N Z
 (U 0xaccaac666884682042042130e8a624104501bc321a88140ea130ce8a4621042433c32a1908406817e0461062448a1424c0d02908a08a) Z))))

set_option maxRecDepth 100000 in
private def aTLRRRRL : E19B.Tree :=
  N aTLRRRRLL (U 0xca30ce8a8a6e6a82ca44e66840c4022130e64a82021d064bc21a810882c132f084a260217034c3aa190807740b2f086a24020901b3c1a90a0087224d0e8a640220a88b43a29188085a0cd0e8a642020882b3c29a0900772072cea48260222514b3a9a0090781432ce86a04220c44cb3a9a0900799070eca846202223243b2a18810780c30ec8a640220c28c3b2a190807988b0eca864201ba1343b2a190805c04b2cea6824017011c3b1aa10806f8330ce8a624016e09cbb21a90805b81b0eca8642016c03f81182504a094325) aTLRRRRLR

set_option maxRecDepth 100000 in
private def aTLRRRRRL : E19B.Tree :=
 (N (N (N (N Z
 (U 0x32a128a31228a39b02809199084c31a90a033942530c4260a8b2301bcb29180a339242f2c26480ab2282c3b11aa00b391190ec642a80b224343b2a190828180fe044885122310a8248700e8) Z)
 (U 0x8ac2ce082a088a664cca6602442130c64a820927064c310289a23c41312c042a868f1033c3299200a3c248f0ca2604892690bcb0a0192a3c2232ec8260a48f05143b1aa10823c1310ec2a06849264943b290a1821e84cf0c4a820687a0cf8118214428d02a086167) (N Z
 (U 0x10aeccea8a8402a60826464212ec68a204eb704c3b1a92083d22290ec8a4026e8e88f81182504910a320b02181c069) Z))
 (U 0x1439ab328902b1b3a2a11a18810843b298920177c452eca842065db10cbb229188172c2930ca684205d7064bb29a09016fc14f0ca684205d086343aa189016e2150cea862405ae4578098148340a40c80e107) (N (N Z
 (U 0x8ac6a840c8862ca2466a04212ec6a4820e5f0a4bb229081b974230ce86a402e5044f8114230521243808a1181c069) Z)
 (U 0xca4ec8644a6cc20a6a0828642130c86a240acd053c32298812b3223e046094106320b00b01a048) (N Z
 (U 0xca48cac6a82a2068846421e04509223051128290921880e00a) Z)))
 (U 0xab3aa3892832a3121b1a1929810884c3a9a0900d741512ea6284035d034c3aa10980d6c06d0ea846203e48a343aa11808eda22d2ea628403ca83343aa09180ed2070cea864203e44c433aa19008ed9232cea682403ca45433aa10980ed10730ca2860439030c3b2a10980ba047e0460941482901a1a6) (N (N (N Z
 (U 0x203103a3311aa99aa0989201084bc2a1810b6dc432f08a6042daf08cc3aa1018b68c06cf084a602d2082bc3118aa035c08cf0ca68420c3c12c3b2a190830080fe04189422451128380920e8) Z)
 (U 0xa84ca8c686a4a8686a0242420130c64a820a3b064c31892a028cc06f0c8a4206a2488bcb12a0982842070ce8a4206a2248c3b2989202828c5e0460921142c08a1482c0c8) (N Z
 (U 0xac42c42eca68a866820044212eca86420fd3063cb2298903f4c1530ca82640fd5034c32a11883e9c0b12c8a4260fa701b43aa18903e2a070ce8a6420f8a42c3b2a19083d601d0eca86420eca03f81182508a1444c0c829092129) Z))
 (U 0x86cac4a6648e6c6a80c24042a82130ca4820673f04c4b290a019cfc0b30ea620847bd01bc32a11881ba228f0ca8240672688bcb290a019c2a0ad0ea6028476681c3b2a19081ba1310eca8420672648cbb2920819c29130cea6208476641c3b2a1881176832f0ca826045da0af8118250520c22901c1a7) (N (N Z
 (U 0x29022b2922a9a3198a10090843b2a11883c14290eca84260eff0944baa09183b7c06d0ea82460ea281f81142488c160430c42881a089) Z)
 (U 0x26ac8e62a88cca04460a862420cf08a6240c6d093c3229900b1ac230ec84a620c6906433a1a900b17c12f0ca64820c5b033c32a1180b13c0b0eca86420b5422c3b21a90829a81be02488c1504a0e025046108) (N Z
 (U 0x39232919aa29982088110843b2a09814114232ce842a610430343b219280c1040ad0ea2860503284c3b2a1908408033e04509222450928450e0260860aa) Z))))

set_option maxRecDepth 100000 in
private def aTLRRRRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x132ba923229982b1a09a0091084bb29a10835dc192eca68240d5f054bb29a08134dc132eca82604d6502cc32a081935ac070ec8a4620d628a43b2a1081b56a22f0ca82604d2882bc32a08193542072eca68204d1a44c3b2a118832082b0eca86420b3a06c3b2a18902ca817e046094148490c22c08c1a8) Z)
 (U 0x2338aa0bb1129a2991a2b19000884bb29a1082704152ce68a40297d04cbb21928825f40d2ce6a48029c102cc3aa190826ac06ed0a842069d290bc3228918274a24d0ea864209b881c339a2900a401130ec864a2090023433aa1180a3004b0ec8a64208c00d433aa19081b68170ec8a46026da03f811821851128340a21c7) (N Z
 (U 0x82a682846ea0cc804a6264212d08a2406f3308cbc29a0813dbc130eca82064e2009f81112428a160450b022858069) Z))
 (U 0x29bb0a11ab10ab20baa0102199084bb2a188119ac432ec8a602466b08cbb218a901a340d2ec864a0266302cbb1a1028998c06d0ea6284068a833c321928097ea0af0c6840a25fa81c33aa09901a210d0eca864205a003f8098112310a816034147) (N (N Z
 (U 0xa906a2c8e46cc2a0468648212f0a82640e5b034bc2a091839ec072cea84260e6e41f810c24454128320a41881a069) Z)
 (U 0x24c8a8e28c8aa0c86a064262412ec84a062b6b054b3a98a102fd40d2cea28604beb02c3b229009adaa230cea82640bea83433a89a012fd20be046094124448c8218380c8) (N Z
 (U 0x4c84c8a80a6a0866242240d0e864a2101682c33a9a100c06913e04510a2448c160430c22602604a) Z)))
 (U 0x32a38934388aa12a023b1a9b19010843b29a108148c510cea6420852110c3b229188147c290ec8a426051d09433a29081946c232eca486205190643b292098145c152eca428604cf034b3a98a0113040b0eca6208450f01bc322909812ba24ed08a42064e488bc329a09013fa14d0ea8406248e81c33a98a0111b10b0eca826404702343b2a09900e002d0ce8a640233e0ac3b2298108ea0270eca684203300743b2a19080c880fe024851130380922a6) (N (N (N Z
 (U 0x1a8b990c22a2810b9b302a19084c3aa1908379c232f0a68420de704bcc299208379c0ad0ea64820d9881c33a9a1083661070eca86420d9821c3b2a190831c8270cea68420c7205b43a9920831c80fe0444922305412838098128) Z)
 (U 0x328921ab10ab20a03281921908433aa1081ab7c430ec6a4280add0943b1928a02b6c150ec4260a8a7101b3c2a1081aafa43e020c51130340a21a01a0a8) (N Z
 (U 0x3b33a33119a80a999220810843caa08193f0406d2e8a2604fc082cb3aa18903f01150ec8a6420fc02643b2a19083c881cf0c8a4602f2206cb42a1018bc8816d308a0426f2203f81144289123052122308a4109) Z))
 (U 0x13283210ab0a2333a9a2998811084c329218821841930ca682046bd04c4b2a098120ac0b30ca8206484501bc32a09811d220af0ca8206474481c33a990a02169452cea4862084e4643b2a101899f8470eca8640265006f8118250488c82502c147) (N (N Z
 (U 0x2291ab1a1230a02809929188433a290983cd424f0c8a6204f2908bcb29a010bbac070eca86420e5609f81142448a160448b02304a089) Z)
 (U 0xb22b29a2b32a92301818a11084bb21289832a4152eca24860bed034bb291a00b29c0af0c84a260c6e854b3a89a0132110be04609215049098218320a8) (N Z
 (U 0x2a232902888129a19908781144289821852124308940c80e00b) Z))))

set_option maxRecDepth 100000 in
private def aTLRRRRR : E19B.Tree :=
  N aTLRRRRRL (U 0x41a33aa8339aa32bb222899189010843b1a92080b64290ec6a42802d7094c32298810b2422f0c64a2802d50544b21a9008b4c132d0864a202d102b439928a00b3a14d0e86a4022cc84b3c2192880ab20b0ce864a2028442c3b22988109e0a2f0c86a4022b824c3b1a920809782be02604c08c160461a6) aTLRRRRRR

set_option maxRecDepth 100000 in
private def aTLRRRR : E19B.Tree :=
  N aTLRRRRL (U 0x21ab389a8c3a11b11b9a8322a1301088433a99208063c4930ca8624018d114c3aa190085dc430ec6a842018f0c4b42289900634252f08a460217708c4ba1a90085bc130f2684a0216f02cc3aa190805ac06d0e86a40213284b3c1a128084ca0ad0ea8642012e81c33a289900621250ce8a460213a48bb41a128085610b0ce8a462015441c3b2a18900620c50eca8640213a30bc321a9008560930eca8642015421c33a9920084404b0eca864200fc11c3b1aa1008440330ce8a46200fc09f80981502a01c305) aTLRRRRR

set_option maxRecDepth 100000 in
private def aTLRRR : E19B.Tree :=
  N aTLRRRL (U 0x8ac702a8e66ed0702eca448c2684a042012cea846200c5124c32a189003044530ca862040c110cbb2299080314312d08a26400c1094b422898103042330ea864200c3064c3aa190802ec1530ea864020bb04cbc22918802ec0d2f08a46020bb02cc3aa190802dc06d0ea864200b286343aa1908029a14d0ea864020a684b3c229188029a0ccf08a46020a682b43aa19080292070ce8a26400ae49433a2898102b9230ce8a46200a843433a2918082a10b0ce8a462009c41c3b2a189002b8c50eca862040ae30c3b2a190802a0950eca864020a824c3b2a19080270870cea8462009013433aa118082404b0eca8642007211c3b2299080240350ec8a64020900cc33a2918801c8270eca8642007a0743b2a190081e81b0eca8642007005c33a2918801c00fe0260540a84c4) aTLRRRR

set_option maxRecDepth 100000 in
private def aTLRR : E19B.Tree :=
  N aTLRRL (U 0x28c3b23a130a9b22b91a28a31c390181084c3aa109801844530ea8620405710cc3a2918801842930e8a602405708cc3a1a881017c1330ea6284005d034c3a99200813c0b30e6a408204f01b43aa1098018244d0ea8620405690b43a29188018228d0e8a602405688b43a1a881017a12d0ea6284005c83343a99200813a0ad0e6a408204e81c33aa10980181450cea8620405650c33a291880181290ce8a602405648c33a1a8810179130cea6284005c43433a9920081390b0ce6a408204e41c3b21a8810168930eca628400582343b29920081308b0ec6a408204c21c3b2a18900128470ec8a642004a0ac3b2a190801200fe00e0160343e4) aTLRRR

set_option maxRecDepth 100000 in
private def aTLR : E19B.Tree :=
  N aTLRL (U 0x2a0b9411ab23b920ab121ac1b232b81908084c329a10800945130ca64820025124c32990a000944530ea8420602310cc31aa10800943130c6a48200250a4c31a90a000942530e8a420602308cc319288200841330c642a0802102cc319082a008406f0ca68420024943c3299208009248f0ca6428002491343aa1081808a42f0c6a84200248c3c31a9208009228f0c6a428002489343a29081808a22f0c64a20802084bc3190a8200820af0c6420a802081c3b29a1080091510eca648200245243b2990a00091450cea8420602250c3b1aa1080091310ec6a48200244a43b1a90a00091250ce8a420602248c3b1928820081130ec642a0802042c3b19082a0081070ec64a20801e24c3b190a8200788b0ec6420a801e21c3b29a0810060530eca6280401812c3b2988210060470ec6a82040180cc3b1a8a0100602b0ec6a208401809f803801c543) aTLRR

set_option maxRecDepth 100000 in
private def aTL : E19B.Tree :=
  N aTLL (U 0x24ed2a62cb0f0ea82cca82644a9286642f000130ea6482000d124c3a990a000344530ea6420800d10cc39a920800342930e6a428000d094c39a908200342330e64a82000d064c39928a000341530e64a20800d04cc3990aa0002c0d30e642a0800b02cc399082a002c06d0ea6482000c92343a990a0003244d0ea6420800c90b439a9208003228d0e6a428000c893439a9082003222d0e64a82000c863439928a0003214d0e64a20800c84b43990aa0002a0cd0e642a0800a82b4399082a002a070cea6482000c52433a990a00031450cea6420800c50c339a92080031290ce6a428000c494339a90820031230ce64a82000c464339928a00031150ce64a20800c44c33990aa000290d0ce642a0800a42c3399082a0029070eca6482000c3243b2990a00030c50eca6420800c30c3b1a92080030a90ec6a428000c2943b1a90820030a30ec64a82000c2643b1928a00030950ec64a20800c24c3b190aa000288d0ec642a0800a22c3b19082a0028870eca864200081343b2a190080204b0eca8604200811c3b22990800202d0ec8a64020080ac3b2298108020270ec86a4200080743b21a90080201b0ec86a04200805c3b2a190800180fe0070742) aTLR

set_option maxRecDepth 100000 in
private def aTRLLLLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x2b091aa9a81920a219087811426086148490c22a0940c80e00b) Z)
 (U 0xe2c8c82a86c6a084ac066244212eca68240ca9054b3a9a08132b4132eca62840cad034b3a98a0132a40b0cea62804c8642c3b29a090321895e046086150490c8288460c8) Z)
 (U 0x2328ab23b228a01a11a9b18091084c3298a011bd40b12ea6208475501b43a12898218214d0e86a0246a884b43a98821209a070ce84a62082c46433a1289820e1152eca628047dc22c3b29a10098001b0eca6804264a05f8114248488c42c02c147) (N Z
 (U 0x4c8a84c8c46c20a06a62482112ea64280f331178102a488c150490e02181c029) Z))
 (U 0x23ab0920b3bb2929992a398a18100843b2990a014e4450cea4620853910c3b2a190814d4312eca8462051f0a433aa108194a4232cea4860251f0643b29209814a4152eca628404c9034b3a89a0113240b0eca8604250d01c3b2a190814c230ed0a862044f488bc329a09013d214d0ea860424f281c33a8a18111c90b0eca826404722343b2a18109128470eca864204540e433aa19008cd02b0eca684203340743b2a19080ca00fe024854124380922a6) (N (N Z
 (U 0xa8c6244a6cc288a0246642012ec6a8204e0d04cbb298a1038340d2eca82064e0701bc31aa100b82a12f0ca64820e0a833c32a08193812070cea86240e0241f80981484c0c2290981502a0e9) Z)
 (U 0xe48c820e4ec88c8a64a066242112ea46082ae301b43a29081ab3222d0ea84062ac081c33a29081ab6923e046092114308b00b01a088) (N Z
 (U 0x34288b2b92a19a02289901083cc2299083f5406d0ea86420fde81c33aa11883f490b0ec8a6420fd224c3b2299083ce8170cea84620f3a03f81124309821854124310a80c9) Z)))
 (U 0x20b11bab39328a3218aa81a30191084bb2a18810b94432ec8a42602df094c3a9a0900b9c1512c68a2042e304cb42a09900b540d2f0a840622c501b43a9a0900a9a14d0e68a2042c084b3c2a09900b3a0ccf0a8406229281c33aa18810b09430cea826402b043433aa101889d106f0c68a20429c24c3b2a1890098017e02604c0c41602a1e6) (N (N (N Z
 (U 0x22b0a38b32ab9a2992190081084bb29a09035844330c842a60d5d034bb1a128834cc0b30ca64280d4301bc31aa100b54222f0c64a280d74853c32990a0351a070cea86420d1e42c3b2a19083378630ec86a420cd80743b2299082d000fe043092150490c42a092168) Z)
 (U 0x2b8b1a38b3a191a293012921808843b2a19082784610eca842069df10bc3229098277c250ec64a8209bd0643b21a890272c14f0c68a2049cb04bc3218a90272c0d0ec682a049cb02c3b2a190826cc06d0ea846208e881c33aa190823a1070ec64a82091c2643b2921881b881cf0c4a86026e206c3b2a19081b1816f0ca846206c603f809223054128310a2207) (N Z
 (U 0xa2b2ba2aa2b00901a1919084c39aa1083ce430d0ea64280f6681c33a91a083d990b0eca86420e2a0cf8110a6086150490a82504c089) Z))
 (U 0x8a6c4eae8628caa8c8a2004664212eca8602465710cbb22988119fc2312c862a4068f0344b1a128099240b2eca6408267d01bc3218a901a220cf0c684a025e282bc329902097ca070ec8a62045f048c33a9902097a9070eca8642059a03f80981482909215038167) (N (N Z
 (U 0xe2acc48aac4880604628642112c86a402e6904bc3229081b94a22f2c86a402e8484f81182484c0d02908a1181c069) Z)
 (U 0x2c48ec8aa4ac8c0a66064824212eca48602c09064c32a18903014152eca68204c0704cbb298a102dac0d0ec8a4206bf288bc32a18902da2150eca68204bfa84c3b2a19082a501de046092150490b022846108) (N Z
 (U 0x2a2111b1b1a28091aa090843b21a908407899e04490c2508a160450c42880e02a) Z))))

set_option maxRecDepth 100000 in
private def aTRLLLLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xc48a6a8c8a64ace8060242642130c8a4260cdf094c32920982d441512ca68024cdb04bc32921882d2218f2ca68204ce684bc3298a0133420b0eca42860b284343b298a0133490b0eca28640a0a073c32a1900ac101be044891130340a821862148) Z)
 (U 0x4ec8ac4a0ce62c6a46a8680242130c8a462092f0a4c32a099024242330c842a608f3034c3291a00a3740af0c8a642092e8c3c32a1890242222f0c84a2608f2853c3292180a372130eca8640293050c3b292180a391132eca468028e442c3b2a19081f88332eca846207e20af8114248490e0260861a7) (N Z
 (U 0xa4c22c8aa4a0c680842664212eca68240ecf054bb2988213a3c06f0c8a6204eba88c33aa1018bd01070eca84260e5409f811824454128308b02301a0a9) Z))
 (U 0x64e8caca4086ce8a8a2c624604212cea642085f110cb3992a0097bc192ec64a0825cf054b399280a17b4132ec842a605eb03433a9908217c2430ce64a8025ee8643b192820973a150ce64a0285ec84c3b210a9817aa0d0eca4862058c07780511303408a1a026167) (N (N Z
 (U 0x182b2b21a9320a98a11a01084bb1a8920393c2530c8a6420e6108f811222851130380941480e049) Z)
 (U 0x2b09aa3b321aab9812020919084c3a9a1082b641312ea86240a8901b43aa18902a52070ce8a6402a9248cb3a1a9082c5112f0ca86240b0021c3b229890292027e04608c144340a81281c0e8) (N Z
 (U 0xca26c64ae8c204a8866421e04129422851130320a41880e00a) Z)))
 (U 0x902eace2ca46846ca860ca8404622130ea68420399064c3a1a8900f941530e86a2043e504cc3aa19080fbc0d30ea864023ef02b43a291880e6a28d0ea8642036283343aa19008d8a0b0cea862403f651433aa18810fd9430cea864203ce43433aa19008f390b30c86a240376254c321a8810dd8932eca684202dc074bb29a1008b701be04609413032026206) (N (N (N Z
 (U 0x18b2b083b9aa232a19211810884b41aa00937542330c48a260dc7054bc1aa090368c06cf0a68420d2282bb429a08135b9430cea86240c0611c3b22990830f82be0448942244c10c380920e8) Z)
 (U 0xea64c28ca44ea8ca86028642012ec8a6420a3d08cb3a1a90828f4132eca42860a3f034bb2a1890289c06d0e8a6420a1a88b3c21a908286a130cea68240a0441c3b2a1890281087e0244541283809812834108) (N Z
 (U 0x2930b13299b11a2980a2010843b2298903f6424f0c8a6204fd708cbb2a19083ef40cf2ca86402f9f02bc32a1900bdd20b0ec86a240f7645781142448c1424a0e0260860c9) Z))
 (U 0xca628e68ecc28aa082ac404642610eca842607cb1143b2a08119f24430ec8a20467c708cbb29a0901e5c152eca6840278704c3b298a101e940d2eca6480279f02c3b2288119f1222f0ca826406c8833c32a11881ad20b0cea6840269244f8094148490e021838167) (N (N Z
 (U 0x1a32b222a9ab0188119092084bb1aa1083c0c3130c8a6204ef708b43a92018baaa070cea42860ebe43781112508a160448a42604a089) Z)
 (U 0x8cae46cee84c62048a06a422810ec8a6420c670943b229900b18422f0c86a420c67053c321a900b18412f0c864a20c5d0343b2a1908312406d0ea68420b4681c33aa19082d19070eca86420a6a09bc329a10829a817e02508a160460c42c04a148) (N Z
 (U 0x903091a99a29a2a0811084bb229881412c230ce86a20503f04cbb211a8841240be04449422850930430e02608606a) Z))))

set_option maxRecDepth 100000 in
private def aTRLLLLL : E19B.Tree :=
  N aTRLLLLLL (U 0x26b0c9084eac42ec86eaae862400642130ca64280193114c3291882064c4330c6a48201930a4c312980a064c2330c64a802193064c311a820864c1530c642a80151034c318928205440b30c2640a815101bc32990a0064a44f0ca4620819290bc31a9208064a28f0c4a602819288bc3192a00864a18f0c46a082192853c3190aa005420cf0c624a0815082bc309902a0542070eca642801925143b2918820649430ec6a48201924a43b12980a0649230ec64a8021924643b11a8208649150ec642a801504343b18928205410b0ec2640a815041c3b2a18108450470ec8a64021140ac3b21a90804501d0eca864200c803f80320a4248703e5) aTRLLLLLR

set_option maxRecDepth 100000 in
private def aTRLLLLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x32289aa1b1a821010908343aa0990418a0d0eca8642105a07781114289821254124428c82c08604b) Z)
 (U 0x6ac22a8ea8c60c4a84086624212ce48a260c53054c3a290982d9c06d0ea86420bd690c33a2909831f1070ec8a6420c8028c3b2a109829d847e0460891484c0d02301a0c8) Z)
 (U 0xac8662caa82ea8e8c6a40024642130c86a2408ab0544b29920822240d12ca468028b702cc3a9a1009d2c06f0c8a62048aa88bcb29920822da0cf2ca4680288882b43aa19081d2a070ec8a620489248cbb21a8902249150cea864206fa41c3b2a190815b8470eca8642066803f8118250520a4248381a7) (N Z
 (U 0xbb193311a82aa201219890844b21a8903cd4152ec86a402f3304f810a260861444c0d02184a049) Z))
 (U 0x82ac4ea8ec28a4a8a842606642012eca8620457f10c3b2290981614250ec64a8205830644b229180958c0b30ca4826057901bc3229098160224f0c8a462055882b43a9a090157a070cea6802455c50c33a9209815a106f0ca8462055222f80941283809413032167) (N (N Z
 (U 0xae486c8ca4a642a0628864212ec8a6402e310c78098150490c22604c0a816029) Z)
 (U 0x2ace46a62cc4a2ca880468642130ca86240b091144b29a0812c24432ec8a6204b0308bcb21a8902c0c14f0c86a240aa88543b2298812aa123e0260540c8290920e00e0c8) (N Z
 (U 0x201aa332b18a89192181084bc2a19083fe419e04429422852124380940c80e02a) Z)))
 (U 0x1b0a9229a3a3a8a13a01b28b0110984bb2a18900e3c450ec6a842038d0c43b2290980e2c24f2c8a260438908c3b192a080dd4192eca6820434304bcb218a900da40d30ca8624034101bc32290980d5a24f0c8a260438088bc3218a900cba0cd0ea8624032c81c33a920980e19450eca6820430e44c33a9a0900c31070ec8a64022a40cc3b2a19080a4827e02504a0e02504a226) (N (N (N Z
 (U 0xa0c8ac8aca6a8c624664802420d2e6a2084daf093b4210a9836b40d0d2462a08dab02c33992a083491190eca48620b900743b12a180ae681be045092230511222a0860c8) Z)
 (U 0x6ac44cb0acc68ea64880280264212f08a64209df08cbc118aa027a40d2f08a462097d02cc3a2909825f406d0ea864209de90b43990aa027a20cd0ea8462097c82b3c2a109825f2072ce8a642092444c3b2a19082490930eca864208d218c3b2a190823301d0eca864207a606c33aa18901e98170eca8264083e03f811423051128320a41e7) (N Z
 (U 0x433a32aa2b18291988a011084c3292081be844330c64a802fa3063c31a89203dca070eca84620ebc11f81092488c150428e02488c089) Z))
 (U 0x322b9ba8a289a33201b2881110984c39a92081e842930c6a024879f08cc3190aa01d5c0cd0ea4680279c9234398a9021a92130ce6a84207204c4339928a01be114f0c6a82045fc0cf8114224428e026046107) (N (N Z
 (U 0x3229a3191302a2a0108999084c31aa0903a7c22f0ca68402eb890bc311a8a03b3a150eca86420e6e18f811422851130320a42480e089) Z)
 (U 0x2933a329a11b29180a0091aa084b3a9218830d4192d0a24680c39034c3a99208303c0b2f0a46280b7901c3b2a109830d224f0ca42860c3883343a992082de20acf0a46280c0e81c3b2a19082a800fe0460941444a0c825032128) (N Z
 (U 0x4ecac46820a808a42664212eca4862102306433aa1098408a25e0460941444a112320a22500e04a) Z))))

set_option maxRecDepth 100000 in
private def aTRLLLLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xc8a2a82c6ee6a0ac68064244212ce86a402cf904cbb29920833f40d2d0a64802c7102cc3aa1890340c06cf08a6204bc288b43aa1890342a070ce86a402cde44c3b29920833608d0eca86420a340ac3b2a19082ae80fe046086148490c22c054148) Z)
 (U 0x8cb0ce8a8ea8a62c66c0460442212ec64a82099b064b3a92009a5dc132ec860a2494102cb4289821266406f0ca4628098e9133c292009a56a12cf0a2608496481c33a29081a381230cea862047860cc3b2a09181d10270eca4862081006f81182285410c30894167) (N Z
 (U 0x8ca62ccaa6e604802a46842112ca64802f0d02cc3aa19083ca406d0ea86420f4881c33aa19083d59070eca86420e7205f81142488c160460c42882c0a9) Z))
 (U 0x4ace68a2ceaec48c0284a08664212eca6820467510cbb1aa08119cc230ec86a420679064c32a190099b40b30c86a04266301bc321a90819da18d0ea864025b482bc321a8109912070ec86a04263a21f8098112320b01502c127) (N (N Z
 (U 0x6a8cac64a8820ca048266420f0c6a4280e78897811821851128308940c80e029) Z)
 (U 0x2339028a23a3a9a31198b029084bb21a9082eec1930ca84620bb1033c32291882eb2290ec8a6204ba288bc32a11882e4a0de0460941484c0a4228160a8) (N Z
 (U 0xea6ccac80a24084826642112ca6482101702bc321a900c08a13e04509122858118308b02302604a) Z)))
 (U 0x2412a2b3a1bb291a3013aa0981890844ba9a108119c190f2a68240467053cc2a09900e3c0d12ea8460245902c3caa1018916406d30a4286037883343aa1180910a0acf0a8406244281bb42a10980dc1250cea8602445248bb429a090119114ed0a8406243841bc32a11880dc0a90eca8620445228bc329a108119098f0ca8460243822b43aa099009402cf0ca864022e40abb42a18108b9026d0ea684202f407343aa19080ba00fe04608c148310522a6) (N (N (N Z
 (U 0xc82ee284c408a668ac6440a2212f0a86042df310cc31928a037c41530ea84260db101b43a9a10835b20b0ce8a6204d6048bc3128a1835708cf0ca86420c7012c3b2299082dc80fe0428942245111838092108) Z)
 (U 0x13ab32392a099a1aab021910884c329a1082a341930ea84620a67033c32298902a1224f0c8a6204a7e88b43aa118829da0de046094128310b0128160a8) (N Z
 (U 0x32322ab1b19a921a09081084bc2a08193e7c06d0ea24860fa0833c32291883f28a8f0ca86420ede03f8118418942225212431092089) Z))
 (U 0x3b09129baa09a32029b2281891084c329218820e41930ca6802478904cc3aa098120dc0b30ca8406281101b43aa09811e2a0af0ca840626b881c33aa10819c29430cea8260480a42c3b2a101899a8472eca6842065006f8118250450c82882c147) (N (N Z
 (U 0xaec86c8a86a0a640682244210cea48260f13054b3aa1018bbf4070cea48260ece453c3229081bae8a30eca84260e6209f81182448c1424a0d02301a0a9) Z)
 (U 0x2b1939b08ba2ab281a00a190904bc290a1830b40d2f0a84620bf902cc3aa10982ed406d0e8a4260c6c893b4229908311222d0ea84260c6e81cb3aa11882d410b0eca86240aee09cb3aa190829980fe043092160450c42a052128) (N Z
 (U 0x33a32a19909a9aa08011084c3aa118840dc06f0c864a0304282c3b1a29084109150ec8a642101605bc32a1180c0580fe04490c250891424a0c4288980aa) Z))))

set_option maxRecDepth 100000 in
private def aTRLLLLR : E19B.Tree :=
  N aTRLLLLRL (U 0x3a31b29c1b2098baa92921900b390a004c3a921880884192f0a8624021d054c3aa1908084412f30a8264021d0344baa118808440b0f2a8426021b01b43a28990087a28d0ea8264020e88b43aa099008620cd0ea846201e082b3c2a09180832070ce8a624021e4c433aa18900839230cea8624021845433aa1908078112ed0a8426020c41c3b2a190088a0c330ca486202262643b2a190807b092f0ca846201ec22bb42a10980700470eca864201bc0e43b2a190805e032f0ca846201780ac3b2a190806301d0eca8642017a06c33aa189005d816d0ea8264017603f8118250520a4385) aTRLLLLRR

set_option maxRecDepth 100000 in
private def aTRLLLL : E19B.Tree :=
  N aTRLLLLL (U 0xab1ba1a2bb1292318a1a39b092810804c3299208033c4930ca264080cd10cc31aa108033c3130c2a46080cd08cc31928a003341530c462a800cd034c319082a032c06f0ca648200ce923c3289902033242f0c6a84200ce8c3c30a9182033222f0c64a2800cc853c3118aa003320cf0c6420a80ca81c3b2992080339490eca264080cc50c3b1aa1080339310ec2a46080cc48c3b1928a00331150ec462a800cc4343b19082a0329070eca842600c821f80340a81901a2c5) aTRLLLLR

set_option maxRecDepth 100000 in
private def aTRLLLRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x29b229a8280a110999084b3a10a9841740d0ec864a0305b02f8114248891424a114380982183204b) Z)
 (U 0x2a8e28c6ac68caa6040648242130c64a280c3d05343a9a08132da42d0ea46802cb082c3b1a92083270a9e044889160460d021832088) Z)
 (U 0xa428ce2a4ccae886ca40608624210cea8620488d10c3b1a9208222c290ec64a82084f0643b1928a02224152ce68a20480904c33a19280a09c0b0ec6a208488701c33aa1081a21242ed0862a046b282b3c218128a20a070ec64a28087625433a1a90815601b0ec8a62405ea05f808c150430c8288641a7) (N Z
 (U 0x264ecaa6c40c8a20864482612f0a48260f2d0544ba90a183be40cd0ea60482ec681f8110a488c1444a0d02901a069) Z))
 (U 0x2830ab0c009b9aaa2393a3182191084c329218815141930ea68420511054c3a9a10093441330ea4682051b02cc3a91a08127406f0ca846205448a343aa1908144224d0ea864024d088b43a99208146a0ad0ea6482049c81c33aa190092e1430cea864024e048cb3a9a1009381130eca6482048021c3b2992080e38470eca846204040ac3b2a19080d80272eca4862040406cbb29a1080d8017e04609410c320b0266) (N (N Z
 (U 0xe84c8a422a8c6a802646420130ca68402e2b04cbb22899038a40d30ca84062e2101b43aa1900b87a130cea86420e0841f81182445412828898128340a9) Z)
 (U 0xaec864a2c6acc8860a048264210cea84260aef0943b2129882bcc192eca42860a77034bb299200ab6c0acf08a6240aea8943b299200aa988be02485412838094118320c8) (N Z
 (U 0x22890a932b2981a18a10803c31a0a903fdc0de045092222581142908a1183802a) Z)))
 (U 0x30aa1c232ba2bb2b21aa18090191084bc2a19080b944330e8a46202e508cc3a9a1080c1c1930ea864202e304cbc2291880b8c0b30ea8426030501b43a9a1080bfa18d0ea864202a484b3c2291880a920ad0ea8426030281c33aa19080a79430ce8a462029c42c33aa09180c01070ec8a462029e28c3b2a19080a70930ec8a426030021c3b2a190809a01be02604c0c81502c226) (N (N (N Z
 (U 0x208cea2ec06ca646a4608824210eca84620d97123c32a0811b65c430ec8a6402d970c3c3228099365c250eca86240d930543b2298813654130eca82640d950343b228981364c0b0eca82604ce012c3b229890338035e02508a144488e026086148) Z)
 (U 0x313ab2a1232b19900a2b99a010884bb2920982754152cea482069e504cbb290a18276c0d30ea648029ed02cb3a90821a5cc06f0ca864209c28c343aa1081a53a22cf0a4820698e84b43a99200a76a0b2cea4806290e41c3b2a109823e8a50eca864207980d43b2a1900a060330eca8642072409c33a9a1081f20170eca6482076603f81182445412830898207) (N Z
 (U 0x432bab320a831991a020910843b2290983e54250ec426a80f93033c3082921be4406d0e24a608f8084f81142448a122460e02508a089) Z))
 (U 0x2891a38a9b12aa321b281010a1884bb2a10981c54452eca8620470b10cbb2298811c04232ec86a420719064bb21a8901c44152ec86a20470704cbb2992009bdc0af0ca684207168643b21a8901c3a150ec86a20470284bc32a11809a820b0eca864205ce06f80981484c0d02182c187) (N (N Z
 (U 0xc682a426488a0ca048266420f0ca64280ea51143b29a100ba8c42f0c6a8240ea10c3c3229810ba7c230ec64a820e9d067809422858114320a42480e0a9) Z)
 (U 0x31a2329a322a13299108a81884c32a1188309c492eca86204c2510cc32a09902dcc0cd0e8a6204b7888bc31a29082f7a19e0430911504a0e0228160a8) (N Z
 (U 0x2b238a3101a181892a920834ba28981401a0be04510a2448c148488e02181c02a) Z))))

set_option maxRecDepth 100000 in
private def aTRLLLRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x86e48a468a8ea06cc8022644212ce84a602d0304cb3990aa034040d30ea68420bc901b43a990a0306a450ec8a4602cd028c3b2a1908289047e046082950490c8250380c8) Z)
 (U 0x8ec2820c0ec8a6a8cea6460442212ec86a420983064bb1a289025c4152ce86a20496f04cc32a118825e40d30c8a624094901c3b2a109825d2450cea8620496290bc32a1188251a0cd0ea8642093881c33a9a100a4a1130eca8642080e11c3b2a190820b01d0ec8a64206fe05f8118230521243408a1a7) (N Z
 (U 0x1231a9908b3a82a00a1199084c321a9083d641530c86a402ec304cc3299200bd2c0b30ca86420f5501bc3299200bac20af0ca86420e9081c33aa19083d09070eca86420e6a05f811825052130310a22602c109) Z))
 (U 0xa8c26e62ac8442ac0c46a08648212eca6820463710cb39aa0811884232ec84a620633064bb22918096d40b2ce86a0425fb01c3b29a08118da430ce6a820462088c3b21298818ca190ec8a46025b482c33a1a81097ea070ce86a0425e041f8052130380921502c167) (N (N Z
 (U 0x32899a3122b23298229909084b3a92188390c190eca84260e42897811825051128320940c80e049) Z)
 (U 0x12bb21abab22b29882021091883c32918a02dbc450eca64208b6d10bc31a90a02dac250ec64a820b690643b210a982d9c0d0ce862a04b6502c33a18a812c710be02508a160450c8218320e8) (N Z
 (U 0xc46ac6c2caa802488664210eca6842101f0644b29a090407413e04609422851130320a22500e04a) Z)))
 (U 0x268ceaeac8ae826ac8e2c4600464210eca86420453183c32290980f5c250ec8a420640108bc321289810f4150ec84a20645104bc3210a98113c0d0ec842a0644d02bcb2908218eac06f0c842a6042083343a10a8190aa0ad0ea4028630a81c33a290818cc1230ce84a20642244c33a10a8190b10af0c84a2604182543b2a189008f0270eca6842028405bc32992080ab00fe0230510c22a058246) (N (N (N Z
 (U 0x8ca2ec2ec8a8668ca46420042130e6a8024db308bcb1928a0371c1512e6a8240da701b43a9a090350a070ce6a8420d4642c3b2a19083410630ec86a420d060743b2a19082ed80fe0448942285113029092108) Z)
 (U 0x650eac8c6aac840428206864210eca64208a4d10c3b1a900a293423e0260448c42a0580d00e048) (N Z
 (U 0x1a0a832193291a112b0218884c3a9a1083e44070eca86420fda387811442891230521222508a049) Z))
 (U 0xe86c4ac486ca6ea8a802c02464210eca642807f5114bb2a10819fb4432ec8a64207f30c3cb2921881fc41912ca682047e104cbb298a011f940b30ca820647dd01bc32921881fba18f0ca6820469484bc3298a011f6a0af0ca840627d681c3b298a011a610b0eca8206469041c3b2a10189908470eca8642063c06f8098150320a22502c1e7) (N (N Z
 (U 0xca644aa2c608a8c028664420cf0a68240ef90544b2a1018bb84070eca86204e9a28f81182428c148490d02301a069) Z)
 (U 0x32a39a1321a902991b00892a084c39aa100b1ac312f06a2804b7f02b43a99208309a48d0ea62840ba4834bb2a1180ab804be0444889504a0e0260160a8) (N Z
 (U 0xaccaca664688620840242130ca6824103504cb3a29098413125e04450a26085150428c82c08604a) Z))))

set_option maxRecDepth 100000 in
private def aTRLLLRL : E19B.Tree :=
  N aTRLLLRLL (U 0xac2e8c8ae20b0ae68a64c82c46640212eca64820203124b3a918a0080c452eca8620420110cbb1aa10807fc312ce6a42801fd094bb22988107ec232ec64a8201fd064b3a1a80907ec132ce264a801f9034bb22918087640b2ce84a0621d901c3b299208080a490cea462802029143b2a18810802430ec6a84201fe8c4339a90a007f2250ec8a62041fa88c3b192a0807f2190ce86a0241fa84c338992a007e20d0ec8a46021d882c33a128188762070cea682401c441c3b2a190807108b0eca8642019e1343b2a190804f84b0cea6824013e11c3b1aa10806a8330ce8a624012a09c3b21a90804a81b0eca8642012803f8054128380943e5) aTRLLLRLR

set_option maxRecDepth 100000 in
private def aTRLLLRRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x30b0199a282128910844baa1908419c07e04490c25088a0c51128448e02508a02c) Z)
 (U 0x31ab9ab9212b329009822099084c321a900b12c1330ea86420c0101b3c2a189032fa450cea86420c9a41c3b2a19082b3047e0460829484c0d02901c0a8) Z)
 (U 0x8ca46e6ac4aceaec8608202644212ec8a62408d1094bb2921882144192eca68240843054bb29a100a2ac132cea62840859034bb299200a32c0b2eca864208ad01bc32a1908233a24cf0a62840752833c3299200a2f20ad0ea8462088481c33aa118821d1070eca6840287224c3b29218815d01d0eca8640263206c3b2a190818a8170cea8462063603f80941484c0c42a062227) (N Z
 (U 0x8a6c846e4c6408a02a64282112e86a402f0504cc3aa1180bc340ad0ea86420ea681c33aa19083b49070eca86420e4c05f81112488c160460d02882c0a9) Z))
 (U 0x192bb23122a3293201b21881a9084bb2a1881169c432ec8a46205a90a43ca9920816940ccf0a6482059283433aa1881167942ed0a6482059c4378098130320540981a0c7) (N (N Z
 (U 0xca68a680acc826a24468042130c6a4820e4d0a4bb229081b90422d0ea68402e3884f8114224521303808a1181c069) Z)
 (U 0x2b3a191ab0ab23082a012199084bb2a11882c54292eca42860b0f034bb290a01ac340b0cea42086b1301bb42988212afa070cea62084afc41c3b298a1029000fe024858118308a4150320e8) (N Z
 (U 0xec8aa40ac8262486680421e04489422450928380940c80e00a) Z)))
 (U 0x8c2a4ec8e2a84c086a684ac66024210eca648203f7124bb2a10818fcc432ec8a64203e50c4c32a10980f34252ec8a24063b708bcb2920980fbc14f2ca428603d90344b2990208efc06f0ca48260336853c3290a180cca0cf0ca6408231c81c33a299080e11310ce8a260431648c3b2a10980e78870eca862402b60d43b2a109809f027e0260510d02a01a206) (N (N (N Z
 (U 0xe0ca0ca8eae4ca2664684802210cea28460dd5053c328a101b73c130cea24860dc3033b4281209b6cc0b0cea24860d6e433c32a190834a8b10eca86240b600d433aa09902db02de0460912185412232086108) Z)
 (U 0x28a6c4c42a2ea8ac84068642010eca28604a2710c338aa181289c230ec86a240a2705433a18a90289c0de020652130340a81901a088) (N Z
 (U 0x8ac00aca6a6c86462840242112ca84602fbb0a4c329a0813f041312ca42806f9902bc32892183dd20d0cea82064f7a41bc32a19083aa02cf0ca86420e9e03f81112428c160460c8288940e9) Z))
 (U 0xca68ac4ec846eca2608a4046282130ca486207b5064c321a8901ecc1530ea6840278f04cc3a992081d840ad0e6a48207aa8a343a992081c7a0b0cea8640270c50cb3a9a1009b01132eca4862061c06f8118250430c82c026127) (N (N Z
 (U 0x290a0aab323219801a1092883c3292081bba4130cea24860ee503433a810a1bb84070cea24860ea6437811824885150488c422838089) Z)
 (U 0xca8ec8a6ac862a60c40648242130e6a8420c5f0c33c2a1081b05242d0ea64802b9282c3b218a902c988de044889160460d028816088) (N Z
 (U 0x2b208b32a28181192099083cb21a8814094132ec8624a102f01bc3292180bfa81be04488a21450930340a22306406a) Z))))

set_option maxRecDepth 100000 in
private def aTRLLLRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xea4c4ac8a806ea8c26682044212ec68a420d3f064bb292018b494152ec86a024d4104cbb1a8a1035140d0ec8a2406d2888c3b1aa108349a190ec86a204d3084c3b2a190832101de046091130428d02a086108) Z)
 (U 0x82ec6acea2860448c4a864a2602130ca684209bd064bb21a890257c1530ca684029bb04cc32a118826940d30ca8624094501bc32291882632290ec8a620495088bc32a1188252a0cf0ca8642093a81c33aa19082391070eca864206c211c3b2a190820e81d0eca864206c005f8118250521302908a1a7) (N Z
 (U 0x38b1a92b09b29a000a21190843b2290983d5c24f0c8a2406f5708bc329a0813da4130eca62840f690343b2a08193d4c070eca86420e1209f80912305092838094228580c9) Z))
 (U 0x2a312b9a23a98232a1a8b098110844ba2918818e428cf2a84260638914b39a28901761152ce68a02465444c3b21a9081760990ec86a20465424f8114230520a41880e0c7) (N (N Z
 (U 0x12a3b83292a309189a1a01084c3a9a08139c412d0e8a4620e4c8a7810924252130380981500e049) Z)
 (U 0x2b0b9133222a199a29a80910843b2a19082f8c60cf0a84206bd310bc32290982f84250ec64a820bdf0643b218a902e140ced0682a04bb102bb41a0a812c810be02508a1444c0c8288160e8) (N Z
 (U 0xbb2aa21831201aa18910844b2290984048a5e04430c2448a160450c82480e02a) Z)))
 (U 0x304ea8e28ae4eca684cc60a860422130ca486024d1064c329a090136c1530ca826404a9034c3a8a18113340b30ca860424d901bc32a1188132a28f0c8a40264c488bc32a099013220cd0ea286044d282bc32a18109302072cea482064b650cb3a921809299192cea286044a242c3b2a181090e0470eca864204360e43b2a19008fe82b2eca684203c00743b2a19080ef80fe04609412432092246) (N (N (N Z
 (U 0xb3ab0a3aa2291b019192a00884c32a1908379c1930ca86420df70544b229900b7dc1312ca84620df7034c3229180b7dc0b30ea86420de301b43aa1188356a070cea86420d5a41c3b2a190835f8990eca86420be6073c3229900af981b0eca86420bc605bc32a11882f180fe04609223054128310a21a8) Z)
 (U 0xca70e8a8e6c28c402a064864212eca86204aab10cbb1a90a02aa4252ec64a280aa7054bb09182a29bc070eca86204aaa90c3b1a90a02aa2250ec64a280aa68543b09182a29ba07e01444c0d02888c1a01a108) (N Z
 (U 0x2ea2088aa8c64c668a0442210cea86420fb448f8112430942285111838086029) Z))
 (U 0xa2ce2aecc8a6c6ac84084066242130c8a4260853094c31a8a0120240b12e8a206483501bc32a1081a15a42d0e6a82046e484b4ba29018a112070ce64a8206ce464c32289811f888b0ec8a64025bc06f8114228488e02504c127) (N (N Z
 (U 0x22b93212a3032898190a18904bb229900bc8c22f2ca42860efb0333ca980a13c3c06d0ea62480e9e81f81142488c1444a0c22901a089) Z)
 (U 0x3b21a28b22b082b2920091990844b2192882d040d12c684a02b2702bc3229098320224f2c864a20c90833cb1a8a0131f20b0eca84206b3850c3b2a1180ac084be046094128310a2260160e8) (N Z
 (U 0x420c026cc66a6a02884421e04610624484924428d02a08600a) Z))))

set_option maxRecDepth 100000 in
private def aTRLLLRR : E19B.Tree :=
  N aTRLLLRRL (U 0x128b0ce906aecc0a8486a284626042130ea8620426510cbc21a89009a4152f086a20426104cc3a99200897c0ad0ea8620426490b3c21a89009a214cf086a20426084b43a99200897a0b0ce86a24026645433a1a8810969130cea6480225c42c3b29920089608be01603404c0e026186) aTRLLLRRR

set_option maxRecDepth 100000 in
private def aTRLLLR : E19B.Tree :=
  N aTRLLLRL (U 0x2c3123a0a99422c12a3983218b2819084c3aa1900844c4330e8a6240121094c3a299008404232f086a240121054bc21a90084041330ea6480212302cc3aa1908040c06d0ea8640211290b43a29890048224d0e8a640210088b3c21a890048214cf086a40210084b43a99200848a0ad0ea8642010281c33a1a8900461150ce86a4020ee44c33a91a0084710b0cea684200f041c3b2298900460a50ec8a64020ee28c3b29920084708b0eca864200f021c3b2a19080380270cea684200e005f80580d013038305) aTRLLLRR

set_option maxRecDepth 100000 in
private def aTRLLL : E19B.Tree :=
  N aTRLLLL (U 0x4ec8a28c462ea48c6a490e8064e6ca02212eca68420073144bb29920801cc492ec6a84200710c4bb1a920801c42930c8a206406f094c322881181bc232ce62a48006d054b398a90201b4132ce624a8006d034b398928201b40b0eca684200729443b29920801ca490ec6a84200708c43b1a920801c228f0c8a206406e893c322881181ba230ce62a48006c8543398a90201b2130ce624a8006c8343398928201b20b0ce62a48006a4543398a90201a9130ce624a8006a4343398928201a90b0ec8a20640642943b2288118190a30ec6a824004e0d43b1aa0810138330ec6a284004e0b43b1a8a0101382be0160260463c4) aTRLLLR

set_option maxRecDepth 100000 in
private def aTRLLRLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x2328ab01182992209908781124309422850924310a22601600b) Z)
 (U 0x232bab20ba2a201329809991084bc0a1029af2406d0ea64280c129133c120829b2ba070ce842a06c8442c3b289a1029e00fe044886160450c2290320a8) Z)
 (U 0x32298b8939b124189023282a19084bb2a190821ac452eca8640285510cb3a2990821ac252ce8a640285508cbb21a900a19c132ce864a0286702cbb2a1908218c06d0e86a40278084b3c2192809e020ad0ea8642071681c33a299081fd9070eca864207f621c3b2a19081898470ce8a642062609f80981484c0d02a01c1c7) (N Z
 (U 0x2caa8a6c8c846448620ca20f0c8a4260f37094bb229900bc8422f2ca62840ef503781142488c1444a0e02181a069) Z))
 (U 0xa2ce4a8c82eaa4a66c88e64264002130ca8462051d0a4c32a188114f42330ca8264049f034c3289a0113340b12ea8604250f01bc322989014d230d0e8a602452888bc329a09013ea14d0ea860424f881c33a9208194e1430cea486024fc46433a8a18113790b2eca82640482233c32a18109160470eca864204560e43b2a190090082b0eca684203520743b2a19080d400fe04509212438092246) (N (N Z
 (U 0x6ca8ac84c8a6a680226442012d0a40628e2310bb4129820b88a252ec64a820e18267810c2484490c380861502a069) Z)
 (U 0x12a3322928219c0ba2899901084c3a299082b9422d0ea68420a6290b43a1a9082b72132ce8a6420aca48c33a1a9082ac113e04508a144380980d00e0a8) (N Z
 (U 0x231aa329aa1a00909190804c32a0091bfb406f0c8a2064fec81c3b29a1083fa119e043092142490e02488c1502a06a) Z)))
 (U 0xac28e682ce8ca26c8aca08640644212d0a864022f510cb3a129880bb41930c86a2402d9054c321a8810b5c130f2a648202d5034c3aa18900b4c06cf0a6482028883343aa18900a1a070cea864022f250bb42992080ac10d0cea862402ae41c3b21a8900a30950ec86a20428a24c3b2a18900ae0870eca684202680743b29a108098017e02504c0c81902a206) (N (N (N Z
 (U 0x102ce42804c66ac6a8468a204212eca48620d91064bb29209836341530ca68204d8304cbb29920834a40b30ca64280d6501bc32a1098358a24f0ca48260d88853c329a009360212f0ca84260d2c81c3b2a118834610b0eca86420b4c06c3b2a1890323017e0460921444c0d02888c188) Z)
 (U 0x2b0828842b9aa12a23b09a1901084bb29218827a4192ce4a82609e9054c3aa190826b41330ea8264097b02cbc22891825ec06d0ea8642095090b3c229890254222d0ea864209ba84c33a2891823c9070eca826408f222c33aa09181d70470ec8a264075c0ac3b2a19081ec81b0ce8a62407b205f811820c52130340a41c7) (N Z
 (U 0x24d0e8428ca60a66a80244210cea68240f851143b2a1180be1c430ec8a6420f87094339a8a013e14230ec64a820f830643b21a900be04130ec684a20f81037809223058114428d02a0860e9) Z))
 (U 0x21b392a93a3a1b32310198090a8843b2992009b7c490ce6a84206dd0c4339a90a01afc250ec6a24086ad08c3b192a081b6c190ec82a0466d904c33990aa01b2c0d0ec64a8206d68643b20a8119b52130ce642a806c4834339a90a01a61250ec6a82045e40cf8098150428a825046187) (N (N Z
 (U 0x3a33291a9aa20a8982119084bb2a1081b9ec232eca42806e7902f8114242521302a0861901c049) Z)
 (U 0x1aa3a9b221b18b1812809292084bb2a18903074452cea86402c0f10cc3aa19082d94070ec8a6402ba688c3b21a900afea12d0e8a6240be881cbb2a19082a2047e043092150490e02281c0e8) (N Z
 (U 0x2b20b29b2a02011a9099084b3992882403913e04490c25088960430942284602a) Z))))

set_option maxRecDepth 100000 in
private def aTRLLRLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x193a21a923a32832a1808991084b3a2990833d42330c642a80cfd034c32a18902e7406cf0a48602b6090b43a12980b3aa130ce8a4602ce448c3b2a1908285047e045089148450e0228380e8) Z)
 (U 0xa2ec68a2ce86c6a4c08a44860220f0ca4268096311433a918822584430ec6a482095f0a3c32290982574250ec8a620495b08c3b192a082564190ec84a26095705433a1a881255412f0c820a4695302c33a1a8812361130ec6a48209062a43b2a11881a802b0eca4862069e06f80922305810c340861a7) (N Z
 (U 0xca2824aca40a6c60488264212ec6a8042e9908c3b29a100ba62430eca86420e8618f811423051128320a42480e069) Z))
 (U 0x824ac6c8a4ca8ecaa02c606448210eca8642061f1843b192a081764190ec46a28061d054bb1a2881182412f0c642a8061b03343918aa016aa0d0ce46a2805d045433a1a88117b1130ec86a4205920778094128310b012826127) (N (N Z
 (U 0x6c8eea6c088a24a2084664212cea68204e3d04c3b2a1881398a232cea68204e5444f811825051128308980d00e069) Z)
 (U 0xe84a6c8ec4caa8a028024664210eca68240b2d1443b2992082cac490ec6a4280b290943b190aa02c9c0d0ec482a06b2502c3b209029ac8c06f0c6248a0b208343b120a81ac7a0b0ec8240a6b1c81c3b2a190829b80fe026051118308a825032148) (N Z
 (U 0x292312a2832180a190990843b292098402c150ec86a20500704cbb299200c00c0be04609223054106310a22602c06a) Z)))
 (U 0x232c22c0a9b9109b80b329218190a04bc28a118103c1530ea486203f504bcc289218103c0d12ea468203f502cc3a921880e4406cf0a8246040e89343aa11880fd222d30a4286040e8334ba992080fd20ad0ea8462039081bb42a10981039250cea864203f448cb42920981039152cea684203f444c33aa19080e41070eca8642037c28cbb29a1080df092f2ca6482037c22c3b2a19080bc0272eca684202f005bcb2992080bc00fe046094148310382a6) (N (N (N Z
 (U 0xca0e2ca2caae82c846860446212ec8a6420deb094b3a29900b7942330ca84620ddf034b42a1900b71c0b2f0a86420ddd01b3c29a10834aa070eca84620d882343b2a19083118270eca68420c180743b2a190830300fe0450922305112838092148) Z)
 (U 0x10ae84ccae880caa82426606420f0ca82406a4710c3b228811a91c22d0ea84206a4490c33a29009a91123e0228510e0248580d00e088) (N Z
 (U 0xc4824a8e66864ac6a80024210ec8a6240fdf094c32a19083f5c22f2ca62840fcf034c32a18903e6c06d0ea86420f7e81c3b29a1083df1130eca86420eda09f81142488c1444a0e02508a0e9) Z))
 (U 0x2cae8a2cce4aa80e2c668064824130ca482606ef054c328a0191bac1312ca248607cb0344b280a191f240af0ca842606ee893c32a08191baa22f2ca428607ca833cb2882191f220b0eca8206472448cbb28a0191c91130eca208647ac42f8118250510c821838167) (N (N Z
 (U 0xa3aabab82299319b20901084b390aa01bb74130ec642a80f0703781182508a1444289821834049) Z)
 (U 0x39098a33b11a82a9b2021189084c329a108313c192eca86240c41054bb29a0813144132eca82640c6f03343a9a108302218d0ea68204bf884c3b2a19082b681de0460891484c0d0228460e8) (N Z
 (U 0x30ab229b21919a80209108433a9a108412951e04450c24884924428e02608602a) Z))))

set_option maxRecDepth 100000 in
private def aTRLLRLL : E19B.Tree :=
  N aTRLLRLLL (U 0xa6c48e68ec8ec48e4a6cb0a86020422130ea864021c110cb3a29188063c2930c8a62401bd094c322988105e42330ea684201c3064c3a9a10086fc132f0a846201bb034bc2a118085c40b30ea862401b701b43a9a10806d218d0ea684021ac84b3c2a118806920ccf0a8460214082b43aa1890068a070cea864021b050c33aa118806990d0cea8460213442c33aa18900669070ec8a62401a82943b22988104f0a30eca684021ae24c3b2a18900660870eca864201200b43b2a190803502b0eca8624010009c3b29a10804401b0cea8642010403f809813032054365) aTRLLRLLR

set_option maxRecDepth 100000 in
private def aTRLLRLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x30289aa9a1a31208110843b2a19084194190ce8a624106505343aa099041940d0eca8642105e07781182488921251130428d02a08608b) Z)
 (U 0x486ea624e2acc60aa80286442130c86a420c59054c321a900b31c1330ca64820cc3034c3aa190832cc06d0ea64820c5483343aa19082da2070cea68420c8841c3b229900b280a30eca86420a9809c3b29a1082bc817e04608c1504a0c42604a148) Z)
 (U 0x8ec668aeca686caac6084024242130c6a48208c70a4c3218a811b2c0b30ea804628bf01bc3212898228214f0c68a2046a484bc3229018a21a070ce64a82076446433a1289822a1150eca8420688030c3b29a10095e81b0eca8624064605f8114248488b023064167) (N Z
 (U 0x2c8ac2aca88a40406866242112e8a4260ef509343a92018baf2070eca86420e7e09f8104a508a1444c0e02304a069) Z))
 (U 0x229ba923233aa299190b201188804bc2a189016141530ea8642057f04bcc2a099016140d12ea8462057f02b43a2899015f222d0ea8264058283343aa1188159a0b0ce8a624057c48c33aa18901609150cea8642056644c3b2a190815b892f0ca8462056e22f8118250520a411838187) (N (N Z
 (U 0x32b9a312aa1b2820819219084c321a90838c41330c86a420e3624f81182504c0c42a04a0981c049) Z)
 (U 0x6a2cc846c84a8ca0a80426642130ca48062a8701bc32a081929e2070cea64208a9a50c3b2a1810a93047e046094124320920a81c088) (N Z
 (U 0x8c6aca28a60a04624864212ec64a821001064bb11a8a03ffc15e046094130430c42a0921282604a) Z)))
 (U 0xa6c2484c28eaac6ee8c8a0460264212eca648203a3124bb2990a00e844530ca8420639f10cbb1aa1080e8c312ec6a24803a1094c32289018e7c232ec84a02639d04cbb1202898e740b0eca648203a29243b2990a00e8244f0ca8420639e90c3b1aa1080e8a310ec6a24803a0893c32289018e7a230ec84a02639c84c3b1202898e720b0ec84a02630844c3b1202898c210b0eca628042aa12c3b1aa0810aa833e0160340a82181c286) (N (N (N Z
 (U 0xc2aeeccaaec60a8486684204212eca68420dc9063cb2a18903714152eca68204dc304cbb2a1180b6dc0af2ca84062daf01b43aa09183562070cea84602d2c42c3b2a11882e602b0eca86420ba206bc32a18902fc017e046092230541243088c148) Z)
 (U 0x2e8a4cc6428ac648a6082642012eca28604a0510cbb0a9a012814232ec86a240a05054bb1a0a9028140d0eca28604a0490c3b0a9a012812230ec86a240a048543b1a0a9028120de01484c0d02a0861901a108) (N Z
 (U 0x3290a329181a9b21a29009083c32920983f0414f0ca42860fb10343b289201bef40b0eca62084f9701bc3298a103dea0d0ce8a4026f7c48c3b2a1900bad02b0eca86420eb803f81182428c144460c829092109) Z))
 (U 0x3a9b033a32a1b2a12129910089884c32291881c842912c8a40267a108bc32298901cea30d0e8a402676a88bc32128189b6a150cea4620877650c33a921809b71190eca8642060a0e78114248490e02480e107) (N (N Z
 (U 0x32988aa1a2aa1830211099084c32290983b64252ec8a6204ed308cc32a10983af406f0c86a240eae853c32a1810bada070eca86420e6809f811422851130380922304a0c9) Z)
 (U 0xc8e4c4a8aca8ca0624066284212eca48602c4f064b42a18903124152eca68204c4b04cb3a98a1031340ccf0a86240b5c8543b2a19082b301de0460829484c0d0290460c8) (N Z
 (U 0x2b119b3201aa02288919083cb2a1180c0140af0ca8460302682c3b29a09040a115e04509123052122380982182c06a) Z))))

set_option maxRecDepth 100000 in
private def aTRLLRLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x8a268ea2ce6c8ca048046264212f0a82640c55034bc2a099033cc0b2f0a82460d0501b43a29890315214d0e8a6240cf284b43a290983412072ce8a4620cde42c3b2a19083378930eca86420a380743b2a19082bd81b0eca86240afa05cb3a289902be80fe043092150490c42a062188) Z)
 (U 0xc2aec2ae6cc64aa87008286404212eca486029b1064b41aa09026a41530ca684029ad04cc32a1188267c0d30ea8642097701b3c2a189025d244cf08a624095e85433aa19082371070eca8642075011c3b2a190821801d0eca8642078e05f811820a52130340a4167) (N Z
 (U 0x8aceec8aa8a86400224664212ec86a204f6704cbb290a183d940d2eca62084ebd01bc3228901ba42230eca86240e0609f811821450928310b0228580a9) Z))
 (U 0x323a12b3b22a93220a9189990084bc290a1819f40cf30a4280667d02b4b99288216f212d30842a0666282cb39928a016f1152d0842a60662437810c244508981a0260c7) (N (N Z
 (U 0x29933b22a2822898a13019084bb29a08139dc12d0e8a4620e4a8a7811824252130290981500e049) Z)
 (U 0x48c22a4eac8aca6608068244212cea68204b9904cc3291a082f540d2f0a46802bd302cbb292018adb4070eca86204bc288bc3298a102f2a0ccf0a64802bc482c3b2a1018ad82072cea68204b2c44c3b2a19082a400fe0460941444a0c226034148) (N Z
 (U 0x6c8a26c2ca4802a846642112c864a2101f034c31a1280c07c0be04609223054128310a22601604a) Z)))
 (U 0x3b12a0a8b3aa32a1b2019ab9181088433a99200929c492eca482604a511433a98902128c430ec6a84204a10c43b229098127c250ce8a240649d08c3b192a08126c192ce84a20649904c3b0992a0125c0d2ce62a08449501c3b1a90a0124a24ed04a260849088bc30992a0123a0cd0ea8642048c81c33a9890211d9430eca6482042213433a9a1080c68470ce6a84024200cc33a291808e9827e02504a1143808a266) (N (N (N Z
 (U 0x23b1b21ba190932a12929800883c321298837c4190ec682a40dd30343b29920836ac0b30ca64280ded01b43a9a10835320b0ce8a6204d5048c3b2990a03640c50eca86240b8e11c3b2a19082ef80fe046094224521142a092128) Z)
 (U 0x102b21b21932228b298a8119084bb290a182a84452eca86402a9f10c3b2299082a2c250ec64a820a99063c3229908295225e024854128380940c80e0a8) (N Z
 (U 0xcaa6c8866ca8a44486020220d2ea62804fa090cb39aa0903e81250ec64a820fdc26781124308a2145410a38086069) Z))
 (U 0x2129b3baa329399a300aa0109908433a98920210c450ec6a28408430a43b192a082104190ce46a2808410543b21a8812094132ec862a4083502cb39a092820d406d0e86a2046d484c339a09281f59070ec862a407d622c3b21298816d01b0ce48a2605b405f80831484c0d029062187) (N (N Z
 (U 0x6ac88cc8a660a6404a2248212ce8a4260f01093c3229081bc84232cea64082edf01c33a920983ab9150eca84260e5c09f81142448c1424a0e02301a0a9) Z)
 (U 0x91b9a90a332328129822189084c3a9920830c40d30ea84602c0902b3c229890316224f0c8a6402c4688bb421a90831d2132eca86420b5622c3b21a90829b01be0430921504a0e0250460e8) (N Z
 (U 0xe24c8ce6c0686a80a2442130e68a02503b01b4ba29900c0ea0b0cea6824103a4343b2a190840700fe04490c26085150488c42a09208a) Z))))

set_option maxRecDepth 100000 in
private def aTRLLRLR : E19B.Tree :=
  N aTRLLRLRL (U 0xe4c86aeac4a84c46ca86a864022200f0ca6248024b113b4289902092c430ec6a284024b0a33c0a9812092c230ce62a80424b0634389a821092c14cf02a604823e88b4389a82108fa14ed0a2640823e50c3398aa0108f918f0ca6248023e3143b1a8a1008f8a9e0248490921c00e186) aTRLLRLRR

set_option maxRecDepth 100000 in
private def aTRLLRL : E19B.Tree :=
  N aTRLLRLL (U 0x4ca68e6e84acc8e28ecac0846640a2212eca6482010b124c32a10980424452d0a4820610910cbb1aa108041c3130c8a42060fd08cb421289803f41530ea860420f901c3b299208042a48f0ca84260108913b42920818422430ec6a84201068c3c322908183f222ed084a2600fc85343aa181083e2070ce84a2600ea45433a920098399070ec8a42060ea28c3b2a10188398870eca860420de11f80580d00b01a265) aTRLLRLR

set_option maxRecDepth 100000 in
private def aTRLLRRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x466224ca0082488664210eca8642105803f811142890a1848914320a42487002b) Z)
 (U 0xa4c68c24c86ac604a808a624212eca84620c470a4bb290a182d8c0cf0ca68240bfe8543b29a0812e5a130eca68240c982543b2921882a701de0450921444c0e0228260c8) Z)
 (U 0x2ba12293b212b28ab182300999084c32a1081a2644330c862a046b902cc3aa0118a2cc06f0c84a2608ae853c31a28811e3212d0e8a40628a681cb3992a081c41190ce84a2608964543b21a90095881b0ec8a624067c05f810c248488d023064147) (N Z
 (U 0x4cae84c84a066c2086a24280d0e64a280f3d054c3a129883c2c1312e846a20f1d02c33a299083a71230ce6a4820e3e0af81182488c150430a4260460a9) Z))
 (U 0x1308cae46ea8ca8648c264026420130ca8240655710cc3229098155c2530c86a420555064bb12a081954c132eca42860553033c32a0901955a42f0c8a4260556893c321a9081552190ec4a820655284c3b290a18154a0d0ec86a4205504643b12a0819539130eca4286054e43780580c82c0861502a1a7) (N (N Z
 (U 0xa3ab1b89b1aa8a0192110803b41aa08138a412f0ca62840e290333c2a081938b406d0ea86240e0e81c33a29900b829130eca84620e0a237809821852124308b01502a0c9) Z)
 (U 0x13a22b1b2291b30a2899181084c32290982bec2530ca62840a670344ba99200ab4c0ad0ea48620a8c86343a99200ab2a0be045091128320b0188160a8) (N Z
 (U 0x8c2aa8c6a6a40628486421e0460941424c0a42604c0a81600a) Z)))
 (U 0x20c86eac828ae6a84ca84c64402620f0ca648203631243b2918a00d84452eca8620435110c3b1aa1080d7c30f0c6a428035d093cb2299008d6c230ec64a820359064bb21a8090d2c12d0e6a4280356893c32299008c8a230cea4628033651433a9a0090c71430ce86a04231444c3b1aa1080a6833e02504a0e02500e1c6) (N (N (N Z
 (U 0x8e2ce8caca606a64486a0824212eca84620d970a4bb2a0099360c252eca24860d35034bb290a01b5640b0eca86420d968c43b2a0819360a250eca28460d348543b292081b562130eca86240c960d4bb2a099032582de045092144488e026086148) Z)
 (U 0x1a8b13b9389ab2932a0a1a0190083c32a189027cc44ed0a682049f310c3b22990827cc28cf06a80249f308c33a1a900a7cc18d0e68a0429f30543b2a190826b40d0cea684029ad02b439aa010a6b406d0e6a804291481c33a9a100a4510b0eca8642091423343aa18109dc8470ce8a64027720ac3b21a9081dc81d0eca8642073603f80922305412438092207) (N Z
 (U 0xbb112aa3a982b19a20811083c32920983eac452eca82406f9d10cc32a09813ea4070eca86420f4c11f810c24888950430e02508a089) Z))
 (U 0x4ae6c88c648ae4602a6ce0a248210eca8642076918433aa10819d9c430ec84a6207650643b2128981d8c150ce86a20476104cb3a98a011d140b0eca6208475701bc32128981c3a14cf086a0246a284b43a990209aca070cea6280469042c3b29a10096b01b0eca682405b605f80921444c0d02882c1a7) (N (N Z
 (U 0x2b3892312b2982282190990843b1aa1083b0c310ec8a6402ea908c3b2128983b04150ec842a60ebf033c3291820baf406f0ca84260eb281f809821854124310a82484a0c9) Z)
 (U 0x1aa3b3aa21b1009a9b009292084bc29892030e4452eca86420c0b10cbc2a09182dc406f0c8a6420bd088bc31a289030b214d0e8a4260bb081cbb2a10982a2847e043092150490e02301a0e8) (N Z
 (U 0xc4ac2ac0c8868a06246421e04610625089148488942284600a) Z))))

set_option maxRecDepth 100000 in
private def aTRLLRRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xca4868caea6ca082c60248642130ea48620c49064bb292009b3fc132cea40826cff02b43a921883012190eca28640a260743b2a1900ac581be0444819484c0d02a0620c8) Z)
 (U 0x8eac8ec4eac4aea64206860248212ec8a246098f094c3219288259c0d30c6a280494702cbc229180a5a4070eca8420698e90bc329a090251a14f0c68a40296684b3c2a190825a2070cea8642092a41cbb2a1180a2704b0ec8a642089c0d43b2a19081c10172ec8a460270403f811422858118310a21a7) (N Z
 (U 0x230ab232a9a320101928990843b21a8093c44130ce6a4820f564a781182488c150418a42281c049) Z))
 (U 0xe26ac882a6ca828ea80c4046642130ca8642065710c3b1a9208196c28f2c842a606590344b21928099340b30ca6428064701bc3210a9817d20cf0c864a205e682b43a990a01912070cea642805e441c3b2a19081908c30eca8462059c03f80981482909815032167) (N (N Z
 (U 0x10ab2ba11bb230a0219299084c321a900b9dc12d0e8a6204e3a88f811821852130308a41500e049) Z)
 (U 0xea848eac6aa6a0c826062842412eca68240b8f054b3a9a0812e34132eca62840b87034bb298a012e040b0ec8a4620b768a3c32a09902daa0d0eca82604b5e82cb3a9a0812cd913e046094148490a226046108) (N Z
 (U 0xaa330a2a82101218999084bb21928840640d2ec864a0300b02cc32a1908403406d0ea8642102081c3b2a190840000fe04509821852124308a8250320aa) Z)))
 (U 0x2131c3942b2a31bab0229a108189084c32a11880f74292eca84260407094bb2a1081914c2312ca48620465064bb292098119c1512ca428603e70344b298a0110e40b2eca6208445901bc3292188118218d0ea68240462853c3290a180e1a0cf0ca6280442882b43aa1018912a070cea8426033a4943b2a10819119230cea6824046045433aa101890a1070eca8460241e22c3b2a099009102d0eca8640229e0ac3b2a18108b08270eca684202f20743b2a19080aa00fe0260520c42c0522e6) (N (N (N Z
 (U 0x4ca2ec2a4cae062884866a042112ea84602dd910cc3a29180b76422d0e8a6420d3e81c33aa190834f9070eca86420c4e11bc3229908313827e041492230541283808a0c8) Z)
 (U 0xa4ec866ea4ac28ca84086246212ec8a4260a69094b3a298812994232cea68420a6d064b3aa0990296c0d0cea68420a6a8633c2a118829520de026051130340a8128160c8) (N Z
 (U 0x2b22a12919299b21a108008843c8aa0193f0c06d2e4a6208f9888cb391a8a03e61150eca64820f2a11f81124309420c5810a29092089) Z))
 (U 0x2bb11b239a2b33ab0a81982091084c3192a081c141930c82a04680504c4b1892a0209c0cf0c8a426080a893c32289019fea22f2c642a80810834b3a0a8119e19130ec6a82046480cf81182504a09422846107) (N (N Z
 (U 0x32290b12322281b01928990844b1aa0903c5c312ec8a6420f0f08f81122508a160450a42480e049) Z)
 (U 0x8ae6c86ec8c40caa820246426130ca84620bcd10cbc190aa0314c0d2f0a82460bf701b43a299082f82232cea84260b4041c3b2a19082be863e0430911504a0c82901a0c8) (N Z
 (U 0x8c0aac6c8a466a08224420d2ea2680503e82c3b2a118840902be04490c25089142430e02608604a) Z))))

set_option maxRecDepth 100000 in
private def aTRLLRRL : E19B.Tree :=
  N aTRLLRRLL (U 0x11ab40030a940bb9a2b202b118a219084bb29920808b4492eca86420215114bb2a19008854432ec6a842022d0c4bb2291880854252ec8a460221508cb3a129880854152ce84a60221504cb3921a8808540d2ce486a0221502cbb2a1908076c070eca6482022c9243b2a19080852450eca8640221490c3b1aa10808b2310ec8a46202148943b2291808852230ce84a62021485433a129808852130ce486a2021483433921a8088520b0eca864201da81c33a9a1080719070eca864201c621c3b29920806c84d0eca648021b212c3b2a19080518470ec6a84201b20d43b1aa10086c8330ec8a462014609c33a129880518170ce486a2014603f805412838098405) aTRLLRRLR

set_option maxRecDepth 100000 in
private def aTRLLRRRL : E19B.Tree :=
 (N (N (N (N Z
 (U 0x23b29911bb23a829b20090990843b2990a0328c452eca86402c8b10cbb229900b36c232ec86a420cd304c3b20929833640d2eca68240c7901bc3229908335a22f0c842a60cd4833c32a18902cba070ec86a420cca44c3b2a1908280847e0250521243809422838168) Z)
 (U 0xbb2a13128ab9b01a91b21a0090843b2990a02444452eca8620490f10cbb2a19082434310eca8462090b0a4bb2a18812424232ec82a4608f5054bb212980a384130ec824a608ff034bb291a00a3c40b0eca846209068a3c32a11882412230ec824a608ea8343b291a00a3620b0eca486028d444c3b2a19081a58330eca846207d80af8094148490e026086207) (N Z
 (U 0xab19b2a32b28190221189084c32128983c741512ea68240f2b01b3c2298813aa2230ec862a40ebe237810a24486150490e02484a089) Z))
 (U 0x2290399a3392b133a8aa208191884b3a990a016cc452ec6a82405b10c4bb192a0816bc192ce86a2045ad04cb3920a9816ac0d0cea642805b29143b1aa09016c2310ec64a8205ae86433a1a88116b2130ce482a605aa83780541283809412826147) (N (N Z
 (U 0xe6caca24a4a8028046c86420ed06a4820e568a7811824252114290980c80e029) Z)
 (U 0xeac46c2aa64cc80a680842642130ca86420af30644b2298902bcc1530ca86204b1504cc3aa09902c640cd0e8a2460a7283433aa099029c90d0eca86204b0624c3b2a190829401de046094130310a812826108) (N Z
 (U 0x2329a332822889182119084c321a8903fec15e044891230541242a0921880e02a) Z)))
 (U 0xea6cc4a8ace46a8e88066ac204224130e64a8203e3064c3a9a0810ebc1312ea648203d5034bc29a0900eb406d0e8a426035c89343a289810ee222d0ea648203fe8333c2a18900fe2072cea482603e6514b3a9a0810ec9132cea682403b041bc32289810d38a30ec8a64022e20cc3b2a19080b1027e0460941282504a1c6) (N (N (N Z
 (U 0x802ee20ceccaa8a664648024210ec86a420de10643b21a900b72c132ec8a4620dbd034bb229180b67c0b0cea86402d3450c3b21a90832c81be0460922304a114340860c8) Z)
 (U 0x6e8a4c48c6848aa66802a242010cea62408a2d10c3b1a90a028b4250ec64a820a35064bb29882128cc070ec64a820a30863c329209828ba070cea62408a0250c3b1a90a02808a5e02604c10c320921502a108) (N Z
 (U 0xce042e2cc6a268a68a80442130c8a6420fc508cc311aa083ec41330c468a20f9502c3b2a19083e01430eca64820ec812f81112508a130430e0260860a9) Z))
 (U 0xa24e270c8ce6c40ae62a8064428130ca86420783064c3aa18901eac1530ca8640277504c4b2a11881f040d30ea8624079d01bc32298901efa24f0c8a640276888b43aa11881ee20cd0ea8624079081cb3a9a0901cc9150eca8640271244c33aa18901b09070eca8642061e09c3b2a190818481d0eca864205c005f81182504a0c42c04a1e7) (N (N Z
 (U 0x3a328b2902319a198a9201083cc1aa010bb7c22f2c46a280ef90578112260861444c0a42480e049) Z)
 (U 0xca2eac86c26ca0a8640628442130ca86420c69064bb2a189031641530ea86420c4704cb42a0990319c0d30ea84620c6502b3c2a099030d20cd0ea84620bd882c3b2a19082d08930eca86420ad40743b2a190829a01be0460941484c0c42a026148) (N Z
 (U 0x10eca80a66a466028284420f0ca6248103311343a8990240cc430ec6a28410330a4338a981240cc22cf062a805033063b409a82140cc15e02508920a52130418e02488c0ca) Z))))

set_option maxRecDepth 100000 in
private def aTRLLRRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xec2a2ca8aca66c0648684024212ec8a4620d6f0a4bb1a900a3594232eca62840d6d033c32a0901b592430ec86a420d4e8643b1a28813552130ce6a8240d164543b2a19082c881de045089160428c82c086108) Z)
 (U 0x1a3b0ab1a9a1a921b113210280883c3299200a73c48ed0a460829cf11343a9890226e4430ec6a84209cf0c4339a90a026e424cf04a06289cf08c3b192a0826e418d0e40a2689cf04c33810aa1a73c0cd0ea6240891290c339a90a02449250ec64a82091226433a90a1822e84cd0e4a82068ba0cf808a2145410a380861c7) (N Z
 (U 0x20932092ab322a00199099084bb218a903dac0d12ea40268edd01b43a12881bd82130ec8a6420e2209f810c2448a160428c225058089) Z))
 (U 0x1ba0a941a1339ab12bb2a01218884bc292098197c1530ea6842065d04bcc290a18197c0d12ea6482065d02b4c290a1818520cd2ea648205da82cb42920981851152cea684205da44cbb29a108177092f2ca648205dc22f8118250520c40e026147) (N (N Z
 (U 0x3a32132b12a0990a9a190084c3a99208391c0ccf086a402e7284f810c244541283809812826049) Z)
 (U 0x10c8e4ac8ce806ca82662a044210cea68240bf31443b2992082fc448f0c6a4280bef093c31892a02fb40d0ec462a08beb02b3c209029afa406cf0a42086b1c81bc32a091829480fe0260861444a0c225032108) (N Z
 (U 0x8c8ac68aa8040a42642620d0e864a2100282c339a2908400913e04490c250891444a0982186204a) Z)))
 (U 0x32c1ba2a33a321a90b01121a91808843b29920813bc492eca842604dd114b3aa108193b4430ce6a48024ef0a4bb22909813b4252ce8a42064dd08c3b192a0813ac190ec86a2404e9054339a288113a4132eca820644e701c3b192a081392190ec86a240490854339a2881124212d0e86a4204e281c339a908211c1230eca642804703143b2a19080c28470ce8a640230a09c3b21a9080e9017e02605410c2c08a266) (N (N (N Z
 (U 0x129b933ab99aa0a310a029900844ba29900b7dc2330ca68420df9064c3aa1900b7240ad0ea86420d6e81c33a9a108361906f0ca84620d8c2343b2a190831a8270eca68420c600743b2a190830980fe0444922305412838092128) Z)
 (U 0x8a6e0486ecae8a2ca8240664212ec8a4602ac70a4bb290a182b2c0d2cea42806a8902cbb290821ab0c070eca42860aac83433a90a01a97a0b0eca42086abe81c3b2a118829000fe0260521243089815032108) (N Z
 (U 0x2b12a92b2939a181922080884c3a9a1083ef406d0ea64820fc082bb429a100bee9132ec8a4260fce2943b2a19083be8272eca68420f1c05f8114428912305810c308980c9) Z))
 (U 0xb3aaa13a930a30223a91818990844b22990821342530ca648207b7034c3299200a0b40b30ea8642081301b43a299081f0224d0ea864206a681c33a9a1081df9450eca8640285a50c33a9a1081fe90730ca648027f022c3b2a190819c8470eca864205d603f81142484a0e025032187) (N (N Z
 (U 0x3392ba23021b0a99a0a811083cb29a0903c4c14f2ca84062f2701b43aa1018ba3a06f0ca84260e3c09f81182508a1444c0c22301a089) Z)
 (U 0x39b12b23b29a0829b2820919084c321a900ad441330c8a6240b2301bc32a1890329244f0ca86402b4c90bc32a18903212070ec8a6402b2a48cbb21a900b251130ec8a6240c7a41bc32a19082c0047e04608c148340a42281c128) (N Z
 (U 0xc4a2caa460648826420130ca4628105901f8106248891424c0e02488c1502a02b) Z))))

set_option maxRecDepth 100000 in
private def aTRLLRRR : E19B.Tree :=
  N aTRLLRRRL (U 0x2b123ba2c13233aba2311898990084bb29081a0aa44330ca8426029d094c322900989d4232eca482602a5054bb2128098a4c132eca2084628502c3b29081a0aa242f0ca8426029c893c322900989d2230eca482602a48543b2128098a4a130eca2084628482c3b2920980a81150ec84a02627044c3b28821189f90be016034086130381e6) aTRLLRRRR

set_option maxRecDepth 100000 in
private def aTRLLRR : E19B.Tree :=
  N aTRLLRRL (U 0x2a31b8ab89bb191a138231b292a010884bb2a1188060c4930ca8624017b114c32a188105ec430ec6a84201810c4bb22909805dc252ec8a420617708bcb21298805fc192f08a462016d034bc22918085b40ad0e64a8201488633c22918804c20ccf08a460213082c33a290980581250ce8a420616048c33a2918805590d0ce8a460215642c3b2a18900508c50eca8620414230c3b2a118804104d0eca8460210412f80981502a016285) aTRLLRRR

set_option maxRecDepth 100000 in
private def aTRLLR : E19B.Tree :=
  N aTRLLRL (U 0x6ea0c8ac0e8668f086ec2484a24c6a40212eca6842009d144bb2992080274492eca6208409d114bb2988120274432ec6a842009d0c4bb1a92080274292ec6a208409d094bb1a88120274232ec20a68409b054bb082992026c132ec206a8409b034bb081a92026c0b0eca6842009c9443b2992080272490eca6208409c9143b2988120272430ec6a842009c8c43b1a92080272290ec6a208409c8943b1a88120272230ec20a68409a8543b082992026a130ec206a8409a8343b081a92026a0b0ce20a684098454338829920261130ce206a8409843433881a9202610b0eca482600821543b2920818208530eca428600821343b290a0182084b0ec4a82600820d43b12a0818208330ec4a28600820b43b128a0182082be016026086484) aTRLLRR

set_option maxRecDepth 100000 in
private def aTRLL : E19B.Tree :=
  N aTRLLL (U 0x23cc301b21043b22aa19138b2990c1aa38804bb29a10800ec512eca6482003b124c32a109800e44530ca8420603910cbb1aa10800ec312ec6a482003b0a4c322909800e42530c8a420603908cb410aa1800e4152d042a80603904cb410a29800e40d2d0428a0603902cc3aa190800dc070eca6842003a9443b29920800ea48f0ca84260038913c32a108180e2430ec6a842003a8c43b1a920800ea28f0c8a4260038893c322908180e222ed042a860038853b410aa0180e212ed0428a60038833b410a28180e20ad0ea8642003681c3390aa1800c9150ce42a80603244c3390a29800c90d0ce428a0603242c33992a0800c1070eca842600323143b2a108180c8c30ec8a42600322943b22908180c8a30eca8642003021c3b29a10800a0550eca6840202814c3b29920800a04d0eca6480202812c3b2a19080080470ec6a84200280d43b1aa10080a0330ec6a48200280b43b1a920080a02b0ec8a642002009c33992a080080170ce648a2002003f8058098603) aTRLLR

set_option maxRecDepth 100000 in
private def aTRLRLLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x2332aa101828a1099908781124309821851122340a42281600b) Z)
 (U 0x2ba1922b291b023092809a19084bb21298832cc192ec842a60b93034bb218a8132c40af0c8a4260b9e89433a99082325943e046092128450d0218320a8) Z)
 (U 0x1aa313b1ac212b32900a182099084b3aa109821a4452eca8642081b10cbb22918821a4292ce8a624081b08cbb21a9082194132eca8642086102cb3a29890218406d0e86a42077284b43aa19081c3a0acf08a624070e81c33a298901fb9070eca864207ee22c33aa189017d8470ec8a64205f60af80981484c0d02901c1c7) (N Z
 (U 0x20ac84a4c8ca86664a0824212ce8a6420f35094bb229180bbd4230ce864a20f2d03781142488c160428a825046069) Z))
 (U 0x86ec6ecaace68664e4a8a48240202130c64a820529064c312288194341330c624a804f9034c3a8a19013dc06f0c4a62804e8893c3228901933222d0e48a20650e84bc31aa0901252072cea628044ec50c339a92009479290ce8a24064c848c3b2990a01208c50eca6840245014c3b2a11880d18470ec6a482044e0b43b2299080eb027e0460921142c08a206) (N (N Z
 (U 0xa6c88a2ca86248a02646420130c8a6402e0d04c4b2a118838340d30ca82064e1701bcb29920838520cf0ca80246e0881cbb1aa100b851130ec8a2064e0841f8118230520c2290981502a0e9) Z)
 (U 0x31a4230b9a30232a19a891010844b2a1018a95c06f0c6a8420ad88c343a92018aae2070cea64208a9e50c3b2a1810a91847e045092124380920a81c0a8) (N Z
 (U 0x122b3b2a2a2980918990804bb29a0093fb4132ec4a2860fef0343b29a0093faa13e046091122460d02a0861283406a) Z)))
 (U 0x84cae6a84caec8086aa2ce642604210eca642802f1114c3aa19008bbc432d0a846202dd0a4c3aa19008b2c22d30a486202dd0644ba9a1008b2c12d0ea4862029486343a9a10089ea130cea846202944a433aa190089e9230eca8640227c28bc329a10089f093e0260540c80d00e186) (N (N (N Z
 (U 0x2b3a3392a10998291b182289084c3229098360c2530c8a0642d21034c3228091b4e406f0ca82406d8290bc32a1809348212f0ca82064d3881c3b29a108344919e04508a144488e02508a0e8) Z)
 (U 0x33a2a32913a91a99ba00b19020884c329a1082634192eca682409d7054bb29a081270c1330ca864209c5034c32a1900a7540b2d0a8604298b01bc32a19082782290eca842609dc893c32a1908258a0cf0ca864029d282bb42a1810a53a070cea860428fa41cbb29a1082408990eca8642084a0b4bb29a1081bb81d0eca864026e806c33aa18109b48170eca864206ec03f811825052130310a2247) (N Z
 (U 0xc8a4a4caac8c0280626644210f28a2640ef103343aa1810bd92070ce8a6402f6442c3b21a90838a81d0eca86420e8003f8104a508a1444c0c8290620a9) Z))
 (U 0x428a6c8ca624cae0a8c6802464212eca6480269d124bb1aa1081a6c312ec8a4260699094bb2289019a5c232ec64a820695064bb1828921a4c132ec624a806910343b2992009a72490ec6a842069a8c43b2290981a62250ec8a240669688c3b192a081a52190ec60a24869284c3b1892a01a420d0ec6a82045e00cf805412838094228461e7) (N (N Z
 (U 0xce6aa4c2ca46c8804628642130ca48620e6b063c32a1900b94a230eca86402e5448f8118250520c42a0920d00e069) Z)
 (U 0xec84ea2cae08c668466a8204212ec86a402bad064b39a2810b034150ec8a6420bac8a4339aa009303223e0460941484c0a42480e088) (N Z
 (U 0x31b2931b028a0229909908343a9920840420be04510a2448c160460c22302602a) Z))))

set_option maxRecDepth 100000 in
private def aTRLRLLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x312390ab32ba311a1802a189084bb212980b3c4132ec842a60cf7034c32a18902fd406f0c8a6420cec88c3b21a90833ba12f0ca86240b9081c3b2a1908285847e04609215049094228380e8) Z)
 (U 0x824eae84ace2c88ca606a602442130c86a4029030644b1a2810a40c1530ca86420929034c321a88123dc0b12c68a0248f701bc3229908240a28f2c6a802490288bc322989023da0cf0ca6840292882bcb1aa010a3da070eca86240902514bb29a0812409430eca864208f6434bb29a100a3d90b0ec6a804292841c3b2a18109fc846f0c8a64027f20acc321a9081fc81d0eca864207ea03f81182504c0c829092267) (N Z
 (U 0xc68aea6ca8a406c0284264212ec8a6240edb094bb229900bd442330ca64820f4f033c3291a083afa0d0ec86a402f4244f811423051128380982184a0a9) Z))
 (U 0x8ac61048ae48e66ca2c4826a04212eca8642060d10c3b1a9208184c290ec842a60611034c321928096f40b30c8642a05fd01bc3210a98183a0cf0c864a205ac82b43a990a017ea070cea864205f050c33a990a01789070eca8462059203f8098118320a415032167) (N (N Z
 (U 0x1320229321a18a28999281084bb229081b984232ec86a402e5704f8112230541243808a1181c049) Z)
 (U 0x428a6ea48ca6caa802068464212eca68420b1110cbb1a92082c44232ec86a420b1304cbb1a12882c4c0af0c84a620abe84bc3121a882afa0be026052130260861502c0c8) (N Z
 (U 0xca68a4a88a0c0282466420f0c8a240700508cbb210a98400c0de0450922244a112380942284604a) Z)))
 (U 0x2a30902b38b229231c11a9ba18090843b2990a0103c4530ca864203f310cc32a19081034312eca8462040b0a4c32a19080edc2312ca684203fb04cc3299208100c0b30ca6428040101b43a9a1080c7a12d0ea6482033482b43a990a00cc2070eca846204084a433aa11880c59230cea648203ba42c33a989200f4906f0ca684203a024c3b2990a00bc8470eca8642028a0cc3b2a11880ad02be0260540c82901c266) (N (N (N Z
 (U 0xc6ee22886c4ac4a8642a8602130c64a820de1054c3192a00b7841312c648a20de10344b192280b7840be0460922305412826086088) Z)
 (U 0xae864cc640a80ac60428a86421e01602488c1504a0e026008) (N Z
 (U 0x2903b12b1989a1298aa2010844b2a18903f7c2530ca86420fdb08cc329a1083f1c1312ca86240f9d01b43aa19083e12070eca86420ed409f81122508a1444c0e02508a0c9) Z))
 (U 0xa8e4826ea8c246c06ac2a064428112c8a02647c708cc32a09901b3c0d30ca846206bb02bcb2288191f1a22f0ca862406ce853c32a19081aea130eca820467ac50c3b29a1009d29132eca6480274a42f8114248490e021838127) (N (N Z
 (U 0x32a13aa302a18a198b0291084c31a90a03b9c24ed08a6402eed08f81122448c160450a82480e049) Z)
 (U 0x2a1321308a320322a9809991084bb1a8a102ec40d30c864a02c2b02b43a99200b03248d0ea64802bf682c3b2a11882b704de0460891504a0c2260160a8) (N Z
 (U 0x32891319aa9a1a0208110843b1a92084134290eca8620504f08c3b289a0140d40b0eca6840305084c3b2a118840982be04509222450930430e0260860aa) Z))))

set_option maxRecDepth 100000 in
private def aTRLRLLL : E19B.Tree :=
  N aTRLRLLLL (U 0xa84ce224ca8ea852b0ceca682060642130ca862041b110cc3229188062c2930c8a42601a9094c3229881058c2330c86a4201b5064c321a88106b41330ca628401a5034c32a1180856c0b30ca8624019701bc32a188106c242f0c8a462018a8a3c322909806a224f0c8a620416288bc321a90806d218f0c86a2041ac84bc3298a1006920cf0ca8460215a82bc32a1890065a070cea684201b246433a9a10086a9130cea8462019e43433aa118084f90b0cea8624019441c3b2a18900648870eca864201180b43b2a190803382b0eca862400ee09c3b29a10804381b0eca864200f203f80580c82c0543a5) aTRLRLLLR

set_option maxRecDepth 100000 in
private def aTRLRLLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x108901aa19aa228901087811243090a2451122460d02a08600b) Z)
 (U 0xeca2a2c88a086a6c46680244212cea42860bc1034b4290a01afc40af0ca48260bf08543b292081af02132cea42806c8042c3b2920983200950eca48620a90074b3a91a00aa401be0450921444c0c22a026108) Z)
 (U 0x8ce6a44e6c8e90a06ac8202644210eca64820869124bb2a19082064432ec8a64208a308cbb21a908231c132ec862a408c5034bb2a1908205c0b2eca862408a101b43a1a90822f212f0ca648208c283343aa19081b220ad0ea6824088e81c33a9a09021c1070ec8a642087228c3b2a190815d04b0eca864205f403f80981504a0c4260341e7) (N Z
 (U 0x23a9132a1ab0812019a908a078101a508a160460c42c04a009) Z))
 (U 0x310aba2a09232bb28b211819908044b29218096144330c4a680258508cc321a90816141512c684a20585034c32a1908159406d0ea4680257490b43a1928815d20cd0ea6482055a81c3392a18095d1230ce68a420574454339aa1081569070eca8642055421f808c148340a81901a187) (N (N Z
 (U 0x38ab2b23b212aa18209991084c39aa10838d4132cea68402e3044f81182504a0c42c04a0981c049) Z)
 (U 0xe8ca8a6c8c62c84028064a642130c6a4280acb0944b219028ab0406f0ca86204b1090bcb211828a9e207e04508c1442888c1a01a088) (N Z
 (U 0x8ca40cc8682a2686a40421e04509222450928380940c80e00a) Z)))
 (U 0xae6304ae688c264e608ca2ca0442810eca6482039b1243b1aa1080e643112c8a462038b0944b2291808e2c232ec84a62035d054bb2129808d741312c846a2036d0344b211a808db40af0c8a4620382893c32291808e0a22d0e864a2033283343a192808cca0b0ce84a62032445433a129808c91130ec6a84202a60d43b1aa1008a9833e02504a0e026046206) (N (N (N Z
 (U 0x80c20ce2c88aa6ca86642404212ec8a4620dc30a3439a900a3704232eca62840dbb0333c192882355a130ce68a240d264543b2a19082e081de0450922245810a2c0860c8) Z)
 (U 0xc4e626ec304e46a8a0c28a80642130ea864209fb064c329a09027dc1530ea864209f104cb4298a1027dc0d2f0a846209f102cc3aa1908265c06d0ea864209e088b43aa190827e218d0ea8642098c84b3c2a118826320b0cea8462093241c3b2a190824c8870eca864207be09c3b2a190821a81d0eca8642085406c3b2a19081eb8170cea846207ae03f811824452130340a8227) (N Z
 (U 0xc20aec0ac68664868a0244212ec6a4802fa50a43b2298903ec42530c8a2604f9101b43a9a1083de2070eca86420eb611f81142488c122430e02508a0a9) Z))
 (U 0xce4aca6e8ac6a828a60c8064242130c64a8206e7064c31aa0811c6c1312c8a26046f702cc32290189d5c06f0c8a4260798893cb1a8a011ab20ad0e8a206478481c3b2a10819c01430ec6a820471c44c33a290189d11070ec8a64205c606f81182504a0a22504c167) (N (N Z
 (U 0x42c626a4a8ea0c60884264212ec8a6240ed9094bb229900bb5c232ec864a20ebf033c321a8903a92150ec86a402e8c84f811422851130380982184a0a9) Z)
 (U 0xae48a8c6648c6ca60a024824212ec84a260c4b054bb210a982edc0d2ec486a02bbd02bb42a1009ad8242f0c84a260c3e8543b299200ab384be04608a144460d0218320c8) (N Z
 (U 0x923293201a282a09199084bb299200c0940be04509821851122320b02182c02a) Z))))

set_option maxRecDepth 100000 in
private def aTRLRLLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x6cb0a86eca8e0844c60228642130ea68204cf904cbc299200ae1c0ad0e8a4620c608a343aa099033f20d0cea86240ce441c3b2a1018b398870eca86420a3c0ac3b2a19082b800fe0424909484c0e026054108) Z)
 (U 0x842e8ca4e2aea648c6ac860240212eca482609ad054c329a10826ac132ec842a609a1034bb219280a6740aed0a8204696090bc3292098260214d0ea6842096c84c33a28091a389230eca648208a412c3b2a189022a0350eca864207480cf81182285111834086167) (N Z
 (U 0x3b2c322323a81908219099084c3a299083ce4132f0a84620f3902bcc2290983ce406d0e8a4260f5881c33aa11883d610b0ec8a6420f5824f81182488c150490c42a01c0c9) Z))
 (U 0x3a2b23b09b229b228211981289084c3a9218819ec1930ea4802664b04c4ba90218992c0cd2ea40862600834b3a9200998011330ca486206662678118250520860d02a0c7) (N (N Z
 (U 0x1b12ab21aa020b28a10199084bb29218839cc18f0ca86402e3c88f811824854128310920d00e049) Z)
 (U 0x8ce6a48e8c46a06ac2064422810eca64820bcf1243b299200af34430ce6a4802bb508c3b192a00ae0412f0c824a60bcb0343b29a0902f2406d0ea68420b2e81c339a9200acc123e02508a144460e022834108) (N Z
 (U 0x2c6a464ca40808a862642130c86a42100f04cc31a128840940be04449223049118340a82186204a) Z)))
 (U 0xd0840eac488aeca62ec6648a602420f0ca64802485124bb2a18901204450eca8240648310c3b1aa108121430f0c8a4260483093cb2289811204230ec64a82047f064bb21288191f412f2c482a6047d034c329a09011ec06f0c8a4260476893c322898111c222f0c482a6046c833c31a8a0111aa070eca862404705143b2a090191d9430ec84a20646c44c3b29a09011a906f0ca648204181343b2a19080e70470ec6a84024180cbc32291808e7027e02504a0e02508a2c6) (N (N (N Z
 (U 0x280a03b9a1b131aa3111aa00884b3a29098375424d0e8a4206df308cbb298a1037b40ccf064a028d4c84c33a9a0903539150eca64820d8a3243b2a18902df01de0450912285810a2c0860e8) Z)
 (U 0xcea6a24ecae40c8a868406242130c86a420a5b053c32299082a5a250eca86402a9050cb3a1a89029d915e046094128310980c80e088) (N Z
 (U 0xc8b08e84e6c60a464a82022130ea64820fc501b43a9a1083ec2072cea64802fa442c3b2a19083c48270eca48620f0c06f811243094228581143088c0a9) Z))
 (U 0x3092a3b10aa3b2aa3218181891084c329218820f41930c86a240839054c329a0811d3c1312ca648027fb02bc32298811e4222f0ca846026aa82c3b2298812039232ec86a24082c454bb29a0811bf9130eca8642066606f8118250520b02182c147) (N (N Z
 (U 0x2329a2a329a811b0099108a04c3a990a03c8444ed060a248ebc44f8102a6085148490d021838049) Z)
 (U 0xac6e6ea22c4a08ac28048642612eca42860bd3034c3298a0130840b0eca86420c748c433a92081ae8212f0ca62804bcc82c33a920982ce915e0450911424a0e0260260c8) (N Z
 (U 0x4ca4a2866aa6620088442112e2a046904f08b4b898229413a0de04450626084924428d02a08604a) Z))))

set_option maxRecDepth 100000 in
private def aTRLRLLR : E19B.Tree :=
  N aTRLRLLRL (U 0x10ec28a42aec6c68a24a88c4606420130ca62480231114c328990208c44330c6a28402310a4c30a981208c42330c62a804231064c309a82108c414f0ca62480230913c328990208c242f0c6a28402308a3c30a981208c222f0c62a804230863c309a82108c2150eca624802305143b28990208c1430ec6a28402304a43b0a981208c1230ec62a8042304643b09a82108c115e00c8290921c00e246) aTRLRLLRR

set_option maxRecDepth 100000 in
private def aTRLRLL : E19B.Tree :=
  N aTRLRLLL (U 0xc2a339ab8a342033aa298aa191901084c32990a003844530ea842060df10cc31a920803842930e8a40260df08cc321a881037412f0ca642800e091343aa1081837a42f0c6a48200e08a343a29009837a22f0c86a2040dc84c3b2990a00381450cea842060de50c3b1a92080381290ce8a40260de48c3b21a8810371130ec86a2040da24f80380580d00e205) aTRLRLLR

set_option maxRecDepth 100000 in
private def aTRLRLRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x29319b02a022889919084bb2a1098416c06d0e8a642105e81f81182488c1444a112340a42281c04b) Z)
 (U 0x84a66aec50680e2c8a024864212f06a4802ca908cc3992a00b2a4130cea68420c8e41c3b2a1908323887e0444829504a0e026034088) Z)
 (U 0x8a4c6ea64c906ace8802a02644212eca8642082f0c4bb2a1098224c252eca8420680f08c3b2921882274192cea4802685704cbb290a01a2340b2cea2408689901c3b292188226a190cea4802674284c3b298a0122120aed0a2408688481c33a8982121e1070eca8620455c0cc3b2a109817c0270eca4862066006f80981504a0c22504c1e7) (N Z
 (U 0xcae66e8cc842864428aa062130ca86420f37094b3a29900bbfc22f2ca68240eff05781122508a1444c0e02480e069) Z))
 (U 0xe290ae4c2ae84a6c86602c4a64802130ca486204b9064c329209814e41530ca6820452104c4b290a1814e40d12ca6280452102cc3aa0819151c06f0ca846205088a3c32a0918148a24f2ca428604b6833cb298a01141a0ad0ea8026452081c3b2a19081421310eca84260522494bb29209812d9152eca6820450644c33aa081914810730ca4862048a2643b2a19080df0390eca862403f40d3c32a09900fd02d30ca286403900743b2a19008de81b0eca860423f205bc32a01908fc80fe046094148310a2306) (N (N Z
 (U 0x2132932a2a22a898198910804bc09812a389c06d0e6240a8e2681f8114228509142888c1901a049) Z)
 (U 0xa46ea24cac84a6c08a0866422112e86a402a6d04cc3a19280aa340ad0e8a6420ad489343a29900a9a222d2e86a402af284cb3a19280aa610be046092130340a81181c0c8) (N Z
 (U 0x321aab289a1a00a119108044ba920983fcc06d0e8a4260fec81c33a921883fb90be04289821854124308941303206a) Z)))
 (U 0x833a1bb2a18b3ab12a212991009884bb2992080cac492cea4628032b114bb2a18810ca4432ec6a84203270c4b39a90a00c94252ec8a620432308cbb192a080c94192ce86a02432304c3b2992080caa490cea4628032a9143b2a18810ca2430ec6a84203268c4339a90a00c92250ec8a620432288c3b192a080c92190ce86a02432284c3b1aa1080a6033e01504a0e02500e226) (N (N (N Z
 (U 0xc4e0aeca4a66a8628624804212ec8a4620d7d0a4bb1aa00934d42330ca64820d9302cc3129820b55c070eca84260d7c9143b29a08134d242f0ca46802d5682bc31a90a0364a070eca86240c9211cbb22990832482be04508c160430c829092148) Z)
 (U 0x8ace8c4ae884a66a648c262040212d0a824069e510cc3298a10271c0d30e6a48029a302cbc2a009925b406d0e6a48029f28a3439aa081274212d0e6a48029a082c33aa18902459070eca682409002543b2a1900a318530ec8a46208ca0b43b2299081cb8170eca8462076a03f810c24458118320a21a7) (N Z
 (U 0x3a30b2a2b18139a1aa1009083c32920983e8c14f0ca42860f9d0343b289a013e7c0b0eca82064f9301b43a892183e1a0cf0ca86420e8a03f811825088944460c8290920c9) Z))
 (U 0xeac9060a6ca8ea8a8c46442026210eca6428073f11433a918821cfc430eca8642073b0c4bb2a11881c8c290ce8a420672f08cb3a921809c8c190ec84a26072f0543b2a19081cda30ed08a40266d688bc32128189b5a150eca864206060e78092150490e02480e167) (N (N Z
 (U 0xa6c8ea868aac8040246264212ec64a820eb1064bb2128983abc152eca46082eab01c3b2290983a92250ec8a6204e9088c3b2990a03a5a070eca86420e5009f81182504c10c310a82484a0e9) Z)
 (U 0x8c6ae4c84e860caa82064264210eca86420c2f18433aa19083084430ec8a4620c2108bc31928a030b414ed0462a80c2d03343a2909830ac06d0e8a4260b3c81c3b2a19082bd063e02488c150490c42a01a108) (N Z
 (U 0x46a82e6cc80a08a2664421e04490c26086144488d02182c00a) Z))))

set_option maxRecDepth 100000 in
private def aTRLRLRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x293a21b2a11b283b21809189084c321a908340c132ec642a80d07034c32a18902ecc06cf0a84602b6c90b43a1a90833c2130ce8a4602cd248c3b2a1908288847e046089148450d0228380e8) Z)
 (U 0x2b00a02b8b23299b1229a19081084c31aa108261c312ec8a460296908cc329a10826141330c864a0294102bb4289021a5ca42f0ca4826096a85343a8a01925a2130eca6482089812c3b2a18902258352eca8642082a0cf81112285811834086147) (N Z
 (U 0x2a0b0ab1b1a902a019a09108343a9a0903d4a070cea84062f4c41f81092508a160460c42484a049) Z))
 (U 0x2382b12b9b312ba290a3208191884c32a1188172c292eca84260623094bb2a1081980c22f2ca4862062f0643b29209818e414f0ca4862062a863c329209818b2150eca842605b04943b2a108197a1230eca482606364578098148310b01480e147) (N (N Z
 (U 0x28b3a12a3092ab1811a219084bb22918839ac292ec8a6204e5308cbb29a08139bc12f0c86a402e6c84f80981484c0c2290981500e089) Z)
 (U 0x2b8b1aba32a1b11821821092884bb2192882e2c0d2ce864a02b8902bc32a10982dba44ed0a84206b6290c33a99200acf90be046086150490c8288160a8) (N Z
 (U 0x2a099b2a2822812109990844b21a881405c1330ca6280500502b43aa0819408207e04449821850930320a22502c06a) Z)))
 (U 0x23189422c09239ab282b11ba0189084bb2a1098103c4530ca864023f510cc3229900914c2312ca6824045d0544b29a10090dc132eca6284045f034c3299200915c0b30ca864203b901bc329a090112214f0ca6840242684b43aa0990116a0cd0ea8462045482b43aa19080e02070ce8a462044648c33aa099011210d0cea8462042642c33aa11880c61070eca8642041c24c3b2a19080910470eca8642028c05c3b2a11880ad80fe0260540c8290382a6) (N (N (N Z
 (U 0x312bb3ab3118228a11a0a990084c3992a083784190eca86420d3c22c3b21a90831201be0406922305412838094068) Z)
 (U 0x8ce6a86cce8a8a028a402664212f086a420a490533c229900a92222ed08a6402a5048cb421a908294115e0460941482c0460b01a088) (N Z
 (U 0x30ab20b2291b11a1a00902883cc092029beb406d0ea86420fe281c3b2a1900bdb0630ec64a820f6c077811243094228511122908a089) Z))
 (U 0x8a4c70ea4ca86e2088ca406624210eca8420681d10c3b1aa108206c310ce6a42808190943b192a08205c192ec6a820481504cbb1a8a01204c0b2ce8a206481101b43992a081b22190ce8a20647d641c3b2289811f608b0ec8a64025b606f80889504a0e02504c167) (N (N Z
 (U 0xe428ca8480cc6a66a84024212eca68420f1b0643b29a0903c641512ca84620ee70344b2a1180bc4c0b0eca68420e7207781182488c1504a0c4248260a9) Z)
 (U 0x32a0ba34232b82991181892a084bb1a920831b42930c8a6420ba708cc3a290982dfc070eca84260c389143b2a19082eaa42d0ea84260b8881c3b2a10982a0047e04508c148490e02301a0e8) (N Z
 (U 0xc2cac0866a466a02884421e04510a24484924428e02608600a) Z))))

set_option maxRecDepth 100000 in
private def aTRLRLRL : E19B.Tree :=
  N aTRLRLRLL (U 0xe86cb0a68c68ce86a64c4a48e02402212eca84620227123cb292098089c4530ca862041ed10c3b1aa1080894312ec8a4260219094c3229881083422f2c84a6202190644b21a80908341330ca86420217034c32a118088240b12ca4806220901bc321298807f218f0c86a0241f484b43a9a09007e20cd0ea864201d082b43a9a09007ca070ec8a42601fc4943b22988107d1230cea864201f843433aa190807c90b0cea682401d041c3b2a18810730c30eca864201a61343b2a190804d04af0ca6824013411c3b1aa10806b8330ec8a624015809bc321a90805601b0eca8642015603f80981502a0943a5) aTRLRLRLR

set_option maxRecDepth 100000 in
private def aTRLRLRRL : E19B.Tree :=
 (N (N (N (N Z
 (U 0x6ad0ac86a88ea60c420826442130ea68420c1904cc3a99208318c0b30ea86420c1b01bc32a1908332224d0ea86420bce88b43a99208331a0ad0ea84620cbe81c33aa11883289072eca68420ca024c3b2a19082b5027e0460941484c0c42a01c148) Z)
 (U 0x322810890232aa19ab32198091084bb299200a354492cea460828d5114b3a98902235c432ec6a84208d50c4b39a90a0235c252ce4a06288d508cbb192a08235c192ec40a2688d504cbb010aa1a3540d0eca648028d492433a91820a352450cea624088d690c3b1aa1082352310ce6a42808d68943392818a2352230ec64a8208d68643b10289a2352130ec042a868d483433a90a1821b04d0ce4a820686c0cf8058114428d02a086287) (N Z
 (U 0x4c6e24826cac8a6028a6442112ea64820f3b0344ba992083c940b0eca68420ed024f81142488c160460c42a026069) Z))
 (U 0x2c23b12b23a12b13028a188199084bc2a1900969c4330e8a46025a708cc3aa1098168c06d0ea8426059081c33aa19009651430cea8246059a41c3b2291809650a30ec8a426059a21f8098130320540b01a107) (N (N Z
 (U 0xa64cac86e428aca08426642130ca68420e43054c3a99208393c0ccf0a82640e42837811825052130310a80981a069) Z)
 (U 0xc64e4ceaca26e8c2880a64642130c86a240add053c32298812b72230ec8a6204b0e48cbb21a8902c3915e046094148290920e00e088) (N Z
 (U 0x3b22aa092a0281198a19083c31228983ffa15e04508a1444c0e02488c1282602a) Z)))
 (U 0x1b3aa2b0b9aa328a1a813a310090984c398a9200f84152f040a2683bd04bcc100aa18eac0ad0e6a24803e08933c12809a0ef222d30420a863aa82c33a9081a0d6942ed08a20463f848cb420a8118fe1130eca64820388323cb2882190b404be04609410c21838166) (N (N (N Z
 (U 0x2013020b931a29a1b298a901084b39a80a1377424f2c862a40ddb033c492818a36b40b0eca82604cfa12c3b22989033b835e045091222581182a0860a8) Z)
 (U 0xc3a32b2a0aa2a3119819090804bb2a0901a8b4432ec8a4260a2d0943b192a0828ac192eca62084a2901bc3192a08286a190ec84a062a0c81c33aa190827f907e0260521302488c1502a0e8) (N Z
 (U 0xa32ab32299aa191920009084bb2918a03e8444f2ca42608fa110cc329a0903f2406d0e42a608f8884c33909aa03e210d0eca86420f4611f810624889150488e02508a0c9) Z))
 (U 0xa4e88c6ee82a46c60a4c206a428130c6a28407c10a4c3a18a901ae40b12e6824a06cb01b4b91a8a01cc214f0c68a0246ba84b4b9a10a81bd2070ce64a8207a84643b21a8811e19132ce864a2074442c3b29a10818681af0c6a82405ba05f8114248490b023062167) (N (N Z
 (U 0x32a12b29aa3202980a1109883c321a8903bd4150ec86a402ef304cbb2992083bc40d0ce8a6402e9048f81182508a144460b02184a089) Z)
 (U 0x2a3123299b3138982a019092084bb2a1908318c1930ca86240c61054bc2a1881317c132f0a84602c4502cc3aa1018b15c06f0ca86240c188533c2a18092dda12d0ea84062b9881c33aa1180acb10b0eca86420a6406c3b2a189029f817e0460921444c0d02882c168) (N Z
 (U 0x92b1899328182122099083cb21a881403c1330ca6428103101c3b29a1083fc01be04289221450930340a22306406a) Z))))

set_option maxRecDepth 100000 in
private def aTRLRLRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x38b2a30a01aa29b119a00910843b2a1908356c60f0ca64028d5910bc31a8120b564250ec64a820d4b0643b212818b554150ec84a026d5704c3b120298b55c0d0ec480a26d5502c3b192a083441190eca48620b1e0743b129a00ac781be02488c144488d02a086168) Z)
 (U 0x20aea082e6866cc4aac8448602212ec8a42609cb094bb229900a724232ec84a2609c7054b3a1a881252412f0ca426809c49143b299200a58242f0ca628409be82cb3a1a88123c1130ec6a482090a2a43b2a11881a982b0eca486206a406f81122305810c34086167) (N Z
 (U 0x2b3a290b3122829811a099084c32289183b240d2eca84602f6902cbb229018bd8406f0ca82640ec88343b2a1180bd820b0ec8a4062f6881c3b21a90838501d0eca86420e8603f811423051128320a424862109) Z))
 (U 0x193a28311b2ba31a8a32288191084c3a9218818c41912ea4826063105343aa1098170224d0ea8402664e88b4ba9209819d2150cea846205c04a433aa10819939232cea486206744678118248510b01480e107) (N (N Z
 (U 0x11a32289a91b8228292189084c3a9a1083934132f0a64820e4d02b43a9a10839ca12cf0a64820e7282f811824452130340a80981c089) Z)
 (U 0x2b10a923b2a2a98321821891084bb29a0812f641330ca86402b7b02cbc2a1810ae9c070ec8a6420be68a43b2a18812f8a22f0ca86402b6e82b3c2a1810ae5a070cea86042b2a41c3b2a1900aa482be0460941484c0c22901c128) (N Z
 (U 0xa48c6846a0a60286442820f30a6208500d01b4c2a0819403a07e04490c26086144488c22502c04a) Z)))
 (U 0xeac8a8e2682e86ca448c6a4642002130c64a82049f054c3192a00927c1312c468a2049f0344b11a280927c0af0c8a46204de893c3229180937a22f2c486a204c8833cb121a8093220b0eca864204de5143b2a19009379432ec84a6204c8454bb212980932112f0ca6482043e133c329920090f84b0ec6a842043e0d43b1aa10090f833e04609412826086206) (N (N (N Z
 (U 0x132c13ab31b2a00920a19a810844baa118837244330e8a4620dc908c4ba1928837140ad0e68a420d7081c33a1a90835c1070ec86a420d7224c3b29a108316846f0c6a8420c5a09c3b192a0831701be041492230541283808c128) Z)
 (U 0x231812a139ab2a28b2081911884bb2290982a4c252ce8a4206abd08cbb2a09902aec0d2cea82604ab102c3b2a09902ada0ced0a82604aac82c33aa09812aa10be026051130308a8160160e8) (N Z
 (U 0xcecaeaac6664228648800420d2e8a6204fa284cb3aa09903e890d0eca86420fdc2643b2a11883c801cf0c8a6402f2006f81124309122854122380860a9) Z))
 (U 0x2ae4c8824e6ca6a06c84a06824210eca8426085b114bb2a188120c4430ec8a620485708cbb21298820f4192ec86a24084f054bb21a8812034132eca6480282102c3b2298811d0a22f0ca8460269e82c3b29a1081fd8990eca684025ce06f80941484c0e02182c167) (N (N Z
 (U 0x398b32b21a202a10291899084b39a92083ca428f0c8a4026f2708f81142488c160418a42281c049) Z)
 (U 0x3b093ab1aa1b9a8232821099084c329a1082d5c1912ca68240c9d0544b29a081327c1330ca82640c87033c3229081b20a22f0ca68240c88853c329a0813252130eca82640b364343b2a19082c001de046092130340a422846128) (N Z
 (U 0x2a31b21aa009099190804bb290a184154070ce4a826105481f810c24850928450d02888c1901a04b) Z))))

set_option maxRecDepth 100000 in
private def aTRLRLRR : E19B.Tree :=
  N aTRLRLRRL (U 0x6ce029268ed10c8e8c8a2646a404212ec6a482028d0a4bb1a90a00a2c2530c8a402627908cbb1928a00a241530c86a40228704cc32192808a140b0ec6a482028c8a43b1a90a00a2a24f0c8a402627888c3b1928a00a2214f0c86a40228684bc32192808a120b0ec64a2802824543b21a9008a01130ec864a0227e42c3b1a920809602be01602c08c16046206) aTRLRLRRR

set_option maxRecDepth 100000 in
private def aTRLRLR : E19B.Tree :=
  N aTRLRLRL (U 0xae648c8a4e2702af046c620e8ca0428130ca8462014f124c3229908052c3130c8a246013d094c322890184f42330ca68420149064c329a09005041530ca6820414104cc32a099004cc0d30ca8260413302bc32a1188053a48f0c8a642014a8c3c322891804f224f0c8a240613c88bc329a108052218f0ca68240140853c329a081050212f0ca82640132833c32a098104ca0b0cea864201464643b29a09004f9150eca6820413e44c3b2a099004a90d0eca8260412a42c3b22989003b8350ec8a62040ee0cc3b2a190803a81d0eca864020ea06f80580d02a046365) aTRLRLRR

set_option maxRecDepth 100000 in
private def aTRLRL : E19B.Tree :=
  N aTRLRLL (U 0x8a4ec2a4ec306a8cd0a664c886a40e02212cea64820091124c32a1881023c432ec6a84200910c4b4228981023c232ec64a82007b064c321289802341530c86a20406d04cb4120a9802340d2d0682a0406d02cc3aa1098022c070cea64820090923c32a1881023a430ec6a84200908c3b4228981023a230ec64a82007a863c3212898023214f0c86a20406c84bb4120a9802320ced0682a0406c82b43aa1098022a070ce8a260408648c33920a9802110d0ce682a0406242c33a289180209070eca8620408630c3b2128980210950ec86a20406224c3b2a10980208870cea8462005e12c3b2299080178330eca8642005c0743b2a190801081b0eca8624004e05c33a2899001380fe01502a064444) aTRLRLR

set_option maxRecDepth 100000 in
private def aTRLRRLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xaca2a8a060488624642112ca8426105d01f81124309122858114340a22301a02b) Z)
 (U 0xa6cec8a62ca8c6480a082644212cea68204cbb04cc3a9920832e40d30ea64802bcd02cb3a99020b2dc06d0ea64820bca83433a9a010b229070eca86204c8228c3b2a190829f00fe0460909504a0c426034108) Z)
 (U 0xeac6908e6a68ae2ca408c0246420f0ca8620488110bc31a920821fc28f0c64a8207f10643b21289821f4152ec86a2047e304bcb2192809f740b12ca6248087b01bc32a188121e242f0c864a0269082bc329892021ba070ec84a2608764543b21a8811a59130ec8a406286e41c3b29a10815481b0eca8624063a05f808c148340a2230641e7) (N Z
 (U 0x32a3b222b2b0811818911a084bb21a9083ce4152ce86a402f1904cb3a99200bcbc0b30ea86420f3301b43aa19083a32070eca86420e4a05f81182488c144460d02882c0c9) Z))
 (U 0xb142a00a2b813a99b2231929810884c329209814441530ea684204fb04c4b299208149c0d30ea6482050302cc3aa1908127c06f0c8a2460512893c3229180926a22d0ea6482054083343a9920814620ad0ea864204c881cb3a9a1081419432cea48260512454b3a9a1081269132cea684204de41c3b2a190811f8a30eca6482046412c3b2a19081170350eca864203740cc3b2a19080d60272eca684203ca05bc32992080f600fe046094128310982a6) (N (N Z
 (U 0x4a2c824ac4ac86a0662842012ec8a2064e2108cc321a890389c12d0ea48602e2084f8112224581143408a11838069) Z)
 (U 0x2a318912b21b32829a01a110884bb2a19082a34192ce8a6240a8d054bb2a18812b9c132eca82640aed033c32a190829aa18ed08a6240a6a8543b2a18812b5a130eca82640aea8343b2a190829081de026054128310b012826128) (N Z
 (U 0xca64e8caa668022846420130ca80642feb033c32298093faa13e043092142490e0260861502a04a) Z)))
 (U 0x426cb0a6e2c8ae4c82ea804608642130ca864202c310cc32291880b0c2330c86a4202ff064c32a19080b041330c8a46202c102cc32a10980bec06f0ca864202c290bc32291880b0a22f0c86a4202fe863c32a19080b0212f0c8a46202c082bc32a10980bea070cea684202fc46433aa19080a81130ce8a46202a042c33aa10980be1070eca842602f621c3b2a190809981be0160320b01502c246) (N (N (N Z
 (U 0xeca00a8eacc66a46846820242130ca84260d8d114bb2a1881361c4330ca86402d2302cc3229890350406f0c8a6024d8e88bc31a289035da14f0c8a6042d4881c33aa190834510b0eca86240c9e11c3b2299082d402be043092150490e02488c148) Z)
 (U 0x23ab32a123a91ab8319a099081084bb229890276c2530c864a2097b034b41a1280a7040b2f08a640294301c33aa1881276a42f0c864a209c0833b41a1280a5ea0ad0ea8642094281cb39a288123d1130ec86a2408f42543b2921881e581d2ce4a860279606c3b2a19081c70170eca8462081403f811423051128320a21c7) (N Z
 (U 0x2e40428ec6a8ca668a2044212eca48620f7d064bb2891a03e140d2eca62804f8102cb3a898213dd4070cea84260f7c89433a90a183e120d0eca62804f7482c33a898213e02070eca86420f4003f811825051128448c828894129) Z))
 (U 0x243293a13aa332a8118b181908a04bb2a10981bbc452eca820466eb10cbb2288119ac4232eca682406e7054bb29a1009b64132eca628406cf034bb2992009aec0af0ca862406e2853c32a19081b52130eca628406c88343b2992009ad20b0cea8462069242f8098150490c821838187) (N (N Z
 (U 0x298b22b19932022810aa1908433aa10983a09070eca84260e8421f811122452130380981482a049) Z)
 (U 0xa26e2a8cca8a48a06404628c2130ca84620c1b114c32a1180b0444330c864a02b6902bc3229908306a24f0c8a6402c1088bc31a2900ada213e0430921504a0e02181c0c8) (N Z
 (U 0x322332aa1809009a9219084c3aa1890402407e04510a2448c160450c82881a02a) Z))))

set_option maxRecDepth 100000 in
private def aTRLRRLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xbaa2092b3b2ab21018198a1084c32921883104192eca68204cef04cc3298a0133fc0ad0ea42860bfa83343a90209b3ea0b0eca28640a18074bb2a1900ac481be04448c1504a0c8218620e8) Z)
 (U 0x30a38b29ab2191932a82110218884bb18aa102574192cea4802693b04cb3a90a01a5940b2cea2608494301c3b1a89202572250cea8420693a88c33a98a01250a0b0cea2408696481c3b1aa10824b0b10eca862046fa0cc3b2a10982008272eca4862080206f81182504a1143088c187) (N Z
 (U 0x4ce8c82ac4c06a60a48264212eca68240ed5054bb298a103b340cf0c8a4602e9a88f811824452130340a82181a069) Z))
 (U 0x2b139ba131ab123218aa0a819084b3aa109818ac452ec8a462062b0a4bb21a9081744192ce68a2405d1054bb21a881181c130cea8426062a9143b22918818aa290ec86a4205d0864339a28901742150ec86a20460684f8052130340a41880e147) (N (N Z
 (U 0x12a3201929a28a309a8111884bb1a2890390c1530c86a402e6504cc321928839640cd0ea64820e3e8378118230541283109812826089) Z)
 (U 0xea86c448a6caa8860c024264210eca64820b531243b2a1009ad2c430ec8a4260b51094bb2128982ca4150ec824a60b41034bb11a280accc0b0ec8a4260b4e893c3290a182cf20d0ec468a02b2e82c3b299200aaa84be0250511283809821832148) (N Z
 (U 0x1ba32931809a828a21190843b292098404415e04609123050918320a42480e02a) Z)))
 (U 0x106c8e464ce8ca6eaaa8c28600244212eca8420643910cbb2291881104292ec8a42603c9094bb2290818f1c2312c86a24043f0544b21a88110f4130eca42860433034bb2a08190fe406f0c86a240424853c321a88110ea12f0ca4286042c833c32a08190cb2070eca8420642850c3b290a1810890d0cea8206431a41c3b2291880c002d0ec8a624023609c3b29a1080ae017e02604c0c422858246) (N (N (N Z
 (U 0x48eacaa4caa6660c486204822130ea86420de9184c3992a08374418ed046a028d4044bc31902a0b5008d0eca26840bc8074338aa1812f201be04069223051128340a20c8) Z)
 (U 0x90ea6ce60c8aa6482420a8642130ca84206a4b10cc3229009a92c22f0ca84206a4a90bc3229009a92a23e0160310a8248580d00e088) (N Z
 (U 0x804e824a66cc4a862ca8042130ca86420fe508cc329a1083edc1312ca64820fb702f81112488c1504a0e026086069) Z))
 (U 0xa24eae28c8e6648ca26ca064428130c84a6207d50644ba291881cf40d12e8a460273d02bc32a19081f3a44f0ca864027ce90b43aa11881dba0cd0ea8460276e82c33a299081cd1250ce8a640273448f8118230520d02a016127) (N (N Z
 (U 0x3b10ab12aa3281a0219099084bb2a19083c341912ca82640f09034bb2a09813b940acf0a82064f0701b3c2a1018ba4a070eca86420e3c03f81182508a148490c2250320c9) Z)
 (U 0x2993992b38a2baa30180a191084b3a9a081315c132eca42860bcb034c3a99200b0840b2eca64082bfd01bc32a18812fca22ed0a68204c4484b43a99200af820b2cea48062b4a41c3b2a190829880fe0460911504a0c226034128) (N Z
 (U 0x2b0ab2b29992182210810844b292180c10412f2ca8620503888c3b2a118840102be044909250831424c0e02608606a) Z))))

set_option maxRecDepth 100000 in
private def aTRLRRLL : E19B.Tree :=
  N aTRLRRLLL (U 0x8e26a8a0e2c8e86ac44e6ca248460212eca648201d7124b3a990208754452cea640281d510cbb1aa108075c312ce6a04821d5094b39a810a0754232ec64a8201d3064b3a128188744152ce84a0261d104cb392029887440d2ce480a261d102c3b299208075a490cea640821d491433a9900a0752430ec6a84201d68c4339a81208752250ce6a04281d488c3b192a08074a190ce84a0621d085433a128098742130ce480a621d08343392028987420b0eca864201c62643b2a099006504d0eca8260419412c3b2298900650350ec8a62041940cc3b2a190804981d0eca8640212606f8054128380863a5) aTRLRRLLR

set_option maxRecDepth 100000 in
private def aTRLRRLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x466224082488664201e04450a24286122450c8290921c00e00c) Z)
 (U 0x28ce6a42e4acca40680a82642130c8a6420cbb08cc3a9a108330c1930ea84620cb502b3c2990a02daa070cea84260c8641cbb2a118832788b0ce8a4260aee09c3b2a19082a280fe04448a1484c0e025052108) Z)
 (U 0xea8484ea6a4c6eca880c6062242130ca842608c90944b2a10819e742312ca6280488d02c4b289021a2b406d0ea480266de84b43a8982122e2070cea864207744c433aa10982329250cea486208c0463cb298a0122008af0ca8620457e0cbc32a10981a0826f0ca4862060c06f8114228508e02504c1a7) (N Z
 (U 0x8a6cae62a8a06c40268844212f0a84620f3d033cc2a18903bd406d0ea86240eda81c3b29a1083b0892f0ca68240e4205f8114260861444c0c82902a0a9) Z))
 (U 0x24c32bc392a30232aa09189819084bb2990a01654452ec624a80593034c321928096440b0eca642805949143b1892a0164a0cf0c864a0259082c33a10a9816390d0ec864a0258c42f80540c8290620e016107) (N (N Z
 (U 0x2ae8a8c4caaca060468624212ce68a240e3f054c3298a10391c0d30ca84260e4501bc3298a1038fa0cd0e8a2460e3881f81182505112829098128320a9) Z)
 (U 0x2a3b2b13b22902a8a1890199084c3a1a9082aec12d0e8a6420ac488cb3a9a1082a41432ce86a420b0e44bc32299082c08a3e046094128310980d00e0a8) (N Z
 (U 0x2a1b09b922b20092a199084339a12883ff90be04189422851130320a41881602a) Z)))
 (U 0xa6c8e464ce6ca8e68a8c0a620244210eca684203dd1443b1a92080f6c292ec8a42603cf094c32298810f1c2312c86a2403d90544b21a8810f5c130eca428603d5034c32a10188eb406f0c86a240332853c321a8810f4a12f0ca428603d0833c32a10188e9a070cea4286036443433aa10188c41070ec8a62043a028c3b2291880ac02d0ec8a624027409c3b29a1080ae817e02604c0c42604a246) (N (N (N Z
 (U 0x431bab2a21b1a92290902188083c31a2890375c150ec86a402dd504cc329a108374c0d30ca68420dd102c33aa1900b4b9430ec6a4820d842a43b2299082da02be04609223049118340860e8) Z)
 (U 0xa1a930a3122a19a9202989080433a990a0285c450ec8a2406a1508c3b192a00a84c190ce42a068a1101c3b1a8902283a22d0ea42806a0c81c33a990a0281145e02504a1123808c128340e8) (N Z
 (U 0xe0c28c0a6c686a46a04824212eca68240fcd0543b290a183f140cf2ca24806f9502c3b2988213ebc06f0ca24806f8082bc32a1900ba482b0eca86420e9803f81182448c142460c8290920e9) Z))
 (U 0x2823a3292a132a219b09a99008904c32920981ecc1530ca684206db04c4b298a101ec40d12ca648206e502bc3298a101e9a0cd0ea6482071c82c3b2a19009ba9432cea48260758454b3a9a1081bf112f0ca6482062e12f81182504a0c426026147) (N (N Z
 (U 0xca486a868caca060248246210d28a2046edf08bc321a8813b74130cea64280ed2517811225089130428e02181c069) Z)
 (U 0x3a32a0ab308223a999189281084bb21a890316c1530ea82460b7301bc32299082f0222f0c68a240c5285343a290982e4a070eca86420b3830c3b2a09182a5847e046092150490b02301a0e8) (N Z
 (U 0xac64864ce08a084226642130ca8462100b02c4b229098402c06d0ea8624102881c33a2990840a10be04609422851130320a42481c08a) Z))))

set_option maxRecDepth 100000 in
private def aTRLRRLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xea082c0ae8a6c8ac46684024210eca64280d2f113c329890234b442f0c6a4820d2b0a3c31a900a34a422f0c84a602d270643b122818b494150ec68a204d2304bc3210298b4840d0ce6a8240d104543b2a19082c701de025089160428c82c086148) Z)
 (U 0xec288a4e24a4a68c66c0a642082130c6a24809a5094bb228901a5542330c860a2499d02cb428982126cc06f0ca4628098a913b420a811a4ea12cf0a2608494081c33a92009a371130cea862046ba0cc3b2a09182110270eca486206b806f81142285810c30894167) (N Z
 (U 0x8ac2a82c8aae04804626642130c8a6240ea908cc3211a883d840b30c8642a0f6501bc321a9083ad212f0c8642a0f6281cb3a992083d710b0eca86420e0c0cf811422858114308a42604c0e9) Z))
 (U 0x132a02a421b3baa18ab1909b01083cc2a099018440d12ea8462060b02b3c229908193a22d0ea8264065883343aa118819520b0ce8a642060248c3b2a19009770c2f0ca8462066822f8118250520a40e016107) (N (N Z
 (U 0x39ab29a0322a0a98a11901084bc2a1810b91406cf086a204e6484c33a29810b9a1070eca86240e3405f810c24458118340a21282c089) Z)
 (U 0x84ea8ac46ca8a0c48e0624226130c6a4028b8708cb3aa09902e740d2eca48602bc902bc329180a2f6a42d0ea28604bbc82cb3aa09902cc90de045089160448c8218380c8) (N Z
 (U 0x26c8268a40c60a8a24642130ca4862101f064c329a108402413e04449223054128380942282604a) Z)))
 (U 0xac428eca84e2d0648806eaac6204210eca648024d11243b2918a0133c450cea624084cd10c3b1aa108132c310ec6a42804c909433928982131c230ec64a8204c50643b18a902130c130ec264a804c1034b39020a992fc06d0ea648024ae9233c2a0901924a42cf04a280649088c3398a82111a9070eca6482042c1343b29a1080cb0470ec6a840242a0cc3b2291880cf027e0214541283808a246) (N (N (N Z
 (U 0x123b32aa3123a92998981208084bb192a0837e4192ce86a402df104cbb1a128837c40d30ea86420dd101b43a29908353a070cea84602d6650c3b2299083598a50cea84602bde11c3b2299082f7827e0460922304a1143408a128) Z)
 (U 0xcae8c826c86a8c84a606a4242130c64a820a6d063c32299082972250eca86420aa05143b2a1900aa7143e046094128320940c80e088) (N Z
 (U 0xec228cac84c66a6428a042130ea86420fab01b43a9a1083e72070eca86420ee609f811243094228581143108a069) Z))
 (U 0x3b22a28ba3b0821b22999189010844ba10a981ecc0d12e864a026db02b4baa1188212242d2e842a608408334ba19280a01a0b0ec84a2607584543b21a9009bf1130ec86a4027e024bc329218819601cf0ca486205c806f8114230520c42a026147) (N (N Z
 (U 0x2b3913022a2a1a99a008910843b29a1083c9418f2ca68240f05054c32a11883bd40d2cea84602f0b02c33aa1900bab90b0eca68420e6407781182508a1444c0c8248260c9) Z)
 (U 0x48ec6aa6c4a8ac2806082464210eca64280c8d1143b2a1081b22c430ec8a4620c890a43b212898321c152ec824a60c7d034bb211a80b2140af0c84a260b308543b291a00b1d90be0248541243809821832108) (N Z
 (U 0x312b12a81a1198a82209084c32a1908413c06f0ca8642103881c3b29a10840f119e04490c2508a144488e02508a06a) Z))))

set_option maxRecDepth 100000 in
private def aTRLRRLR : E19B.Tree :=
  N aTRLRRLRL (U 0x104cae2b00ed04ce2a0a428868642130e86a20425704cc3a18a90095c0cd0e86a20425684b43a18a90095a0d0ce86a20425644c33a18a9009590d0ec86a20425424c3b218a9009508de00e01504a0e026106) aTRLRRLRR

set_option maxRecDepth 100000 in
private def aTRLRRL : E19B.Tree :=
  N aTRLRRLL (U 0x2bb09c140ab3b9932a20a320299019084c329920804644930ca864200f710cc31aa10804643130c8a46200f708cc3192a0803dc1330c468a200f702cc32190a8045c06f0ca64820118923c32a190803da42f0c6a84201188c3c322918803da22f0c64a8200f684bc311a28803da0af0c8642a011681c3b2992080461490eca864200f650c3b1aa1080461310ec8a46200f648c3b192a0803d9130ec468a200f642c3b2190a80459070ec8642a011421c3b29920803884b0ec6a84200e20cf80340a81901c305) aTRLRRLR

set_option maxRecDepth 100000 in
private def aTRLRRRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xc2c4666a86a0088244210cea6842106286781124309122254128418e02508a02b) Z)
 (U 0x6a302a8eaca8ca40840866242130c86a402c5104cc32298902d9406d0ea86402b6e90b43a1a900b2d2130ce8a6420c8441c3b2a19082b6847e0460891484c0d02281c0c8) Z)
 (U 0x84cee28c84a28cc4aa086026642130ca486208b5064c32920099d441330ca6280489902cc3a8982122b406f0ca842608aa893c32a10819e4222f0ca628048a482b43a8982122c2072cea4802670044cb3a898212251070eca862045660cc3b2a109819f8272eca4862066a06f81182504a0c22504c1a7) (N Z
 (U 0xc4a88ec664a628c02644a820d30a84260f3b094c3aa19083c5c22f30a68240f0104f81122508a1444c0e02500e069) Z))
 (U 0x239b0abb0a9a20ab1a31182910804bb2a190815cc612ec64a280569054b399288215c4132ec642a80571034b3990a8215a40b0eca864205729843b1928a015a2150ce64a20857084c3b190aa015c20d0ce642a0856882c33990a8215390b0ec64a28054e2578051130308a816026187) (N (N Z
 (U 0x2289b228a39b2920118990804bc218a90387c0b2f08624a0e2901b439a2890387a12d0e6842a0e2881cb39a128838310b0ec86a420e0c24f810c24854124310a81881c0c9) Z)
 (U 0x2133ab210232ab1289898192084c3a98a1029740d30ea64802ad102b43aa18902bda252cea48620a6c464b3a99200aac10be043092144340a8188160a8) (N Z
 (U 0xe6c8a68aa2a004826464212ec46a820ffb063c32128983fe415e0460922305410c290921182a04a) Z)))
 (U 0xa4ec288a6468eaca6caec6400248210eca6482037d1243b2990820dec432eca84260355094bb2290818d2422f2ca48260355053cb2128818d24130eca4286036b034c32908218d6c06f0ca48260320853c32128818c4a12f0ca24860330833c32890218c8a070eca842603204943b2290818c49230eca428603304343b2908218c89070eca8624027809bc329a09009e017e0260540c422838246) (N (N (N Z
 (U 0xe4c8ce8aac2ca608a660844220f0ca48602d9f063b412a018b67c14d0e86a204d9d04cbb2a0990366c0cd0e64a208d9284c3b2a190832981de0460922245410a2c0860c8) Z)
 (U 0x4aecae282e4a6c626ca8468040212eca486209f1064bb29209826541530ca684029e504cbb290a1827140d30ca6428096101bc32a1188275a28d0ea864029d288bc329218827ca18d0ea684029d484c33a98a102439070eca8624091a2943b2a11881de02d0eca8642073e09c3b29218821701d0eca6842077605f8118244521303408a1e7) (N Z
 (U 0xca44ca0266c86a68082442130c6a8420fb30c44b092a01be4c12f0ca46082f7881f81112508a122460e02508a069) Z))
 (U 0x3a291b232939abb09182a0190a084bb2a18901dfc452eca8640277910cbb2298901d7c250ec84a620783064bb2992081db40d2eca6480276302cbb2a19081d1c070ec84a620780863c32992081caa0cf0ca6480270e82b43aa19081a7a070cea6842069641c3b2a190816c8470eca864205d203f80981504a0c8250321c7) (N (N Z
 (U 0xe6cac6a88c0a2840842664212eca68240ead054bb2a00993a7c070eca84206eba88c3b29a0903b0214f0ca82064e9881f811824854124308b02301a0a9) Z)
 (U 0xc0ae68c6ae8c824a644a802620ed0a68240c391143b2a1900b09c42cf06a8240c39093c3229900b09c230ec64a820c3b0643b21a900b08c13e02488c1504a0e02500e0c8) (N Z
 (U 0xc88e8acac064062244682130ea8624100b01b43a29908402a0be04510a2448c148490e02481c04a) Z))))

set_option maxRecDepth 100000 in
private def aTRLRRRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x2b3a1ba92b1b321a81810a09084bb2a091833e4252eca42860bef034b3a90209b3ac0af0ca84260d04893c32920982ee2150eca68204d0a84cb3a90209b3490b0eca28640a2c0743b2a1900aac81be0450921444c0a821862128) Z)
 (U 0x4d02c2aeec4c660aa688468042212eca4862098d064bb29a09025d41530ca6840295104cbb289218264c0d30ca6842097301c3b2a11882632290eca86240974893c32a1900a542230eca42860992833c32a190825ca070cea6482093041c3b2a118820c82d0eca8642070c09cbb29218820c81d2eca6842070c05f8118250521303108a1e7) (N Z
 (U 0x8aecac2aaea0864028664420cf0a62480f4481c33a9a0903d1112f0ca64820f4422f8110a488c1444a0d02901c069) Z))
 (U 0xc48ea6a62cac428280ca804664210eca6420866b10cbb21298819a4192ec84a260667054bb2128819994130eca42860663033c3290a1817ea0d0eca6420866050c3b290a1819110d0ec84a62059a07780941303108a1a026127) (N (N Z
 (U 0x2339120b02322a1281899908343a909a03972450ec6a4820e682a7811821852124308940c80e049) Z)
 (U 0x2e4aa8624c6880ac680642a42130c624a80bb1034bb209281ad940b2ce2840a6baf01b43a990a02e9a44cf04820a6b9a81c3b2a19082a180fe046086148450c2290320c8) (N Z
 (U 0xea6c8ac602a80846246420f0c84a26101705433a29009c08923e046090a3051118320a42480e04a) Z)))
 (U 0x2a41a1abaa1b23299b00ab9201090844ba10a9810c40d0f2842a0643102bcc2900a18d1406d2e84a2604308533ca1288190c212d30a4208634481bb4a290818da922ed284a20643244c34a10a8190c90af2c8a426036a293cb21289810c89512c842a604322343b2a1908093026d0ea684202d005cc3a992080b400fe04308a144308581e6) (N (N (N Z
 (U 0xca680c0a864aa484c6402862210eca48260db1053cb1aa08136a4132eca62840da9033c3128a01b6c40ad0e46a208d4684c33990aa035190cf0ca82604d0a12c3b229890342835e0460912285412226086108) Z)
 (U 0x640ae8ac86a4ca2c86248604210eca64820a851243b2a1900aa0c430ec8a6240a8109433a1a8902a0415e024454128380980c80e088) (N Z
 (U 0x312b301319a1a0a9a281108843b29a1083ed8990eca68420f280778112430942285111238086049) Z))
 (U 0x12b3923b229b31a82229881891084c329a090205c1530ca6840280504cc3aa099020a40d30ea8462082502bc3228811a00222d0ea8264081683343aa118820120b0eca864207de24f8118250418c829038107) (N (N Z
 (U 0xa6c8ac826c8ac060284464210ec84a620f0d063c321a8903c4c1512ca86042f1101b43a9a0903ada070eca86420e7409f81182508a1444c0922304a0a9) Z)
 (U 0x6caeaec28c680aa864084624212ce86a420c55064c32a0990316c0d30ea84620c3f02cbc2a109831c406d0ea82640c3083343aa11882fba0acf0a84260b9e81c3b2299082cb0a30ec8a6240a5809c3b2a190829d80fe04608c1444a0c825052148) (N Z
 (U 0x2a32a29aa1a198801109084c38a901a411422d2e6208a504483433a9a108411151e04450626084924428c82c08606a) Z))))

set_option maxRecDepth 100000 in
private def aTRLRRRL : E19B.Tree :=
  N aTRLRRRLL (U 0x21bb1ab3b1baa329929bb120821100884c39a8210886c2912e4608a21dd0343c91820a87740af304a028620701b439aa010886a30d2e4680a21dc8533c91a00a877212d304a208620681bb4a990820869430cea48602206463b41928820771132d0642a081dc42bcb2990a00868c50eca48620206263c31928a007709530c642a801dc2334c2a081906e0470ec8a64201b80e43b28a19005a01d0cea2860416806b4c0a902185a016f302a048616803f8114248490a22c5) aTRLRRRLR

set_option maxRecDepth 100000 in
private def aTRLRRRRL : E19B.Tree :=
 (N (N (N (N Z
 (U 0xabb1a1b0aab32a101812099084bb2a109833a4250eca48620c9d064bb2920983254150eca48026ce704cbb290a18324c0d0eca62804ce502bc32921882d1a18f0ca68204ce084c3b298a0133320b0eca28640a040743b2a1900abf01be024452130340a821862168) Z)
 (U 0x12b0a38133a9bb19a0a91aa01084bb2a190824cc452eca8640293310cbb22918824cc252ec8a460293308cbb21a90824dc192ec86a42092f054bb21a900a4bc132ec684a2092f034bb1a1280a4bc0af0ca68420934863c329a108241a14f0ca6840290684bc31a9208241a0cf0c6a480290682c3b2a19081fd81d0eca864027f606f80981484c0d02a086207) (N Z
 (U 0x8a64c84a6e08ac80264264212ec82a604f4704cc3190aa03d140d0ce4a2806f3e48f811820a51118340a821834069) Z))
 (U 0xa4e8c284acec8a8c08a6606424210eca642805dd1143b298902176c42f2ca486205d5063cb292009971c130eca428605bd033c3292188173a18f0ca480265c484bc3290a1816da0d0eca408625ac4378098150320860d02a127) (N (N Z
 (U 0x28c4cea8ca8a8060a4266420d0ea62840e489278118230511183088c0a816029) Z)
 (U 0xa4d0a64e62ca8c0a260884642130ea86402afb08cc3a9a100abbc1330ea86420b1301b43a99200a9ca0ad0ea84620b1081c3b2a19082c1087e04488c142340a81901c0c8) (N Z
 (U 0x48a6a86aa2080c62846421e0450912305810c2a0921282600a) Z)))
 (U 0xc1babc0a3932931821ab2128118884c3a9a1081014192f0a862403e3053cc2a09900e2c0d12ea8460240302c3ca290188f8406d0e8a46204068a343aa09900d620cd0ea846023fa82b3c2290188eca070cea86240374453b42290188d21070eca862043f430cbb29a1080f6898f0ca846023c622c33aa10188b90470eca864202d60743b2a19080b280fe04609414829032226) (N (N (N Z
 (U 0x2a0302b13133a89aa1991200884c32990a037644530ca86402dcd10cc3aa1890366c06d0ea68420d9282c33aa1180b4c10b0eca86240ca811c3b2299082e200fe04289422458114320920e8) Z)
 (U 0x2b20b2a18a2b1b211a818910804c3992a0828f41912e2064a8a1101b43a989022852430ce6a4280a144943b292098281887e046083112320b01502a0a8) (N Z
 (U 0x3289130a9ba998a1a02011084c3192a083f541930c86a420f9f04c4b1a12883e7c0af0c6a4820f8888c3b29a1083e21430ec64a820f4e06f811824885130430d02a0860c9) Z))
 (U 0x233a92a3bb2a2121b010980992884c32921881ccc1930ca2846075f054c329a1009c041312ca468026b102bc32a11881cca28f0ca8246075e893c32a19009c0222f2ca648026b082c3b2a10981ee9250eca864026de48cbb2920981ee9152eca684026de44bc32a118817302b30ca486205cc06f8118250520b0230461c7) (N (N Z
 (U 0x12b1a11b22a9812009aa0908343aa11883c0c290eca84260f01094c32a10983bf4070eca48260ea425781142448c160430c82881a089) Z)
 (U 0x293b2a3123b12a1a8181890a084bb2921883184192eca42860c1b034c3299200b0940b30ca64280b6101bc32a1900af0a22f0ca48620c6286343a99200af6a0b0cea68240b4a41c3b2a19082a880fe0460911504a0c824834128) (N Z
 (U 0xca282ca66a0660488424212ce62a80503f064bb09a82140fc15e046084a0c54124428c82c08604a) Z))))

set_option maxRecDepth 100000 in
private def aTRLRRRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x2b080323a899b139a29a0811084bb29a10835d41930ca86240d73054bb29a08135bc132eca62804d2d02cc32a00993584070eca84206d5288bc32a1890357a14f0ca86204d2a84bc32a08193562070cea84602d1842c3b2a11882cb02b0eca86420b3806c3b2a1890320017e046092150490c22c08c1a8) Z)
 (U 0x33a99b229ba1a9299102312080884c31a8920272c252ec8a240695b08cb4218289250c0b2eca2408699901bc32918a0275244f0ca480269ce84b43a898212672072cea628048ec42c3b1aa1082460b10eca862046d80cc3b2a10982088270eca486206ca06f8114228581143088c187) (N Z
 (U 0x212b3a991a283218091a09084c321a8903c341512e8a6042f6d01b3c229900bda20aed0a86402f6042c3b21a90838901d0eca86420e7003f81122448c150490a8248620c9) Z))
 (U 0x109ab3aba311b2a2b218082119084b3aa18811984432ce8a602466108cbb190aa01a240d2ce864a0264502cb39a10289914070cea8620466090c33a298091982230ec642a8068883433a1928099120b0ce6840a264481c3b298a101a108d0eca8642058c03f80511283809216034187) (N (N Z
 (U 0x123b02b1a93210a89a2190084bc228990391c0d30e8a4260e7101b43aa0990391a0ccf0a84260e7081f811423051128320a41881a089) Z)
 (U 0x8ec4ac48ac80c66a8a622044212ce8a4260c07094c3210a982e940d2ec486a02beb02bb4292009adb242f0c84a260bee8543b299200ab084be04508a144460e0218320c8) (N Z
 (U 0x29b0aa29812b0211a0990833c29a100c05213e04510a26083144460c22c02602a) Z)))
 (U 0x123b28a28b2c13a31b1a9812180908433a992081454490cea46280513114b3aa1908130c430ec6a84205150c43b1289a0144c252ec8a46204c308c3390aa181444192ce84a26050f04cbb120a98143c0b2ce4286a050d01b3c10aa18142a18cf062a48048e84b438992a0123a0acf04286a04f281c33aa190811b1430ec8a462046c28c33a992080cb84b0cea4628036411c3b1aa1080cb8330ec4a268036409c3390aa180f401be02604a1143408c2a6) (N (N (N Z
 (U 0xa9430ab932b99a210201a90884c329a10838041530ea68420df904c4b29920838040d12ea64820df902cc3aa1908378406d0ea64820d8481c33a9a1083611070eca86420d7e28c3b2a190830e8270eca68420c6805bc329920831a00fe0460922305412831098168) Z)
 (U 0x8ac4068aecac6e26a8246804210eca84602ad90a433a90a182b4c0d2eca42806a7b02cb3a90821ab3c06d0ea84620ad68a33c290a182ada0d0cea62084aaa41c3b2a118829100fe024258118320a415032108) (N Z
 (U 0x39329331ba2a118a299000884c3aa11883efc06d0ea86420fdc81cb39aa100bf49132eca64820fd223433a29900bc90170eca84620f2403f81124309821851128340a20c9) Z))
 (U 0x84ce8ea4ec8a08aac8266620442112c64a28082b054c398a902207c1330c642a8084503343a288119d2a230cea46802856524b3a0a901a081130ec6a820467c0cf8118218490d0228460e7) (N (N Z
 (U 0xa9b21b12a321828212989084bb2290983b9c24ed08a6204f3308cc32990a03cc4070eca86420e7809f81142448c160430a82484a089) Z)
 (U 0x46caca48ac86a460ec0822642130c86a402b4904c4b1a1280ad240af0ca86420ca2913c32a1900ad4a42f2c684a02c8882c3b2291883289250ec8a4602b5248cbb21a900b22113e04608c148340a82181c108) (N Z
 (U 0x2b212a20b021a9891908781144289821452124308980c80e00b) Z))))

set_option maxRecDepth 100000 in
private def aTRLRRRR : E19B.Tree :=
  N aTRLRRRRL (U 0x6e8ac4ec28c8aee8a608c4660a24210eca648202cb123c32918a00b2c450eca642082c910c3b1aa1080b1c310ce6a24802c50934398aa100b1418d0e62a840292864339a89200a49250eca642082b230c3b1aa1080af0b1e02605408c0a816146) aTRLRRRRR

set_option maxRecDepth 100000 in
private def aTRLRRR : E19B.Tree :=
  N aTRLRRRL (U 0xb3a2c22b10ba2b1201ba9920b1981084bb299208062c4930ca84260189114c32a19008584432ec6a842018b0c4c322891806242530c8a460216108cc321a900859c1330c684a0216702cc32a19080594070eca6482018a923c32a1098062244f0ca8640216090c3b1aa108062a30f0c8a2460188893c3229180858222f0c86a40216684bc31a1280859a0af0ca8642016481c33a1a90084a9130ce684a0212a42c33aa19080499070eca8642015021c3b29920084384b0eca864200ea11c3b1aa1008438330ec8a46200ea09f80580d02a01c345) aTRLRRRR

set_option maxRecDepth 100000 in
private def aTRLRR : E19B.Tree :=
  N aTRLRRL (U 0x2439182a3433a1aa190bb09abb1228890043b2992080304490eca642800c1114c32a188102fc4330ca864200bd0c4bb22918802ec292ec8a42600bb094c32a188102dc22f2c84a6200bb063cb21289802ec1512ca682040b704cc3a9920802e40b30ea642800b901b4398aa10029a18d0e62a4800a685343a9a081026a12d0ea268400a282b43a89920028a070ce6a28400a64a4339a89200299250cea8620409a48c33a98a1002890b0cea624800a241c3b2a188102b0c30eca864200aa2c43b2a18810270a2f0ca6820409c24c3b29920802384b0eca6428008e11c3b2a19080230390eca8624008c0d43b2a188101b8330eca8462006c0ac3b2a109801b026f0ca4862006c06bc329209801b017e02605408c464) aTRLRRR

set_option maxRecDepth 100000 in
private def aTRLR : E19B.Tree :=
  N aTRLRL (U 0xca6e48a82ce6648ac2682a8ee0ac64042130ca64280057114c3299082015c4330c6a84200550c4c3a12988014c1930e84a260051054c3a1288181441330c842a6004f034c3210a81813c0af0ca64280056913c3299082015a42f0c6a84200548c343a12988014a18d0e84a26005085343a12881814212f0c842a6004e833c3210a81813a0b0eca642800565143b2990820159430ec6a84200544c433a129880149190ce84a26005045433a128818141130ec842a6004e4343b210a8181390b0ec842a6004c2343b210a8181308b0eca486200480743b29218081201be00d01a026384) aTRLRR

set_option maxRecDepth 100000 in
private def aTRL : E19B.Tree :=
  N aTRLL (U 0x12bc321a312c392b21b422892b9b1900b8084c3a9908200744330e6a482001b0a4c39a90a0006c2530e8a420601908cc3992a08006c1930e64a28001b054c3a1288180641330e820a4601902cc3a08129806406d0ea6420801c90b439a9208006a28d0e6a428001a89343a29081806222d0e64a82001a863439928a0006a14d0e84a20601884b43a0829180620ad0e8204a601881c33a990820071430ce6a482001a4a4339a90a00069250ce8a420601848c33992a080069190ce64a28001a45433a128818061130ce820a4601842c33a081298061070eca6420801c30c3b1a92080068a90ec6a428001a2943b2290818060a30ec64a82001a2643b1928a00068950ec84a20601824c3b20829180608b0ec8204a601821c3b2a118800582b0eca8426001609c3b29218800581b0eca4826001605f801c04c503) aTRLR

set_option maxRecDepth 100000 in
private def aTRRLLLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xc84aa8c0602a8642642112ca4680305b02f81144249221450928380982183202b) Z)
 (U 0xa6e48c4aec6ca0a8280266442130c64a082ca9054bb2a099032bc0d2d0a26804caf02c33a8a18132390be046081950490c824838088) Z)
 (U 0xace8a26e2ca6acca46042068842130c84a620867064c3a992081ecc0d30ea6480286102cc3a9a108208406d0e8a624075c89343a9a1081bda070cea8640283250cb3a99200a0e90b0eca684207e221c3b29a1081890470eca8642061c03f8118248450d02a032167) (N Z
 (U 0x30aa32ab232181181190a2884c3229900bca42312c86a402f2904f81112508a160460b02184a049) Z))
 (U 0x32a3ab2132a12b1b818a12b19900884c3992a0814f41912c62a40850f04cc30992a0143c0d30e2064a849501b43a99200947248d0ea6240849e90b43928a0193a2230cea482604e8514339aa1081471310ce6a428049e4943b2a190811e8870eca6482044c1343b29a1080d0046f0c6a840244c0cbc31a92008d0027e04608510a340a81e6) (N (N Z
 (U 0x24a68cc26ac486a0482642012ec8a2604e1908cbb21a890385c132ec842a60e15033c3229908384a230ec86a240e0484f8092150490e02508a118380a9) Z)
 (U 0x1cb43abab09b282a19a101090843b2990a02a8c450cea46208aa310c3b1aa1082b9c310cea42086ae301c3b1aa1082b5a30d0ea86042ab481c3b2a1810a91047e024858114340a20b01a0e8) (N Z
 (U 0xc2648aa8468a0468264200f0c48a206feb04bc3210a983fac0de024289160460c82c0861502a04a) Z)))
 (U 0x4ca90a84ca86e8ca6a2c86426402130ca864022e910cbb2291880b74292ce8a42602d9094b42298810b2c22f2ca486202e7064bc29a1008b8412d0e84a6202a68633c29a1008a6a130ce8a42602b649433a2988109f1230cea684022be44c3b2a19008aa0c3e0260520b01500e186) (N (N (N Z
 (U 0xf0a0c44aca266a486c608824210eca82064d81113c32a0091b604430ec8a6420d810c3c3229180b604290eca86240d45053c32a188135b4130eca82640d6d033c32a098135140af0ca62804d0c82c3b29a090343115e025089148488e026086148) Z)
 (U 0x3283a8231a2191a938b2912180884c3229908276c2530c86a24095d054c31a288127441330e8a640294101bc32a1180a76a42f0c862a409d0833c31a0a8125720ad0ea8462094081c33aa190823b9070ec64a82091e2643b2921881b981d2ec4a68026e606cbb2a19081b30170ec8a46026cc03f811223054128310a21c7) (N Z
 (U 0x231aab391a2831a01208990844b1a28903cbc14f308a6042f6b01b43aa1810bd9a070ce8a6402f6242c3b21a90838a01d0eca86420e7603f81122508a1444c0a4248620c9) Z))
 (U 0xa82ea8e286ac82e60ac68064442130ea6284068d034bc29920097f40af306a40825fd01b43aa1881183242d2e6840a25fe81c33a298091831232ce864a025fe42c3b2a09901a388d0eca864205a203f81182285109216034127) (N (N Z
 (U 0x86acac68ca2802a04468642112ca84206e6f08c4b292081b9a412f0ca42806e5082f8112230508d02a0861901c069) Z)
 (U 0x13b2ab0923203229a998a011084b3a29098304c2530c864a20bf7034c31a0a812fb40aed0a84206c0a90c3b2a1180ab284be04508a160460c4288160a8) (N Z
 (U 0xec6ac48660280a6248a42112e8a624101501b4baa1890404a07e04490c2508a160450c42881a04a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLLLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x22b893293232a23182809991083c322909833cc250eca46820cb3063c329209832d414f0ca48026cf104c3b290a1832f40d0cea40826cef02c33a90209b3310b0eca28640a0e0743b2a1180aaf81be02508a1444c0c821862128) Z)
 (U 0x2933ac3b2b120199398a29a009084c329a108247c1930ca6824092f054c329a100a4641312ca846208ff034c322989023c406f0ca86240932913c32a1900a44242f0ca846208f4833c32a18902382070ec8a62048fa48cbb21a8902431150eca6840292c44c3b229890239106f0ca864207e811c3b2a19081fc01d0eca864207e605f8118230520d02908a207) (N Z
 (U 0xeac4ca28a8c06ac0842664212ec84a026ebd04bc3228901ba2a230ec86a204f4c84f81182444c10a340a82181c069) Z))
 (U 0x4ce8ae8acca488e842c626640210eca68420603143c3192820971c150ec64a02860104bc3210a9817fc0d0eca428065fd02bc3290a1817aa0cd0ea428065f282c3399280a16b1130ce842a065fa42f808c144308981a026127) (N (N Z
 (U 0x10ba23ab29329a18292189084bb2a1890393c152cea82640e4f037811824452130340a80981a049) Z)
 (U 0x4ca86e6824acc80a620a4864212eca86420afd10cbb2291882bf4232ec64a820afd04cbb11a2882bf40b0eca86420afc90c3b2291882bf2230ec64a820afc84c3b11a2882bf20be01484c0d02a0861901c108) (N Z
 (U 0xc82a6ac8c408042a686421e04508c1444a0e02488c1282600a) Z)))
 (U 0xc4e2902c8ed0c84a0a4a6e860642212f0a6842039b064c3a9a090101c1530ea6820440704cbc29a1080f9c0d2f0a684023e702b3c2a19080e6a28d0ea8624040689343aa1881101a22cf0a864203e68333c2a19008f9a0b0cea8642037843433aa19008de10b0eca862403dc2943b2a18810f70a32eca682403dc254bb29a0810f70930cea864202de0b433aa19008b782b2cea684202de074b3a9a1008b781be04609413032046286) (N (N (N Z
 (U 0xc2aa602aea8e8c24c86406420f30a62048db910bcc1a80a136e4250eca82604cfe12c3b22989033f835e0418942285112238086088) Z)
 (U 0xa8c4a84e8a466a2ca80662420130ea84620a3b08cc3a98a1028e40d12ea86240a1901b43a9a108288212d0ea68240a1681c33a299082871230ce86a420a2a44bc32a1890282887e04508a1443809812834108) (N Z
 (U 0x248e42cacc6a46860a8204212eca86420fdf094c32a19083f7422f2ca64820fd5034c32992083efc0b0eca68420f8244f81142488c1444a0e0260860a9) Z))
 (U 0x1318ba2b89ab1382a8a3102190984bb2a18901f3c452eca682047cb10cbb2291881f0c292ec8a620479b08cb39a28901f44152eca864207b3034b3a298901e3c070ce68a24077a85343aa19081caa0ccf08a624070281c33a298901a69070eca862405b011f80981484c0d02901a187) (N (N Z
 (U 0xac244ceaa8c608608a62442130c6a8240eff0c4b3a29900bb8422ed0a86204ea250f811225089128450e02480e069) Z)
 (U 0x5026ca682e6c80ec8a0a24642130e624a80c1f034bb290a01afa40b2ec4620a8b9b01bb41a92082fea28d0e642a80c028343b2a190829c00fe046090948450a4260320c8) (N Z
 (U 0x203083391b219aa28091084b3aa1098411c252cea8642104b08cbb29a09040e413e04489123058114428d02a08606a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLLLL : E19B.Tree :=
  N aTRRLLLLL (U 0x86ceb06ea48c8a468eceac46280024212eca648201a9124bb2990a006244530ca8640215f10cc3229098069c2530c8a640219b08cbb21289806941530c86a4021a304cc321928086840b30ca8642015301c3b29920806a2490eca64280188913c32a1900857a42f0c8a42601a6893c3229900866a230ec84a2601a4853c321a900868a12f0c864a021a082bc32a1908054a070ec84a26019e4543b21a9008651130ce846a2019c42c33a9a1080491070ec8a640219228c3b29920804704b0eca864200cc11c3b22990803a0270ec86a4200f405f80580d023038365) aTRRLLLLR

set_option maxRecDepth 100000 in
private def aTRRLLLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x1292b3299982208811084b41aa081418412ed0a6284106083781114289422252130418e02508a04b) Z)
 (U 0x310aaa30922031aa319810a9084c3120a81aef40ad0ea68240cc4943b4209029b2c2070cea42086c9a41c3b2909a02a180fe04448a160460c2250320a8) Z)
 (U 0x329a3922939b3aa1b22818090908433aa1081a2e4430ec6a48208c10a43b192a08211c190ec64a2808b7054b3a1a8811ff4130ce862a0482302cbb299020a2fc070ec6a48208bc8a3b4218a811b120af0ca842608ba81c33aa1081a1d1430ec64a2808702543b29a10815c01b0eca862405e405f8094130430c8288641c7) (N Z
 (U 0x8e424a8aac06c480a86624212d0a82640ef9033cb2a09813ccc0aed2a84062f0701bc32a09813b488b0eca86420e4803f8114248891424a0e0250320a9) Z))
 (U 0x846caeea8ca8c48684a62062420130c8a620457d08c4b29a090160c1512ca6840256704cbb298a1016140d30ca6480257f02bc329a09015d214f0ca6840255c84b43aa099016020cd0ea8462057682c33a2918815c9230cea8264057443433aa118815710b0eca8642055624f8098150320a4118381a7) (N (N Z
 (U 0x3aa00b3b22a2aa111818990843b2a188138d430d0ea86420e328c78090960460d02904c0a816049) Z)
 (U 0x33a92198ab28a0a03281219908433aa1081ac44430ec6a4280b0f0943b1928a02c34152ce8420a6b0b01c33aa1081abf143e02444c10c340a21a01a0a8) (N Z
 (U 0x2329328a2a2801a19189084b39928a03fe415e044894224581122c08c1182a02a) Z)))
 (U 0x846c2ea5022ae68ea0ca8c6806424130ca86420391114c32a19008e444330ca8642034f094c32a19008d3c2312ca6842034f0544b29a1008d3c1330ca64820389034c32992008e240af0ca68420318853c329a1008c6212f0ca46820380833c3291a008e020b0eca864203184943b2a19008c61230eca648203804343b2992008e010be0260540c821838206) (N (N (N Z
 (U 0x3212b0a8922b2a031998a101084b3a2909836e424f0c8a4206db708cbb2a091836d40d0cea68240d4a4543b2a18902fa01de0450912305810a2a0860a8) Z)
 (U 0x1b09118c23ba2830a3129aa019084bb21a90827ec1930e86a4209ef04cc3aa190827a40d30ea864209b102cc3a1a90825fc06d0ea8640298c90b3c229900a63222d0ea864209bc82c339a290824b9070ec86a42092e21c3b29a1081ea8470ce6a84207aa09c3b21a90821981b0eca864207b403f811821452130340a81c7) (N Z
 (U 0x3382bb32899aa191902209084bb2a0901be7c432ec8a4260f9f0943b0829a13ea406d0e64a820f7281f81062508a144488e02508a089) Z))
 (U 0x232b9aa32bb2219a3100980912884c3192a081c7c1930c64a2806f7054c32128819d1c12f0c6a482071e8a3c31a90a01bda24f0c8a420674688c33a290819e31232ce84a20678c44f8118250430b022846107) (N (N Z
 (U 0x31b932a19230aa28210999084bb2921883b44192eca68240ea1053c32299083b2a24f0c8a6402ea088f811825052130310a82480e089) Z)
 (U 0xe048ea8cca8ac6ac26624084212ec642a80b71034bb120a81ae440b2cea42086c0101b43a9a090311250ed0a42086b5881c3b2a118829e00fe04608a144460c2250320c8) (N Z
 (U 0x10cea8c8aa0260846246420f0ca6280502682c33aa0819409907e04429123058118320a22502c04a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLLLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x2289b228a39b2c0292011899084bc2a09902f2c432f0862a40cf702cbc218928341c06d0e8a6240bca88b439a289033da12d0e6842a0d0681cb39a128833610b0ec86a420cd824c3b2a190828e063e043092150490c42a01c128) Z)
 (U 0xcae88ac00c8c6a6a842e660424212eca682409a5054c31a2900a68c132eca628409a1034bb1a8a01267c0b30ca8206496901b439aa100a64230d0e6a840296684b439a8a0125720b0cea864208e241c3b2a1180a2884b0ec8a64208aa0d43b2a19081d30170ec8a462078803f811824454128288981a7) (N Z
 (U 0x31209332ba81b2102a1989084bc2a1018bba406d0ea82604f5482bc32a09813d588b0eca86420e6003f8112250891424a0e025032089) Z))
 (U 0x2b120aa3233aab213201981910884c3992a0816fc192f086a20464b04c4b9a0a9019b40cd2e4a286061a83433a990a019c9452ce86a02464c44f81182504a094128260c7) (N (N Z
 (U 0xc84e48ac0aa82862a66440212d0a68402e7104bb422988138f222ed0a68204e7a84f811824849118308b01500e069) Z)
 (U 0x241bab22b21aab200980919108433a9a1082f0c50d0ea64280bc11143b1a92082ee428f0c624a80bbf0343b209281adf40acf04620a8bbd01b3c11882a2cba070ec6a4820b4e2a43b2a11882ad00fe026086148490c225032128) (N Z
 (U 0x312a12aa3281818a10990844b210a81c0340be04149422852122380922304602a) Z)))
 (U 0x3ab100882b13baa1b231992a1809084bb29920091d4492eca84260471114bb2a090191cc432ec6a84204750c4bb22909811cc252ec8a240647108cbb192a0811bc192ec62a40846d04cbb0992a011b40d2ec2064a846b01c3b29920091d2490eca842604709143b2a090191ca430ec6a84204748c43b22909811ca250ec8a240647088c3b192a0811ba190ec62a40846c84c3b0992a011b20d0ec2064a846a81c33aa190811a1070eca648204141343b2a19080c20470ec6a84024140cc3b2291808c2027e01504a0e02508a326) (N (N (N Z
 (U 0x2b13b92a22b1a1318a9820900843b2a118837dc290eca84260df5094c32a118837cc0af30a82460dc101b43aa09183592070cea86204d8044c3b2921883598990eca86420b7a06c3b2a18902de017e0450922305810c310a2128) Z)
 (U 0xca860ea86cca8a2a48204664210eca68402a93144bb2a10982a44452ec8a4206a8f08cb3aa08192a1c070cea62048a5281c33aa1018a9b907e026052130308940b01a0c8) (N Z
 (U 0xc42ec04a6866c8a68a04422130ea68420f9501b43aa19083e52070cea64820fcc42bc32a19083c202730ca68420f0805f811442898218511303088c0a9) Z))
 (U 0x32a130aa028b2b31a1a9198821084c32921809b041930c84a260789053c32a11881b0228f0c8a420678888c3b2a19081c21310ec8a402680648cbb212818a019150eca864206680e78118250520a42480e107) (N (N Z
 (U 0x93210a3a2830a981a1928903cb2a18813c7c232cea42860f09033b4a980a13bbc070cea42860eac43781142448a1424c0c82901a089) Z)
 (U 0xa8ce422ca8ca0c26a8086642410ec8a6420c750c3c3229180b1d4290cea68240c6f05343a9a08131c4130cea62840c7103343a98a0131bc0ad0ea62804b3082c33a9a0902cc115e025089148488e026046108) (N Z
 (U 0xc2acc06c64a46a80882420f0ca8620504a88c3b2a118840382be04490c25083142490e02608604a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLLLR : E19B.Tree :=
  N aTRRLLLRL (U 0x2a40ab3a238921342989b9a3128190804c3a9a10808bc1930ea6842021f054c3a9a100887c132f0a68420223034bc29a100888c0b30ea6842021301b43aa190808ba28d0ea8642021e89343aa1900887a22cf0a864202228333c2a1900888a0ad0ea8642021281c33aa190808a9450cea8640222a50c33aa190808990d0cea8640222642c33aa190807b9070eca864202242943b2a19008890a32eca68420224254bb29a1008890930eca864201ea21c3b2a19080610470eca8642018e0b43b2a190086382b0eca8642018009cbb29a10806381d2eca6840218e06cbb29a1080600170cea8642018203f81182504c0c83c5) aTRRLLLRR

set_option maxRecDepth 100000 in
private def aTRRLLL : E19B.Tree :=
  N aTRRLLLL (U 0x29c213a318b92398a92198a2b32810804c3aa1908035c4930e8a62400d5094c3a298810354232f086a2400d5054bc21a88103541330ea864200d3034c3aa1900834c0ad0ea864200d692343a29890035224d0e8a62040d488b3c21a890035214cf086a2040d484b43aa1908034a0cd0ea864020d282c33a1a8900339150ce86a2040ce44c33a9a10803310d0cea684020cc42c3b2298900338a50ec8a62040ce28c3b2a190803308d0eca864020cc22f80580d0118382c5) aTRRLLLR

set_option maxRecDepth 100000 in
private def aTRRLLRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x230aa3029828a1119908781144289222450914380982183200b) Z)
 (U 0xa4e686ac4c8ca0886a024624212f06a4028cad08cc3992820b2b4150cea26804c7842c3b298a1031e08de044881950490e024838088) Z)
 (U 0x128a338a9322ab9a3291802099084bb2a1900a254430ec8a640289908c3b192a0820f4192ec86a240889054bb21a900a02c130ec862a40897034bb219280a0ac0af0c8a640288488bc3218a90223a0cf0c684a026f282c3b29a1081a201d0eca6842055a06f80941484c0a821864187) (N Z
 (U 0x24ace28ac406c68064a248212d08a4620f030a4c3a9a0903c7414cf0a80462e9e81f8110a488c150490e02301a069) Z))
 (U 0x230c2130c21333baa9ba91821900884c321a90814b41912c68a24052d054c321a88112d41330ea86420543034c3aa1908147c0b12e8a624051f01bc322990814ba28f0c8a602450888b43a2989014520cd0ea864204a082b43a2989013f2070eca8624052e5143b2a18811421430cea8642051443433aa190813f10b0ce8a62404a041c3b2a19081220930eca862403dc11bc32299080f702b0eca8642040c0743b2a19080dd81af0c8a624037605c3b2a19080f300fe046094130320a42e6) (N (N Z
 (U 0x86a48a46a88c6a80226442012ce82a604e2d04cb3990aa038ac0d0ec8a2604e0628f811820a541243209411838069) Z)
 (U 0x3a83092babb132a211a18190884c32291882bc42930ca42860a5b034c3a91a00ab340ad0e86a240aec854b3a91a00aab90be04509212438098118320a8) (N Z
 (U 0xa32ab189a218118a1108044b2190a83fd406d0ea48620ff082c33a291883fa90be04289422458114308981303206a) Z)))
 (U 0xa64c82826a4e8aa86c0e8ac40422612eca64820319124bb2990a00c5c452cea2406831510cbb1a89200c4c252ec6a204831108cbb18a9200c3c152ce62a04830d04cbb10829a0c2c0b0eca648203189243b2990a00c5a450cea2406831490c3b1a89200c4a250ec6a204831088c3b18a9200c3a150ce62a04830c84c3b10829a0c2a0b0ce62a04830844c3b28821909f84be0160430d021838246) (N (N (N Z
 (U 0x3b0200bb30ab9a29a9189201084bb1aa010b5642330c4a2680d71034c329920836540b30c4a6082d3301c3b29a100b56242f0ca42860d70833c3291a00b4ca0af0c6a4280d9481c3b2a190833a0630ec86a420ce20743b2a190832400fe04508c1444a0c829092168) Z)
 (U 0x48aec00ab08eac6ce462868204210eca864209f518433aa190827b4430ec8a46209ed08c33992a0827ac18f0c6482a09eb0543b229908268c12cf0642a809eb03433aa1188268c0ad0e8a42609a301b43a2909823f2070cea846208fc42c3b22990823f0930eca864208ce18c3b2a190823081d0eca8642072806bc32298901ca016ed0a8264072803f809223054124310a8227) (N Z
 (U 0x8c02ce086cea46a6a80244210ec8a6240f9d094bb2289813e6c232ec864a20f9303781142488c128418e02508a069) Z))
 (U 0x2c2313a823292a219b09a990089043b2992081cd4492eca8640272510c3b1aa1081ccc310cea48260731054bb29a1009cbc132ec862a4072d034bb2192809c6c0b0cea4826072a853c329a1081b5a130ec862a40728833c32192809b820b0eca6482062a12f80981504a0c426026187) (N (N Z
 (U 0x229ba1ab32829220089199084bb2289813aac232ec624a80ea90343b2909823a7a430ec62a804e8884f81142285110a3809821834089) Z)
 (U 0x3aa1231aab318289b2019208904bb2920982f6c152cea48206c2504cbb290a182f840d2eca42806c2102bc32a19082dda310cea48206c0a84bc3298a012f4a0be0460911504a0c2260260e8) (N Z
 (U 0x133102b221a99aa00891084b39a9200c0790be04510a260861444c0c82881602a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLLRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x48ac8c4ae88cca8406026624212ec8a4260d05094c3290a18312c0d2eca62804d0302b43a90a18301a0cd0ea62804cf482c33a92009b339130eca28640a220743b2a1900ab381be04508c1444a0c821862108) Z)
 (U 0xac82ca2ecaa8a88640ec660424212eca48620971064bb212898252c152ec86a20493b04cb3a91a00a54c0b0eca846209708a43b229098252a250ec8a620493a88c33a99200a54a0b0cea6420893050c3b2a118820202b2eca4862080806f81182504c10c32086167) (N Z
 (U 0xec84c82aae068c60a482642130ca68420ed304cc32992083a9c0af0ca86420e9a88bc329a1083d5a12f0ca64820f4882f811824452130340a82181c0a9) Z))
 (U 0x29233baa32392baa0b1189990084bb29a08118e4432ec8a620462508c3b21298818d41912c8a46025bb02cbb29a01097f406f0ca6820462c90bc32a118096aa0ad0ea680425f281c339aa08116c9230ce86a0425e241f808c148380921502c147) (N (N Z
 (U 0x22b1022bb19a2a989b2101084c32891a0393c0ced0a42860e4e837811825051118320a40a816049) Z)
 (U 0xac8e8ca68c6aca6804022644212ce8a4260b81094bb210a982dfc0d2ec862a04b7d02bc32918a02de2450cea68204b6c90c3b192a082d2099e04508a148450e0218320c8) (N Z
 (U 0x2a13292a281b00a190990843b212988407c192ec86a42101b04c3b290a1840640de04609422852114310b02282606a) Z)))
 (U 0x31aba423292a139b0b3a90218189084c32a19081164430ec6a842040b0c43b229098117c2530ca864203e108c3b192a0811741930ca682403af04c4b29920810c40b30ca4628044d01bc3229098116a24d0ea8642033e88b43a9920810820ad0ea4628042c81c33a9a09010a1430cea6824031244c33a918a010e906f0ca6482041822c3b2a19080900330eca842602ce09c3b2921880a201be02504a0e02504c266) (N (N (N Z
 (U 0x22b12ba8921b1ab01a18a1010844b1aa09037943130c8a6420daf08c4b9aa090368406d0ea68240d3881c33aa1180b5210af0ca86240bb411c3b2a19082ec00fe04489422858114290920e8) Z)
 (U 0x4ca6ca8ee428ac84ca082664210cea86240a4c50cbb29a1082930c3e0460941182904c0a816048) (N Z
 (U 0x862aa08648c44ca4ca0862210ec64a820fe42678112430942284510a38086029) Z))
 (U 0x393022a2b12a23b1ab209980910843b2992082004490ec6a48207ff0a43b1a90a01fec250ce6a42087fd08c33992a009ffc190ec64a2807fd054339928821fec12d0ea648207c4924339928821f61130ec6a42807d8297808c160430d022846147) (N (N Z
 (U 0xa4c88aa408ec66a624082420f306a8024eef08cc31928a03c4c150eca86420e7018f81122448c150490a82480e069) Z)
 (U 0x4a6e46ace28ae0a8c40286426130ca46802c2110cc3212980b1341330ea68420bf501b439a9200ae3222d0e64a802c6e84c33aa19082cc907e042891160460d0228340c8) (N Z
 (U 0x2332aa09ba119a8208110844b2a189040fc06d0ea8624104a81c3b2a1908402017e04490c26086144488d02908a06a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLLRL : E19B.Tree :=
  N aTRRLLRLL (U 0x39aa0b341ba9b8a1b21baa0b112900083c3299208084c490eca842602111143b2a10818844430ec6a84202130c3c3228918084424f0c8a240621108c3b192a0807a4192ec86a240209054bb21a881082412f2c682a40209033cb1a0a8108240af0c8a2460200893c3228901880222f0c6a28401f2833c31a8a0107ca0b0eca842602005143b2a10818801430eca682401f24543b29a08107c9130eca864201ca263c32a099006884cf0ca826041a212c3b2298900688350ec8a62041a20cc3b2a190804b81d0eca8640212e06f809412838086345) aTRRLLRLR

set_option maxRecDepth 100000 in
private def aTRRLLRRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x42866a6a808a204421e0461062488921251130428d02a08600c) Z)
 (U 0xc6ae6ac484acca40860826242130ea86402c0702cbc29a010b01c06cf08a6240cc689343a1a908331a190cea68042c9e41c3b2a1900b2788b0cea86042ad809c3b29a100ab601be0430909504a0e02504c108) Z)
 (U 0x12bb238aa130abab21021809990844b2a190823442530ea6482075d034c3299200a3040b30ea8642088d01b43aa1908234a24f0ca682407b8853c329a100a24a12d0ea864208a481cb3a992081d790d2eca6480288a42cb3aa118822e106f0ca6840287e24c3b29218816081d0eca8640263406bc32a190818b8172eca8462067403f81142484c0c42a062207) (N Z
 (U 0x229329aa31a832101a08990844ba9a0903c0c150cea86402ece42c3b2a11883b688d0eca68420e5e07781122508a1444c0e024826089) Z))
 (U 0x22b180aba33239a1b292291809083cc29218816a41912ca482065a704c34a90a18169c0cd0ea4862059686343a92081967a12cf0a4286059e833b4290a1816510cf0ca4820659424f8098150320460d02a107) (N (N Z
 (U 0x3138a9232a232a98219189084c32a189039341530ea84062e4101bc32a1890392a14d0ea84062e3c81f811824851130340a20b01a089) Z)
 (U 0x1b3ab118a8b10a0322012999084c3292009a9c406f0ca84062a7081c3b1aa1082c51310cea86042b0a41c3b2a1810a93847e046094148288940b01a0a8) (N Z
 (U 0x80c66cca8a282a044664212d0a64802ff902c33aa1180bff90be04509821851130320a20b01604a) Z)))
 (U 0x1082ec4c8ae8ca480a6c64a866024210eca648203fd1243b2990a00fec450eca640283bf10c3b1aa1080ff4310ec6a24803fb0943b1a810a0efc230ec64a0283f904c3b11828a0fe40af0c64a02832c84bc311828a0cb20b0cea648203e8524339aa1080fa1310eca628042cc12c3b1aa0810b3033e0260418d02a01c1c6) (N (N (N Z
 (U 0x8ce22c08cea664a8ca648024212ec64a820d9f0644b122881b674130d2460a28dad02bb4190aa034c10d0eca48620bf40743b12a180b2b81be044492230541222a0860c8) Z)
 (U 0x8a2c8ac4a428a82a840666420130ea26804a2510cc3a18a9028940cd0e2a8604a2488b439a2890289215e043092106340a81901a088) (N Z
 (U 0x290393281b19b0a9a020910843b2a18903f44312eca84620fc70a4c3289a013ef40ad0ea82064f7481c33a892183df90d0eca86420ea203f811126086150488c8290920c9) Z))
 (U 0x26ac8ea8e6288ca80c4a204642610eca624807bb114339a8a101ee4290ce64a8207b70643b11a8a01ecc150ec86a20479f04cb3a18a901e140b2ec6824a079301b4391a8a01caa14f0c68a0246b484b439a10a81bc2070ce864a2069042c33a9218816a81b0ec6a82405b405f8092150490b0230621a7) (N (N Z
 (U 0x28930aaa322832181a1891084b4229009bbb4232d068a024eeb04f811225089160428b02181c049) Z)
 (U 0x4a8e684cc86aca604602a428212ec6a4820c630a4bb229900af442330e8a6240b7d01c3b2a1890306a450cea86402b7890b43aa19082e0a070ce86a402b2844c3b2a190829e847e04508c148490e02281c108) (N Z
 (U 0x32299b32a282011089990844b1a0a81400c0af0c8642a102c81c3b21a9083fb01be04149223050928340a22306406a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLLRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x10aeccea8a8260ac648680424212ec86a420d4b064bb1a28903494152ec68a204d4904cbb298a1034e40d0ec8a4620d368a43b229009b4b2230eca62840d208343b2a190831e81de046094124428c82c086108) Z)
 (U 0xa8ce04aec84e86a6624ac6480220f0ca842609c5113b42a0901a714430ec6a84209c30c4339a9200a70c28f0ca6824099b05433a9a0812704130eca628409c1033b4298a01266c0ad0e8a20649a701b43aa19082412070cea648028ea42c3b29a10823a894d0ea864207c411c3b2a19081a88170cea846026a203f809821854124320a21e7) (N Z
 (U 0x28ea2a8caca06480648264212ec86a204f6904cc32900a1ba5406f0c8a4260ea6893c3290a183da20d0eca86240e1609f810a24258114310b0228580a9) Z))
 (U 0xe84ae688ca68a6428cae264402130ea68420679063cc29a08118e4132f0a8260462502c3caa08191a0c06cf0a8420661e88b43a9a08118ba12cf0a8206467e81cb3a98a0117310aed0a8206465641c3b29a10818d0990eca864025a606f81182484c0c21502c167) (N (N Z
 (U 0xec8a80a66e8a2c82640446212d08a6204e4108cc3a9a100ba0412d0ea68402e7684f811222458118308b01500e069) Z)
 (U 0x28b93092ab2b21ab1a218108904bb2a18812f94432d0862a40b93034bb1a0a812d9c0acf08a6240bc4894b3a992082c990de043092150488c42a0160a8) (N Z
 (U 0xb31292a2a8201921899084c3aa1180c0340be04450c26086150488c82182c02a) Z)))
 (U 0x3201baab1c03a1a90b29122310188843b2992009384490eca642804dd114bb2a0901937c430ec6a84204e10c4bb229098137c250ec6a24084dd08c3b192a08136c190ec84a2064d904c3b120a9813640d2eca620844d701bc3192a0812b2190ec84a20648e84c3b120a98123a0d0ec84a06248c81c33aa190811a9070eca6482043a1343b2a19080c30470ec6a840243a0cc3b2291808c3027e0260541282508a266) (N (N (N Z
 (U 0xb2882413b1aabb099a1201084c3a2918837d42930ea68420dc70644baa189037c414d0ea80462d6081c33a99200b5910b0eca86204d8a24c3b2a118831582b0eca86420c2406bc32a189030c817e044292230541243808c128) Z)
 (U 0x3a2b18aa3b22a1980a01192908433aa1081aacc430ec6a4280abb0943b1928a02a3c150ce4260a8ab901c3b1a90a02ada24ed08420a6ab481c33aa1081aaa943e02504c10c310a21a01a0e8) (N Z
 (U 0xce4ccaa468e4082806a2462130ea86240fa501b3c2299083eca0b0cea86420fda42c3b2a19083c601b0eca86420f1603f81144289123058114320a20a9) Z))
 (U 0x12b3b2092a099b009aaba02191084c31a28901df41530ea8642076d034c3a298901c1c06f0c8a64208548a3c3229881206a22d0ea8642084083343a298902032072cea684026ee50c3b2298901f98870eca862405c011f8118250490c82c01a147) (N (N Z
 (U 0xa64ee4ca8a0ca2608624824130ca86402f1f08b3c298120ba6206ed0a64082e9841f81112488c1504a0c22901a069) Z)
 (U 0x11b2b2292b21aa21830089190844b229098327c2512ca42860b41034c3121a80b1e40af0ca86024c8a90bc321289831fa152ec468a02b2442c3b299200ac104be04508a14438098218320e8) (N Z
 (U 0x24ca40c6a8466ac0882421e04490c2508a144488e02608600a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLLRR : E19B.Tree :=
  N aTRRLLRRL (U 0x34122ba8b9232312ac3228098199084b3992a0809a41930c86a20425f04cb41a0a81097c0b30e8642a026f01c33992a0809a218f0c86a20425e84bb41a0a81097a0ad0e8642a026e81c339a0a8109610b0cea6248026c41c3b21a8810960930ec6a428026c21c3b2a190809581be0130320621502c1a6) aTRRLLRRR

set_option maxRecDepth 100000 in
private def aTRRLLR : E19B.Tree :=
  N aTRRLLRL (U 0x323929a8931b9a409b9a03b320a810904c32a11880514492eca64082143114bb29900a050c4330c8a4062135094c322900984d4232ec84a062141054bb21280985041330ca8462012d034c32a118084b40af0ca846201449243b299020850a450eca6402814290bc322901884d224f0c8a402613488c3b2128188502150ec84a02614084bc32a118804b20cf0ca8460212c82c3b21281884f9150ec84a02613e44c3b2a190804910d0eca8640212442c3b2a190803c04d0eca864020f012f80580d021838305) aTRRLLRR

set_option maxRecDepth 100000 in
private def aTRRLL : E19B.Tree :=
  N aTRRLLL (U 0x1b2c3a3a8a11a11c218baa3193b00a80904c32a118801fc4930ca8426007f114c3aa188101dc4330c8a642007d0c4c322908181cc232f0a6842007b064bc29a09001ec152f0a6820407104cc3aa118081b40b30ea8406206d01bc32a118801fa48f0ca8426007e91343aa188101da42f0c8a642007c8c3c322908181ca22cf0a6842007a8633c29a09001ea14cf0a6820407084b43aa118081b20ad0ea8406206c81c33a9a10801e1190cea6824007845433a9a0810199130cea8460206a42c33aa101881a9070ec8a420606828c3b2a118081888b0eca8406206221c3b2a118081584b0eca8406205611c3b2298810150330eca8642005006c3b2a1890014017e01603402c424) aTRRLLR

set_option maxRecDepth 100000 in
private def aTRRLRLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x1a298a8320290a119908781184189123050928340a42281600b) Z)
 (U 0xa84c8ac6e4c60a82a80642642130e8a4260bcd0933c2a1081af32432ce682a04c7c42c3b218a9031f08de04488a1444c0d028816088) Z)
 (U 0x26ea8ca8c6e2a8ec84a0604264212eca8620487510cbb1a920821cc292ec64a8207ef064bb21289821c4152ec86a2047d904cbb218a811f5c0b2ec6802a486f01c3b2a188121d2430ec6a48208728a43b192a081fba190ec84a2608708543b21a8811f62130ec862a047d682c3b1a00a921ba070eca8426086c41c3b29a10815381b0eca862405e005f8052130340a223064227) (N Z
 (U 0x12a331319aaa80a0189a11084bb2a11883c6428d0ea62480e8e81f81112488c160430d02881a049) Z))
 (U 0x4cae26ac30c24e8a860e4ac88064210eca64820549124bb2a1908151c430ec6a84205450c4bb2a1098150c252eca8642053d08cb3a92098150c152cea6842053d04cbb290a1815040d2eca6482053f02cbb2a1908134c06d0e6a84205328c343aa190812b222cf0a684204ac84b43a9920814020b0cea6842047641c3b2a190811d8870eca6482046212c3b2a19081168350eca864203de0cc3b2a19080d58270cea6842035605c3b2992080d980fe024454128380982c6) (N (N Z
 (U 0x229921932a229aa0089910804b3a28819388c2330c642a80e25033c320a990386a130ce8a2604e1648f8114224521143808a11838089) Z)
 (U 0x2b10bab1022b22b99a1a0901084c3a9a0902ba41530ea84260a9f01b43aa1908299222d0ea84260aa281c33aa19082af1232cea68240ad445433aa10982b2107e046094148310b00b01a0e8) (N Z
 (U 0x8a6c62caa284024866420130c684a20ff102cc31928a03fac06f0c6a4820fea82bc31920a83fc207e046094124460c22a0941303208a) Z)))
 (U 0xead02464a2cece64a28c80a608642130c6a42802f7094c32290818aac2330c64a8202f7064c32128098aac1330c820a462ab02cc32009298aac06f0c6a42802f6893c32290818aaa22f0c64a8202f6863c32128098aaa12f0c820a462aa82bc32009298aaa070ec6a42802f64943b2290818aa9230ec64a8202f64643b2128098aa9130ec820a462aa42c3b2009298aa9070eca8426026a09c3b29218809a81be00c22a0941c04c286) (N (N (N Z
 (U 0xcea840cea4a66a46c862802420f0ca84260d911143b2a1881362c430ec8a4620d910a3c3229809362c230ec86a420d75063c31a289035d4150eca86402d3b02bc3229810b4ec06d0e8a6240d0e81c33aa190834390af0ca86240b4e11c3b2299082d382be02488c150490e02488c188) Z)
 (U 0xac908acec88ca66a8604260424212ec86a4209eb064bb1a2890278c1530ea8642096b04cc3aa1188271c0b30e8a42609cd01bc3229188279a28d0e8a624094e88b43aa1188251a0ad0e8a42609d081c33aa190823d9130eca864208fa30c3b2a10981ee8470ec8a46208420ac3b2a19081d681b0ec8a62407b605f8118250521242c08c1e7) (N Z
 (U 0xc2a44a0c6aa66c86880244212eca84260f87114b3a92081be1c432cea62840f7301c33a298813e22230ec86a240f888543b1aa010bde2072eca86420f3e11f810c24858112430d02908a0e9) Z))
 (U 0x130abab210b2a219b21198a810843b29a1081bb4510cea640286eb10cbb2291881b04292ec8a42606dd094bb2290819abc230eca486206cd06433a920981b94150eca486206c686433a128189b82150ec8a462069a2a780981484c0c42480e147) (N (N Z
 (U 0x1ab0a91b293202a010a199084bc229809395c06cf0a86042e5681c33aa1810ba11070ec86a042e3005f811423058118308a41302a089) Z)
 (U 0x2933a329a1192b18820091aa084bb29218830641930ca62840c1d034c3299200b02c0b30ca68240b6d01c3b2a1900afca22f0ca62840c1a833c3299200aeaa0af0ca84260bfc81c3b2a19082a700fe0460941444a0c824834128) (N Z
 (U 0xac86286a0684064a24a821e04490c2508a144488e02181c00a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLRLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x2ac4a28ca8ae8c4a06086264212eca84260cf3094bb290a182fe40d2eca40826cf502bc32921882d7218f0ca68204cec84c3b298a0133ea0b0eca28640a160743b2a1900ac401be0450911484c0a821862108) Z)
 (U 0xac2862ace8864cac46a4840062212d02a068496d094b412818a25242330c042a8695b033b4291820a52244ed0a2604896c90bc310289a256a130ec64a82092a264bb290a1822184d0ec4a82068860cf81142284510a38086127) (N Z
 (U 0xaec8ea4cca026a60288464212ec8a4260ed5094bb2298813d5c2330ca86042f4d01bc32a1810ba52070eca86420e8409f811423051128380922304a0a9) Z))
 (U 0xe0a48c8c428aceea646686a2042130ca862406151144b29a081177c4330c8a640262308bcb21a90818a41930ca8460261d02bc321a908189a18d0ea846025d082c3b22990096c1230cea846025d242f8098150320b00b016127) (N (N Z
 (U 0xa24c4ca88aa8a060864624212eca68402e4504c3b229081b8ea230eca68204e5684f8118248541242c08a1181c069) Z)
 (U 0x122b0992a33082b29200a1990843b2992082d14492eca84206b3b10c3b1aa100ad0c312ec8a4260b2b094bb298a102d040d2ec6a2804b3f02bc32192882cf20d0ec6a2804b2082c3b2a1180aaa04be026054128310a226016128) (N Z
 (U 0x4a2cc8a48c06084a2664210ec6a48030130a3c3229098403c25e0450922224c10c380942284604a) Z)))
 (U 0xca842e284eaccab086c0e6840624212cea6240842910cb39a9200909c292ec8a42603e9094b3a290818eec232ec84a260425054b3a1a881108c132eca42860421034bb2988210e9c070cea6240842890c339a9200909a290ec8a42603e889433a290818eea230ec84a26042485433a1a881108a130eca428604208343b2988210e9a070eca682404162543b2a11880be02d0eca8624023209c3b29a1080a0017e01444c0e022858286) (N (N (N Z
 (U 0xa4c2ac30ac66868e2a60844020f0c8a4260deb094c32a190837a422f2ca62840dd70344b2a118837540b0cea68420d2e44c3b2a19083610990eca86420c1a0743b2a190830401be0450922305112838086108) Z)
 (U 0x230a982b39ba2b2292101899084bb22891829242530ca62084a4701b43a99020a912070cea84260a4249433aa0819290107e0260520c42c0520a81c0a8) (N Z
 (U 0x20ca2404acca668640882420f2ca82406fc510cbb2290983f142530ca68240fe301bc329a100bda0530ec6a4820f680b781062448c148488e02508a0a9) Z))
 (U 0x30aba1a3389bab123298901a90a04bb2a19081ebc452eca864027af10cb3a299081ebc252ce8a64027af08c3b21a9081f54192cea846207b5034b3aa11809ed40b0ec86a4207d28633c2a11881ce20ccf0a8460273882f80981484c0d02a016147) (N (N Z
 (U 0xa42cc42acaa68080862464212ec64a820f0d0643b21a8903c2c14ed2a68042edd01b3c29a0903a52070ec8a6420e3809f81182508a130430c42484a0a9) Z)
 (U 0xca2882e44cc80ac8a6046264212f0a84206c2110b4391aa00b10a18d0e6a2804bec82c3b218a902cf88de0428911484c0d028816088) (N Z
 (U 0x3b32aa00b9919aa20091083c329920841220be04510a2448c142430e02608602a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLRLL : E19B.Tree :=
  N aTRRLRLLL (U 0x84312cc8e50c26c64aea820a86e0642130ca864201850c4b42a11880614292eca842601c1094bb2a1081870422d30a48620185063cb292098070414f2ca482061c104bb4a90a1807040ced2a428061c102b43a92188053a18d0ea284601b085343a8a10186c212cf0a248601b08333c28920186c20b0cea8462014e4a433aa091806c1250cea824061b048bb4290a1806c10ced0a428061b042c3b2a19080538b10eca842601b02943b2a108186c0a2f0ca482601b0253c329208186c0930eca864200d60e43b2a18900448350eca862041120cc33aa099004482d0cea826041120ab43a8a19004481cd0ea2860411206f8098150320463e5) aTRRLRLLR

set_option maxRecDepth 100000 in
private def aTRRLRLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xca86ca028446264201e046084a0c50928450c42c08a1602600c) Z)
 (U 0x91b929b38b2982229028a19084c3a9a108319c152f0a64820c67034c3aa1908305c06cf08a6402be688c33aa11883261070eca86420c9821c3b2a19082a1027e0460911484c0d02a01a0e8) Z)
 (U 0x243a9b3242a39ba819312009890843b2a18902174450cea6820485d10c33a29881232c230ec86a2408cb054bb29920822a40d2cea468028a902cbb2a1908209406ed08a62048bc88bc321a89022f214d0ea864206d481c33a92180a1c10b0eca846208702343b2a190815d8470eca8642060603f8092150490e0248381c7) (N Z
 (U 0x6a8ec6ca8ca208404286426130c864a20f3d034c3a192883cbc0b30ea84620ee301b43aa19083afa070ce68a420eb044c3b2a190838f8170eca84620e5a03f81142488c1444a0a4260620e9) Z))
 (U 0x2289b3881bab033a1a80a12a19084c319082a162406f0c6420a858881c3b19082a1621070ec8642a058621f80320b0188540b01a087) (N (N Z
 (U 0x8c06a48a8c8628c2466a0420d0e6a2480e430943b2299083904230ce84a620e3f067809223051128380941480e069) Z)
 (U 0x29319a2bbb2a020b298a0119084c321a8902ac414f0c8a6204ad088cb3a9a0812a7143e046094124320920e00e068) (N Z
 (U 0x3289b932a92a0118a219084bb2a1908400419e046094148490c22a0940c80e02a) Z)))
 (U 0x10a31bb8ab3212b1aba2a01181890843b2992080f24490eca642803c7114bb2a10818f14430ec6a84203c30c43b1a89200f04252ec8a24063bf08bcb2128098ec4130ec682a043bd02bc32128098c3212f0c482a0633c82c3b1a89200ee9250ec8a240631c48c339202898e990b0eca628042ae12c3b1aa0810ae033e0260540a82181c1e6) (N (N (N Z
 (U 0x2328ab2bab319a8190992102083c3229009b734232d048a062d9f054b39a280936b4130ce6a8240d3e4543b2a19082d901de0448942245810a2c0860a8) Z)
 (U 0xe6ca84a84684ca8ca602264200f2ca28604a0b10cbb0a9a01282c232ec86a240a0b053cb1a0a90282c0cf0ca28604a0290bc31a0a90280a0d0ec2a6804a0248c3b21a890280915e0230520d02a0861901a108) (N Z
 (U 0x2ca44ca206866c8682a044210ec6a4802fc70a3c32298903f142530ca82604fc301c33aa1081be11430eca86420e9411f811424888930430e02508a0a9) Z))
 (U 0x8a6ea68c8e4aa8c86ca04042262130ca68420719064c321a8901d8c1530ca6820472104c4b2a11809a9c0af0ca84260778913c32a18811cfa42f0ca846026ac82c3b2298811b79232ec86a240764454bb21a8811c89130eca864205d406f8118230520d02182c167) (N (N Z
 (U 0xec86a46c8a2806c08a246420f0c8a6420ed90943b229180bb64230ec64a820ed10643b21a900bab412f0c864a20ead03780922305412838094228460a9) Z)
 (U 0x6a4c8a6cc846ca604a0824282130e6a4280c51094c3a90821ae0c06d0e6a4280c4a8933c1892a02e2a0d2ce462a08b3242c33a921882b880fe041890960450c42a0320c8) (N Z
 (U 0xa31a33181228291a099084bb299200c0340be04509223058106310a22602c02a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLRLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xa93a332891a819aa31a0109084b3aa1098346c452cea84206d1910cbb229188346c292ec8a4026d1908cbb21a908345c192ce68a240d17054bb21a8813454132eca82640d130343b21a9083442190ce68a240d108543b21a881343a130eca82640d0c8343b2a190831d81de026054124428c82c0861a8) Z)
 (U 0x311c11808093b80b229b2aa219084c3aa190826d41930ea864209a9054c3aa1900a6a4132f0a846209a9034bc2a1180a6a40ad0ea864209888643b2a190821881d0eca8640286206f811820652130340a8107) (N Z
 (U 0x38a32913a2ab00a02191990843b1aa1083d6430f0c8a6420f4508c3b21a8903d14130ec864a20f6702bc32118a83d9c06d0ea64280f5a81c3b2192883d690b0eca86420e0a0cf809821854124308a82504c109) Z))
 (U 0x42cee8aca284ca828c0a606464212f0642a80611034c3a1928818040b0f2a6428066301b3c2990a017fa070cea8642067e50bb42990a01921070eca8642066a30cbb21928817188b0eca846205a403f8118248460a415032127) (N (N Z
 (U 0x993ab21a92302a0210999084c3a9a108392c1330ea64820e5f02b43a9920839920b2eca68420e6a24f811825052130310a80981c089) Z)
 (U 0x8ace644a8e6aa0c4c6062422810eca64082bd7113c329180a2f5c42f0c6a4028b8f08c3b192820ae3c150cea62840bb303343a89a012ecc0ad0ea28604b2e82c33aa09902cb90de025089160448c821838108) (N Z
 (U 0x2b0a191ab01a812a2099084c329a108404c13e04489422851130380942282602a) Z)))
 (U 0x2329388ab3bb1229a1ab18211810884bb2a109812e4450cea462084b710cbb22989012d4312eca846204a10a4bb229009926c230cea486024b3064bb29a09012c4152eca6284049f034b3a89a0112a40b2eca8604249701c33a9218092ba190eca682404ac8543b2a0990124a0ced0a2680449282bc32a1810923a070cea2860447642c3b2a181090a0470eca864204260e433aa19008c782b0eca684203ba0743b2a19080c700fe026054124320922a6) (N (N (N Z
 (U 0x8ca4ce8cc46a664a08608242212ec8a4620df70a433aa1081b7a42330ca64802dc102bc4aa109836cc06cf0a82460d6a81c33aa18813639130eca48620d7626433aa118832e82b0eca86420bda06c33aa18902f4017e0450922305810c308a4148) Z)
 (U 0x29b0b2a39a2b3201a9821109084c321a890298414f0ca84260aa2913c3292081aa7a430ec8a6204a8e48cbb21a89029e915e04608c148340860b01a0a8) (N Z
 (U 0xb8b2b1319a1aa29902100884c3aa1900be5c0b0ce8a4260fa6494bb29a1083ef8990eca68420ef20778111430942285211238086089) Z))
 (U 0x32a3b2991aa33a3a3009a81891084c3a9892021344530e862a4080302c4b9a0928204406d0e46a28076c853439a2809201212d2e6842a084481c33a1a8811b611330c864a207dc22cbb21298816e81b0ec6a824066c05f810c248430d029062147) (N (N Z
 (U 0x84ae4c86a6a0a8206862442130ea82640f1f08cc3298a103ba40b12ca62480ee901b43a9a0903a4a130cea68420e9244f81142448a148490c22c01c0a9) Z)
 (U 0x4ce88ca46ec68c2a420664a28130e8a6420c69094c3a29900b1a4232f086a420c69054bc21a900b1a412cf0864a20c3a8333c219280b0ea0be04488c1504a0e0260460c8) (N Z
 (U 0xc88ecac6628462aa48042112c8a462104d02bcb2a1908413213e04450c24889160460d02a08604a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLRLR : E19B.Tree :=
  N aTRRLRLRL (U 0xa846ce68ac8c646c8a6ea8420422012d0a8260425110cc322989009442530ea68420253064c3a29900893c132f0a8462024f034c3aa1908092c06d0ea6842024886343a29900890212cf0a8462024083343aa190808fa070cea8260424450c33aa118809090d0cea8460223641c3b2298900910a50ec8a640224224c3b22990808d887e02604c0c81502a206) aTRRLRLRR

set_option maxRecDepth 100000 in
private def aTRRLRL : E19B.Tree :=
  N aTRRLRLL (U 0x29c23b239ab13b21992880c129b812084c3a2990804342930e8a624010b094c3a29881042c232f086a240111054bc21a88104441330ea864200fb034c3aa190083ec0ad0e8a642010c8a343a29890042a24d0e8a620410a88b3c21a890044214cf086a20411084b43aa190803ea0cd0ea864020fa82c33a1a8900439150ce86a20410e44c33aa190803d10d0cea864020f442c3b2a190803a08d0eca864020e822c3b22990803802d0ec8a64020e00af80580b0160462c5) aTRRLRLR

set_option maxRecDepth 100000 in
private def aTRRLRRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xcaca6664868402280420d0ea6842106486781144289820652122450c42c08a02b) Z)
 (U 0x212b1b2a12a9a33020819099084c311882a2ecc06cf06a4820cbc8a33c1892a02d9a0d0cea42806c7a42c3b290a1829c00fe044890960450a4260320a8) Z)
 (U 0x8a2eae82ac28cac4ca840066642130ea846028ad10cc3a18a9022840d30e864a0278b02b43a29900a2b222d0e68a2408a0853439a29009e2a132ce64a8207184643b2a19081a301d0eca8642056406f810c248418d02a064127) (N Z
 (U 0x2923ab292a281b08099219083c329a0903cec1530ca68420f0304cb3a992083cf40d12ea86240f3501b43aa18903a92070eca86420e4205f81182488c150490c42602a0c9) Z))
 (U 0x8eac428ac42a48a8a86c206642010eca6042856710c3b1a9020959c252ec86a4205650643b122809958c130ec840a6256303343a9a108158218f0c48a02655e84bc3210298957a0d0cea8642055a4678098106320b01502a127) (N (N Z
 (U 0x32a08a329b1aa098192110804b39aa100b894132eca64820e25034c3aa190838b406d0ea86240e2e81c339aa100b831130eca64820e0c237811821852124308b01502a0c9) Z)
 (U 0xca4e0a8c48caca84262866042112ca86402af708cc3a99200abb40b30ea86420ac301b43aa1900abe222f0c86a402a5884b43aa19082b3a072cea46802a5842cb3aa11882ac907e045092130308a81901c108) (N Z
 (U 0x10ecaca028ca84860626421e043092160450d0288460b01a00a) Z)))
 (U 0x6ce482a82ea6488ae806c4ac042260f2ca482603791143b1aa1080ddc312ec8a4260359094bb2289018d3c22f2c84a6203750644b29a0810d241330ca648203690344b29a0108d1c06f0c84a620372863c329a0810c4a12f0ca64820364833c329a0900c42070ec8a42603244943b2289018c61230eca6482032e4343b2a18900c69070ec8a640229c0cc3b2a190809d027e0260540a82504a246) (N (N (N Z
 (U 0xa204ec42ca268e64a86ca804210eca86420d991143b2a1900b66442f0c8a6420d99093c3229900b664230ec64a820d990543b192a00b66412f0c648a20d99033c3192280b6640be02488c1504a0e026086108) Z)
 (U 0x2b9090b99bb29a22aa09321810084bb2a189027c4452cea682049f110cc32a190826040d2d0a6840298102cc39aa010a6bc06cf06a80249d688b439a2810a75a14d0e6a80429ba81c33a9a100a4610b0eca864209182343b2a1810a190470ce8a64027740ac3b21a9081dd01d0eca8642073a03f810c24854124380921c7) (N Z
 (U 0x2e0cca0a6686a846a04824212eca68420fb50643b292018becc150eca62840fab034bb2a1180bebc0b0eca68420f5407781182488c150418c42a0920a9) Z))
 (U 0x6a4e8c8c6ec84aca6a06402428210eca6428077911433aa10819ddc430ec8a64207750c4bb2921881d94190cea6820476b04cb3a98a011d240b0eca8206475501c3b2299081dca30cf0a682046d684b43aa10189b12070cea8260469842c3b2a101897e0470eca8642060406f8092160450d02882c1a7) (N (N Z
 (U 0xc24a2ae4a806a8c0864264212ec84a260ead054bb218a903b240d30ca46280ec501c3b229900ba4a22f0ca64280eb681f811821854124310a82484a0a9) Z)
 (U 0x3293822b212a19a9b09a1008904c329a10830ec1930ea84620c39034c3aa118830a40b0ec8a6240c2e893c3229900af8a22cf0a84620c3683343aa11882f720be0460941484c0c42a0160e8) (N Z
 (U 0xc8c42ca8a06a0266884421e04510a2448c148450e02282600a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLRRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xbb2b228a3a3283121819891084c321a900b4141330ca64820d07034c3299200b1bc0b30ea86240cff01b43a298812fca22d0ea86240cec81c33aa18903341070eca86420a2a0ac3b2a19082ac00fe0460861484c0c229054128) Z)
 (U 0x8ca4ae8ccaa44668a602e60284212ec86a40298d064b39a2810a6441530ca8642096f034c329a100a5340b2d068a02496b01c3b2299082632290ce6a802499088bc32a190825320cf0ca6840296e82bb41aa010a5aa070ce6a804292c41c33aa18109c48470ec8a640282e0acbb21a90820b81d0eca8642070803f811825052130290921e7) (N Z
 (U 0x82a62c846ccaa0804682642130ea86240eeb01b3c29a0903d32070ec8a6240e7809f810c2508a160430c42484a069) Z))
 (U 0x21b3a9131ba2b0228b29a081190843b2990a0197c452eca8620465d10cbb229188196c2912ca6480265102cc32a1018992c06f0ca648205ec82b43aa109816da070cea840625c441bc329920818f08b0eca8426059e11f8098148340a40c81c147) (N (N Z
 (U 0x13b00aab3132aa1201899908433a99208398c48d0ea46280e631143b1aa10839d4310ec6a8420e662c78098218541243088c0a816089) Z)
 (U 0x2329890b1b9328232281910898433a99020ae8c44d0ea46028ba110c339a900a2e7c230ce64a082b8d05433a98a102e740cd0ea26804b9b02b43a8a1812c7a0be025089148448e0218380e8) (N Z
 (U 0xa24e8ca808a608a62464210eca6802501704bc3298a0140940b0eca8206500301bc3298a0140820be04609123050918320a22502c08a) Z)))
 (U 0x320ab92a34138aa38b32a10181990844b2a1900919c4330c8a460246708bc3192a08104c1930c86a42045f054c321a9008f8c1312c684a2045f0344b1a12808f8c0b30ca8642043501b43aa1180918242d0e864a2044883343a192808dca0ad0ea8462042481c33a299009181230ce68a420448454339a29008dc9130ce8a642042441c3b2a19081068870eca864202fe0743b2a190809201b0eca864202a605bc32291880a980fe0230520d02a0642a6) (N (N (N Z
 (U 0x6422ee0644c0aa2c6c8a86421e0406922305412838098008) Z)
 (U 0x1bb29228b1b92b031282219088433a8992029dc450ce2a4680a750943b192a0829cc192ce6284a0a7101c339920a829b907e0214521303808c1482a0a8) (N Z
 (U 0x28928aa921aa2032118981083448a91823e52230ce64a280f944578114424912185810a2a092049) Z))
 (U 0xc8e44ac8ca8e8c8662c466a2042130c84a6026cd0644b2920981e5414f0c8a426080c893c32290819ffa22f0ca4826081485433a990821f21430ec8a46207e62a781182484c0c42480e0e7) (N (N Z
 (U 0x68e448ca6cac0260a264842130c6a8420f190c4bc229900bc1c22d0ea84062eb681f811126086150490a82484a069) Z)
 (U 0xca4ec48a866ca2c8640624a82130e64a820c73064c3a1a908308c12d0ea86402bac90b3c229900aeb223e0460851484c0d02a00e088) (N Z
 (U 0x24c842a68ca66ca2480421e04490c2508a160418c42889800a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLRRL : E19B.Tree :=
  N aTRRLRRLL (U 0x2b1c008bb289c4cbbb2a132a101a19084c32a189008ac4530ca8620422b10cc322990808bc2930c8a624021f094c3229881087c2312c86a42022f0644b21a890087c1512c86a20421f04cc32a190808840d30ca8640222102cc32a1908078c06d0ea6842022c86343a9a10807fa14d0ea684021fe84b43a9a108080a0cd0ea6840220282b43a9a108075a070cea8642022c4a433aa190807f9250cea864021fe48c33aa190808090d0cea8640220242c33aa19080759070eca864201ce21c3b2a19080538470eca8642018a0b43b2a190086282b0eca8642014a09bc329a10806281cf0ca6840218a06bc329a1080528170eca8642014c03f8098150320b0405) aTRRLRRLR

set_option maxRecDepth 100000 in
private def aTRRLRRRL : E19B.Tree :=
 (N (N (N (N Z
 (U 0x8cea6464ea8c80a8c6024264210eca82460cdf094bb2921883224190eca48260c9f0543b292081b36c132eca42860c7f034bb298a01333c0af0ca84260cdc893c32920982d3a150eca68204cd684c3b298a0133290b0eca28640a020743b2a1900aaa81be024851130340a821862188) Z)
 (U 0x2a3388a83b2a99939b121a081084bb2a1890246c452eca8620491110cbb229188240c292ec8a62048f908cbb21a908247c192ec86a24090b054bb21a8812464132eca826408f3034bb229890237406f0ca6842091c8643b21a890241a14f0ca6840291484bc32a118823aa0cf0c8a62408d881c33aa19082351070eca8642069c11c3b2a19081fb81d0eca8642069a05f80981484c0d02908a247) (N Z
 (U 0x32188ab2320092b0292190984b42a19083c740cd30a86402f2d02b43aa1900bb020b0ce86a240ec245781142448c1424a0e026026089) Z))
 (U 0xe2ca84a84cace88aa806606442210eca642805cd1143b1aa090172c30f2c84a6205c90644b21a881171c132ec682a405bb033c321298816ba18f0c86a2045c484bc31a0a9016d20d0ec6a28405aa43780981502a09412826127) (N (N Z
 (U 0x3289b299133a32a010a199084b3a129883964190ec8a6420e5228f811822851130320941480e049) Z)
 (U 0x3091a98b30a94223b2821199084c3aa18902c6c2530ca62840a77034c3299200ac3c0ad0e8a6240afa894bb299200ac088be045092128310b0188160a8) (N Z
 (U 0x2ac82a84a20a04866c64210ec84a620ffb063c31228983fec15e046094228511302488c1282604a) Z)))
 (U 0x2c6e2b066e84a46e60acca4808422130ea482603fd054bc2128818ebc1312ea248604010344ba890218d2c06d0ea842603fc8933c2290818eba22d2ea428604008334ba908218d2a070ce8a420634248cb3a128818d0912f0ca842603c8294c32920980f20950eca862402c809cbb29a0900b2017e046094144228381c6) (N (N (N Z
 (U 0xa02ea2acaeac6c8468680442212eca64820de1063cb29a09037641512ca86420dc304c3b298a10377c0d2eca84620ddd02c33aa118834d10b0eca86420cbe0743b2a11882ff81be0460942285113032086108) Z)
 (U 0x22b189129bb0a31a22809910804bb229180a884232ec86a402a3b04cbb218a9028e40d2eca86240a2501b43a1a90828c212f0ca64820a3683343a9a090283a070cea68240a0241c3b2299082800a3e0260541283109812834128) (N Z
 (U 0x32a38b28aba982198a1011084bb2299083f3c252ec8a6402fa708cbb21a900beec1330ca86420faf01b43a921883dea070cea64802f7c42c3b2a19083b38270eca48620eb006f81122508a160450c22c08c109) Z))
 (U 0x6ca86a2eca828c8aec064024462130c86a42075d0544b2992081cb40d12c468a026cf02cc3aa19081be406f0c8a642075e89343a992081e9a0cf2c486a0279682b43aa19081d22070eca864026d050cb3a1a8901ee1152cea684206be41c3b29920098d04b0eca864205c803f81182504a0c4260321a7) (N (N Z
 (U 0xce42c88a0866ca6680a24420f0c86a240f01053b421a8813bfc12f0c8a6240ea029781182508a1444c0c22600e069) Z)
 (U 0x2a1322991bb2b1902a018908a04bb2298903184252ce8a6204c6b08cb42a1900b0fc0b30ea68042c5101b3c21a8092f6212d0ea68042bb881c33aa1900ad410b0ec8a6240ad809c3b29a1082b981be04508a160450c22c04c128) (N Z
 (U 0xc0844c662c6a6a288044212ec8a426103b0943b22988140e4232ec846a2103702c33a1a88140ca13e04509122850930430e02608608a) Z))))

set_option maxRecDepth 100000 in
private def aTRRLRRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x30a91232a8819ba9b21a0811084bb212988357c192eca62840d71034bb299208348c0b30c6a4280d6d01c3b2298903542230ec8a2640d5c8343b29920835520af0c6a4280d2081c3b2a1900b461430eca86240b3611c3b2a190831f00fe046094128450c829092168) Z)
 (U 0x3212b88bb1231a29a1932990008843b299208275c48ed0a842069d510c339aa100a75c30f0c8a24609d50943b29a090273414ed068a2049a104bc3218a9026840d0ce6a28049cd02b3c2a081926ac06d0ea8642091281c339aa100a3f1130eca648208fc23433aa1180a2f04b0ec8a64208bc0d433aa19081b58170ec8a46026d603f809821851128340a2207) (N Z
 (U 0x23188a2b9b2813181298a1084c3228901bb942330ca48206f6b04b3c210a983d7a0d0eca82064e2209f81112428c160428a825058089) Z))
 (U 0x2c13a2b19b29289a2083281921084c3a9920098340b12ea6408260d01b43a92098184a14cf0a6802460284b4ba9902099aa070cea48620612463b429a0811809132cea6480266a42cbb29920099588af2ca6408265621c33a9a10816981ad0ea682405a605f8114248510b01882c187) (N (N Z
 (U 0x2a09933931a2b0a0219299083c32a1890396414ed08a2640e5903343a290983a0406d0e8a4260e6c81f809223054124310a81881a089) Z)
 (U 0x4e8cac42a880c6aca66280442130c624a80b89034bb120a81afd40b2d08240a6c0101bc31a90a02fe224cf0a42086b6481c3b2a19082b000fe0460861444a0c2250320c8) (N Z
 (U 0x2b22aa3210198208919288343a9a108401a13e04490c2448a160450d02282602a) Z)))
 (U 0x10ca28e8ca2e6864aa04e648c4602210eca68420509144bb2a1081941c432ec8a46204e10a4bb22909813f4252ec8a42064ef08cbb2921881414192eca48260503054bb290a1813a40d2eca628044f902cb3a98821136406f0ca684205008643b29209813fa150eca42860490833c32a118093ca0b0cea6208448e81c33aa101891b1070ec8a46204742a43b2a09900c602d0ec8a64023120ac33a298108c38270eca684203d20743b2a19080c500fe026052130310922c6) (N (N (N Z
 (U 0x3b2c319b33aa299208219081084bb2a1908380418f2c8a6240e01054c3a2990837ac12ed2a82640e01034bc2a118837ac0af308a4260deb01b43a2909835ea070cea84620d7a42c3b22990835e8930eca86420cc80743b2a190830b81af0c8a6240c2e05bb42a099030b80fe04609223054124310a81a8) Z)
 (U 0x40c8aeea4c8aa8c246280664210eca64820ad5124bb2a190829f4432ec8a6420ad108cbb21a9082b4c12d0e86a420ab684c3b2299082aa0a3e026054128310980d00e0c8) (N Z
 (U 0x33ab299aaa31120a0198900844ba298903eec06d0ea86420fd084c33aa19083f590b0eca86420fce23343aa19083c081b0eca86420efe03f81124309122858114340a20c9) Z))
 (U 0xac330baa31b9a012932181a09084c329a09020cc1530ca6820481904c4b298a1021740d30ea8260485302c4baa08191f2406f0ca8426084a893c3298a10216a0cd0ea8260481882b43aa00991baa070cea862046d044c33aa09811e610b2eca682407f42543b2a19081768170eca8462065c03f8118250510c8288381c7) (N (N Z
 (U 0x28b112ab0229b219a309010844b2289813cc422ed240a628eeb04f81112508a1604289821834049) Z)
 (U 0x1c3b430b9b2a02aa19021099084c329218832841912ca42860ca50344b299200ace40b30ca46280c8b01bc32a1900b20a22f2ca42860ca2833cb299200acea0af0ca64280c9681c3b2a1900acb1230eca64280b4a41c3b2a19082c200fe046094148310a824834168) (N Z
 (U 0x11b2a11a2020918990803cc1a0829415c06d0ea8426105881f811243094228509142888c1901a04b) Z))))

set_option maxRecDepth 100000 in
private def aTRRLRRR : E19B.Tree :=
  N aTRRLRRRL (U 0x211b3a92b023b29a23230a918819084bb1a92080adc292ec6a42802b5094c32298810acc232ec64a2802b1054c321a9008abc132ec864a022ad02c3b1a92080ada290ec6a42802b4893c32298810aca230ec64a2802b0853c321a9008aba130ec864a022ac82c33a1928809f90b0ec86a4022aa24c3b1a920809702be01303808c160461e6) aTRRLRRRR

set_option maxRecDepth 100000 in
private def aTRRLRR : E19B.Tree :=
  N aTRRLRRL (U 0x1b2b92a31b11b9ba330a8aa190892004c32a1908060c4930ca86240183114c32a1881060c432d08a64201830a4b4229890060c252d08a620418308b4c21a908060c18d3086a2401830534c21a881060c12d0e86a42014c86343a1a890053214d0e86a20414c84c33a299080531290ce8a624014c49433a298810531230eca8642014c3243b2a18900530c50eca8620414c30f80981502c00e245) aTRRLRRR

set_option maxRecDepth 100000 in
private def aTRRLR : E19B.Tree :=
  N aTRRLRL (U 0x23b2c22b093ac00b11c298b1203a199084c32a118802d44930ca842600af114c32a108182bc4330c8a64200b50c4c322891802bc2530c8a24060af08cc329a10802cc1930ca682400a7054c329a081029c1330c6a28400a7034c31a8a01029c0b30ca8642009b01bc32a118802d248f0ca842600ae913c32a108182ba42f0c8a64200b48c3c322891802ba24f0c8a24060ae88bc329a10802ca18f0ca682400a6853c329a081029a12f0c6a28400a6833c31a8a01029a0af0ca8642009a81c33aa190802c1190cea864200a045433aa19008281130ce8a46200a043433a2918082810b0cea8642009841c3b2a19080258870eca846200881343b2a118082204b0eca8642006811c3b2299080220350ec8a64020880cc3b22918801a0270eca864200780743b2a190081e01b0eca8642006605c3b22918801980fe0160340a8524) aTRRLRR

set_option maxRecDepth 100000 in
private def aTRRL : E19B.Tree :=
  N aTRRLL (U 0x6c8a2e4ae8c6e8c26aa684a86442ec020130ea82064045114c3aa081181144330e8a64200450c4c3a2918801142930ea68240043054c3a9a081010c1330ea62840043034c3a98a01010c0ad0ea8206404491343aa0811811242d0e8a64200448c343a29188011228d0ea6824004285343a9a081010a12d0ea6284004283343a98a01010a0b0cea8206404451433aa08118111430ce8a64200444c433a291880111290cea6824004245433a9a0810109130cea6284004243433a98a0101090b0eca682400402543b29a0810100930eca628400402343b298a0101008be00e016026384) aTRRLR

set_option maxRecDepth 100000 in
private def aTRRRLLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x20928a83202989a11908781184189222454106308a82503200b) Z)
 (U 0xa84cc826c4a6c80a6a064284212ce84a602c43064c32a11882d6c0cf0c8a6204ba088c3b2a10983260c5e046092150490b022816088) Z)
 (U 0x2b212a1022b422ab9a30998091084c3a1a9081c4c1330ea8642076502c4ba298901d9406f0c8a64208688a343a298901b4a22d0ea8642082c82b43a29890211a070eca8624086851433aa19081b49430cea8642084642c33a2989020b10730c86a4207f224c3b2a1890196846f0c8a642065a0af81182504c0c82901c1c7) (N Z
 (U 0x309ab229b23291912280a1884bb2299083cdc252ce8a6402f1708f81142488c1444a0e02480e049) Z))
 (U 0x22bb3a32a9a3a1923013a90991880844b29a10814141930ca682405170544b2a099012740d12ca846024f902cc32a1018943c06f0ca8420652090bcb298a1013b20cf0ca8460249882b43aa1018930a070ec8a42604a64943b22988113b9230eca6824051845433aa1018930106f0c8a46204842a3c32a09900d382d0ec8a64023480ac3b2298108ec8270eca684203d6073c32a19080ed00fe04608c14831092266) (N (N Z
 (U 0x3b28a18aa09aa29021991080343a990823874430ec2a6480e1b0943389aa10386c18d0ea64208e1290f808a21452122310921c00e089) Z)
 (U 0x322ba9bb2a01a309aa0991010844b290a182b840d30ca42806a6102cc3290821ab7c06d0ea84620ae68a343a90a182b920d0cea62084ab241c3b29920829180fe046090918320a4150320e8) (N Z
 (U 0x8ac2a82c8a4804626642012ec468a02feb02cc31a90a03fb406f0c6842a0fee81cb3a992083fa10be04508a160450c2290981303208a) Z)))
 (U 0x2aec86ae2c8ae26caeca486404682130ea864202f1114c3aa19008bc44312ea684202d90544ba9a1008b64130f2a648202d90343ca992008b640ad0ea684202b685343a9a1008ada12cf0a648202b68333c2992008ada0aed0a6482028c433b42992008a310af0ca6842028c253c329a1008a3093e0260540c80e0261c6) (N (N (N Z
 (U 0xac422ac84a6e6ca684680024212ec8a6420d850a4bb229900b6042330c68a420d5d034c321a908349c0b0eca86240d909143b2a1900b63a42f0ca68420d78833c329a108353a0b0ec86a402d1a44cbb22990832202be04508c148490e026086148) Z)
 (U 0x8ca4ec4a8ecaa6648826c620402130e6a84209af0c4c3aa1081a524232f0a4802694904b439aa10826b230cf06a24809cc8934398aa102732192ce8042a68ec41cbb210289a3b08b2eca862048240cc33aa09181d50270eca2864075406f81032425412838094167) (N Z
 (U 0x43b0aa32ab29819182210908433a992083ddc490eca28406f7510c3b1aa1083ddc310ce2a4806f7508c3b2128983dd4150ce482a60f750343398902a3dcc06d0ea84260f7081f809821851128448d02908a109) Z))
 (U 0x50aec88ca48ca88c2a06606244210eca648026c31243b1aa1081b04312ec8a42606bf0943b1a89021aac230ec64a8206bd06433a0a8119aec130ec642a806b9033c3192a081ada190ce82a0466b484c3b190aa01aca0d0ec6a82045e20cf80981504a09422846167) (N (N Z
 (U 0x30a9a99312aa302010a199084b3a1a900b9e4132ce86a402e8244f8118230521243408a1181c049) Z)
 (U 0x3a31310aba2032b29998a011084bb2921882eb4192eca48260bff054bb29a0812fc4132eca42860c150343b2a11882ea2290eca42860c0e834bb2921882b201de0460941484c0c4228260e8) (N Z
 (U 0x309b229a281a01aa1091084c3a9a108403c06d0ea8642102481c3b2a19083fe80fe04510a26086148490c22503206a) Z))))

set_option maxRecDepth 100000 in
private def aTRRRLLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xc6a48e4cea688ac8060226442130c8a4260cf9094bb29209830fc152cea68204cf104bc3290a182e520cf0ca62804cea82cb3a92009b391130eca28640a140743b2a1900ab081be04488c1444a0d021862108) Z)
 (U 0x393228aa28b29a321a81b18901083c3218a8124ec48ed08260a493b11343a9890224fc430ec6a84209390c4338a992024f424f0c4a062893b08c3b09aa1024f418ed040a26893b04c3b010aa1a4e40cd0ea6240892090c3b290a1822084d0ec08642a8820cf808a2145810a34086187) (N Z
 (U 0x29931932328a8218229099084bb2920983b6c1530ca64280e8b01bc32a11883b0a290eca84260f4041f811824452130340a22301a089) Z))
 (U 0x431a2ba3b282a329b8a1909901084bb2a109818544530ca864025db10cc3229900980c232eca62840611034c3299200982c0ad0ea8264060e83343aa1188181a0b0ec8a64025e848c33aa099017d10d0cea846205ee42f8098150320a40e016147) (N (N Z
 (U 0xce2aaec86ca6a4806684422130c86a420e4f054c321a900b97c1330c864a20e5b037811821854128310b012826069) Z)
 (U 0x4caea26ca6c28300a60884642130ea84620adf10cc39922882b7c0ad0e8a6420ade88b4391aa082b7a13e043092106340a81901c088) (N Z
 (U 0x18a30aab2281029209990843b21a890402c14f0c86a20500904bc3299200c0140be04609121854122320b02182c06a) Z)))
 (U 0x1ab4192bb3a2a923182ba0990120884c3a9a1080d4c1312ea6482035302c3ca990a00dac06d0e8a264040a8a343aa09900d3222d2ea648203c082b3c2989200f5a070ce8a624040a4c433aa18900d31232cea684203c044bb42990a00f59070eca8642037a30cbb29a1080f1892f2ca648203c622c3b2990a00bd0470eca864202d60cbc32a11880b582be0460941482901c226) (N (N (N Z
 (U 0x8ce48ecaa484c6a02660a248212eca68420de70643b29a09037941512ca84620dd90344b2a1180b7240b30ea86420db901b43aa190834da070cea68420d9641c3b2a19082ea0270eca68420cc00743b2a19082eb00fe0460922305412831092148) Z)
 (U 0x64eca8c80a64ac842a286064212cea62408a4110cb39a88122904230cea62408a4090c339a8812290223e01444a0e0248580d00e088) (N Z
 (U 0x321093b2b01b11a1aa2809084c32a19083f642330ca48620fd3064c329a1083e9412d0ea86420f8681c3b29a0903e11070eca86420ed809f81112488c1504a0e02508a0c9) Z))
 (U 0x4ec8a2e42a0e8c866a6a2608424130c86a2407ab054c3aa19081cc40d30ea8624072101bc32a18901eba44f0ca684027ca90b43aa19081d620cd0ea8624074e81c3b2298811b49232ce68a2407cc45433a298901b01070eca8624062211f8118230520d02901a167) (N (N Z
 (U 0x22b1baa3298128a009a1910843b2128983be4150eca62840ee3033b4299020bbac06cf0a68240e9681f81182508a124460c42484a089) Z)
 (U 0xb119aa33931b3aa02821099084bb192a083104192ec842a60bb1034bb218a812fa40af0ca46280c0e91433aa1081aff243e04608a148450d0218320a8) (N Z
 (U 0xeca0486ca8c66a822044210eca8642105118343a0190ac14442ed00a642905108bc3192a00c144190ce6480a30510533c1902a0c1440d0ec8a420702a18bc310a29840a81de02488921251130428d02a08610a) Z))))

set_option maxRecDepth 100000 in
private def aTRRRLLL : E19B.Tree :=
  N aTRRRLLLL (U 0x20ab41a2989a3aaa1c1b02b13920108843b29920806f4490eca6428018d114c32a190085d4432ec8a42601bb094c322990086dc22f2c84a2601bb0544b21a90086dc1330e864a201b902cc3aa190805a406d0e62a4801a485343a1a900865a12d0e846a201a082b43a9218804b2070ce6a24801a449433a299008659230ce864a201a042c33aa118804b1070eca8640213830c3b2299008660a2f0c86a40219824c3b29920804884b0eca864200d211c3b22990803e826f0c86a4200fa05f809815023038305) aTRRRLLLR

set_option maxRecDepth 100000 in
private def aTRRRLLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x244c68a6a6a880042420f0ca8642106482f81184189123052124448d02a08602b) Z)
 (U 0x84aea864a2e60ac48c0628642130e8a4260c67094c322990833142330ea84260ca901b43aa10982e1a070cea84620c9242c3b2a118832508b0eca86240b1809c3b2a19082a000fe04488a1444c0e025052108) Z)
 (U 0x23a8a1ab0a1b23aab102181891084c39a920823242912e862a0479302c4b9a00a9221c06d0ea8420688c90b439a28811a9a130ce64a820762464339928a02241150eca8426087a21c3b29a10815e01b0ec8a62405fc05f811420c488c82c064147) (N Z
 (U 0x22932b2a32b0118819a108a044ba09a903b8c0ccf0a68042ec481f8108a508a144460e02504a049) Z))
 (U 0x29b221a92a31a29198b22810908044b990228958c0d0f264082a56302b4b992028958a14cf264802a56284bb411a8821589132d0462a0856242bc311a8a015889530c462a80562237810c228510c216026107) (N (N Z
 (U 0x23ab31a1293190a818a21908781182504a0c22504c0981a009) Z)
 (U 0x2e8c48caca488a80460a62642112ca46082ab901bc32a1081a9f242f2ca64082b0a81c3b2290982c00a5e04608c144320920a81c088) (N Z
 (U 0x2a30a31a9a9a0129a109084c3aa1180bfec0be04449223058118340a20b01602a) Z)))
 (U 0xe2ad04ea86e8426ea86ca42c04628130ca86240393114c32a18810e4c432eca846203990a4c32298900d7c2530c8a620435f08bcb2921880e641912c86a24035f0544b21a8810d7c12f0ca4862039486343a9a1080c9a14d0ea6840232684c3b2a11880e51290cea8642032649433aa19008c9923e0260540c82c00e1c6) (N (N (N Z
 (U 0x8caeca84a4466ca628608420212ec84a620dc90643b1a2890371c1530ca86420db102cb4229810b6ac06cf06a8240d5481c33a2980934a9230eca86240bee11c3b2299082e502be0460922305410c29092108) Z)
 (U 0x318400bb409b9031a90aa2a219084c3a9920827e44530ea648029f910cbc21928827e40d2f0864a029f902cc3a99208262406d0e6a84209f8893439aa100a7e222cf068a4209f88533c1a2900a7e212d0e6a842098881c33a9a10824d9070eca8642093621cbb2a19081f50470ec8a46207d409c33a129881f50172ce486a207d403f810c2485412838098207) (N Z
 (U 0x3ab22332299a2991808091083c31a9200beec290ec428a60f97034bb2920983ee406d0e62a408f7a84c3b2918a03df9450eca86420eaa11f811424889122460e02508a0c9) Z))
 (U 0x2b93322baa303b1a1a0a998108904c32a18811cbc1312c8a260471f02cc3aa08191e8406f0c8a246079a89343a281891aba0ad0ea8026478881c33aa10099c99430cea860246fc44c33aa08191d3106f0ca8260460212f81182504a0c42881c147) (N (N Z
 (U 0xa46ec4868c260ca08a4264212eca48260ed9054c32990a03a8c06f0ca84260ea0893c32920983b5214f0ca84260e8e81f811824851130340a22301a0a9) Z)
 (U 0x3ab0c323aa0232a9919a0901084bb298a102edc0d2ce6a2804c1f02b439aa100b11a30cf06a2804b5a82c3b2a1180ab404be0460911504a0a2260160a8) (N Z
 (U 0xe4cacaa802a60884266421e0430922225410c380942284600a) Z))))

set_option maxRecDepth 100000 in
private def aTRRRLLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x2b1b9a2cac2302a189009219084bc2299082f54232f0684a20cfd02cc39a10a833f406d0ea86420bd490b43a1928833f20acf08642a0cfc81cb39a29083389130ec86a420ce224c3b2a190828f863e04508c1444a0c82901c128) Z)
 (U 0x2313a2b92b32a99a1309a18010884b3a9209826bc152cea280649ab04cb3a10a98268c0d30ea6482099902b43a99208265248d0e8a64209588c43b2a08192378a30eca648208ac12c3b2a18902280350eca8642078a0cf81182065412831098147) (N Z
 (U 0x28b239a32b28292011a099083c32290983d24250ec8a2406f5508c3b21a8813d8412f0ca42860f5f033c32900a1bd34070eca86240e0409f8090a2858114310b0228580c9) Z))
 (U 0x23982b193aab213212b0a081990843b29908219fc430ec64a802655064bb21289819ec150ec64a20865104c3b210a9819f40cf0c842a605f283433a128981739150eca486205a0077809410a310b01a026107) (N (N Z
 (U 0xc6a4a64c862ca0a08842642130c86a402e7d04f811820a52130340a41181c029) Z)
 (U 0x3b2ab210b232199aa190a81084b3aa18812f344330c862a40bbf034bb1a0a812d6c0ad0e8a6240bd28943b192a082d5899e0430921504a0c4288160a8) (N Z
 (U 0xa329229301a0129a099084c321a908405413e04489422858114310b02282602a) Z)))
 (U 0x2310bab3a092b229a9ba18311809084bb2a1098122c44f2ca4820648b10cc32a19081224312eca846204850a4c32a188111fc22f2ca486024850644b29a09011fc1530ca628404830344b289a01120c0b30ca8604247d01bc329218091d218f0ca6824046e853c3298a1011da0cf0ca2680447282bc329a00911b2070eca846204744a43b2a188111b9230eca628404724343b289a0111d90b0eca8604246c41c3b2a18109078470eca8642041c0e43b2a19008e802af0ca684203a00743b2a19080e780fe0260540c829092326) (N (N (N Z
 (U 0xc8a22e8aac68a668c46440022130ca64280dd711434aa188137044330ea68240dbb01b43a9a10835a20b0ce8a6204d6a48c3b1a8a1035e08d0eca86240cac11c3b2299082e280fe0428942245211438092108) Z)
 (U 0x2a1b32823a29a2a0b1091819084c32129882a641912ca24860a970344b299200aa540af0ca84260a72893cb290a1829720cf2ca64802a8e82c3b2a1890296125e0460941482a094118320e8) (N Z
 (U 0xcaaccaac8824806864024620f12a24680fab0334c290a183eaa0cd30a86420eec03f8114422982125112832094069) Z))
 (U 0x10a3aa1333a8821a992b1980a1084c321a9081dbc1912c68a24076f054c321a8811c2412d0e8a46207ce8a3c32298091bb2230cea842607ce5143b2a18811bb1430eca864207ea24f81182504c0c82900e107) (N (N Z
 (U 0xae4ceaacc8066a208684224130ea84602f2308b3c298120bae2070cea48260ec045781112488c1424a0d02901a069) Z)
 (U 0xa64eac62a4acc6088a084624212ec86a420c69064b3a1a900b1d41330ea86420c53034c3aa1908310c0ad0ea86420c2c83343aa19082f7a0b0ec8a6402b4228cbb21a9082bc81be04608c1504a0c825046108) (N Z
 (U 0x2cc0a266486a6a8248042130ea8462104901b43aa19084122070eca8642101005cbb2a118840400fe04490c2508a142490c42889808a) Z))))

set_option maxRecDepth 100000 in
private def aTRRRLLR : E19B.Tree :=
  N aTRRRLLRL (U 0x70c4aee4ac8686506c8c862a0242012eca64820245124c3229098090c2530c8a402623708cbb21289809041530c86a20423f04cc3218a8108f40b0eca64820244923c3229098090a24f0c8a402623688c3b212898090214f0c86a20423e84bc3218a8108f20b0ec84a26023a4543b21a88108c9130ce846a2023842c3b22988108c0a3e01603408c11838206) aTRRRLLRR

set_option maxRecDepth 100000 in
private def aTRRRLL : E19B.Tree :=
  N aTRRRLLL (U 0x2b4123229b92923b1ac1b9b0a2890084c32990a003cc4530ca264080f110cc31aa10803bc3130c8a42060ed08cc31928a003ac1530c462a800e9034c309182a039c06f0ca642800f2913c328990203c242f0c6a84200ee8c3c322908183b222f0c64a2800ea853c3118aa003a20cf0c2460a80e681c3b2990a003c9450eca264080f050c3b1aa10803b9310ec8a42060ec48c3b1928a003a9150ec462a800e84343b09182a0399070eca842600da11f80340a41a01a2c5) aTRRRLLR

set_option maxRecDepth 100000 in
private def aTRRRLRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x32a1b2b0280a110999084b399082a416c070eca6482105403f81122228514249118310a82487004b) Z)
 (U 0x2933aa090b22a032a1809991084b3a1a900afe41330c8a6240b8301c3b2a109832fa450cea86402b6290b43aa1908329a072ce86a402c9244c3b2a19082c3047e04608c148490d02281c0e8) Z)
 (U 0x2131abb229b139aaa08320109908433aa1081a2b4430ec6a48208ab0a43b192a0820e4190ec64a2808a9054339a2881207c130ec862a0483502cbb218128a29c06cf0a8620488490b3c1a28811a82130ce8604a286e41c3b29218815781b0eca862405fa05f80831484c0d028864187) (N Z
 (U 0x8a6ec6c2848a0c802a4646212ec64a820f3b0644ba1a9083cb41330e864a20ef902c33a291883ab9230ec64a820e5806f81182508a148450b0230460a9) Z))
 (U 0x2e468c300904ea4ec806ca2a864212eca86420549114bb2a19009524432ce8a6420549094b3a299009524232ec86a42054d064bb2a19081514152eca8640254504cb3aa118815140d2cea8460254502cbb2a1908135406d0ea8642054a86343aa190814ca14d0ea8640253284b3c2a118814ca0ccf0a8460253282b43aa190812ea070ce8a642047841c3b2a190811e0870eca8642039611c33a299080e58270eca864204100743b2a190090401b0eca8642039405c33aa11880e500fe026052130340a8306) (N (N Z
 (U 0x68acc48ac468686042a242012ce86a204e1b04cbb20929838940cf0c8a6420e2e88bc3210a9838a20d2cea28604e0844f8118250521242508a118380a9) Z)
 (U 0xc86ea4ca8a4c6824c268640212eca84260af90943b2921882bc4192cea62840a8103433a99200ab840ad0ea48620a6a8633c299200aab20be024452130340a8188160c8) (N Z
 (U 0x28a44cc88aa40686624200d0e46a208fec84c33990aa03fb10de04189222450930380861502a04a) Z)))
 (U 0x3093aa29b8aa11aa1a01b3b281089043b29a1080d3c510eca6428034d1143b29009a0d2c430ec6a42803490943b1a88120d1c22f2c42a08634504bc31892a00d0c0d0ec820a4634102bc310a8218c2a12f0c624a8033e83343980a920cf20b0cea4026832250c3b2280918c69230ce820a4632c42bc328a0190a1053e0260450c8218381e6) (N (N (N Z
 (U 0xac4ee2ac4ac660a648608824212ec8a4620d890a4bb229809365c2330ca86402d3102cc3229810b554070eca84260d889143b2a1881365a42f0ca86402d5482bc3229810b4c2070eca86240c9411cbb22990832502be04508c148490e02488c148) Z)
 (U 0x2908031438abb12b219aa1a081084bb21a90827e41930c86a4029c304cc3aa1908278c0d30ea8642098302cc3a9a1082564070ec8a64209e6893c3229900a75a22d0ea864209ea83343aa190827620ad0ea8642097081c339aa1082431070eca8640290230c3b2a19081cc8470ec8a64207cc09cbb21a90821401b0eca8642076e03f8118250521302a094207) (N Z
 (U 0x33a03b2299909a29aa00910843b2921883e94190eca24860f9b0343b298a013e540af2ca26084f9301b43a8a0193e02070eca86420e8e03f81182508a144448c8288940c9) Z))
 (U 0x2ba431432bab0222b2099990810843b291a009d44490ec6a842074f0c43b1a92081d34290ce6a024874b08c3b1928a01d24150ce62a40874704c3b190aa01d140cd0ea468027429233c18a9021a7a130ec6a82045f20cf8089160460d022846147) (N (N Z
 (U 0x39ab2b20a2b28210210999084bb2a19083ac41930ca82640ead034bb2a09813a9c0b2eca82064ea901bc32a09903a720d0eca82604e8c82c3b2a08193a4a070eca86420e5403f811825052124308a825032109) Z)
 (U 0x328baa38a32901a31a819092084b42a11882f4c432d0842a60c31034bc2a09182edc06f0c8a6420bd288bc312289830c214d0e8a4260bb681c3b2a19082bd863e043092150490c42a01a0e8) (N Z
 (U 0x32b2132a029880a19219084bc21a900c01c13e04450a26086150430c22c02602a) Z))))

set_option maxRecDepth 100000 in
private def aTRRRLRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x22b123292b3a9b2182008991084b3a290983424252d0a42860c51034b4290209b40c0ad0ea48620b688643b292009b340930eca28640a240743b2a1900ab781be0450819484c0c42a0620e8) Z)
 (U 0xc82a0eeca2c86aa646c4868240210eca6482098d1243b2a1081a62c430ec6a840298d0c43b228918262c24f0ca68240979053c31a288125f412f0c862a4097d033c31a8a0125e40aed0a8206498501b3c2a1908236a070cea8642092041c3b2a1180a2684b0ec8a642089a0d43b2a19081ad8170ec8a46026b603f809422858118310a21e7) (N Z
 (U 0xc8a44cc66ca808a066224420d0ea68240f4681c33a298813d11230eca62840f4e23781092508a144460e02484a069) Z))
 (U 0x432a3a9a329b232a0a99090190843b29a108193c510ec64a28064d053c319280a192c130ec842a60649033c3210a81991c0ad0e64a2085b684b43a10a8199120b0ec842a6063a2378091118308b01a026107) (N (N Z
 (U 0x8c0a64aec8a82ac2480664210ec8a4620e730a433a29881398422f0c86a204e7104f809223058118308a41500e069) Z)
 (U 0x3b29a923ab22b21a02810891884bb2129882da4192eca24860b73034bb299200ad640b0ec8a4260b8e8943b290a182e2a0d0cea64802b7c82c33a990822d2943e046094128450c8218320e8) (N Z
 (U 0x6ca86cca082404a826642112c86a40300904c4b21928840440be04449422858118308b02302604a) Z)))
 (U 0x10ea6c8c8aea86d0684c02ea40624210eca862404671143b2291881194292ec86a4203f1064bb1a28901014152ec86a20445704cc32a19080f540d30ca8640243302cbb229810913406f0ca8624046291343aa19080d920cf0ca8640242282b43a2981090aa070ce68a240338454339a28091099130ce8a604243a41c3b2a190090608b0ec86a4202400743b29a1008a901b0ec6a80422c005c3b2a19080a680fe0230520d029062286) (N (N (N Z
 (U 0x6a2c2eca6ac884a826840640212f0a68204dc310bcc1aa009370c22d0e6a8240d3a81c33a9a10834e90af0ca86240c4a11c3b22990831282be040c9223054124380920c8) Z)
 (U 0x68a40e48e68a6c2ca82a4604210eca68402a6514433a990a0298c450ec8a4206a6108c33a9081a295c06f0c8a4206a5e88b43aa1009a94a07e024850930380940b01a0c8) (N Z
 (U 0x32328312319aa189a80921083c32990a03e70c4f0ca86420eea11f8114424922125810c2c08a049) Z))
 (U 0x31939ab22ba132321a81a80909084c3192a081dac1912c82a04682504cc3190aa0208c0cd2e82a04679e84c33a99200a071490ce8a24067fc48bc31a90a01f90a50ec6a82046460cf8118228450d022846107) (N (N Z
 (U 0x130a292282331a99a8a0110843b2921883c6c190eca68240f1705781182488c1504a0c42480e049) Z)
 (U 0xae288c6286ca0642ac064a428130ca86402c5f0c4b3a92081aeac1330ca42806bc502bc32a1908317a310cea48260baa853c3290a182f120de0444909504a0e0260260c8) (N Z
 (U 0xc8c40c6ca8a6620a2844212eca8420702e18c3b10aa1840b81de04450c24884924428d02a08604a) Z))))

set_option maxRecDepth 100000 in
private def aTRRRLRL : E19B.Tree :=
  N aTRRRLRLL (U 0xae3086e82a26f0870cc0a4a48ce460210eca642802291143b29908208a44330ca864201eb0c4bb2a1188084c292eca8426020d094bb2a1081883422f2ca48620213063cb292098083414f2ca4820620d04c3b290a18086c0d0eca4280621b02bc3292188075a18f0ca482601f4853c329208187d212f0ca248601fa833c328920187ea0b0eca846201d64a43b2a109807d1250eca842061f448c3b290a1807e90d0eca428061fa42c3b2a19080738b10eca864201440e43b2a189004e0350eca862041380cc3b2a099005782d0eca8260415e0abc328a19005781cf0ca2860415e06f8098150320863a5) aTRRRLRLR

set_option maxRecDepth 100000 in
private def aTRRRLRRL : E19B.Tree :=
 (N (N (N (N Z
 (U 0x9a3b2a3ab18b212a0010999084bb299082332c432ce6a4280ccb094bb192a08332c192ce642a80c77034bb118a8231dc0b2ce4260a8c7701c3b299082332a430ce6a4280cca8943b192a08332a190ce642a80c768343b118a8231da0b0ce4260a8c7681c3b2a190827f00fe01444a112320a2250701a8) Z)
 (U 0xace8208ac28ee64a66ac860244210eca648208fb1243b2918a023e4450ec6a84208f70c43b1a892023d4252ec8a24068e508c3b192a0823cc190ec82a0468f104cbb290a01a3bc0b0eca240868ed01bc318aa1023aa190ec82a0468d884c3b290a01a3a20b0eca240868e681c33aa1081a351230eca862046920cc3b2a09181a40270eca486207d606f8098150430c22a094227) (N Z
 (U 0x8c6ec86ca620a840462a4820f3086a240f3b054c3a9a1083c6412f30a86240ee701b43aa18903b62070eca86420e4e05f8112260861444c0d02902a0a9) Z))
 (U 0x4c22bb1b93229b29010980a219084bb118aa0166c0d2ec426a0859b02cbb19082a1684070ec462a8059a8343b109a82166a0b0ec6420a85a081c3399082a1631070eca6482058803f80520a22506414838107) (N (N Z
 (U 0x4ca6a6248ca8ca608864422130c864a20e3f03343a1a908390a14f0c86a402e4a84f811422858118310b012826069) Z)
 (U 0x32b9b09291ab3202a1021899084c3992a082c641930e4286a0b0b01cc310a1a82bf887e04608510c320b01482a068) (N Z
 (U 0x6ac2e88ca6620a448864210ec86a420fff063c31a28903ffc15e02508a1444c0c8290921880e04a) Z)))
 (U 0x33aa32a1a29ba823130a12991180884c3992a080e2c192f086a04234b04b3c1a90a00e2a24d0e8a640234a88cb42918a00fb9452cea680243be50cb421a8108ed112f0ca648203ee3243b2a18810ef8c2f0c8a64023b428c3b1aa1080b8033e0460941282500e166) (N (N (N Z
 (U 0x8e0a80ca8c64a6462c62a4082130c6a0284dc3094bb2909a0369c0cf124a0826dab02b3c19280a34ca130eca82604cf412c3b22989033c035e04509122858106288980c8) Z)
 (U 0x6a8cc84a8ac4866a860422420130c26a804a1504c4b18a29028540cf0ca82604a2c90bcb209a90288a0d0ec8a6240a2c494bb0a2981288913e04608c148260861502a0c8) (N Z
 (U 0xe0caa4a4266ac68640882420f2ca82406fbd10cbb2290983ef4250ec20a684fc301b438929823dd2130ce426a80f7443781062448a150488e02508a0a9) Z))
 (U 0x29b3b29a23b1131a828a18110a0844b2128981cc41530e86a42072f04b43aa11881d9a42d0e842a607b683343a192881e220b0ce64a82073c464b3a1a9009c11130ce864a026bc42c3b29218818401d0eca486205be06f8112230510d02a026147) (N (N Z
 (U 0x29b2329aa2b21880121091883c328a101bbdc130eca24860ef303433a89021bbbc070cea84260e8c497811824885150428c428838089) Z)
 (U 0x4ac8c4866eca026c8406a4282130c6a4820c670a4c3229908304c2330e8a4260b5b01b43aa19082f6a432ce8a4260b3e41c3b2a1098299847e0450891484c0e02301a0c8) (N Z
 (U 0x11b2a11a2b0202091899083cc1a082940bc06d0ea8426103081c3b2a19083fd01be04490c2508a142450a22306406a) Z))))

set_option maxRecDepth 100000 in
private def aTRRRLRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x3ab223b2aa1b2a1891980811084c329900a35ac432ec682a40d69034c3120289b4ec0af0c46a802d268643b21a881355a12f0c482a06d4082cb3a128983451150eca48620b320743b12a180b1e01be043091148488d02a086128) Z)
 (U 0x22bb33a9b3a1a2a90b11a11800884bb2921882564192eca682049bf04cbb20929827040d2cea6480295b02c3b2289182742250eca846029ce88c3b210a9827320d0cea628049c882c33a990822439430ec6a842090c2c43b2a19081ab0332eca486207fc06f81182504a11432086187) (N Z
 (U 0x32a3a10b2a0319a818aa11083c329a0813dac130eca62840f6b0343b2a08193cc4070eca86420e1c09f81182448c1424a09422858089) Z))
 (U 0x8a4ec8e4a6828ca608a6c062442130e86a420613054c3a9a100975406d0e8a640261288b43aa19081752070cea86420614514b3a9a1009851430cea8642066641bc32299009968a330c86a42065a2543b2a19081948870cea864205a811f81182504c0c80b01a167) (N (N Z
 (U 0x2b132938b32aa1a198110884bb21a890391c152ce682a40e47034c3aa109839f406d0ea84260e7481f811821851130320a41482a089) Z)
 (U 0x2c84c42ac8086a66ac6082442130ca68420bad064bb29a0902f74152eca68204b7504c3b2a11882f1a290ce8a4062be2894bb29a1082d1099e0460941484c0c42880e0c8) (N Z
 (U 0x8aa8864a602c0c624a4821e04450a24885150488e02480e00a) Z)))
 (U 0x20baa303a9a0a1a913b2b1219188084c329218093841930ca682404c50544b298a10128c0d12ca268044df02cc329a009130c06f0ca846204e08a3c32a1881131222f2ca628404de833cb289a01128a0af0ca860424c281c3b2a190812d1310eca8620449a48cbb29a0901269150cea8604249841c3b2a18109108470eca864204400e43b2a19008f182b2eca684203c60743b2a19080f100fe04609414829092266) (N (N (N Z
 (U 0x8a42a28ea46a06cc686084422130ea48620dbf0643ca918a036fc14f30a42860dbf0333c298120b5aa070cea68042d6a44bc3299200b5a88b0eca86420cb80743b2a190830801aed0a84260c2005b43aa099030800fe04429223051128340a4148) Z)
 (U 0xec68a48a624c8a0ca8042664210cea64280a9d1143b2918822b24430ec6a8420ac70c4bb2a08192b0406f0ca86024a5281c3b2a1810a90047e026054122320940b01a0c8) (N Z
 (U 0x32a9aa2193292191080218884c3a9a1083ee406d2e26a408fbc84cb39892a03ef10d0eca86420fd6387811243091228541222508a089) Z))
 (U 0x2b932933a39aa1a01b29201889084c32298811e742312ca846026a502bc32a1098217244f0ca8620477690bcb2992009ff20b2ec8a620481c48c3b21a8902119150ec86a2046dc44c3b29a1081fe0990eca684025d406f8114230520e02182c147) (N (N Z
 (U 0x3289233a3202b19821a891083cb11aa083cb418ed08a6204e8a48f81182448c148450a82480e049) Z)
 (U 0x29b11b12bb2a32809a00a119084c32921882d141930ca48260c99054c329a08132041312ca42860c8d033c32a11882d0a28f2ca42860b4c834bb2920982d49152eca68204b2a44cc32921882c201de046094148310b022826128) (N Z
 (U 0xa2866ca8a04842664200f0c8642a105481f81112508a122460e02488c1283402b) Z))))

set_option maxRecDepth 100000 in
private def aTRRRLRR : E19B.Tree :=
  N aTRRRLRRL (U 0x8ac6e468a24eca8686c6028c04a4212eca6482029f124bb1aa1080a74312eca8420629b08cc320a90189dc132ec824a0629102cbb2908218a1c070eca6482029e9243b1aa1080a72310eca8420629a88bc320a90189da130ec824a0629082c3b2908218a1a070eca8420629848c33a90a018a390b0eca4208628041c3b2a1881096033e0150308a81901c206) aTRRRLRRR

set_option maxRecDepth 100000 in
private def aTRRRLR : E19B.Tree :=
  N aTRRRLRL (U 0x10482ec48ca86a2ac68e86a6c0e4024210eca6842017914433a990a005dc452eca8420617510cbb22918805cc290ce6a4280171093c3192a0805bc18f2c842a6016d0344b298a0105ac0aed22480a616901b43992a08059a18d0e624a8013083343a98a0105920acf02480a615281c339a90a0050124ed02680a412c41c3b2a10818578c30ec8a462015c2a3c3298a0105508b0cea640820fe11c3b22899003e82d0eca846200f803f8098148250322a5) aTRRRLRR

set_option maxRecDepth 100000 in
private def aTRRRL : E19B.Tree :=
  N aTRRRLL (U 0x28b94221ac38a0b3ba191b2a41903281084c3aa188102544330ea8642007d0c4c32a118802442930ca84260091094c3aa188101cc232d0a48620091064b42920980244152f0a6820407304cc3a99200823c0b30ea6408208f01b43aa1881025242d0ea8642007c8c3c32a1188024228f0ca8426009089343aa188101ca22ed0a48620090863b4292098024214cf0a6820407284b43a99200823a0ad0ea6408208e81c33a921880221190cea4826008845433a9a08101a1130cea4680208642c33a918208219070eca846200882a43b2a10980220a50eca8620406828c3b29920082188b0eca6408208621c3b2a19080180390eca862400600d43b2a18810110330eca846200560ac3b2a10980158270cea4862005606c33a92098015817e01603404c4a4) aTRRRLR

set_option maxRecDepth 100000 in
private def aTRRRRLLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x133120a3182a0a919908781124309821454122310a82480e00b) Z)
 (U 0x2a31baa322b9823291009989084bb2291883194292ec8a4206cbb08cc32a099032b40cd0ea82640b8083433a9a08131f9130eca86240c882543b2a190829e81de04508c148490e0228460e8) Z)
 (U 0x8c650aa8c46ae8a0e82c6024642130ca862407f51144b29a0811fd44330c8a620487f08c4b21a89021fc1530ca6482087d0344b291a00a1f40b30ca864207df01bc321a89021ca14f0ca64820876833c3291a00a1c20af0ca6840269281c3b22988121c9230eca648208704343b291a00a1d90b0eca8642069241c3b2a19081558470eca8642064003f8098150320a424838227) (N Z
 (U 0xc826ae8c6a06a480462a482130ca86420f1508cc329a1083ca41312ca64820f2902f81112488c1504a0e02181c069) Z))
 (U 0xc8f0eca282aeca68a60862c464402112c8a246052b094c3aa118814a42330ea62840527034c3a99208145c0b12ea864204a901b43a9a108148242d0ea4826051485343a9a108131212d0ea684204a281c339aa10814d9310cea864204b048c33a9a1081369130cea6482050442bc32a19081208870eca6482046612c3b2a19081178350eca864203e20cc3b2a19080e2826f0ca6842035c05c3b2992080db00fe04508a14438098286) (N (N Z
 (U 0x8ce686ce4aa62a804268420130ca64820e1f034bc2a0981388406f0c6a8402e1e84b3c2298903882070cea86420e1841f810c24858118308a41502a0a9) Z)
 (U 0x2b213239b0229b0a2989a901084c3992a082bc418d0e8a6240a5a89433aa1900ab2143e046092114340a80c80e068) (N Z
 (U 0xca848c2aa866062a844200f0ca86204ff304c3b2a09903fcc0de046091230509282508a1602604a) Z)))
 (U 0xa70ce88e2ac6a90e9006c24a0464212eca842602f3114c321a8900ac41530c86a20430104cbb218a900b3c0d30c864a0230302cc32a08190ab4070eca842602f2913c321a8900ac214f0c86a20430084c3b218a900b3a0cf0c864a0230282bc32a08190ab2070ce862a402824343b2192808be10b0cea8026427e41c3b21a9008bd8930eca8642025805c3b2a118809700fe0150320a418838246) (N (N (N Z
 (U 0x10c8ae2ce8aac08466468a024210eca86420d8d113c32a1180b63442f0c8a6420d8d0943b229180b634230ec64a820d7f0643b21a900b5cc12f0c864a20d730343b2a190834f406d0e8a6420d1081c33aa19083441070eca86420b5411bc32299082d5027e02488c1504a0e02508a188) Z)
 (U 0x38b128b2429381ab1aba09a110084c322918827c4292ec8a62049e508cc32a099027040d30e8a624095b01b43aa1900a71242f0ca684209d886343a9a100a532130cea864208f041c3b2298902428950eca8642079c11c3b2a19081d881d0ec8a642072005f8114224521303808a187) (N Z
 (U 0x3aa0b1131aa1ba99a001090843b2a19083e2c610eca28406f8910c338a9201be24230ec64a802f8b0643b2128983e24150ce482a60f890343390982a3e3c06d0e8a6420f8c81c3b2a1900bd68630ec64a820f5a077809223051128448d02908a149) Z))
 (U 0x923b2b0a92a021b2b1991a0090843b2990a01c34450cea4620870b10cbb2298901c24312ec8a46206ff0a4bb2290099bf4230cea486027070643b2128189c14150cea486027028643b2128189ada150eca864205ee0e78098150490c82480e147) (N (N Z
 (U 0xea284c2aa8a0c860862464210eca64280e91113c32989023a3c430ec6a4820e8d0a43b1a900a3a2c230ec48a026e8904f80942245810a320b02181c0a9) Z)
 (U 0xa84e0ac884a886662c624a04212ec8a6240be1094c3219288300c0d2d06a4802b7302c33aa18812f8242f0ca64820b72833b41a1280b00a0be04508c1444a0c8288160c8) (N Z
 (U 0xacc2a8ca06a608468244212f0a6480301702c3b212898406095e04450c26086150430c22a02604a) Z))))

set_option maxRecDepth 100000 in
private def aTRRRRLLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x231ba3b2ac1a83091a0109a1084c329920833dc0d30ca64802b8d02cbc2a189033ec070ce8a6204c4488bc321a900b3ca12cf0a86240cee81c33aa18903399070eca86420a1c0acbb2a19082b280fe043092160460c229054128) Z)
 (U 0x32b82b9a321b2b29109a12098084bb22918825fc292ec8a206495308cbb210a9825ec0d30ca4680297702b43a92180a5ca42d0ea4860293a84b43a89a0125120b0ec6a842092e2c43b2a19081bd8330eca846208200af81142245811832086147) (N Z
 (U 0x286cc268ca8406a0a482642130ca64820ec9033c3229900bd5a22f0c86a402f4884f810c24454128380982184a069) Z))
 (U 0x8ca6ea8ecac86ca8a624264402130ca6820462f10c4b1aa081173422f2c86a420635064c3229180986c0b12c86a0425ff01bc321a90818ca18d0e8a64025aa82bc321a8109792070eca6820462a50c33aa190098590b0eca680425ea41f8098130320921502c167) (N (N Z
 (U 0x32919a33a0b23298229909084bb292188392c190eca86402e3a88f811825051128320920d00e049) Z)
 (U 0xaba31128b2a318229821099084bb2291882d0c292ec8a4206b2d08cbb292180ad5c192eca68240b49054bb29a0812d44132eca82640b35033c329a1082d52190eca68240b468543b29a0812d3a130eca82640b308343b2a19082a981de026052130340a422846168) (N Z
 (U 0x3118930902a2828a2199083c321a8904064152ec86a40301304cbb219280c05c0be04609422851118308b02302606a) Z)))
 (U 0xa1b3ab98ab220ac32ba31180191084bb2a1908111c612ec8a42603d3094b3a289018f4c232ec84a26043b054b3a128819114132ec842a60445034b3a10a8190ec0b2eca420863a501c3b2a1908111a610ec8a42603d289433a289018f4a230ec84a26043a85433a128819112130ec842a6044483433a10a8190ea0b0eca420863a481c33a10a8190510b0ec84a2604142543b2a190808e0270eca6842027e05c33a9920089f80fe01444c0c22a0582a6) (N (N (N Z
 (U 0x231290a8b92b1bb22998a001084b39a8821373c24cf0840a62dab0334c118a82368c0ad0e462a08d3a82c339928a03521150eca48620bbc073c312a180aec81be045091230521222a0860e8) Z)
 (U 0x3b2289c33aaa1b2921018a19084c32a1908293c430ec6a8420a510c43b2a19082928c3e0260540a42604c0a816068) (N Z
 (U 0x2320a82319399b29a9010a0843c8aa0193ea4070eca64820f3011f81124309820c5410a29092049) Z))
 (U 0x10c29b31890bb2b82a31a021190843b2992009fa4490ec6a84207e70c43b2290981f9424f0c8a24067e308c3b192a081f84192ec82a0467df04bc31892a01f740cf0c8a42607da893c32289019f6222f0c642a807d68343b20a8119a49130ec6a820463a0cf80941283809422846187) (N (N Z
 (U 0x8ca48cc46ca0a88026426420d30a20648ee110bcb102a09bc4412cf04a2608e9488f810a24486150428e021834069) Z)
 (U 0x3b098b22b21a2b0291021989084c322918831ac292ec8a4206c5708cbb2a099031c40cd0ea48602bde86343a9a0812fba130eca86240b482543b2a190829801de0450891484c0e0228460e8) (N Z
 (U 0xc2ce08a6c46a68a0824421e04490c25089144428e02608600a) Z))))

set_option maxRecDepth 100000 in
private def aTRRRRLL : E19B.Tree :=
  N aTRRRRLLL (U 0x2833988833ab3a2190b3a1212a9918084bb2a118807bc492eca842601ed114bb2a108187b4432ec8a64201eb0c4bb2289180784252ec8a24061e108c4b29a10807a41912ca682401e70544b29a081079c132ec6a28401dd034bb1a8a0107740af0ca684201d2863c329a090079214f0ca682041e484bc31a8a1007620cf0c6a28041d882c3b2289180751250ec8a24061d448c3b1a8a1007410d0ec6a28041d042c3b2a099006684d0eca8260419a12c3b2298900660350ec8a62041980cc3b2a190805501d0eca8640215406f80981502a086345) aTRRRRLLR

set_option maxRecDepth 100000 in
private def aTRRRRLRL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0xcac820084a64266421e046106250891444a112320a22500e00c) Z)
 (U 0x6ad0a86e8cc6a84a040826242130ca86402c5708cc3a990a02db406f0ca86402cba88bc3292188331a18d0ea64802bd682cb3a920983229070eca62840ca22343b2a19082a780fe0448911504a0e024834108) Z)
 (U 0x33a12a0c22989ba83231a80991084c3a1a90823041312ca648208c5034c3aa19081b3c0b30ea8624089101b43a29908222a22d0ea648208cc83343aa19081e5a0ad0ea862408a881cb3a9a1081b41432ce86a42089244cb3a9a09022d9070ec8a642087e28c3b2a190816084b0eca8642065803f81182504a0c4260341c7) (N Z
 (U 0x22b1a3b21b0118a8129890a044b9a29083c341330e684a20f0d02b43aa11883b22070cea86420ec841c3b2a1908391816f0ca84620e4603f81112488c1504a0a4260620c9) Z))
 (U 0xcb04e6a86e4cc4a8c228a06864212eca6428059f114c3210a9816740d30c862a0459b02c3b2990a0167a44f0c842a6059c833c3218a81166a0b0ec864a0259822f80520d0290620e0160e7) (N (N Z
 (U 0xc6a4c68ac80c26828460a4212eca48620e3f063c3229098390a24f0c8a6420e3a88f8118248511302a0941480e069) Z)
 (U 0x313a3932a2833209a9882119084c3298a102b240d30ca62804a7d02bc32a10982af2250cea82604a9042cbb298a102c208de046092144340a20e0160a8) (N Z
 (U 0x23292303298a09a9218108433a9a1083ff919e04489422850924380940c80e02a) Z)))
 (U 0x2432b92a03ab122319319a0a9881084bb2a18900f9c452ec8a46203db0a4c32298900f3c2530c8a62043c908bc32129880fc41912c86a2403ef0544b21a8810fb41330ca860423ab01bc32129880faa18f0c86a240336853c321a8810fa212d0ea682403a481c3b2a18900e19450cea8624030a41c3b2298810e88a30ec8a624027609c3b29a1080af017e02604c0d02304a226) (N (N (N Z
 (U 0x8cae0cca86c446a48242a860210ec8a6420db308bcb1a8a10374c0cf2ca84620dad02cc32990a0368406d0ea84602d2282c3b2990a03620c50eca68240b6a11bc32a19082d680fe045098214521242a092108) Z)
 (U 0x8e46caa864a88a682c026442012ec8a4026a1308cbb21a8902874152eca64820a15034b3a91a00a8640b0ec86a240a1a8543b2a1188283a0ced0a46802a0e82c33a92180a8110be0260541243209211838108) (N Z
 (U 0x3b288baa3b019929a12009084c309a9203f3c1530c68a420f9904c4b211a883ef40af0ca64820f7a90c3b1aa1083dd1230ec6a4820ebe0af811822486150430c82c0860c9) Z))
 (U 0xea28a2c4c8ae4c026ca86046482130ca4826076d0544ba9a1081dac1330c842a607b10344ba992081e540ad0e6a842077c8c343a9a1081c1212d0e864a026cc82c33aa19081c91430eca6482063012f8118244460d02a026127) (N (N Z
 (U 0x2a84ea8cac08c6606824a420f0c86a240ee70543b21a900bb94132ec864a20ee303781182508a1444c0982184a069) Z)
 (U 0x233aa2b19bab011aa0819108a04bb21a8903174152cea42860c5b034c3a9920830f40b30ea84260c4b01b43a298902e6222d0ea84260bb881c33aa11882cd10b0eca86420aec0ac3b2a190829680fe0460861444c0c829052128) (N Z
 (U 0x2a31b21aab0200909919084b39a0a8140840b2eca6248102d01c3b21a8814082130ce6a428102c81c3b2a19083fa01be0430921424a114340a2230640aa) Z))))

set_option maxRecDepth 100000 in
private def aTRRRRLRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x33a90a93289b019a289a2011084bb292180b4fc1930c6a8240d3d054bb1a288134ec132ec840a62d39033c32a109834d244f0c6a8240d248543b2a190832681de046082950490c82c0860e8) Z)
 (U 0x80e68ace08864246cca844a062212eca4862095f064c329218826dc1330c824a6099b034bb299200a5540b0ec8a24609468943b2a1180a4e2230ec842a609788343b299200a5220b0cea826048e048c3b2a19081aa8332eca486207fa06f8118250521142a086167) (N Z
 (U 0xc8ae64a64c8c0a80422664210ec86a420f4b063c31a28903d2c150eca82640f4f0343b2a1180bd940af0c8a4062f6501b43aa1810bd6a070ce8a6402f5a42c3b21a90838281d0eca86420e6c03f809422851130320a424862129) Z))
 (U 0x2a10abb12b1bb229a321a81891084c3a1298818a4190f2a846025d702b43a29900970222cf0a846025d882c33aa18901979450cea864025de50bb42a118099b90af0c8a64025ca28f81182504c0c80b016107) (N (N Z
 (U 0x33993298b2ba0b20292199084c321a900ba0412d0ea68402e7a84f811822452130308981500e049) Z)
 (U 0xa8c4ac468cc68a086a062424212ce84a602bdf064c32a11882dfc0d0ec8a4620bdc8a433a298812f5a22f0ca84620bbe8343b2a10982d48c5e046094148490b0228160c8) (N Z
 (U 0x1aaa2a12b180821318920834c1a9082409223e04490925083160448b02284602a) Z)))
 (U 0x30a3ab40b2a113b922019aab1810884c31a90a012a42530e4a28064c708cc30992a013640d30e2a86404d701bc3292098133a44f0ca824064d290bc3212881930a12f0c84a0624be81cb3a9920092c9490cea824064a850cb3a289811271232eca648204321343b29a1080fe0470ec6a84024300ccbb2299080ef027e04508a1143808a1e6) (N (N (N Z
 (U 0x2b39319b92a22031a8a18110884bb2a190837e41930ca86420df5054b4229900b7941330ca84620de5034b4229180b7d40b30ea86420de901b43aa1188354a070ce8a6402d6244c3b2a118835888d0eca86420bce07433a29180af381b0ce8a6402be205c3b2a11882f880fe04609223051128340a21a8) Z)
 (U 0x4c8a0ae8a86c682c4626c0a42112ca62840aa30344b298a01298c0af0ca84260a7e893cb298a102a720cf2ca62804a9082c3b2a1098299125e046094148310a20e0160c8) (N Z
 (U 0xb22abb123a81b19aa01108834baa09903e720cf0ca68420f320778112430982125112834086049) Z))
 (U 0xa48eace4e8ac8a08ec662062442130ca68420851064c329a0901f341530ca6820482f04cc3aa118821340d30ea8624081d01bc32298901dc224f0c8a620484a88b43aa1188210a0cd0ea8624080e81c33aa11881ee90d0cea862406de41c3b2a19009fc8930eca8642067009c3b2a190819681d0eca864205ca05f81182504c0c42a04a1e7) (N (N Z
 (U 0x8a4c6486ca88a6c06a2244210ce84a602f25063cb29a0903c04150eca86420eca29781182508a1444c0c82480e069) Z)
 (U 0x3ab1320ab228aa1832009199084c31892282cfc0d12c482a06c8f02cc3209029b26c06f0c482a06b3282c3b1a90a03249252eca24086c8441c3b2a10982bf80fe046091118308a8250320e8) (N Z
 (U 0x244cca6c6a486a88002420f0c6a840304c84c3b29920841310de04490c2448a150488e02608604a) Z))))

set_option maxRecDepth 100000 in
private def aTRRRRLR : E19B.Tree :=
  N aTRRRRLRL (U 0x130a8ce068eacce8a8a2628464604212ec6a48202610a4b3a29081897c232ec64a802261064b3a12898097c150ec6a48202608a433a29081897a230ec64a80226086433a12898097a150ce8a420625c48c33a12898097115e01482c0641480e146) aTRRRRLRR

set_option maxRecDepth 100000 in
private def aTRRRRL : E19B.Tree :=
  N aTRRRRLL (U 0x22b1b91a2894329bba29b2980a3011084b3a9920804844930ea864200ff10cbb1aa1080484312f08a46200ff08cc3992a0803fc132f0468a200ff02cc3a190a8047c070cea6482012092343aa190803fa430ec6a84201208c33c22918803fa22d0e64a8200fe84b3c11a28803fa0ad0e8642a011e81c33a2918803b1230ce468a200ec42c339209a80469070eca864200ec30c3b192a0803b0930ec8462a011a21c33a9920803904b0ec6a84200e40cf80540a81901c2c5) aTRRRRLR

set_option maxRecDepth 100000 in
private def aTRRRRRLL : E19B.Tree :=
 (N (N (N (N (N Z
 (U 0x13311a01a98a822109084c3a29908419406d0ea8642106281f81124309821851128448d02908a04b) Z)
 (U 0xa938a3b1929b228298190a1084c321a900ad741330c864a02c4102bc322990832fa24f0c8a4602bfe88bc31a1280b2ca0be0460941484c0a82181c0a8) Z)
 (U 0x28ce26ac6c8aae8ca4206068442112c6a482089d0a44b2192809bd40b30ea8426088701bc32a1881225242f2c864a0274482bc32a1098229a070ec84a260888454bb1a28811aa9130cea8426089e41c3b29a10815a81b0eca8624064805f8114230520a223064167) (N Z
 (U 0x2ac64cc4a6c084a088662420cf286a204f0704c4ba92018bc44070ec824a60ec8237810a24486160450d02884a069) Z))
 (U 0xba1b2bb2a31a0aa18b11812908043b2a190815f460f0c64a82056b0643b19288215ec12f0c462a8057b0343b19082a15e406d0e642a80558833439900a2957a070ce46a20855844c3391882a157906f0c64a820552267808c148308a41502a147) (N (N Z
 (U 0x192b229b2922a11808a190804c3a29881389412d0ea82640e2483433aa19083859070eca82064e1821f810924252130380981502a089) Z)
 (U 0x3b1928a9b3ab1902a2010a190843b2990a02c2444f0ca46208b0910c3b1aa1082c1c3130ca86042aff01bc328a011a9ba070eca82064a6e41c3b2a1810a92847e0260540c8288940b01a0e8) (N Z
 (U 0x3b212a2b02898a812199084bb2a19083fec19e04609422852124308940c80e02a) Z)))
 (U 0xca64e282ce8e64aca66c40a80428212eca8426037f114c32a18810df4432ec8a46203710a44b29a1080dbc1912ca68240375054c32a09900d740d30ca8460235302cc32290188d0c06f0ca68420338863c329a0900dca14d0ea82640356833c32a11808cd20af0c8a406233e81c3b2291880ce9290cea826403244343b2a11808c790b0ec8a406230e41c3b2a10188a78470eca8642028a0743b2a190809f00fe0260540c829032286) (N (N (N Z
 (U 0x3a10a320a129ab321a9810900843b21a90836a418f0c4a8206da304bb4290a18368c0cd0e4620a8da701b4391882a3652070eca86024cea14c33a28190b3a82de046092230489143108a0e8) Z)
 (U 0x2b1bb0aba8b1a121928b220019084c39aa100a7c43130e6a820497d04cbc1a8a01272c0ad0ea648209f09233c29a090272a14d0ea6284097c83433aa19082499070eca8206492a21cbb2a1180a3204b0ec8a64208c80d43b2a19081e80172ec8a46027a003f81112225412838098187) (N Z
 (U 0x2c8ac28aac08466648a0242130c64a820fb50678101a488c1504a0e02508a029) Z))
 (U 0xa931ba9a3311a233a02a811890843b2992081e44490ec6a840278f0c43b1a89201e34250ce6a420878b08c3b192a081e24190ce60a2847870543b190a821e140ad0e6a84027028c33c1a90821bca230ec6a82405fa0d780831504a0e024846147) (N (N Z
 (U 0x22b099299202b2a01209990843b2a19083b2c610eca68402ec710bc31aa010bb1c230ec64a820eaf063c311a8a03abc150eca86420e6c18f809422851130320a42480e0c9) Z)
 (U 0x32b982b39b32289299122009884c32a190830e44530ca86402c2910b439aa09030da24f0c8a6402c0c88b439a29082dd213e0430921504a0e02500e0a8) (N Z
 (U 0x2bab292a280980a19219084bc2990a0406406d0ea4682101882bc329a1083ff00fe046106250891444a0c82503206a) Z))))

set_option maxRecDepth 100000 in
private def aTRRRRRLR : E19B.Tree :=
 (N (N (N (N Z
 (U 0x2a31b88b9abaa822318190910843b229188331c28cf08a6204cbb08bb421a881341412f0ca62840d0703433a99200b2b40acf0a84062d0301b43aa1890335a070cea68402cdc44c3b2a118833508d0eca86420a300ac3b2a19082ad80fe026086148490c22c054168) Z)
 (U 0x30660e28e86a44842cca4a8602130ca84620995114c32a1180a6544330ca64820959034c3299200a5640af0c8a6420994893c3229900a65222f0c6a8420958853c31aa100a562130eca864209362643b2a19081c601d0eca8640271806f810c2485412838086167) (N Z
 (U 0xac26acc86c6a40408826a42130ea86240edd01bb42298813d21230ce8a6240e5609f810c2448a150430e02484a069) Z))
 (U 0x3121baab8b2b192a22031810990843b2a109819cc44f0c8a46206730a4bb21298819bc18f2c48a26066f054c321a881199c12f0c8a46206208a43b2a10981881450ec86a20463e24f80941303808c12826107) (N (N Z
 (U 0x2b12228193238b28812199084c32a189039cc1530ea84062e5d01b43aa1018b98a070eca86240e6a257811825051130320a20b01a089) Z)
 (U 0x32b93b22aba01a298b1810a1084c32192882edc0d30c684a02b7102b3c2a1081ae8242d0e8a4260b968943b2a1180aac04be0460861504a0c4288160a8) (N Z
 (U 0x3a32ab2a0129808a1199084c3192280c01c19e04249422852112380942284602a) Z)))
 (U 0x2b40a934233aa12b281a39a10118884bc2a1890117c1530ea8642045704bcc2a0990117c0d12ea8462045702cc3aa19080e2406d0e8a462045288b43aa099011720cd0ea8462043682b43aa11880d3a070ce8a642045248c33aa18901171150cea8642043644c33aa19080d39070eca8640237c30c3b2a1908110092f0ca8462044022c3b2a19080940470eca864202d805bc32a11880b600fe04609414829038266) (N (N (N Z
 (U 0x6c8ecae88642044ca64a68022130c64a820de7064c321a900b7141312c864a20dc5034c3aa1908369406d0e8a6420d4a81c33aa19083529070eca86420bba11bc32299082ee827e046092230541282508a108) Z)
 (U 0x8a4c8ac648c06e2aa82646042130ca84206a8310c4ba91820a9c406f0c8a4260a888934ba91820aa1a07e043092144380920a81c088) (N Z
 (U 0x8e8c02acc66864a60a428420d0e864a20f9282c33a299083eb922f0c648a20ee206f8112430982145410c2a086069) Z))
 (U 0xe428ca6e26846c8c8a0c4062a42130c6a4280813094c3228901a0dc2330c64a20883504b43980aa11aea0d0ce6a48027064a433a28901a0a9230ec6a28406620b78112230450e0228460e7) (N (N Z
 (U 0xe8aca4a408ca686648220420d3042a608f1104cb3990aa03ba40cd0e62a408ec484f81182448a1504289821834069) Z)
 (U 0xaec6864c8ca4602a68042a482130ea48602c23064c3292081ae9c132d0a42806ba702b43a92188308a18f0ca48260ba6853b4290a182e9a0d0eca48620a82074bb292180aa081be0444909484c0d02a026108) (N Z
 (U 0x32ab3299891918a02201084c329920840dc0af2c8a620504488c3398a92040e915e04450c250831424a0e02608606a) Z))))

set_option maxRecDepth 100000 in
private def aTRRRRRL : E19B.Tree :=
  N aTRRRRRLL (U 0x2b942c1ba2b9aa193081308a322899004c3a1a90808841930e86a240221054c3a1a881078c1330e86a42020702cc3a1a890081c06d0e8a64202208a343a29890088224d0e8a62041e288b43a29908081a0ad0e8a624020681c33aa19080881490cea8624022051433aa18810789430cea8642020642c33aa18900819070eca862041ea30bc322988107a8a330c86a2041ea24c3b2a190805c84b0eca8624017211bc322990805c82af0c8a624017209cc321a90805c81b30c86a24017205f81182504c08c305) aTRRRRRLR

set_option maxRecDepth 100000 in
private def aTRRRRRRL : E19B.Tree :=
 (N (N (N (N Z
 (U 0x11bb29b22329283aa1809099084c3229188336c2330c642a80cd90344b2a18902ccc06f0c8a6420ce688bc321a908334212f0ca86240b2481cbb2a1180ad29430ec86a420cce44c3b2a1908282847e0450921243809422838128) Z)
 (U 0x300aab2383209a91829a31a091084c318aa1023fc1930c82a0468dd04cc3290a01a48c0b30c8062a48ed01bc31a892023fa24f0c8a24068dc88bc321828923b20af0ca2408692281c3b1aa10824a1310eca824068e048cbb28a011a381130eca862047de0cc3b2a09181f70272eca286407dc06f8118250430c22a0941c7) (N Z
 (U 0xe4aceac8c42a06808426642130c64a820ec10643b2298903ae2230eca86402f4050f81182504a114320a42480e069) Z))
 (U 0x1033a9ab2129b2238b21189829084bb2a1098177c452eca842065dd10cbb22918817042912ca684205d90644b29a090172414f0ca684205d2863c329a09016ba150ce8a46205b04a78098150320a40c80e107) (N (N Z
 (U 0x3293b3a2a3020a98a10199084b3a9a0813974130eca86204e5228f811824254128310980d00e049) Z)
 (U 0x229b3a1aabb20231288901990844b229081ac4c2330c6820a4a8701c3391a8a02a2115e0450891422c08c1a01a068) (N Z
 (U 0xa46cc668c20a088a426421e040c9422851130380921282600a) Z)))
 (U 0x2b0426ec8c4684aca0ca688e06422130ea486203b9054c3a921808ee41312ea468203b90344ba91a008ee40ad0ea846203b889343aa11808ee222d2ea648203b88334ba992008ee20b0cea864203b849433aa19008ee1232cea684203b8454b3a9a1008ee113e04609414821838186) (N (N (N Z
 (U 0x8e2aa24ec4a46ca68c6084202112e6a8024dcf08cc31928a037241512e8a6240da901b439aa10836520b0cea48602d3242c3b2a190833e0630ec86a420cfc0743b2a19082e900fe044891230541242a092108) Z)
 (U 0x212b23b2a2919a309a019090804c32a190828741930ca86204a3b04c4b22899028ec0d30ea82064a3d01b43aa0190a84a0cd0ea80246a2081c33a298092849130ce8a2064a2041c3b2a1908282099e04608c148308a41502a128) (N Z
 (U 0x22bb22b19a992098a9201084bb2298903f54252ec8a6420fb308cc321a9083f2c1312ca68240fab01bc329a0903e1a070eca86420ecc09f81122508a160450c42c08a0c9) Z))
 (U 0xcae6a84e84ca6cc6a8240042682130ca68240779054c329a0811e641312ca628407790344b298a011e640b30ea820647ad01bc32a09181da224f2ca62840714833cb298a011b420ad0ea8026472481c3b2a10981da1252eca68240714454bb29a0811b41130cea8206472441c3b2a1908177016f0ca846205dc03f8118250520c4288381e7) (N (N Z
 (U 0x21b2aa2329a32818090991084b39a92083bcc28d0e8a4026efd08b3c1928823aaa130eca64280ed6317811424889160418b02281c089) Z)
 (U 0x329221329bb1a883210198a1084b3a29890319c2530c8a6402c6508cc32a1188314c0d30ca84602c4302b43a1a9082dda130eca84602b5622c3b21a9082a301be04508a1484c0e0250460e8) (N Z
 (U 0xc4824a6668ac6a800424210eca682410470543b21a900c0ec132eca64821043034bb229018c0fc06f0ca8624103281c3b2a1908408817e04609223051122460d02908a0ca) Z))))

set_option maxRecDepth 100000 in
private def aTRRRRRRR : E19B.Tree :=
 (N (N (N (N Z
 (U 0xa3b2913a2ab1ab18a1a00110843b2a190835ec60f0ca68402d6b10c3b1aa010b5ac230ec64a820d77063c311a8a035dc150ec642a80d790343b211a80b50c0af0c4860a2d4301b43aa18903472070ce8a6420d1c42c3b2a19083370630ec86a420cd40743b2a19082cf00fe02508a1444c0c8290921a8) Z)
 (U 0x23b2a9a3b221a9232b99091808084bb21a9082764192ec86a240959054b3a1a88125341330ca846209cb034c32a18902724070ec8a46209d68a433a29881274a22f0ca846209d083343aa1908273a072cea684028f644c3b2a10982468c50eca864206de11c3b2a190821181d0eca864206dc05f8118250521242c08a1c7) (N Z
 (U 0xc8aeac6ac6a608204682442112e86a240ee904c4b2190a83db406d0ea46820f6882c33a992083d790b0eca86420e240cf810a25089160450c22604c0a9) Z))
 (U 0x31a894128a1bb120a031a82a19084bb2a190819dc432ce8a642067708cbb192a0819dc132ce648a2067702cbb2a19081a2c070eca8642067690c33a2990819da230ec64a82067684c3399228819da0b0eca8642068a81c33a299081a11070eca8642068421f8052130340a81901c187) (N (N Z
 (U 0x4a286c8c4ac80a206a4864212eca84206e8708cbb292081ba14132eca42806e8302f80909484c0d02a0861901c069) Z)
 (U 0xeac22ea88c08caa6466842042130ca64820ba5034b39a9200b00c0b0ec8a4260bf0893c3298a102fda0ced06a2804b6682c33aa1180ab104be0460941444a0a2260160c8) (N Z
 (U 0xa8a6a8a6a06806482244212d08a426101a493c3212988406899e04510a26085148448c42880e04a) Z)))
 (U 0x2289342310abb2a99a13b1a018108843b29920814bc492eca8640252110c3b1aa10814b4312ec8a2460515094bb2291809314230cea4826052b054bb21a90094a4132ec862a40527034bb219280945c0b2eca864204cd01c33a92098142a14d0ea684204f484bc329920814920cd0ea648204fe82b43a9a108124a070cea6842047241c3b2a190811b8a30eca6482046012c3b2a19081120350eca864203720cc3b2a19080c90270cea6842038205c3b2992080cc80fe026054128310982e6) (N (N (N Z
 (U 0x9a3b2b3aa18a210109990804bb299082380c432ce6a4280e03094bb192a08380c190eca64208e0290c339a90a0380a250ec64a820e028678051128448c8288941c00e0c9) Z)
 (U 0xe8ca04aec84aac88242666402130ea64280ae11144b99082a295c06d0e8a4206ac288c3391a8a0298115e043083142340a41a01a088) (N Z
 (U 0x2b32ab32a2009922019099083c4a288193f3406d30a82064fcc81cb3a299083f31190eca86420fcc2643b2a19083c781d0cea86402f1e06b4c2a08193c7816f30a80264f1e03f81124309422850924310a2109) Z))
 (U 0x33a1128b8baa2a32b190081a19084c3a9a108218c1930c86a240861054c321a8811e3c1330ea8460281f02bc32298811d4222d0ea8460274682cb3a9a10820f1190eca8642067a06f8118250418c82c02c107) (N (N Z
 (U 0x64caa8e2a8eca800826644210eca48260f2905433a90a183ccc0d0cea40286f0f01f811825089148448c422838069) Z)
 (U 0xa48cc8a4a66e0886ca026424212ec84a260cad054bb2092982efc0d2eca46802cab02bc321289831c2150cea64208c8a50c3b1a92083220a9e046092124460d0218320c8) (N Z
 (U 0x2b31b102289222819908781144289121858114320a40c80e00b) Z))))

set_option maxRecDepth 100000 in
private def aTRRRRRR : E19B.Tree :=
  N aTRRRRRRL (U 0x2129b38aa3321aab1232281901908843b2992080b7c490ec6a84202dd0c4b3a289180b5c252ce8a24062cb08c4b29a0810b14130f2864a022db02b43a9a08109ca12cf0864a0229082c33a289180ad1250ce8a240627a48bb42192808ae90af0ca6820427424c3b229900898033e0260540a81181c1a6) aTRRRRRRR

set_option maxRecDepth 100000 in
private def aTRRRRR : E19B.Tree :=
  N aTRRRRRL (U 0x28b3a4398a211ba2b91b282128b010984c3aa18810614432f08a642018f0a4bc229890063c252f08a620418108bcc21a908063c18f3086a24018f053cc21a88106041330ea8640217302cc3aa181085cc06d0e86a42018a86343a1a890062a14d0e86a20414a84b43a9a10085720ad0ea6804215c81c33a299080629290ce8a624018a49433a298810529230cea8640215c42c33aa18108571070eca8620414e30c3b2a190084d88b0eca8604213621c3b2a190804182b0eca8624010609bc329a10804181af0ca6824010605f80981502c04c345) aTRRRRRR

set_option maxRecDepth 100000 in
private def aTRRRR : E19B.Tree :=
  N aTRRRRL (U 0xac409090ce8f0084ea60ca62ca6284642130ea864200c5124c3aa189003144530ea862040c510cbc2299080314292f08a62400c5094bc229881031422f3086a4200c5063cc21a890031414f3086a2040c504cc3aa190802f40d30ea864020bd02cc3aa181082f406d0e86a4200b486343a1a89002d214d0e86a2040b484b43a1a90802aa0cd0e86a4020aa82b43a1a81082aa070ce8a64200b44a433a2989002d1250ce8a62040b448c33a2990802a90d0ce8a64020aa42c33a2981082a9070eca864200b43243b2a189002d0c50eca862040b430c3b2a190802a88d0eca864020aa22c3b2a181082a8870eca8642007c1343b2a190081f04b0eca8604207c11c33a2990801f02d0ce8a640207c0ac33a2981081f026d0e86a42007c07343a1a90081f01ad0e86a04207c05c3b2a190801d00fe0260540b0504) aTRRRRR

set_option maxRecDepth 100000 in
private def aTRRR : E19B.Tree :=
  N aTRRRL (U 0xa2c8f08cae246e4ac886a300866e4c042130ea864200550c4c3aa118801542930ea82064055094c3aa081181542330ca4826005f054c3292081817c1330ca4286005f034c3290a01817c0ad0ea864200548c343aa1188015228d0ea8206405489343aa0811815222f0ca4826005e853c3292081817a12f0ca4286005e833c3290a01817a0b0cea864200544c433aa11880151290cea8206405449433aa08118151230eca4826005e4543b2920818179130eca4286005e4343b290a0181790b0eca4826005a2543b2920818168930eca4286005a2343b290a0181688b0eca8624004a0d43b2a18810128330eca8264004a0b43b2a098101282be00e016046404) aTRRRR

set_option maxRecDepth 100000 in
private def aTRR : E19B.Tree :=
  N aTRRL (U 0x23a9b4130baa32ba18a349419920130ab8084c3aa109800b44530ea8420602d10cc3a2990800ac3130e8a462002b0a4c3a2909800942530e8a420602508cc3a9a09000a41530ea6820402904cc3a98a1000a40d30ea6280402902cc3aa0819008406d0ea8426002c91343aa108180b242d0e8a642002a8c343a2918800aa28d0e8a426002489343a29081809222d0ea6824002885343a9a08100a212d0ea6284002883343a98a0100a20ad0ea8206402081c33aa109800b1450cea8420602c50c33a2990800a9310ce8a462002a4a433a290980091250ce8a420602448c33a9a09000a1150cea6820402844c33a98a1000a10d0cea6280402842c33aa08190081070eca682400262543b29a0810098930eca628400262343b298a0100988b0eca8206401e21c3b2a19080070470eca8642001a0d43b2a19008068330eca8462001a0b43b2a118080682b0eca8642001409c3b29a1080060170eca6482001803f80380585c3) aTRRR

set_option maxRecDepth 100000 in
private def aTR : E19B.Tree :=
  N aTRL (U 0xb092ce6f2b0c4d0e8aa864ed3046a80264202130ea86420013144c3aa1188004c4930ea84260013114c3aa1081804c4330e8a64200130c4c3a29188004c2930e8a4260013094c3a29081804c2330ea86420011064c3aa189000441530ea8620401104cc3aa099000440d30ea8260401102cc3aa0819004406d0ea8642001294343aa1188004a48d0ea8426001291343aa1081804a42d0e8a64200128c343a29188004a28d0e8a426001289343a29081804a22d0ea8642001086343aa1890004214d0ea8620401084b43aa099000420cd0ea8260401082b43aa08190042070cea8642001254433aa11880049490cea8426001251433aa10818049430ce8a64200124c433a291880049290ce8a426001249433a290818049230cea8642001046433aa18900041150cea8620401044c33aa099000410d0cea8260401042c33aa08190041070eca8642000e2643b2a18900038950eca8620400e24c3b2a099000388d0eca8260400e22c3b2a08190038870eca8642000c1643b2a18900030550eca8620400c14c3b2a099000304d0eca8260400c12c3b2a08190030470ec8a642000c0e43b2298900030350ec8a620400c0cc3b22899000302d0ec8a260400c0ac3b2288190030270eca8642000a0743b2a190080281b0eca8604200a05c3b2a019080280fe00e0802) aTRR

set_option maxRecDepth 100000 in
private def aT : E19B.Tree :=
  N aTL (U 0x10b23c1940b38c93ab32a190c3822831a289c1004c3aa190800146130ea68420005144c3a9920800144930ea64280005114c3a9908200144330e6a84200050c4c39a920800142930e6a4280005094c39a908200142330e64a820005064c39928a000141530e64a20800504cc3990aa000140d30e642a0800502cc399082a001406d0ea8642000498343a9a108001250d0ea6482000492343a990a0001244d0ea6420800490b439aa108001230d0e6a48200048a3439a90a0001224d0e6a420800488b43992a08001218d0e64a28000485343992882001212d0e642a8000483343990a8200120ad0e6420a800481c33aa19080011610cea6842000454433a992080011490cea6428000451433a990820011430ce6a84200044c4339a92080011290ce6a4280004494339a90820011230ce64a820004464339928a00011150ce64a20800444c33990aa000110d0ce642a0800442c3399082a0011070eca864200043843b29a1080010d10eca648200043243b2990a00010c50eca6420800430c3b1aa1080010b10ec6a48200042a43b1a90a00010a50ec6a420800428c3b192a080010990ec64a2800042543b1928820010930ec642a800042343b190a8200108b0ec6420a800421c3b2a19080008710eca846200021a43b2a10980008650eca8420600218c3b2921880008590eca482600021543b2920818008530eca428600021343b290a0180084b0eca4208600211c3b12a1880008390ec4a82600020d43b12a0818008330ec4a28600020b43b128a0180082b0ec4a208600209c3b10aa1800081d0ec42a80600206c3b10a8218008170ec420a8600203f80a01) aTR

set_option maxRecDepth 100000 in
private def astart : List (ℕ × ℕ × ℕ) := [(15,0,361617201270),(23,0,361617754230),(27,0,361617784950),(29,0,361617786630),(30,0,361617786720),(39,0,361625618550),(43,0,361625649270),(45,0,361625650950),(46,0,361625651040),(51,0,361626079350),(53,0,361626081030),(54,0,361626081120),(57,0,361626104070),(58,0,361626104160),(60,0,361626105360),(71,0,361735719030),(75,0,361735749750),(77,0,361735751430),(78,0,361735751520),(83,0,361736179830),(85,0,361736181510),(86,0,361736181600),(89,0,361736204550),(90,0,361736204640),(92,0,361736205840),(99,0,361742078070),(101,0,361742079750),(102,0,361742079840),(105,0,361742102790),(106,0,361742102880),(108,0,361742104080),(113,0,361742409990),(114,0,361742410080),(116,0,361742411280),(120,0,361742426640),(135,0,363245668470),(139,0,363245699190),(141,0,363245700870),(142,0,363245700960),(147,0,363246129270),(149,0,363246130950),(150,0,363246131040),(153,0,363246153990),(154,0,363246154080),(156,0,363246155280),(163,0,363252027510),(165,0,363252029190),(166,0,363252029280),(169,0,363252052230),(170,0,363252052320),(172,0,363252053520),(177,0,363252359430),(178,0,363252359520),(180,0,363252360720),(184,0,363252376080),(195,0,363330670710),(197,0,363330672390),(198,0,363330672480),(201,0,363330695430),(202,0,363330695520),(204,0,363330696720),(209,0,363331002630),(210,0,363331002720),(212,0,363331003920),(216,0,363331019280),(225,0,363334934790),(226,0,363334934880),(228,0,363334936080),(232,0,363334951440),(240,0,363335135760),(263,0,383378327670),(267,0,383378358390),(269,0,383378360070),(270,0,383378360160),(275,0,383378788470),(277,0,383378790150),(278,0,383378790240),(281,0,383378813190),(282,0,383378813280),(284,0,383378814480),(291,0,383384686710),(293,0,383384688390),(294,0,383384688480),(297,0,383384711430),(298,0,383384711520),(300,0,383384712720),(305,0,383385018630),(306,0,383385018720),(308,0,383385019920),(312,0,383385035280),(323,0,383463329910),(325,0,383463331590),(326,0,383463331680),(329,0,383463354630),(330,0,383463354720),(332,0,383463355920),(337,0,383463661830),(338,0,383463661920),(340,0,383463663120),(344,0,383463678480),(353,0,383467593990),(354,0,383467594080),(356,0,383467595280),(360,0,383467610640),(368,0,383467794960),(387,0,384469962870),(389,0,384469964550),(390,0,384469964640),(393,0,384469987590),(394,0,384469987680),(396,0,384469988880),(401,0,384470294790),(402,0,384470294880),(404,0,384470296080),(408,0,384470311440),(417,0,384474226950),(418,0,384474227040),(420,0,384474228240),(424,0,384474243600),(432,0,384474427920),(449,0,384521412870),(450,0,384521412960),(452,0,384521414160),(456,0,384521429520),(464,0,384521613840),(480,0,384523579920),(519,0,641076365430),(523,0,641076396150),(525,0,641076397830),(526,0,641076397920),(531,0,641076826230),(533,0,641076827910),(534,0,641076828000),(537,0,641076850950),(538,0,641076851040),(540,0,641076852240),(547,0,641082724470),(549,0,641082726150),(550,0,641082726240),(553,0,641082749190),(554,0,641082749280),(556,0,641082750480),(561,0,641083056390),(562,0,641083056480),(564,0,641083057680),(568,0,641083073040),(579,0,641161367670),(581,0,641161369350),(582,0,641161369440),(585,0,641161392390),(586,0,641161392480),(588,0,641161393680),(593,0,641161699590),(594,0,641161699680),(596,0,641161700880),(600,0,641161716240),(609,0,641165631750),(610,0,641165631840),(612,0,641165633040),(616,0,641165648400),(624,0,641165832720),(643,0,642168000630),(645,0,642168002310),(646,0,642168002400),(649,0,642168025350),(650,0,642168025440),(652,0,642168026640),(657,0,642168332550),(658,0,642168332640),(660,0,642168333840),(664,0,642168349200),(673,0,642172264710),(674,0,642172264800),(676,0,642172266000),(680,0,642172281360),(688,0,642172465680),(705,0,642219450630),(706,0,642219450720),(708,0,642219451920),(712,0,642219467280),(720,0,642219651600),(736,0,642221617680),(771,0,654247596150),(773,0,654247597830),(774,0,654247597920),(777,0,654247620870),(778,0,654247620960),(780,0,654247622160),(785,0,654247928070),(786,0,654247928160),(788,0,654247929360),(792,0,654247944720),(801,0,654251860230),(802,0,654251860320),(804,0,654251861520),(808,0,654251876880),(816,0,654252061200),(833,0,654299046150),(834,0,654299046240),(836,0,654299047440),(840,0,654299062800),(848,0,654299247120),(864,0,654301213200),(897,0,654802362630),(898,0,654802362720),(900,0,654802363920),(904,0,654802379280),(912,0,654802563600),(928,0,654804529680),(960,0,654820258320)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLLLLL : aTLLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLLLLLLL : aTLLLLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLLLLR : aTLLLLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLLLL : aTLLLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLLLLL
    exact E19B.Tree.all_node_of haTLLLLLLL (by decide +kernel) haTLLLLLLR
  have haTLLLLLRL : aTLLLLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLLLRR : aTLLLLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLLLR : aTLLLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLLLLR
    exact E19B.Tree.all_node_of haTLLLLLRL (by decide +kernel) haTLLLLLRR
  unfold aTLLLLL
  exact E19B.Tree.all_node_of haTLLLLLL (by decide +kernel) haTLLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLLLLR : aTLLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLLLLRLL : aTLLLLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLLRLR : aTLLLLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLLRL : aTLLLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLLLRL
    exact E19B.Tree.all_node_of haTLLLLRLL (by decide +kernel) haTLLLLRLR
  have haTLLLLRRL : aTLLLLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLLRRR : aTLLLLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLLRR : aTLLLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLLLRR
    exact E19B.Tree.all_node_of haTLLLLRRL (by decide +kernel) haTLLLLRRR
  unfold aTLLLLR
  exact E19B.Tree.all_node_of haTLLLLRL (by decide +kernel) haTLLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLLLRL : aTLLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLLLRLLL : aTLLLRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLRLLR : aTLLLRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLRLL : aTLLLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLLRLL
    exact E19B.Tree.all_node_of haTLLLRLLL (by decide +kernel) haTLLLRLLR
  have haTLLLRLRL : aTLLLRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLRLRR : aTLLLRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLRLR : aTLLLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLLRLR
    exact E19B.Tree.all_node_of haTLLLRLRL (by decide +kernel) haTLLLRLRR
  unfold aTLLLRL
  exact E19B.Tree.all_node_of haTLLLRLL (by decide +kernel) haTLLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLLLRR : aTLLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLLLRRLL : aTLLLRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLRRLR : aTLLLRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLRRL : aTLLLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLLRRL
    exact E19B.Tree.all_node_of haTLLLRRLL (by decide +kernel) haTLLLRRLR
  have haTLLLRRRL : aTLLLRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLRRRR : aTLLLRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLLRRR : aTLLLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLLRRR
    exact E19B.Tree.all_node_of haTLLLRRRL (by decide +kernel) haTLLLRRRR
  unfold aTLLLRR
  exact E19B.Tree.all_node_of haTLLLRRL (by decide +kernel) haTLLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLLRLL : aTLLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLLRLLLL : aTLLRLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRLLLR : aTLLRLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRLLL : aTLLRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLRLLL
    exact E19B.Tree.all_node_of haTLLRLLLL (by decide +kernel) haTLLRLLLR
  have haTLLRLLRL : aTLLRLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRLLRR : aTLLRLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRLLR : aTLLRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLRLLR
    exact E19B.Tree.all_node_of haTLLRLLRL (by decide +kernel) haTLLRLLRR
  unfold aTLLRLL
  exact E19B.Tree.all_node_of haTLLRLLL (by decide +kernel) haTLLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLLRLR : aTLLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLLRLRLL : aTLLRLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRLRLR : aTLLRLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRLRL : aTLLRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLRLRL
    exact E19B.Tree.all_node_of haTLLRLRLL (by decide +kernel) haTLLRLRLR
  have haTLLRLRRL : aTLLRLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRLRRR : aTLLRLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRLRR : aTLLRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLRLRR
    exact E19B.Tree.all_node_of haTLLRLRRL (by decide +kernel) haTLLRLRRR
  unfold aTLLRLR
  exact E19B.Tree.all_node_of haTLLRLRL (by decide +kernel) haTLLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLLRRL : aTLLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLLRRLLL : aTLLRRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRRLLR : aTLLRRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRRLL : aTLLRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLRRLL
    exact E19B.Tree.all_node_of haTLLRRLLL (by decide +kernel) haTLLRRLLR
  have haTLLRRLRL : aTLLRRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRRLRR : aTLLRRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRRLR : aTLLRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLRRLR
    exact E19B.Tree.all_node_of haTLLRRLRL (by decide +kernel) haTLLRRLRR
  unfold aTLLRRL
  exact E19B.Tree.all_node_of haTLLRRLL (by decide +kernel) haTLLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLLRRR : aTLLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLLRRRLL : aTLLRRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRRRLR : aTLLRRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRRRL : aTLLRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLRRRL
    exact E19B.Tree.all_node_of haTLLRRRLL (by decide +kernel) haTLLRRRLR
  have haTLLRRRRL : aTLLRRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRRRRR : aTLLRRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLLRRRR : aTLLRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLRRRR
    exact E19B.Tree.all_node_of haTLLRRRRL (by decide +kernel) haTLLRRRRR
  unfold aTLLRRR
  exact E19B.Tree.all_node_of haTLLRRRL (by decide +kernel) haTLLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLRLLL : aTLRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLRLLLLL : aTLRLLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLLLLR : aTLRLLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLLLL : aTLRLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRLLLL
    exact E19B.Tree.all_node_of haTLRLLLLL (by decide +kernel) haTLRLLLLR
  have haTLRLLLRL : aTLRLLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLLLRR : aTLRLLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLLLR : aTLRLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRLLLR
    exact E19B.Tree.all_node_of haTLRLLLRL (by decide +kernel) haTLRLLLRR
  unfold aTLRLLL
  exact E19B.Tree.all_node_of haTLRLLLL (by decide +kernel) haTLRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLRLLR : aTLRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLRLLRLL : aTLRLLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLLRLR : aTLRLLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLLRL : aTLRLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRLLRL
    exact E19B.Tree.all_node_of haTLRLLRLL (by decide +kernel) haTLRLLRLR
  have haTLRLLRRL : aTLRLLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLLRRR : aTLRLLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLLRR : aTLRLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRLLRR
    exact E19B.Tree.all_node_of haTLRLLRRL (by decide +kernel) haTLRLLRRR
  unfold aTLRLLR
  exact E19B.Tree.all_node_of haTLRLLRL (by decide +kernel) haTLRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLRLRL : aTLRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLRLRLLL : aTLRLRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLRLLR : aTLRLRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLRLL : aTLRLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRLRLL
    exact E19B.Tree.all_node_of haTLRLRLLL (by decide +kernel) haTLRLRLLR
  have haTLRLRLRL : aTLRLRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLRLRR : aTLRLRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLRLR : aTLRLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRLRLR
    exact E19B.Tree.all_node_of haTLRLRLRL (by decide +kernel) haTLRLRLRR
  unfold aTLRLRL
  exact E19B.Tree.all_node_of haTLRLRLL (by decide +kernel) haTLRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLRLRR : aTLRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLRLRRLL : aTLRLRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLRRLR : aTLRLRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLRRL : aTLRLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRLRRL
    exact E19B.Tree.all_node_of haTLRLRRLL (by decide +kernel) haTLRLRRLR
  have haTLRLRRRL : aTLRLRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLRRRR : aTLRLRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRLRRR : aTLRLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRLRRR
    exact E19B.Tree.all_node_of haTLRLRRRL (by decide +kernel) haTLRLRRRR
  unfold aTLRLRR
  exact E19B.Tree.all_node_of haTLRLRRL (by decide +kernel) haTLRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLRRLL : aTLRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLRRLLLL : aTLRRLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRLLLR : aTLRRLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRLLL : aTLRRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRRLLL
    exact E19B.Tree.all_node_of haTLRRLLLL (by decide +kernel) haTLRRLLLR
  have haTLRRLLRL : aTLRRLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRLLRR : aTLRRLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRLLR : aTLRRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRRLLR
    exact E19B.Tree.all_node_of haTLRRLLRL (by decide +kernel) haTLRRLLRR
  unfold aTLRRLL
  exact E19B.Tree.all_node_of haTLRRLLL (by decide +kernel) haTLRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLRRLR : aTLRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLRRLRLL : aTLRRLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRLRLR : aTLRRLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRLRL : aTLRRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRRLRL
    exact E19B.Tree.all_node_of haTLRRLRLL (by decide +kernel) haTLRRLRLR
  have haTLRRLRRL : aTLRRLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRLRRR : aTLRRLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRLRR : aTLRRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRRLRR
    exact E19B.Tree.all_node_of haTLRRLRRL (by decide +kernel) haTLRRLRRR
  unfold aTLRRLR
  exact E19B.Tree.all_node_of haTLRRLRL (by decide +kernel) haTLRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLRRRL : aTLRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLRRRLLL : aTLRRRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRRLLR : aTLRRRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRRLL : aTLRRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRRRLL
    exact E19B.Tree.all_node_of haTLRRRLLL (by decide +kernel) haTLRRRLLR
  have haTLRRRLRL : aTLRRRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRRLRR : aTLRRRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRRLR : aTLRRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRRRLR
    exact E19B.Tree.all_node_of haTLRRRLRL (by decide +kernel) haTLRRRLRR
  unfold aTLRRRL
  exact E19B.Tree.all_node_of haTLRRRLL (by decide +kernel) haTLRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTLRRRR : aTLRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLRRRRLL : aTLRRRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRRRLR : aTLRRRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRRRL : aTLRRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRRRRL
    exact E19B.Tree.all_node_of haTLRRRRLL (by decide +kernel) haTLRRRRLR
  have haTLRRRRRL : aTLRRRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRRRRR : aTLRRRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTLRRRRR : aTLRRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRRRRR
    exact E19B.Tree.all_node_of haTLRRRRRL (by decide +kernel) haTLRRRRRR
  unfold aTLRRRR
  exact E19B.Tree.all_node_of haTLRRRRL (by decide +kernel) haTLRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRLLLL : aTRLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRLLLLLL : aTRLLLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLLLLR : aTRLLLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLLLL : aTRLLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLLLLL
    exact E19B.Tree.all_node_of haTRLLLLLL (by decide +kernel) haTRLLLLLR
  have haTRLLLLRL : aTRLLLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLLLRR : aTRLLLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLLLR : aTRLLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLLLLR
    exact E19B.Tree.all_node_of haTRLLLLRL (by decide +kernel) haTRLLLLRR
  unfold aTRLLLL
  exact E19B.Tree.all_node_of haTRLLLLL (by decide +kernel) haTRLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRLLLR : aTRLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRLLLRLL : aTRLLLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLLRLR : aTRLLLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLLRL : aTRLLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLLLRL
    exact E19B.Tree.all_node_of haTRLLLRLL (by decide +kernel) haTRLLLRLR
  have haTRLLLRRL : aTRLLLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLLRRR : aTRLLLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLLRR : aTRLLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLLLRR
    exact E19B.Tree.all_node_of haTRLLLRRL (by decide +kernel) haTRLLLRRR
  unfold aTRLLLR
  exact E19B.Tree.all_node_of haTRLLLRL (by decide +kernel) haTRLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRLLRL : aTRLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRLLRLLL : aTRLLRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLRLLR : aTRLLRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLRLL : aTRLLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLLRLL
    exact E19B.Tree.all_node_of haTRLLRLLL (by decide +kernel) haTRLLRLLR
  have haTRLLRLRL : aTRLLRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLRLRR : aTRLLRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLRLR : aTRLLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLLRLR
    exact E19B.Tree.all_node_of haTRLLRLRL (by decide +kernel) haTRLLRLRR
  unfold aTRLLRL
  exact E19B.Tree.all_node_of haTRLLRLL (by decide +kernel) haTRLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRLLRR : aTRLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRLLRRLL : aTRLLRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLRRLR : aTRLLRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLRRL : aTRLLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLLRRL
    exact E19B.Tree.all_node_of haTRLLRRLL (by decide +kernel) haTRLLRRLR
  have haTRLLRRRL : aTRLLRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLRRRR : aTRLLRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLLRRR : aTRLLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLLRRR
    exact E19B.Tree.all_node_of haTRLLRRRL (by decide +kernel) haTRLLRRRR
  unfold aTRLLRR
  exact E19B.Tree.all_node_of haTRLLRRL (by decide +kernel) haTRLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRLRLL : aTRLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRLRLLLL : aTRLRLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRLLLR : aTRLRLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRLLL : aTRLRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLRLLL
    exact E19B.Tree.all_node_of haTRLRLLLL (by decide +kernel) haTRLRLLLR
  have haTRLRLLRL : aTRLRLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRLLRR : aTRLRLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRLLR : aTRLRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLRLLR
    exact E19B.Tree.all_node_of haTRLRLLRL (by decide +kernel) haTRLRLLRR
  unfold aTRLRLL
  exact E19B.Tree.all_node_of haTRLRLLL (by decide +kernel) haTRLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRLRLR : aTRLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRLRLRLL : aTRLRLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRLRLR : aTRLRLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRLRL : aTRLRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLRLRL
    exact E19B.Tree.all_node_of haTRLRLRLL (by decide +kernel) haTRLRLRLR
  have haTRLRLRRL : aTRLRLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRLRRR : aTRLRLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRLRR : aTRLRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLRLRR
    exact E19B.Tree.all_node_of haTRLRLRRL (by decide +kernel) haTRLRLRRR
  unfold aTRLRLR
  exact E19B.Tree.all_node_of haTRLRLRL (by decide +kernel) haTRLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRLRRL : aTRLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRLRRLLL : aTRLRRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRRLLR : aTRLRRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRRLL : aTRLRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLRRLL
    exact E19B.Tree.all_node_of haTRLRRLLL (by decide +kernel) haTRLRRLLR
  have haTRLRRLRL : aTRLRRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRRLRR : aTRLRRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRRLR : aTRLRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLRRLR
    exact E19B.Tree.all_node_of haTRLRRLRL (by decide +kernel) haTRLRRLRR
  unfold aTRLRRL
  exact E19B.Tree.all_node_of haTRLRRLL (by decide +kernel) haTRLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRLRRR : aTRLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRLRRRLL : aTRLRRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRRRLR : aTRLRRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRRRL : aTRLRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLRRRL
    exact E19B.Tree.all_node_of haTRLRRRLL (by decide +kernel) haTRLRRRLR
  have haTRLRRRRL : aTRLRRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRRRRR : aTRLRRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRLRRRR : aTRLRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLRRRR
    exact E19B.Tree.all_node_of haTRLRRRRL (by decide +kernel) haTRLRRRRR
  unfold aTRLRRR
  exact E19B.Tree.all_node_of haTRLRRRL (by decide +kernel) haTRLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRRLLL : aTRRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRRLLLLL : aTRRLLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLLLLR : aTRRLLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLLLL : aTRRLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRLLLL
    exact E19B.Tree.all_node_of haTRRLLLLL (by decide +kernel) haTRRLLLLR
  have haTRRLLLRL : aTRRLLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLLLRR : aTRRLLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLLLR : aTRRLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRLLLR
    exact E19B.Tree.all_node_of haTRRLLLRL (by decide +kernel) haTRRLLLRR
  unfold aTRRLLL
  exact E19B.Tree.all_node_of haTRRLLLL (by decide +kernel) haTRRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRRLLR : aTRRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRRLLRLL : aTRRLLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLLRLR : aTRRLLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLLRL : aTRRLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRLLRL
    exact E19B.Tree.all_node_of haTRRLLRLL (by decide +kernel) haTRRLLRLR
  have haTRRLLRRL : aTRRLLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLLRRR : aTRRLLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLLRR : aTRRLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRLLRR
    exact E19B.Tree.all_node_of haTRRLLRRL (by decide +kernel) haTRRLLRRR
  unfold aTRRLLR
  exact E19B.Tree.all_node_of haTRRLLRL (by decide +kernel) haTRRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRRLRL : aTRRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRRLRLLL : aTRRLRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLRLLR : aTRRLRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLRLL : aTRRLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRLRLL
    exact E19B.Tree.all_node_of haTRRLRLLL (by decide +kernel) haTRRLRLLR
  have haTRRLRLRL : aTRRLRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLRLRR : aTRRLRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLRLR : aTRRLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRLRLR
    exact E19B.Tree.all_node_of haTRRLRLRL (by decide +kernel) haTRRLRLRR
  unfold aTRRLRL
  exact E19B.Tree.all_node_of haTRRLRLL (by decide +kernel) haTRRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRRLRR : aTRRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRRLRRLL : aTRRLRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLRRLR : aTRRLRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLRRL : aTRRLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRLRRL
    exact E19B.Tree.all_node_of haTRRLRRLL (by decide +kernel) haTRRLRRLR
  have haTRRLRRRL : aTRRLRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLRRRR : aTRRLRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRLRRR : aTRRLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRLRRR
    exact E19B.Tree.all_node_of haTRRLRRRL (by decide +kernel) haTRRLRRRR
  unfold aTRRLRR
  exact E19B.Tree.all_node_of haTRRLRRL (by decide +kernel) haTRRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRRRLL : aTRRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRRRLLLL : aTRRRLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRLLLR : aTRRRLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRLLL : aTRRRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRRLLL
    exact E19B.Tree.all_node_of haTRRRLLLL (by decide +kernel) haTRRRLLLR
  have haTRRRLLRL : aTRRRLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRLLRR : aTRRRLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRLLR : aTRRRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRRLLR
    exact E19B.Tree.all_node_of haTRRRLLRL (by decide +kernel) haTRRRLLRR
  unfold aTRRRLL
  exact E19B.Tree.all_node_of haTRRRLLL (by decide +kernel) haTRRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRRRLR : aTRRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRRRLRLL : aTRRRLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRLRLR : aTRRRLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRLRL : aTRRRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRRLRL
    exact E19B.Tree.all_node_of haTRRRLRLL (by decide +kernel) haTRRRLRLR
  have haTRRRLRRL : aTRRRLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRLRRR : aTRRRLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRLRR : aTRRRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRRLRR
    exact E19B.Tree.all_node_of haTRRRLRRL (by decide +kernel) haTRRRLRRR
  unfold aTRRRLR
  exact E19B.Tree.all_node_of haTRRRLRL (by decide +kernel) haTRRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRRRRL : aTRRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRRRRLLL : aTRRRRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRRLLR : aTRRRRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRRLL : aTRRRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRRRLL
    exact E19B.Tree.all_node_of haTRRRRLLL (by decide +kernel) haTRRRRLLR
  have haTRRRRLRL : aTRRRRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRRLRR : aTRRRRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRRLR : aTRRRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRRRLR
    exact E19B.Tree.all_node_of haTRRRRLRL (by decide +kernel) haTRRRRLRR
  unfold aTRRRRL
  exact E19B.Tree.all_node_of haTRRRRLL (by decide +kernel) haTRRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem haTRRRRR : aTRRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTRRRRRLL : aTRRRRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRRRLR : aTRRRRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRRRL : aTRRRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRRRRL
    exact E19B.Tree.all_node_of haTRRRRRLL (by decide +kernel) haTRRRRRLR
  have haTRRRRRRL : aTRRRRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRRRRR : aTRRRRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by decide +kernel
  have haTRRRRRR : aTRRRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRRRRR
    exact E19B.Tree.all_node_of haTRRRRRRL (by decide +kernel) haTRRRRRRR
  unfold aTRRRRR
  exact E19B.Tree.all_node_of haTRRRRRL (by decide +kernel) haTRRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_aT : aT.all (E19B.rowQ 10 3 3 3 aT) = true := by
  have haTLLLL : aTLLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLLL
    exact E19B.Tree.all_node_of haTLLLLL (by decide +kernel) haTLLLLR
  have haTLLLR : aTLLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLLR
    exact E19B.Tree.all_node_of haTLLLRL (by decide +kernel) haTLLLRR
  have haTLLL : aTLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLL
    exact E19B.Tree.all_node_of haTLLLL (by decide +kernel) haTLLLR
  have haTLLRL : aTLLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLRL
    exact E19B.Tree.all_node_of haTLLRLL (by decide +kernel) haTLLRLR
  have haTLLRR : aTLLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLRR
    exact E19B.Tree.all_node_of haTLLRRL (by decide +kernel) haTLLRRR
  have haTLLR : aTLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLLR
    exact E19B.Tree.all_node_of haTLLRL (by decide +kernel) haTLLRR
  have haTLL : aTLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLL
    exact E19B.Tree.all_node_of haTLLL (by decide +kernel) haTLLR
  have haTLRLL : aTLRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRLL
    exact E19B.Tree.all_node_of haTLRLLL (by decide +kernel) haTLRLLR
  have haTLRLR : aTLRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRLR
    exact E19B.Tree.all_node_of haTLRLRL (by decide +kernel) haTLRLRR
  have haTLRL : aTLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRL
    exact E19B.Tree.all_node_of haTLRLL (by decide +kernel) haTLRLR
  have haTLRRL : aTLRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRRL
    exact E19B.Tree.all_node_of haTLRRLL (by decide +kernel) haTLRRLR
  have haTLRRR : aTLRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRRR
    exact E19B.Tree.all_node_of haTLRRRL (by decide +kernel) haTLRRRR
  have haTLRR : aTLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLRR
    exact E19B.Tree.all_node_of haTLRRL (by decide +kernel) haTLRRR
  have haTLR : aTLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTLR
    exact E19B.Tree.all_node_of haTLRL (by decide +kernel) haTLRR
  have haTL : aTL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTL
    exact E19B.Tree.all_node_of haTLL (by decide +kernel) haTLR
  have haTRLLL : aTRLLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLLL
    exact E19B.Tree.all_node_of haTRLLLL (by decide +kernel) haTRLLLR
  have haTRLLR : aTRLLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLLR
    exact E19B.Tree.all_node_of haTRLLRL (by decide +kernel) haTRLLRR
  have haTRLL : aTRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLL
    exact E19B.Tree.all_node_of haTRLLL (by decide +kernel) haTRLLR
  have haTRLRL : aTRLRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLRL
    exact E19B.Tree.all_node_of haTRLRLL (by decide +kernel) haTRLRLR
  have haTRLRR : aTRLRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLRR
    exact E19B.Tree.all_node_of haTRLRRL (by decide +kernel) haTRLRRR
  have haTRLR : aTRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRLR
    exact E19B.Tree.all_node_of haTRLRL (by decide +kernel) haTRLRR
  have haTRL : aTRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRL
    exact E19B.Tree.all_node_of haTRLL (by decide +kernel) haTRLR
  have haTRRLL : aTRRLL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRLL
    exact E19B.Tree.all_node_of haTRRLLL (by decide +kernel) haTRRLLR
  have haTRRLR : aTRRLR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRLR
    exact E19B.Tree.all_node_of haTRRLRL (by decide +kernel) haTRRLRR
  have haTRRL : aTRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRL
    exact E19B.Tree.all_node_of haTRRLL (by decide +kernel) haTRRLR
  have haTRRRL : aTRRRL.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRRL
    exact E19B.Tree.all_node_of haTRRRLL (by decide +kernel) haTRRRLR
  have haTRRRR : aTRRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRRR
    exact E19B.Tree.all_node_of haTRRRRL (by decide +kernel) haTRRRRR
  have haTRRR : aTRRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRRR
    exact E19B.Tree.all_node_of haTRRRL (by decide +kernel) haTRRRR
  have haTRR : aTRR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTRR
    exact E19B.Tree.all_node_of haTRRL (by decide +kernel) haTRRR
  have haTR : aTR.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aTR
    exact E19B.Tree.all_node_of haTRL (by decide +kernel) haTRR
  have haT : aT.all (E19B.rowQ 10 3 3 3 aT) = true := by
    unfold aT
    exact E19B.Tree.all_node_of haTL (by decide +kernel) haTR
  exact haT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_astart : E19B.startQ 10 4 aT astart = true := by
  decide +kernel


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro L hsize hlin _ _ _ _ hle4 huniq4
  obtain ⟨A0, hA0f⟩ := Finset.card_eq_one.mp huniq4
  have hA0mem : A0 ∈ L.filter (fun b => b.card = 4) := by rw [hA0f]; simp
  obtain ⟨hA0, hc0⟩ := Finset.mem_filter.mp hA0mem
  have hle3 : ∀ A ∈ L, A ≠ A0 → A.card ≤ 3 := by
    intro A hA hne
    have h4 := hle4 A hA
    by_contra hgt
    have heq4 : A.card = 4 := by omega
    have hmem : A ∈ L.filter (fun b => b.card = 4) := Finset.mem_filter.mpr ⟨hA, heq4⟩
    rw [hA0f, Finset.mem_singleton] at hmem
    exact hne hmem
  refine E19B.solve2 (n := 10) (K := 4) (L1 := 3) (H1 := 3) (M := 3)
    (by decide) (by decide) (by decide) aT astart chk_aT chk_astart
    L hsize hlin A0 hA0 hc0 (fun A hA hne _ => hle3 A hA hne) ?_
  by_cases h1 : ∃ A1 ∈ L, A1 ≠ A0 ∧ 3 ≤ A1.card
  · obtain ⟨A1, hA1, hne1, h3⟩ := h1
    exact Or.inl ⟨A1, hA1, hne1, h3, hle3 A1 hA1 hne1⟩
  · push_neg at h1
    exact Or.inr h1
