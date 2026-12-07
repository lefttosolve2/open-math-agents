import OMAReductions.R_oeis_a399492_R3

/-!
A reduction of the bound on nonsingleton representations for the step-echo
sequence. The array recurrence, the uniqueness of adjacent ordered gap pairs,
and the separation of singleton representations follow Yu Masumoto's work in
PR 124713 and the merged parent reduction. The new two-gap count uses the
interval of possible first gaps, followed by induction on their total width.
-/

open Finset OMA.S_oeis_a399492

namespace OMA.R_oeis_a399492_R3_H2_R1

/-- A gap is at most twice its successor plus a uniform constant. -/
def H1 : Prop :=
  let gap (i : ℕ) := a (i+1)-a i
  ∃ B : ℕ, ∀ i, gap i ≤ 2*gap (i+1)+B

/-- At each queried width, the count of intervals of at least three gaps
is at most half the width up to an additive constant. -/
def H2 : Prop :=
  let gap (i : ℕ) := a (i+1)-a i
  let pairs (n d : ℕ) := ((range (n+1)) ×ˢ (range (n+1))).filter fun z : ℕ×ℕ =>
    z.1 < z.2 ∧ a z.2-a z.1 = d
  ∃ E : ℕ, ∀ i, 2*((pairs (i+1) (gap i)).filter fun z => z.1+2<z.2).card ≤ gap i + E

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem main : H1 → H2 → OMA.R_oeis_a399492_R3.H2 := by
  classical
  rintro ⟨B,ratio⟩ ⟨E,three⟩
  have size_prefix (n : ℕ) : (termsThrough n).size=n+1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|_|n
      · rfl
      · rfl
      · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

  have old_value (n i : ℕ) (hi : i≤n) :
      (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
    cases n with
    | zero => have : i=0 := by omega
              subst i; rfl
    | succ n =>
      have in0 : i<(termsThrough (n+1)).size := by rw [size_prefix]; omega
      have in1 : i<(termsThrough (n+2)).size := by rw [size_prefix]; omega
      rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
      simp only [termsThrough,Array.getElem_push_lt in0]

  have prefix_eq (n i : ℕ) (hi : i≤n) : (termsThrough n)[i]! = a i := by
    induction n with
    | zero =>
      obtain rfl : i=0 := by omega
      rfl
    | succ n ih =>
      by_cases lt : i≤n
      · exact (old_value n i lt).trans (ih lt)
      · obtain rfl : i=n+1 := by omega
        rfl

  let gap (i : ℕ) : ℕ := a (i+1)-a i

  let pairs (n D : ℕ) : Finset (ℕ×ℕ) :=
    ((range (n+1)) ×ˢ (range (n+1))).filter fun z => z.1<z.2 ∧ a z.2-a z.1=D

  change ∀ i, gap i ≤ 2*gap (i+1)+B at ratio
  change ∀ i, 2*((pairs (i+1) (gap i)).filter fun z => z.1+2<z.2).card ≤ gap i + E at three

  have next_eq (n : ℕ) : a (n+2)=a (n+1)+1+(pairs (n+1) (gap n)).card := by
    let A := termsThrough (n+1)
    let x := A[n+1]!
    let D := x-A[n]!
    let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1<z.2 ∧ A[z.2]!-A[z.1]! = D
    have heq : source=pairs (n+1) (gap n) := by
      ext z
      simp only [source,pairs,mem_filter,mem_product,mem_range]
      apply and_congr_right
      rintro ⟨h1,h2⟩
      simp only [A,x,D,gap,prefix_eq (n+1) _ (by omega : z.1≤n+1),
        prefix_eq (n+1) _ (by omega : z.2≤n+1),
        prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
    have hs : A.size=n+2 := size_prefix _
    change (A.push (x+1+source.card))[n+2]! = _
    have hn : n+2<(A.push (x+1+source.card)).size := by simp [hs]
    rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
    simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
    rfl

  have advance (n : ℕ) : a n<a (n+1) := by
    cases n with
    | zero => decide
    | succ n => rw [next_eq]; omega

  have step (n : ℕ) : gap (n+1)=1+(pairs (n+1) (gap n)).card := by
    simp only [gap,next_eq n]
    omega

  have echo_increases {i j : ℕ} (ij : i<j) (same : gap i=gap j) :
      gap (i+1)<gap (j+1) := by
    rw [step i,step j,←same]
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
    · apply Finset.filter_subset_filter
      exact Finset.product_subset_product (range_mono (by omega)) (range_mono (by omega))
    · refine ⟨(j,j+1),?_,?_⟩
      · apply mem_filter.mpr
        exact ⟨by simp,by omega,same.symm⟩
      · simp [pairs]
        omega

  have no_repeat : Function.Injective (fun i : ℕ => (gap i,gap (i+1))) := by
    intro i j eq
    have h := congrArg Prod.fst eq
    have e := congrArg Prod.snd eq
    change gap i=gap j at h
    change gap (i+1)=gap (j+1) at e
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((echo_increases lt h).ne e)
    · rfl
    · exact False.elim ((echo_increases gt h.symm).ne e.symm)

  have add_gap (i : ℕ) : a i+gap i=a (i+1) := by
    have := advance i
    unfold gap
    omega

  let frequency (N D : ℕ) : ℕ := ((range N).filter fun i => gap i=D).card

  let longPairs (N D : ℕ) : Finset (ℕ×ℕ) :=
    (pairs N D).filter fun z => ¬z.2=z.1+1

  have echo_split (N D : ℕ) :
      (pairs N D).card=frequency N D+(longPairs N D).card := by
    have bij : ((pairs N D).filter fun z => z.2=z.1+1).card=frequency N D := by
      apply card_bij (fun z _ => z.1)
      · intro z hz
        obtain ⟨base,eq⟩ := mem_filter.mp hz
        obtain ⟨bounds,lt,dx⟩ := mem_filter.mp base
        have j := mem_range.mp (mem_product.mp bounds).2
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [gap,eq] using dx⟩
      · intro z hz w hw eq
        have l := (mem_filter.mp hz).2
        have r := (mem_filter.mp hw).2
        exact Prod.ext eq (by omega)
      · intro i hi
        obtain ⟨mem,eq⟩ := mem_filter.mp hi
        have h := mem_range.mp mem
        refine ⟨(i,i+1),mem_filter.mpr ⟨mem_filter.mpr ⟨?_,by omega,eq⟩,rfl⟩,rfl⟩
        exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    exact (card_filter_add_card_filter_not (s:=pairs N D) (fun z => z.2=z.1+1)).symm.trans (by rw [bij])

  have frequency_of_ratio (N d : ℕ) :
      frequency N d ≤ 2*d+B+2 := by
    let parent := fun i : ℕ => if i = 0 then 0 else gap (i-1) + 1
    rw [← card_range (2*d+B+2)]
    apply card_le_card_of_injOn parent
    · intro i hi
      have out := (mem_filter.mp hi).2
      apply mem_range.mpr
      cases i with
      | zero => simp [parent]
      | succ k =>
        simp only [parent,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
        have bound := ratio k
        change gap (k+1) = d at out
        omega
    · intro i hi j hj he
      have oi := (mem_filter.mp hi).2
      have oj := (mem_filter.mp hj).2
      cases i <;> cases j
      · rfl
      · simp [parent] at he
      · simp [parent] at he
      · rename_i k l
        simp only [parent,Nat.succ_ne_zero,if_false,Nat.succ_sub_one] at he
        apply congrArg Nat.succ
        apply no_repeat
        exact Prod.ext (Nat.add_right_cancel he) (oi.trans oj.symm)

  /- Every nonsingleton interval spans either two or at least three steps. -/
  have longPairs_split (N d : ℕ) :
      (longPairs N d).card = ((pairs N d).filter fun z => z.2 = z.1+2).card +
        ((longPairs N d).filter fun z => z.1+2 < z.2).card := by
    have eq : (longPairs N d).filter (fun z => ¬ z.2 = z.1+2) =
        (longPairs N d).filter (fun z => z.1+2 < z.2) := by
      ext z
      simp only [mem_filter]
      apply and_congr_right
      intro hz
      have indices := (mem_filter.mp (mem_filter.mp hz).1).2.1
      have hlong := (mem_filter.mp hz).2
      omega
    have two : (pairs N d).filter (fun z => z.2=z.1+2) =
        (longPairs N d).filter (fun z => z.2=z.1+2) := by
      ext z
      simp only [longPairs,mem_filter]
      constructor
      · rintro ⟨hm,he⟩
        exact ⟨⟨hm,by omega⟩,he⟩
      · rintro ⟨⟨hm,_⟩,he⟩
        exact ⟨hm,he⟩
    rw [←eq,two]
    exact (card_filter_add_card_filter_not (s:=longPairs N d) (fun z => z.2=z.1+2)).symm

  have twoBound (N d B C : ℕ)
      (bounds : ∀ i, i+2 ≤ N → gap i + gap (i+1) = d →
        gap i ≤ 2*gap (i+1)+B ∧ gap (i+1) ≤ 3*gap i+C) :
      12*((pairs N d).filter (fun z => z.2=z.1+2)).card ≤ 5*d+4*B+3*C+12 := by
    classical
    let P := (pairs N d).filter (fun z => z.2 = z.1+2)
    let src := fun z : ℕ × ℕ => gap z.1
    have spec {z : ℕ × ℕ} (hz : z ∈ P) :
        z.2 = z.1+2 ∧ z.1+2 ≤ N ∧ gap z.1 + gap (z.1+1) = d := by
      obtain ⟨hp,hlen⟩ := mem_filter.mp hz
      obtain ⟨hpr,hlt,heq⟩ := mem_filter.mp hp
      have he := mem_range.mp (mem_product.mp hpr).2
      have h₁ := add_gap z.1
      have h₂ := add_gap (z.1+1)
      change a (z.1+1) + gap (z.1+1) = a (z.1+2) at h₂
      rw [hlen] at heq
      exact ⟨hlen, by omega, by omega⟩
    have inj : Set.InjOn src (↑P) := by
      intro z hz w hw e
      obtain ⟨hzlen,_,hzsum⟩ := spec hz
      obtain ⟨hwlen,_,hwsum⟩ := spec hw
      change gap z.1=gap w.1 at e
      have other : gap (z.1+1)=gap (w.1+1) := by omega
      have equal : z.1=w.1 := no_repeat (Prod.ext e other)
      exact Prod.ext equal (by omega)
    let S := P.image src
    have each {x : ℕ} (hx : x ∈ S) : 3*x ≤ 2*d+B ∧ d ≤ 4*x+C := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨_,hn,hs⟩ := spec hz
      obtain ⟨hl,hu⟩ := bounds z.1 hn hs
      dsimp [src]
      omega
    change 12*P.card ≤ _
    rw [← card_image_of_injOn inj]
    change 12*S.card ≤ _
    by_cases hS : S.Nonempty
    · let lo := S.min' hS
      let hi := S.max' hS
      have lh : lo ≤ hi := min'_le _ _ (max'_mem _ _)
      have low := (each (show lo ∈ S from min'_mem _ _)).2
      have upp := (each (show hi ∈ S from max'_mem _ _)).1
      have contains : S ⊆ Icc lo hi := fun x hx =>
        mem_Icc.mpr ⟨min'_le S x hx, le_max' S x hx⟩
      have hc := card_le_card contains
      rw [Nat.card_Icc] at hc
      omega
    · rw [not_nonempty_iff_eq_empty.mp hS]
      simp

  let C := 8 * (B + E + 10)
  have bounds (d : ℕ) : ∀ i, gap i = d →
      12 * (longPairs (i+1) d).card ≤ 11*d + 4*B + 3*C + 12 + 6*E ∧
      gap (i+1) ≤ 3*d + C := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hi
      have two := twoBound (i+1) d B C (by
        intro j _ hw
        have pos : 0 < gap (j+1) := Nat.sub_pos_of_lt (advance (j+1))
        have smaller : gap j < d := by omega
        exact ⟨ratio j, (ih (gap j) smaller j rfl).2⟩)
      have hthree := three i
      rw [hi] at hthree
      change 2 * ((pairs (i+1) d).filter fun z => z.1+2 < z.2).card ≤ d + E at hthree
      have triple : (longPairs (i+1) d).filter (fun z => z.1+2<z.2) =
          (pairs (i+1) d).filter (fun z => z.1+2<z.2) := by
        ext z
        simp only [longPairs,mem_filter]
        constructor
        · rintro ⟨⟨hm,_⟩,hlt⟩
          exact ⟨hm,hlt⟩
        · rintro ⟨hm,hlt⟩
          exact ⟨⟨hm,by omega⟩,hlt⟩
      rw [←triple] at hthree
      have splitting := longPairs_split (i+1) d
      have combined : 12 * (longPairs (i+1) d).card ≤ 11*d + 4*B + 3*C + 12 + 6*E := by
        omega
      refine ⟨combined, ?_⟩
      have next := step i
      rw [hi, echo_split] at next
      have freq := frequency_of_ratio (i+1) d
      dsimp [C] at *
      omega
  refine ⟨12, 4*B + 3*C + 12 + 6*E, by decide, ?_⟩
  intro i
  change 12 * ((pairs (i+1) (gap i)).filter fun z => z.1+1 < z.2).card + gap i ≤ _
  have eq : (pairs (i+1) (gap i)).filter (fun z => z.1+1 < z.2) =
      longPairs (i+1) (gap i) := by
    ext z
    simp only [longPairs, mem_filter]
    constructor
    · rintro ⟨h,lt⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h,ne⟩
      have lt := (mem_filter.mp h).2.1
      exact ⟨h, by omega⟩
  rw [eq]
  change 12 * (longPairs (i+1) (gap i)).card + gap i ≤ 12 * gap i + _
  have bound := (bounds (gap i) i rfl).1
  omega

end OMA.R_oeis_a399492_R3_H2_R1
