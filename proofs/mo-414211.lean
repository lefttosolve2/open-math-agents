import OMAStatements.S_mo_414211

namespace OMA.S_mo_414211

open Finset

private def MonotoneThree (a b c : ℝ) : Prop :=
  (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)

private theorem right_lt_middle {a b c : ℝ}
    (h : ¬ MonotoneThree a b c) (hab : a ≤ b) : c < b :=
  lt_of_not_ge (fun hbc => h (Or.inl ⟨hab, hbc⟩))

private theorem middle_lt_right {a b c : ℝ}
    (h : ¬ MonotoneThree a b c) (hba : b ≤ a) : b < c :=
  lt_of_not_ge (fun hcb => h (Or.inr ⟨hcb, hba⟩))

private theorem left_lt_middle {a b c : ℝ}
    (h : ¬ MonotoneThree a b c) (hcb : c ≤ b) : a < b :=
  lt_of_not_ge (fun hba => h (Or.inr ⟨hcb, hba⟩))

/-- If there is no monotone four-term subsequence, each middle gap must be an extremum.
Comparing the three gaps obtained by skipping every other term contradicts that condition. -/
private theorem weak_seven (f : Fin 7 → ℝ) (hf : StrictMono f) :
    ∃ i j k l : Fin 7, i < j ∧ j < k ∧ k < l ∧
      MonotoneThree (f j - f i) (f k - f j) (f l - f k) := by
  by_contra h
  have hno (i j k l : Fin 7) (hij : i < j) (hjk : j < k) (hkl : k < l) :
      ¬ MonotoneThree (f j - f i) (f k - f j) (f l - f k) :=
    fun hh => h ⟨i,j,k,l,hij,hjk,hkl,hh⟩
  let a := f 1 - f 0
  let b := f 2 - f 1
  let c := f 3 - f 2
  let d := f 4 - f 3
  let e := f 5 - f 4
  let g := f 6 - f 5
  have h0 : ¬ MonotoneThree a b c := hno 0 1 2 3 (by decide) (by decide) (by decide)
  have h1 : ¬ MonotoneThree b c d := hno 1 2 3 4 (by decide) (by decide) (by decide)
  have h2 : ¬ MonotoneThree c d e := hno 2 3 4 5 (by decide) (by decide) (by decide)
  have h3 : ¬ MonotoneThree d e g := hno 3 4 5 6 (by decide) (by decide) (by decide)
  have hab : a+b = f 2-f 0 := by dsimp [a,b]; ring
  have hcd : c+d = f 4-f 2 := by dsimp [c,d]; ring
  have heg : e+g = f 6-f 4 := by dsimp [e,g]; ring
  have hend : ¬ MonotoneThree (a+b) (c+d) (e+g) := by
    rw [hab,hcd,heg]
    exact hno 0 2 4 6 (by decide) (by decide) (by decide)
  by_cases hle : a ≤ b
  · have hbc := right_lt_middle h0 hle
    have hcd' := middle_lt_right h1 hbc.le
    have hA : ¬ MonotoneThree a b (c+d) := by
      rw [hcd]
      exact hno 0 1 2 4 (by decide) (by decide) (by decide)
    have hB : ¬ MonotoneThree c d (e+g) := by
      rw [heg]
      exact hno 2 3 4 6 (by decide) (by decide) (by decide)
    have hb := right_lt_middle hA hle
    have hd := right_lt_middle hB hcd'.le
    have ha : 0 < a := sub_pos.mpr (hf (by decide : (0 : Fin 7) < 1))
    have hc : 0 < c := sub_pos.mpr (hf (by decide : (2 : Fin 7) < 3))
    exact hend (Or.inr ⟨by linarith, by linarith⟩)
  · have hbc := middle_lt_right h0 (le_of_not_ge hle)
    have hcd' := right_lt_middle h1 hbc.le
    have hde := middle_lt_right h2 hcd'.le
    have heg' := right_lt_middle h3 hde.le
    have hA : ¬ MonotoneThree (a+b) c d := by
      rw [hab]
      exact hno 0 2 3 4 (by decide) (by decide) (by decide)
    have hB : ¬ MonotoneThree (c+d) e g := by
      rw [hcd]
      exact hno 2 4 5 6 (by decide) (by decide) (by decide)
    have hc := left_lt_middle hA hcd'.le
    have he := left_lt_middle hB heg'.le
    have hd : 0 < d := sub_pos.mpr (hf (by decide : (3 : Fin 7) < 4))
    have hg : 0 < g := sub_pos.mpr (hf (by decide : (5 : Fin 7) < 6))
    exact hend (Or.inl ⟨by linarith, by linarith⟩)

private def NoProgression (B : Finset ℝ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a < b → b < c → b-a ≠ c-b

private theorem seven_subset (A : Finset ℝ) (hcard : A.card = 7) (strict : Bool)
    (hstrict : strict = true → NoProgression A) :
    ∃ B : Finset ℝ, B ⊆ A ∧ B.card = 4 ∧ monotoneFour strict B := by
  classical
  let f : Fin 7 ↪o ℝ := A.orderEmbOfFin hcard
  obtain ⟨i,j,k,l,hij,hjk,hkl,hm⟩ := weak_seven f f.strictMono
  have a : f i < f j := f.strictMono hij
  have b : f j < f k := f.strictMono hjk
  have c : f k < f l := f.strictMono hkl
  have ia : f i ∈ A := A.orderEmbOfFin_mem hcard i
  have ja : f j ∈ A := A.orderEmbOfFin_mem hcard j
  have ka : f k ∈ A := A.orderEmbOfFin_mem hcard k
  have la : f l ∈ A := A.orderEmbOfFin_mem hcard l
  let B : Finset ℝ := {f i, f j, f k, f l}
  refine ⟨B, ?_, ?_, f i, f j, f k, f l, a, b, c, rfl, ?_⟩
  · intro x hx
    simp only [B, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · simp [B, card_insert_of_notMem, mem_insert, mem_singleton, a.ne, (a.trans b).ne, (a.trans (b.trans c)).ne,
      b.ne, (b.trans c).ne, c.ne]
  · cases strict
    · exact hm
    · have hneq1 := hstrict rfl _ ia _ ja _ ka a b
      have hneq2 := hstrict rfl _ ja _ ka _ la b c
      rcases hm with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl ⟨lt_of_le_of_ne h1 hneq1, lt_of_le_of_ne h2 hneq2⟩
      · exact Or.inr ⟨lt_of_le_of_ne h1 hneq2.symm, lt_of_le_of_ne h2 hneq1.symm⟩

private theorem extend_progression_free {A B : Finset ℝ} (hB : B ⊆ A) (hc : B.card ≤ 6)
    (hA : 79 ≤ A.card) (hFree : NoProgression B) :
    ∃ x ∈ A, x ∉ B ∧ NoProgression (insert x B) := by
  classical
  let Outer := (B ×ˢ B).image (fun p => 2*p.1 - p.2)
  let Mid := (B ×ˢ B).image (fun p => (p.1 + p.2)/2)
  have hTooSmall : (Outer ∪ Mid).card < A.card := by
    have ho : Outer.card ≤ (B ×ˢ B).card := card_image_le
    have hm : Mid.card ≤ (B ×ˢ B).card := card_image_le
    have he := Finset.card_union_le Outer Mid
    rw [card_product] at ho hm
    have hs := Nat.mul_le_mul hc hc
    omega
  obtain ⟨x,hxa,hx⟩ : ∃ x ∈ A, x ∉ (Outer ∪ Mid) := by
    by_contra! h
    exact (not_le_of_gt hTooSmall) (card_le_card h)
  have not_outer {a b : ℝ} (ha : a ∈ B) (hb : b ∈ B) : x ≠ 2*a-b := by
    intro he
    exact hx (mem_union_left _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he.symm⟩))
  have not_mid {a b : ℝ} (ha : a ∈ B) (hb : b ∈ B) : x ≠ (a+b)/2 := by
    intro he
    exact hx (mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he.symm⟩))
  refine ⟨x,hxa,fun hb => not_outer hb hb (by ring),?_⟩
  intro a ha b hb c hc hlt hlt' he
  simp only [mem_insert] at ha hb hc
  rcases ha with rfl | ha
  · have hb' := hb.resolve_left (ne_of_gt hlt)
    have hc' := hc.resolve_left (ne_of_gt (hlt.trans hlt'))
    exact not_outer hb' hc' (by linarith)
  · rcases hb with rfl | hb
    · have hc' := hc.resolve_left (ne_of_gt hlt')
      exact not_mid ha hc' (by linarith)
    · rcases hc with rfl | hc
      · exact not_outer hb ha (by linarith)
      · exact hFree a ha b hb c hc hlt hlt' he

private theorem free_seven (A : Finset ℝ) (hA : 79 ≤ A.card) :
    ∃ B : Finset ℝ, B ⊆ A ∧ B.card = 7 ∧ NoProgression B := by
  classical
  have general (n : ℕ) (hn : n ≤ 7) :
      ∃ B : Finset ℝ, B ⊆ A ∧ B.card = n ∧ NoProgression B := by
    induction n with
    | zero => exact ⟨∅, empty_subset _, card_empty, by simp [NoProgression]⟩
    | succ n ih =>
        obtain ⟨B,hB,hsize,hfree⟩ := ih (by omega)
        obtain ⟨x,hxA,hxB,hnew⟩ := extend_progression_free hB (by omega) hA hfree
        exact ⟨insert x B, insert_subset hxA hB, by rw [card_insert_of_notMem hxB,hsize], hnew⟩
  exact general 7 le_rfl

private theorem counting (strict : Bool) (A : Finset ℝ) (m : ℕ)
    (hex : ∀ S ∈ A.powersetCard m,
      ∃ B : Finset ℝ, B ⊆ S ∧ B.card = 4 ∧ monotoneFour strict B) :
    A.card.choose m ≤ countFour strict A * A.card.choose (m-4) := by
  classical
  let All := A.powersetCard m
  let Good := (A.powersetCard 4).filter (monotoneFour strict)
  let Tail := A.powersetCard (m-4)
  have h (S : Finset ℝ) (hs : S ∈ All) := hex S hs
  choose B hB using h
  let select (S : Finset ℝ) : Finset ℝ := if hs : S ∈ All then B S hs else ∅
  have hselect (S : Finset ℝ) (hs : S ∈ All) :
      select S ⊆ S ∧ (select S).card = 4 ∧ monotoneFour strict (select S) := by
    simpa [select, dif_pos hs] using hB S hs
  let encode (S : Finset ℝ) := (select S, S \ select S)
  have hbound : All.card ≤ (Good ×ˢ Tail).card := by
    apply card_le_card_of_injOn encode
    · intro S hs
      obtain ⟨hsub,hsize⟩ := mem_powersetCard.mp hs
      obtain ⟨hsel,hselcard,hmono⟩ := hselect S hs
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsel.trans hsub,hselcard⟩,hmono⟩,
         mem_powersetCard.mpr ⟨sdiff_subset.trans hsub,by rw [card_sdiff_of_subset hsel,hsize,hselcard]⟩⟩
    · intro S hs T ht he
      have hrecover (U : Finset ℝ) (hu : U ∈ All) : (encode U).1 ∪ (encode U).2 = U := by
        change select U ∪ (U \ select U) = U
        ext x
        simp only [mem_union, mem_sdiff]
        have hsub := (hselect U hu).1
        by_cases hb : x ∈ select U
        · simp [hb, hsub hb]
        · simp [hb]
      exact (hrecover S hs).symm.trans ((congrArg (fun p => p.1 ∪ p.2) he).trans (hrecover T ht))
  simpa only [All, Good, Tail, card_product, card_powersetCard, countFour] using hbound

end OMA.S_mo_414211

open Finset OMA.S_mo_414211 in
theorem OMA.solution : type_of% @OMA.S_mo_414211.main := by
  classical
  intro A
  constructor
  · apply counting false A 7
    intro S hs
    have hcard := (Finset.mem_powersetCard.mp hs).2
    exact seven_subset S hcard false (by simp)
  · apply counting true A 79
    intro S hs
    have hcard := (Finset.mem_powersetCard.mp hs).2
    obtain ⟨T,hTS,hT,hfree⟩ := free_seven S (by omega)
    obtain ⟨B,hBT,hB,hmono⟩ := seven_subset T hT true (fun _ => hfree)
    exact ⟨B,hBT.trans hTS,hB,hmono⟩
