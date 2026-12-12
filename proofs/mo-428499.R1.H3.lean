import OMAReductions.R_mo_428499_R1

-- The declarations below are copied verbatim from that merged proof (all of it except its final OMA.solution).

namespace Mo428499

open OMA.S_mo_428499

/-! ### Section 1: Discrete 4-cube vertices, edges, faces, and ternary words -/

def vtxOfNat (v : ℕ) : Vertex := fun i => v.testBit i.val

def natOfVtx (u : Vertex) : ℕ :=
  (if u 0 then 1 else 0) + (if u 1 then 2 else 0) +
  (if u 2 then 4 else 0) + (if u 3 then 8 else 0)

lemma natOfVtx_lt (u : Vertex) : natOfVtx u < 16 := by
  unfold natOfVtx
  cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> simp

lemma testBit_small (v i : ℕ) : v.testBit i = ((v / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases (by omega : v / 2 ^ i % 2 = 0 ∨ v / 2 ^ i % 2 = 1) with h | h <;> simp [h]

lemma vtxOfNat_natOfVtx (u : Vertex) : vtxOfNat (natOfVtx u) = u := by
  funext i
  fin_cases i <;>
  · dsimp [vtxOfNat, natOfVtx]
    rw [testBit_small]
    cases h0 : u 0 <;> cases h1 : u 1 <;> cases h2 : u 2 <;> cases h3 : u 3 <;> rfl

lemma natOfVtx_vtxOfNat {v : ℕ} (hv : v < 16) : natOfVtx (vtxOfNat v) = v := by
  dsimp [natOfVtx, vtxOfNat]
  simp only [testBit_small]
  interval_cases v <;> rfl

lemma fin4_filter_card (P : Fin 4 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
      (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by
    ext i; fin_cases i <;> simp
  rw [h]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3 <;>
    simp [h0, h1, h2, h3]

lemma cubeStep_iff (v w : ℕ) :
    cubeStep v w = true ↔ cubeAdjacent (vtxOfNat v) (vtxOfNat w) := by
  unfold cubeStep cubeAdjacent vtxOfNat
  rw [fin4_filter_card]
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr]
  simp only [List.countP_cons, List.countP_nil, bne_iff_ne, ne_eq, beq_iff_eq]
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, h2, h3]
  by_cases b0 : v.testBit 0 = w.testBit 0 <;>
  by_cases b1 : v.testBit 1 = w.testBit 1 <;>
  by_cases b2 : v.testBit 2 = w.testBit 2 <;>
  by_cases b3 : v.testBit 3 = w.testBit 3 <;>
    simp only [b0, b1, b2, b3, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceEqDiff]

lemma cubeAdjacent_symm {u w : Vertex} (h : cubeAdjacent u w) : cubeAdjacent w u := by
  unfold cubeAdjacent at h ⊢
  convert h using 2
  ext i; simp [ne_comm]

lemma cubeAdjacent_irrefl (u : Vertex) : ¬ cubeAdjacent u u := by
  simp [cubeAdjacent]

def optCode : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

def codeOpt (d : ℕ) : Option Bool :=
  if d = 0 then none else if d = 1 then some false else some true

lemma codeOpt_optCode (o : Option Bool) : codeOpt (optCode o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

lemma optCode_codeOpt {d : ℕ} (hd : d < 3) : optCode (codeOpt d) = d := by
  interval_cases d <;> rfl

lemma optCode_lt (o : Option Bool) : optCode o < 3 := by
  cases o with
  | none => simp [optCode]
  | some b => cases b <;> simp [optCode]

def cellOfWord (w : ℕ) : Cell := fun i => codeOpt (digit w i.val)

def wordOfCell (c : Cell) : ℕ :=
  optCode (c 0) + 3 * optCode (c 1) + 9 * optCode (c 2) + 27 * optCode (c 3)

lemma wordOfCell_lt (c : Cell) : wordOfCell c < 81 := by
  have h0 := optCode_lt (c 0); have h1 := optCode_lt (c 1)
  have h2 := optCode_lt (c 2); have h3 := optCode_lt (c 3)
  unfold wordOfCell; omega

lemma digit_wordOfCell (c : Cell) (i : Fin 4) :
    digit (wordOfCell c) i.val = optCode (c i) := by
  have h0 := optCode_lt (c 0); have h1 := optCode_lt (c 1)
  have h2 := optCode_lt (c 2); have h3 := optCode_lt (c 3)
  fin_cases i <;> (dsimp [digit, wordOfCell]; omega)

lemma cellOfWord_wordOfCell (c : Cell) : cellOfWord (wordOfCell c) = c := by
  funext i; simp [cellOfWord, digit_wordOfCell, codeOpt_optCode]

lemma wordOfCell_cellOfWord {w : ℕ} (hw : w < 81) : wordOfCell (cellOfWord w) = w := by
  dsimp [wordOfCell, cellOfWord]
  have d0 : digit w 0 < 3 := by unfold digit; omega
  have d1 : digit w 1 < 3 := by unfold digit; omega
  have d2 : digit w 2 < 3 := by unfold digit; omega
  have d3 : digit w 3 < 3 := by unfold digit; omega
  rw [optCode_codeOpt d0, optCode_codeOpt d1, optCode_codeOpt d2, optCode_codeOpt d3]
  unfold digit; omega

lemma noneCount_eq (w : ℕ) :
    (Finset.univ.filter fun i : Fin 4 => cellOfWord w i = none).card =
      (List.range 4).countP (fun i => digit w i == 0) := by
  rw [fin4_filter_card]
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr]
  have hiff : ∀ k : ℕ, (codeOpt (digit w k) = none) ↔ (digit w k == 0) = true := by
    intro k
    have hk : digit w k < 3 := by unfold digit; omega
    interval_cases (digit w k) <;> simp [codeOpt]
  change (if codeOpt (digit w 0) = none then 1 else 0) +
    (if codeOpt (digit w 1) = none then 1 else 0) +
    (if codeOpt (digit w 2) = none then 1 else 0) +
    (if codeOpt (digit w 3) = none then 1 else 0) = _
  simp only [List.countP_cons, List.countP_nil, hiff]
  cases (digit w 0 == 0) <;> cases (digit w 1 == 0) <;>
  cases (digit w 2 == 0) <;> cases (digit w 3 == 0) <;> simp

lemma mem_cellsOf_iff (dim w : ℕ) :
    w ∈ cellsOf dim ↔
      w < 81 ∧ (Finset.univ.filter fun i : Fin 4 => cellOfWord w i = none).card = dim := by
  simp [cellsOf, noneCount_eq]

lemma nodup_cellsOf (dim : ℕ) : (cellsOf dim).Nodup :=
  List.nodup_range.filter _

lemma cellsOf2_length : (cellsOf 2).length = 24 := rfl

lemma cellsOf1_length : (cellsOf 1).length = 32 := rfl

lemma mem36_cellsOf2 : 36 ∈ cellsOf 2 := by
  rw [mem_cellsOf_iff]
  refine ⟨by omega, ?_⟩
  rw [noneCount_eq]; rfl

def faceWord (f : Face) : ℕ := wordOfCell f.val

lemma faceWord_mem (f : Face) : faceWord f ∈ cellsOf 2 := by
  rw [mem_cellsOf_iff]
  exact ⟨wordOfCell_lt f.val, by simpa [faceWord, cellOfWord_wordOfCell] using f.property⟩

lemma faceWord_injective : Function.Injective faceWord := by
  intro f h heq
  apply Subtype.ext
  rw [← cellOfWord_wordOfCell f.val, ← cellOfWord_wordOfCell h.val]
  exact congrArg cellOfWord heq

def faceOfWord (w : ℕ) (hw : w ∈ cellsOf 2) : Face :=
  ⟨cellOfWord w, ((mem_cellsOf_iff 2 w).mp hw).2⟩

lemma faceWord_faceOfWord (w : ℕ) (hw : w ∈ cellsOf 2) :
    faceWord (faceOfWord w hw) = w :=
  wordOfCell_cellOfWord ((mem_cellsOf_iff 2 w).mp hw).1

lemma faceOfWord_faceWord (f : Face) :
    faceOfWord (faceWord f) (faceWord_mem f) = f := by
  apply faceWord_injective
  exact faceWord_faceOfWord _ _

def faceEquiv : Face ≃ {w : ℕ // w ∈ cellsOf 2} where
  toFun f := ⟨faceWord f, faceWord_mem f⟩
  invFun w := faceOfWord w.1 w.2
  left_inv f := faceOfWord_faceWord f
  right_inv w := Subtype.ext (faceWord_faceOfWord w.1 w.2)

lemma card_face : Fintype.card Face = 24 := by
  have h1 : Fintype.card Face = Fintype.card {w : ℕ // w ∈ (cellsOf 2).toFinset} :=
    Fintype.card_congr (faceEquiv.trans (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm))
  rw [h1, Fintype.card_coe, List.toFinset_card_of_nodup (nodup_cellsOf 2), cellsOf2_length]

def rootFace : Face := faceOfWord 36 mem36_cellsOf2

lemma faceWord_rootFace : faceWord rootFace = 36 :=
  faceWord_faceOfWord 36 mem36_cellsOf2

lemma containsCorner_iff (f : Face) (v : ℕ) :
    containsCorner (faceWord f) v = true ↔ onFace (vtxOfNat v) f := by
  unfold containsCorner onFace vtxOfNat
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  have hcoord : ∀ i : Fin 4,
      (digit (faceWord f) i.val = 0 ∨
        digit (faceWord f) i.val = (if v.testBit i.val = true then 2 else 1)) ↔
      (∀ b : Bool, f.val i = some b → v.testBit i.val = b) := by
    intro i
    rw [faceWord, digit_wordOfCell]
    cases hf : f.val i with
    | none => simp [optCode]
    | some b =>
        cases b <;> cases hv : v.testBit i.val <;> simp [optCode]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ i => by
      fin_cases i
      · exact (hcoord 0).mp h0
      · exact (hcoord 1).mp h1
      · exact (hcoord 2).mp h2
      · exact (hcoord 3).mp h3,
    fun h => ⟨(hcoord 0).mpr (h 0), (hcoord 1).mpr (h 1), (hcoord 2).mpr (h 2), (hcoord 3).mpr (h 3)⟩⟩

lemma containsWord_iff (w e : ℕ) :
    containsWord w e = true ↔
      ∀ i : Fin 4, ∀ b : Bool, cellOfWord w i = some b → cellOfWord e i = some b := by
  unfold containsWord
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  have hc : ∀ i : Fin 4,
      (digit w i.val = 0 ∨ digit w i.val = digit e i.val) ↔
      (∀ b : Bool, cellOfWord w i = some b → cellOfWord e i = some b) := by
    intro i
    dsimp [cellOfWord]
    have dw : digit w i.val < 3 := by unfold digit; omega
    have de : digit e i.val < 3 := by unfold digit; omega
    interval_cases (digit w i.val) <;> interval_cases (digit e i.val) <;> simp [codeOpt]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ i => by
      fin_cases i
      · exact (hc 0).mp h0
      · exact (hc 1).mp h1
      · exact (hc 2).mp h2
      · exact (hc 3).mp h3,
    fun h => ⟨(hc 0).mpr (h 0), (hc 1).mpr (h 1), (hc 2).mpr (h 2), (hc 3).mpr (h 3)⟩⟩

/-- Every face contains exactly 4 vertices, forming a 4-cycle under `cubeAdjacent`. -/
lemma face_free_coords (f : Face) :
    ∃ i j : Fin 4, i < j ∧ f.val i = none ∧ f.val j = none ∧
      ∀ k : Fin 4, k ≠ i → k ≠ j → ∃ b : Bool, f.val k = some b := by
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin 4), s = Finset.univ.filter (fun i => f.val i = none) :=
    ⟨_, rfl⟩
  have hcard : s.card = 2 := hs ▸ f.property
  rw [Finset.card_eq_two] at hcard
  rcases hcard with ⟨a, b, hab, rfl⟩
  have hmem : ∀ k : Fin 4, k ∈ ({a, b} : Finset (Fin 4)) ↔ f.val k = none := by
    intro k; rw [hs]; simp
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨a, b, hlt, (hmem a).mp (by simp), (hmem b).mp (by simp), fun k hka hkb => ?_⟩
    cases hfk : f.val k with
    | none => exfalso; have := (hmem k).mpr hfk; simp [hka, hkb] at this
    | some v => exact ⟨v, rfl⟩
  · refine ⟨b, a, hgt, (hmem b).mp (by simp), (hmem a).mp (by simp), fun k hkb hka => ?_⟩
    cases hfk : f.val k with
    | none => exfalso; have := (hmem k).mpr hfk; simp [hka, hkb] at this
    | some v => exact ⟨v, rfl⟩

def mkFaceVtx (f : Face) (i j : Fin 4) (bi bj : Bool) : Vertex :=
  fun k => if k = i then bi else if k = j then bj else (f.val k).getD false

lemma onFace_mkFaceVtx {f : Face} {i j : Fin 4} (hi : f.val i = none) (hj : f.val j = none)
    (bi bj : Bool) : onFace (mkFaceVtx f i j bi bj) f := by
  intro k b hfk
  have hki : k ≠ i := fun h => by rw [h, hi] at hfk; cases hfk
  have hkj : k ≠ j := fun h => by rw [h, hj] at hfk; cases hfk
  simp [mkFaceVtx, hki, hkj, hfk]

lemma eq_mkFaceVtx_of_onFace {f : Face} {i j : Fin 4}
    (hrest : ∀ k : Fin 4, k ≠ i → k ≠ j → ∃ b, f.val k = some b)
    {v : Vertex} (hv : onFace v f) : v = mkFaceVtx f i j (v i) (v j) := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [mkFaceVtx]
  · by_cases hkj : k = j
    · subst hkj; simp [mkFaceVtx, hki]
    · obtain ⟨b, hb⟩ := hrest k hki hkj
      simp [mkFaceVtx, hki, hkj, hb, hv k b hb]

lemma cubeAdjacent_mkFaceVtx {f : Face} {i j : Fin 4} (hij : i ≠ j)
    (bi₁ bj₁ bi₂ bj₂ : Bool) :
    cubeAdjacent (mkFaceVtx f i j bi₁ bj₁) (mkFaceVtx f i j bi₂ bj₂) ↔
      (bi₁ ≠ bi₂ ∧ bj₁ = bj₂) ∨ (bi₁ = bi₂ ∧ bj₁ ≠ bj₂) := by
  unfold cubeAdjacent
  have hsub : (Finset.univ.filter fun k : Fin 4 =>
      mkFaceVtx f i j bi₁ bj₁ k ≠ mkFaceVtx f i j bi₂ bj₂ k) =
      (if bi₁ ≠ bi₂ then {i} else ∅) ∪ (if bj₁ ≠ bj₂ then {j} else ∅) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_union]
    dsimp only [mkFaceVtx]
    by_cases hki : k = i
    · subst hki
      by_cases h1 : bi₁ = bi₂ <;> by_cases h2 : bj₁ = bj₂ <;> simp [h1, h2, hij]
    · by_cases hkj : k = j
      · subst hkj
        by_cases h1 : bi₁ = bi₂ <;> by_cases h2 : bj₁ = bj₂ <;> simp [h1, h2, hki]
      · by_cases h1 : bi₁ = bi₂ <;> by_cases h2 : bj₁ = bj₂ <;> simp [h1, h2, hki, hkj]
  rw [hsub]
  by_cases h1 : bi₁ = bi₂ <;> by_cases h2 : bj₁ = bj₂
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2, Finset.card_pair hij]

/-- Construct the unique 1-cell word spanned by two `cubeAdjacent` vertices `u, w`. -/
def edgeCellOf (u w : Vertex) : Cell :=
  fun i => if u i = w i then some (u i) else none

lemma edgeWordOf_mem {u w : Vertex} (hadj : cubeAdjacent u w) :
    wordOfCell (edgeCellOf u w) ∈ cellsOf 1 := by
  rw [mem_cellsOf_iff]
  refine ⟨wordOfCell_lt _, ?_⟩
  rw [cellOfWord_wordOfCell]
  unfold cubeAdjacent at hadj
  convert hadj using 2
  ext i; simp [edgeCellOf]

lemma containsWord_edgeCellOf {f : Face} {u w : Vertex} :
    containsWord (faceWord f) (wordOfCell (edgeCellOf u w)) = true ↔
      onFace u f ∧ onFace w f := by
  rw [containsWord_iff]
  simp only [faceWord, cellOfWord_wordOfCell, onFace, edgeCellOf]
  constructor
  · intro h
    refine ⟨fun i b hfi => ?_, fun i b hfi => ?_⟩
    · specialize h i b hfi
      split_ifs at h with heq
      exact Option.some.inj h
    · specialize h i b hfi
      split_ifs at h with heq
      exact heq.symm.trans (Option.some.inj h)
  · rintro ⟨hu, hw⟩ i b hfi
    have h1 := hu i b hfi; have h2 := hw i b hfi
    simp [h1, h2]

lemma edge_unique_none {e : ℕ} (he : e ∈ cellsOf 1) :
    ∃ i₀ : Fin 4, cellOfWord e i₀ = none ∧
      ∀ k : Fin 4, k ≠ i₀ → ∃ b : Bool, cellOfWord e k = some b := by
  obtain ⟨_, hcard⟩ := (mem_cellsOf_iff 1 e).mp he
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
  have hm : ∀ k : Fin 4, k = i₀ ↔ cellOfWord e k = none := fun k => by
    rw [← Finset.mem_singleton, ← hi₀, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ k, h⟩⟩
  refine ⟨i₀, (hm i₀).mp rfl, fun k hk => ?_⟩
  cases hc : cellOfWord e k with
  | none => exact False.elim (hk ((hm k).mpr hc))
  | some b => exact ⟨b, rfl⟩

lemma edge_eq_join {e f h : ℕ} (he : e ∈ cellsOf 1) (hf : f ∈ cellsOf 2) (hh : h ∈ cellsOf 2)
    (hne : f ≠ h) (hfe : containsWord f e = true) (hhe : containsWord h e = true) :
    ∀ k : Fin 4, cellOfWord e k = match cellOfWord f k with | some b => some b | none => cellOfWord h k := by
  obtain ⟨hflt, hfc⟩ := (mem_cellsOf_iff 2 f).mp hf
  obtain ⟨hhlt, _⟩ := (mem_cellsOf_iff 2 h).mp hh
  obtain ⟨_, hec⟩ := (mem_cellsOf_iff 1 e).mp he
  have cf := (containsWord_iff _ _).mp hfe
  have ch := (containsWord_iff _ _).mp hhe
  let join : Fin 4 → Option Bool := fun k =>
    match cellOfWord f k with | some b => some b | none => cellOfWord h k
  have hagree : ∀ k : Fin 4, ∀ b : Bool, join k = some b → cellOfWord e k = some b := by
    intro k b hk; dsimp only [join] at hk
    cases hfk : cellOfWord f k with
    | some bf => rw [hfk] at hk; cases hk; exact cf k b hfk
    | none => rw [hfk] at hk; exact ch k b hk
  have hsub : (Finset.univ.filter fun k : Fin 4 => cellOfWord e k = none) ⊆
      (Finset.univ.filter fun k : Fin 4 => join k = none) := by
    intro k hk; rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    cases hjk : join k with
    | none => rfl
    | some b => rw [hagree k b hjk] at hk; cases hk.2
  have hstrict : (Finset.univ.filter fun k : Fin 4 => join k = none) ⊂
      (Finset.univ.filter fun k : Fin 4 => cellOfWord f k = none) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun k hk => ?_, fun heq => hne ?_⟩
    · rw [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, ?_⟩
      cases hfk : cellOfWord f k with
      | none => rfl
      | some b => dsimp only [join] at hk; rw [hfk] at hk; cases hk.2
    · have hcell : cellOfWord f = cellOfWord h := by
        funext k
        cases hfk : cellOfWord f k with
        | none =>
            have hk : k ∈ Finset.univ.filter (fun j : Fin 4 => join j = none) := by
              rw [heq, Finset.mem_filter]; exact ⟨Finset.mem_univ k, hfk⟩
            rw [Finset.mem_filter] at hk; dsimp only [join] at hk; rw [hfk] at hk; exact hk.2.symm
        | some bf =>
            cases hhk : cellOfWord h k with
            | some bh => exact (cf k bf hfk).symm.trans (ch k bh hhk)
            | none =>
                exfalso
                have hsub2 : (Finset.univ.filter fun j : Fin 4 => cellOfWord f j = none) ⊆
                    (Finset.univ.filter fun j : Fin 4 => cellOfWord h j = none) := by
                  intro j hj
                  have hj' : j ∈ Finset.univ.filter (fun t : Fin 4 => join t = none) := heq ▸ hj
                  rw [Finset.mem_filter] at hj hj' ⊢
                  dsimp only [join] at hj'; rw [hj.2] at hj'; exact ⟨hj.1, hj'.2⟩
                have hss : (Finset.univ.filter fun j : Fin 4 => cellOfWord f j = none) ⊂
                    (Finset.univ.filter fun j : Fin 4 => cellOfWord h j = none) :=
                  Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, fun e2 => by
                    have : k ∈ Finset.univ.filter (fun j : Fin 4 => cellOfWord f j = none) := by
                      rw [e2, Finset.mem_filter]; exact ⟨Finset.mem_univ k, hhk⟩
                    rw [Finset.mem_filter] at this; rw [hfk] at this; cases this.2⟩
                have hc1 := Finset.card_lt_card hss
                obtain ⟨_, hhc⟩ := (mem_cellsOf_iff 2 h).mp hh
                rw [hfc, hhc] at hc1; exact Nat.lt_irrefl 2 hc1
      rw [← wordOfCell_cellOfWord hflt, ← wordOfCell_cellOfWord hhlt, hcell]
  have hlt2 : (Finset.univ.filter fun k : Fin 4 => join k = none).card < 2 :=
    hfc ▸ Finset.card_lt_card hstrict
  have heq_set : (Finset.univ.filter fun k : Fin 4 => cellOfWord e k = none) =
      (Finset.univ.filter fun k : Fin 4 => join k = none) :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [hec]
      cases hc : (Finset.univ.filter fun k : Fin 4 => join k = none).card with
      | zero =>
          have h1 : 1 ≤ (Finset.univ.filter fun k : Fin 4 => join k = none).card :=
            hec ▸ Finset.card_le_card hsub
          rw [hc] at h1; cases h1
      | succ m =>
          rw [hc] at hlt2
          cases m with
          | zero => exact le_rfl
          | succ m' => omega)
  intro k
  change cellOfWord e k = join k
  cases hjk : join k with
  | some b => exact hagree k b hjk
  | none =>
      have : k ∈ Finset.univ.filter (fun j : Fin 4 => cellOfWord e j = none) := by
        rw [heq_set, Finset.mem_filter]; exact ⟨Finset.mem_univ k, hjk⟩
      exact (Finset.mem_filter.mp this).2

lemma edgeTriple_spec {e : ℕ} (he : e ∈ cellsOf 1) :
    ∃ a b c : ℕ, (cellsOf 2).filter (fun f => containsWord f e) = [a, b, c] ∧
      a ∈ cellsOf 2 ∧ b ∈ cellsOf 2 ∧ c ∈ cellsOf 2 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨i₀, hi₀, hsome⟩ := edge_unique_none he
  let mkF : Fin 4 → ℕ := fun j => wordOfCell (fun k => if k = j then none else cellOfWord e k)
  have hmk_mem : ∀ {j : Fin 4}, j ≠ i₀ → mkF j ∈ cellsOf 2 ∧ containsWord (mkF j) e = true := by
    intro j hj
    have hset : (Finset.univ.filter fun k : Fin 4 => (if k = j then none else cellOfWord e k) = none) =
        {j, i₀} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      by_cases hkj : k = j
      · subst hkj; simp
      · by_cases hki : k = i₀
        · subst hki; simp [hkj, hi₀]
        · obtain ⟨b, hb⟩ := hsome k hki; simp [hkj, hki, hb]
    have hm : mkF j ∈ cellsOf 2 := by
      rw [mem_cellsOf_iff]; refine ⟨wordOfCell_lt _, ?_⟩
      rw [cellOfWord_wordOfCell, hset, Finset.card_pair hj]
    have hc : containsWord (mkF j) e = true := by
      rw [containsWord_iff]; intro k b hk
      rw [cellOfWord_wordOfCell] at hk
      by_cases hkj : k = j
      · simp [hkj] at hk
      · simpa [hkj] using hk
    exact ⟨hm, hc⟩
  have hmk_inj : ∀ {j₁ j₂ : Fin 4}, j₁ ≠ i₀ → j₂ ≠ i₀ → mkF j₁ = mkF j₂ → j₁ = j₂ := by
    intro j₁ j₂ h1 _ heq
    have := congrFun (congrArg cellOfWord heq) j₁
    simp only [mkF, cellOfWord_wordOfCell, ↓reduceIte] at this
    by_cases h12 : j₁ = j₂
    · exact h12
    · obtain ⟨b, hb⟩ := hsome j₁ h1; simp [h12, hb] at this
  have hiff : ∀ f : ℕ, f ∈ (cellsOf 2).filter (fun x => containsWord x e) ↔
      ∃ j : Fin 4, j ≠ i₀ ∧ f = mkF j := by
    intro f; rw [List.mem_filter]
    constructor
    · rintro ⟨hf, hfe⟩
      obtain ⟨hflt, hfc⟩ := (mem_cellsOf_iff 2 f).mp hf
      have cf := (containsWord_iff _ _).mp hfe
      have hne_sub : ({i₀} : Finset (Fin 4)) ⊂
          (Finset.univ.filter fun k : Fin 4 => cellOfWord f k = none) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun k hk => ?_, fun heq => ?_⟩
        · rw [Finset.mem_singleton.mp hk, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          cases hfk : cellOfWord f i₀ with
          | none => rfl
          | some b => have := cf i₀ b hfk; rw [hi₀] at this; cases this
        · have := congrArg Finset.card heq; rw [Finset.card_singleton, hfc] at this; cases this
      obtain ⟨j, hjf, hji⟩ := Finset.exists_of_ssubset hne_sub
      rw [Finset.mem_singleton] at hji
      have hset : (Finset.univ.filter fun k : Fin 4 => cellOfWord f k = none) = {j, i₀} :=
        (Finset.eq_of_subset_of_card_le
          (fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | hki
            · exact hjf
            · rw [hki, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              cases hfk : cellOfWord f i₀ with
              | none => rfl
              | some b => have := cf i₀ b hfk; rw [hi₀] at this; cases this)
          (by rw [hfc, Finset.card_pair hji])).symm
      refine ⟨j, hji, ?_⟩
      rw [← wordOfCell_cellOfWord hflt]; congr 1; funext k
      by_cases hkj : k = j
      · subst hkj; simp [(Finset.mem_filter.mp hjf).2]
      · simp only [hkj, ↓reduceIte]
        cases hfk : cellOfWord f k with
        | some b => exact (cf k b hfk).symm
        | none =>
            have : k ∈ ({j, i₀} : Finset (Fin 4)) := by
              rw [← hset, Finset.mem_filter]; exact ⟨Finset.mem_univ k, hfk⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, hkj, false_or] at this
            rw [this, hi₀]
    · rintro ⟨j, hj, rfl⟩; exact hmk_mem hj
  set fs := (cellsOf 2).filter (fun f => containsWord f e)
  have hnd : fs.Nodup := (nodup_cellsOf 2).filter _
  have hfs_card : fs.toFinset.card = 3 := by
    have heq : fs.toFinset = (Finset.univ.erase i₀).image mkF := by
      ext f; simp only [List.mem_toFinset, hiff, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨j, hj, hf⟩ => ⟨j, hj, hf.symm⟩, fun ⟨j, hj, hf⟩ => ⟨j, hj, hf.symm⟩⟩
    rw [heq, Finset.card_image_of_injOn (fun j₁ h1 j₂ h2 =>
      hmk_inj (Finset.mem_erase.mp h1).1 (Finset.mem_erase.mp h2).1),
      Finset.card_erase_of_mem (Finset.mem_univ i₀)]
    rfl
  rw [List.toFinset_card_of_nodup hnd] at hfs_card
  rcases hfl : fs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · rw [hfl] at hfs_card; cases hfs_card
  · rw [hfl] at hfs_card; cases hfs_card
  · rw [hfl] at hfs_card; cases hfs_card
  · rw [hfl] at hnd
    have ma : a ∈ fs := by rw [hfl]; exact List.mem_cons_self
    have mb : b ∈ fs := by rw [hfl]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have mc : c ∈ fs := by rw [hfl]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact ⟨a, b, c, rfl, (List.mem_filter.mp ma).1, (List.mem_filter.mp mb).1,
      (List.mem_filter.mp mc).1, hnd.1.1, hnd.1.2, hnd.2.1⟩
  · rw [hfl] at hfs_card; cases hfs_card

lemma sharedCorners_of_edge {e f h : ℕ} (he : e ∈ cellsOf 1)
    (hf : f ∈ (cellsOf 2).filter (fun x => containsWord x e))
    (hh : h ∈ (cellsOf 2).filter (fun x => containsWord x e)) (hne : f ≠ h) :
    ∃ a b : ℕ,
      (List.range 16).filter (fun v => containsCorner f v && containsCorner h v) = [a, b] ∧
      a < 16 ∧ b < 16 ∧ a ≠ b ∧ cubeStep a b = true ∧
      containsCorner f a = true ∧ containsCorner h a = true ∧
      containsCorner f b = true ∧ containsCorner h b = true := by
  obtain ⟨hf2, hfe⟩ := List.mem_filter.mp hf
  obtain ⟨hh2, hhe⟩ := List.mem_filter.mp hh
  have hjoin := edge_eq_join he hf2 hh2 hne hfe hhe
  obtain ⟨i₀, hi₀, hsome⟩ := edge_unique_none he
  let u₀ : Vertex := fun k => if k = i₀ then false else (cellOfWord e k).getD false
  let u₁ : Vertex := fun k => if k = i₀ then true else (cellOfWord e k).getD false
  have hcc_iff : ∀ v : ℕ, v < 16 →
      ((containsCorner f v && containsCorner h v) = true ↔ v = natOfVtx u₀ ∨ v = natOfVtx u₁) := by
    intro v hv
    have hck : ∀ {w : ℕ}, w ∈ cellsOf 2 →
        (containsCorner w v = true ↔ ∀ k b, cellOfWord w k = some b → vtxOfNat v k = b) := by
      intro w hw
      have h1 := containsCorner_iff (faceOfWord w hw) v
      rw [faceWord_faceOfWord] at h1
      exact h1
    rw [Bool.and_eq_true, hck hf2, hck hh2]
    constructor
    · rintro ⟨cf, ch⟩
      have hag : ∀ k : Fin 4, k ≠ i₀ → vtxOfNat v k = (cellOfWord e k).getD false := by
        intro k hk; obtain ⟨b, hb⟩ := hsome k hk; rw [hb, Option.getD_some]
        have hj := (hjoin k).symm.trans hb
        cases hfk : cellOfWord f k with
        | some bf => rw [hfk] at hj; cases hj; exact cf k b hfk
        | none => rw [hfk] at hj; exact ch k b hj
      cases hvi : vtxOfNat v i₀
      · left; rw [← natOfVtx_vtxOfNat hv]; congr 1; funext k
        by_cases hk : k = i₀
        · subst hk; simp [u₀, hvi]
        · simp [u₀, hk, hag k hk]
      · right; rw [← natOfVtx_vtxOfNat hv]; congr 1; funext k
        by_cases hk : k = i₀
        · subst hk; simp [u₁, hvi]
        · simp [u₁, hk, hag k hk]
    · have cf := (containsWord_iff _ _).mp hfe; have ch := (containsWord_iff _ _).mp hhe
      have hok : ∀ u : Vertex, (∀ k, k ≠ i₀ → u k = (cellOfWord e k).getD false) →
          (∀ k b, cellOfWord f k = some b → u k = b) ∧ (∀ k b, cellOfWord h k = some b → u k = b) := by
        intro u hu
        refine ⟨fun k b hk => ?_, fun k b hk => ?_⟩
        · have hek := cf k b hk
          have hki : k ≠ i₀ := fun he => by rw [he, hi₀] at hek; cases hek
          rw [hu k hki, hek]; rfl
        · have hek := ch k b hk
          have hki : k ≠ i₀ := fun he => by rw [he, hi₀] at hek; cases hek
          rw [hu k hki, hek]; rfl
      rintro (rfl | rfl) <;> rw [vtxOfNat_natOfVtx]
      · exact hok u₀ (fun k hk => by simp [u₀, hk])
      · exact hok u₁ (fun k hk => by simp [u₁, hk])
  have hu_adj : cubeAdjacent u₀ u₁ := by
    unfold cubeAdjacent
    have hset : (Finset.univ.filter fun k : Fin 4 => u₀ k ≠ u₁ k) = {i₀} := by
      ext k; by_cases hk : k = i₀ <;> simp [u₀, u₁, hk]
    rw [hset, Finset.card_singleton]
  have hne01 : natOfVtx u₀ ≠ natOfVtx u₁ := fun heq => by
    have := congrFun (show u₀ = u₁ by rw [← vtxOfNat_natOfVtx u₀, ← vtxOfNat_natOfVtx u₁, heq]) i₀
    simp [u₀, u₁] at this
  set vs := (List.range 16).filter (fun v => containsCorner f v && containsCorner h v)
  have hnd : vs.Nodup := List.nodup_range.filter _
  have hmem_vs : ∀ v : ℕ, v ∈ vs ↔ v = natOfVtx u₀ ∨ v = natOfVtx u₁ := fun v => by
    simp only [vs, List.mem_filter, List.mem_range]
    exact ⟨fun ⟨hv, hc⟩ => (hcc_iff v hv).mp hc,
           fun h => by
             have hv : v < 16 := by rcases h with rfl | rfl <;> exact natOfVtx_lt _
             exact ⟨hv, (hcc_iff v hv).mpr h⟩⟩
  have hlen : vs.length = 2 := by
    rw [← List.toFinset_card_of_nodup hnd]
    have : vs.toFinset = {natOfVtx u₀, natOfVtx u₁} := by
      ext v; simp [List.mem_toFinset, hmem_vs]
    rw [this, Finset.card_pair hne01]
  rcases hvl : vs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · rw [hvl] at hlen; cases hlen
  · rw [hvl] at hlen; cases hlen
  · rw [hvl] at hnd
    have ma : a ∈ vs := by rw [hvl]; exact List.mem_cons_self
    have mb : b ∈ vs := by rw [hvl]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hab : a ≠ b := (List.nodup_cons.mp hnd).1 ∘ fun h => List.mem_singleton.mpr h
    obtain ⟨ha16, hac⟩ := List.mem_filter.mp ma
    obtain ⟨hb16, hbc⟩ := List.mem_filter.mp mb
    rw [List.mem_range] at ha16 hb16
    rw [Bool.and_eq_true] at hac hbc
    have hstep : cubeStep a b = true := by
      rw [cubeStep_iff]
      rcases (hmem_vs a).mp ma with rfl | rfl <;> rcases (hmem_vs b).mp mb with rfl | rfl
      · exact absurd rfl hab
      · simp only [vtxOfNat_natOfVtx]; exact hu_adj
      · simp only [vtxOfNat_natOfVtx]; exact cubeAdjacent_symm hu_adj
      · exact absurd rfl hab
    exact ⟨a, b, rfl, ha16, hb16, hab, hstep, hac.1, hac.2, hbc.1, hbc.2⟩
  · rw [hvl] at hlen; cases hlen

lemma unique_edge_of_shared {f h : Face} (hne : f ≠ h) {e₁ e₂ : ℕ}
    (he₁ : e₁ ∈ cellsOf 1) (he₂ : e₂ ∈ cellsOf 1)
    (hf₁ : containsWord (faceWord f) e₁ = true) (hh₁ : containsWord (faceWord h) e₁ = true)
    (hf₂ : containsWord (faceWord f) e₂ = true) (hh₂ : containsWord (faceWord h) e₂ = true) :
    e₁ = e₂ := by
  have hwne : faceWord f ≠ faceWord h := fun he => hne (faceWord_injective he)
  have j1 := edge_eq_join he₁ (faceWord_mem f) (faceWord_mem h) hwne hf₁ hh₁
  have j2 := edge_eq_join he₂ (faceWord_mem f) (faceWord_mem h) hwne hf₂ hh₂
  have hcell : cellOfWord e₁ = cellOfWord e₂ := funext fun k => (j1 k).trans (j2 k).symm
  rw [← wordOfCell_cellOfWord ((mem_cellsOf_iff 1 e₁).mp he₁).1,
      ← wordOfCell_cellOfWord ((mem_cellsOf_iff 1 e₂).mp he₂).1, hcell]

lemma shared_symm {f h : Face} {v w : Vertex} (hs : shared f h v w) :
    shared h f v w :=
  ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2, hs.2.1, hs.2.2.1⟩

lemma shared_corners_eq {f h : Face} (hne : f ≠ h) {u w : Vertex} (hs : shared f h u w) :
    ∃ a b : ℕ,
      (List.range 16).filter (fun v =>
        containsCorner (faceWord f) v && containsCorner (faceWord h) v) = [a, b] ∧
      a < 16 ∧ b < 16 ∧ a ≠ b ∧
      ((a = natOfVtx u ∧ b = natOfVtx w) ∨ (a = natOfVtx w ∧ b = natOfVtx u)) := by
  let e := wordOfCell (edgeCellOf u w)
  have he : e ∈ cellsOf 1 := edgeWordOf_mem hs.1
  have hfe : containsWord (faceWord f) e = true :=
    containsWord_edgeCellOf.mpr ⟨hs.2.1, hs.2.2.1⟩
  have hhe : containsWord (faceWord h) e = true :=
    containsWord_edgeCellOf.mpr ⟨hs.2.2.2.1, hs.2.2.2.2⟩
  obtain ⟨a, b, hlist, ha, hb, hab, _, _, _, _, _⟩ :=
    sharedCorners_of_edge he
      (List.mem_filter.mpr ⟨faceWord_mem f, hfe⟩)
      (List.mem_filter.mpr ⟨faceWord_mem h, hhe⟩)
      (fun heq => hne (faceWord_injective heq))
  have hmu : natOfVtx u ∈ [a, b] := by
    rw [← hlist, List.mem_filter, List.mem_range, Bool.and_eq_true]
    refine ⟨natOfVtx_lt u, ?_, ?_⟩
    · rw [containsCorner_iff, vtxOfNat_natOfVtx]; exact hs.2.1
    · rw [containsCorner_iff, vtxOfNat_natOfVtx]; exact hs.2.2.2.1
  have hmw : natOfVtx w ∈ [a, b] := by
    rw [← hlist, List.mem_filter, List.mem_range, Bool.and_eq_true]
    refine ⟨natOfVtx_lt w, ?_, ?_⟩
    · rw [containsCorner_iff, vtxOfNat_natOfVtx]; exact hs.2.2.1
    · rw [containsCorner_iff, vtxOfNat_natOfVtx]; exact hs.2.2.2.2
  have huw : natOfVtx u ≠ natOfVtx w := fun heq =>
    cubeAdjacent_irrefl u (by
      have : u = w := by rw [← vtxOfNat_natOfVtx u, ← vtxOfNat_natOfVtx w, heq]
      exact this ▸ hs.1)
  refine ⟨a, b, hlist, ha, hb, hab, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmu hmw
  rcases hmu with rfl | rfl <;> rcases hmw with h1 | h1
  · exact absurd h1.symm huw
  · exact Or.inl ⟨rfl, h1.symm⟩
  · exact Or.inr ⟨h1.symm, rfl⟩
  · exact absurd h1.symm huw

/-! ### Section 2: Unit squares in `ℤ × ℤ`, automatic `allowed`, and `attach` rigidity -/

def twiceC (p : Point) : Point := (2 * p.1 + 1, 2 * p.2 + 1)

def origOf (tc : Point) : Point := ((tc.1 - 1) / 2, (tc.2 - 1) / 2)

lemma origOf_twiceC (p : Point) : origOf (twiceC p) = p := by
  ext <;> dsimp [origOf, twiceC] <;> omega

lemma twiceC_injective : Function.Injective twiceC := by
  intro p q h
  have := congrArg origOf h
  rwa [origOf_twiceC, origOf_twiceC] at this

lemma abs_add_abs_eq_one (a b : ℤ) :
    |a| + |b| = 1 ↔ (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]; omega
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]; omega
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]; omega
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]; omega

lemma neighbors_iff (p q : Point) :
    neighbors p q ↔
      (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
      (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1) := by
  unfold neighbors; rw [abs_add_abs_eq_one]; omega

lemma neighbors_symm {p q : Point} (h : neighbors p q) : neighbors q p := by
  unfold neighbors at h ⊢
  rwa [← neg_sub p.1 q.1, abs_neg, ← neg_sub p.2 q.2, abs_neg]

lemma neighbors_add_right (p q o : Point) : neighbors (p + o) (q + o) ↔ neighbors p q := by
  unfold neighbors
  simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

lemma neighbors_sub_right (p q o : Point) : neighbors (p - o) (q - o) ↔ neighbors p q := by
  unfold neighbors
  simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right]

lemma neighbors_irrefl (p : Point) : ¬ neighbors p p := by
  simp [neighbors]

lemma bit01_add_eq {a b p : ℤ} (ha : a = p ∨ a = p + 1) (hb : b = p ∨ b = p + 1) (h : b = a + 1) :
    a = p ∧ b = p + 1 := by
  rcases ha with rfl | rfl
  · exact ⟨rfl, h⟩
  · rcases hb with hb | hb <;> omega

lemma square_edge_dir {p u v : Point}
    (hu : u ∈ square p) (hv : v ∈ square p) (huv : neighbors u v) :
    let d : Point := u + v - twiceC p
    (d = (-1, 0) ∧ u.1 = p.1 ∧ v.1 = p.1 ∧
      ((u.2 = p.2 ∧ v.2 = p.2 + 1) ∨ (u.2 = p.2 + 1 ∧ v.2 = p.2))) ∨
    (d = (1, 0) ∧ u.1 = p.1 + 1 ∧ v.1 = p.1 + 1 ∧
      ((u.2 = p.2 ∧ v.2 = p.2 + 1) ∨ (u.2 = p.2 + 1 ∧ v.2 = p.2))) ∨
    (d = (0, -1) ∧ u.2 = p.2 ∧ v.2 = p.2 ∧
      ((u.1 = p.1 ∧ v.1 = p.1 + 1) ∨ (u.1 = p.1 + 1 ∧ v.1 = p.1))) ∨
    (d = (0, 1) ∧ u.2 = p.2 + 1 ∧ v.2 = p.2 + 1 ∧
      ((u.1 = p.1 ∧ v.1 = p.1 + 1) ∨ (u.1 = p.1 + 1 ∧ v.1 = p.1))) := by
  rcases hu with ⟨ux, uy⟩; rcases hv with ⟨vx, vy⟩
  have mkD : ∀ {dx dy : ℤ}, u.1 + v.1 - (2 * p.1 + 1) = dx → u.2 + v.2 - (2 * p.2 + 1) = dy →
      u + v - twiceC p = (dx, dy) := fun e1 e2 => Prod.ext e1 e2
  rcases (neighbors_iff u v).mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨ax, bx⟩ := bit01_add_eq ux vx h1
    rcases uy with ay | ay
    · exact Or.inr (Or.inr (Or.inl ⟨mkD (by omega) (by omega), ay, h2.trans ay, Or.inl ⟨ax, bx⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨mkD (by omega) (by omega), ay, h2.trans ay, Or.inl ⟨ax, bx⟩⟩))
  · obtain ⟨bx, ax⟩ := bit01_add_eq vx ux (by omega)
    rcases uy with ay | ay
    · exact Or.inr (Or.inr (Or.inl ⟨mkD (by omega) (by omega), ay, h2.trans ay, Or.inr ⟨ax, bx⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨mkD (by omega) (by omega), ay, h2.trans ay, Or.inr ⟨ax, bx⟩⟩))
  · obtain ⟨ay, by_⟩ := bit01_add_eq uy vy h2
    rcases ux with ax | ax
    · exact Or.inl ⟨mkD (by omega) (by omega), ax, h1.trans ax, Or.inl ⟨ay, by_⟩⟩
    · exact Or.inr (Or.inl ⟨mkD (by omega) (by omega), ax, h1.trans ax, Or.inl ⟨ay, by_⟩⟩)
  · obtain ⟨by_, ay⟩ := bit01_add_eq vy uy (by omega)
    rcases ux with ax | ax
    · exact Or.inl ⟨mkD (by omega) (by omega), ax, h1.trans ax, Or.inr ⟨ay, by_⟩⟩
    · exact Or.inr (Or.inl ⟨mkD (by omega) (by omega), ax, h1.trans ax, Or.inr ⟨ay, by_⟩⟩)

lemma square_set_eq (p : Point) :
    square p = {(p.1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2), (p.1 + 1, p.2 + 1)} := by
  ext ⟨x, y⟩
  change ((x = p.1 ∨ x = p.1 + 1) ∧ (y = p.2 ∨ y = p.2 + 1)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inl rfl⟩
    · exact ⟨Or.inr rfl, Or.inr rfl⟩

lemma neighbors_unit_right (a : Point) {d : Point}
    (hd : d = (-1, 0) ∨ d = (1, 0) ∨ d = (0, -1) ∨ d = (0, 1)) :
    neighbors a (a + d) := by
  unfold neighbors
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp only [Prod.fst_add, Prod.snd_add, add_zero, sub_self, abs_zero, zero_add, add_zero,
      sub_add_cancel_left] <;> rfl

lemma not_neighbors_diag (a : Point) {d e : Point}
    (hd : d = (-1, 0) ∨ d = (1, 0)) (he : e = (0, -1) ∨ e = (0, 1)) :
    ¬ neighbors a (a + d + e) := by
  unfold neighbors
  rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;>
    (simp only [Prod.fst_add, Prod.snd_add, add_zero]
     have h1 : a.1 - (a.1 + -1) = 1 := by omega
     have h1' : a.1 - (a.1 + 1) = -1 := by omega
     have h2 : a.2 - (a.2 + -1) = 1 := by omega
     have h2' : a.2 - (a.2 + 1) = -1 := by omega
     try rw [h1]
     try rw [h1']
     try rw [h2]
     try rw [h2']
     intro hc; cases hc)

/-- Constructive consequence of `square_shared_edge`: reflecting `p₁` across edge `{u, v}` produces
a valid neighboring unit square. -/
lemma square_reflect {p₁ u v : Point}
    (hu₁ : u ∈ square p₁) (hv₁ : v ∈ square p₁) (huv : neighbors u v) :
    let d : Point := u + v - twiceC p₁
    let p₂ : Point := (p₁.1 + d.1, p₁.2 + d.2)
    twiceC p₂ = twiceC p₁ + d + d ∧
      neighbors p₁ p₂ ∧
      u ∈ square p₂ ∧ v ∈ square p₂ ∧ u + d ∈ square p₂ ∧ v + d ∈ square p₂ ∧
      neighbors u (u + d) ∧ neighbors v (v + d) ∧ neighbors (u + d) (v + d) ∧
      ¬ neighbors u (v + d) ∧ ¬ neighbors v (u + d) ∧
      u ≠ v ∧ u ≠ u + d ∧ u ≠ v + d ∧ v ≠ u + d ∧ v ≠ v + d ∧ u + d ≠ v + d ∧
      square p₂ = {u, v, u + d, v + d} := by
  have hdir := square_edge_dir hu₁ hv₁ huv
  dsimp only at hdir ⊢
  set d : Point := u + v - twiceC p₁
  have htc : twiceC (p₁.1 + d.1, p₁.2 + d.2) = twiceC p₁ + d + d :=
    Prod.ext (by show 2 * (p₁.1 + d.1) + 1 = 2 * p₁.1 + 1 + d.1 + d.1; omega)
             (by show 2 * (p₁.2 + d.2) + 1 = 2 * p₁.2 + 1 + d.2 + d.2; omega)
  have hd4 : d = (-1, 0) ∨ d = (1, 0) ∨ d = (0, -1) ∨ d = (0, 1) := by
    rcases hdir with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hp2 : (p₁.1 + d.1, p₁.2 + d.2) = p₁ + d := rfl
  have hnu := neighbors_unit_right u hd4
  have hnv := neighbors_unit_right v hd4
  have hnuv : neighbors (u + d) (v + d) := (neighbors_add_right u v d).mpr huv
  have ne_of_nb : ∀ {a b : Point}, neighbors a b → a ≠ b :=
    fun h he => neighbors_irrefl _ (he ▸ h)
  have hset_all :
      u ∈ square (p₁ + d) ∧ v ∈ square (p₁ + d) ∧
      u + d ∈ square (p₁ + d) ∧ v + d ∈ square (p₁ + d) ∧
      ¬ neighbors u (v + d) ∧ ¬ neighbors v (u + d) ∧
      u ≠ v + d ∧ v ≠ u + d ∧
      square (p₁ + d) = {u, v, u + d, v + d} := by
    have h4 : ∀ {a b c e : Point} {s : Set Point},
        s = {a, b, c, e} → a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ e ∈ s := by
      rintro a b c e _ rfl
      exact ⟨by simp, by simp, by simp, by simp⟩
    have perm1 : ∀ a b c e : Point, ({c, e, a, b} : Set Point) = {a, b, c, e} := fun a b c e => by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); exact Or.inl h; exact Or.inr (Or.inl h),
             fun h => by rcases h with h|h|h|h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)); exact Or.inl h; exact Or.inr (Or.inl h)⟩
    have perm2 : ∀ a b c e : Point, ({b, a, e, c} : Set Point) = {a, b, c, e} := fun a b c e => by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)),
             fun h => by rcases h with h|h|h|h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h))⟩
    have perm3 : ∀ a b c e : Point, ({a, c, b, e} : Set Point) = {a, b, c, e} := fun a b c e => by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)),
             fun h => by rcases h with h|h|h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))⟩
    have diag_ok : ∀ (a : Point) (dx dy : Point),
        (dx = (-1, 0) ∨ dx = (1, 0)) → (dy = (0, -1) ∨ dy = (0, 1)) →
        ¬ neighbors a (a + dx + dy) ∧ a ≠ a + dx + dy := by
      intro a dx dy hdx hdy
      refine ⟨not_neighbors_diag a hdx hdy, fun h => ?_⟩
      have := congrArg Prod.fst h
      rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl <;> (dsimp at this; omega)
    have finish : ∀ (hsq : square (p₁ + d) = {u, v, u + d, v + d})
        (hn1 : ¬ neighbors u (v + d) ∧ u ≠ v + d) (hn2 : ¬ neighbors v (u + d) ∧ v ≠ u + d),
        u ∈ square (p₁ + d) ∧ v ∈ square (p₁ + d) ∧
        u + d ∈ square (p₁ + d) ∧ v + d ∈ square (p₁ + d) ∧
        ¬ neighbors u (v + d) ∧ ¬ neighbors v (u + d) ∧
        u ≠ v + d ∧ v ≠ u + d ∧ square (p₁ + d) = {u, v, u + d, v + d} := fun hsq hn1 hn2 =>
      let ⟨m1, m2, m3, m4⟩ := h4 hsq
      ⟨m1, m2, m3, m4, hn1.1, hn2.1, hn1.2, hn2.2, hsq⟩
    have eq_pt : ∀ {q : Point} {x y : ℤ}, q.1 = x → q.2 = y → q = (x, y) :=
      fun hx hy => Prod.ext hx hy
    have hV : ∀ (hd : d = (-1, 0) ∨ d = (1, 0)) (x : ℤ)
        (hux : u.1 = x) (hvx : v.1 = x)
        (hy : (u.2 = p₁.2 ∧ v.2 = p₁.2 + 1) ∨ (u.2 = p₁.2 + 1 ∧ v.2 = p₁.2)),
        ¬ neighbors u (v + d) ∧ u ≠ v + d ∧ ¬ neighbors v (u + d) ∧ v ≠ u + d := by
      intro hd x hux hvx hy
      rcases hy with ⟨uy, vy⟩ | ⟨uy, vy⟩
      · have ev : v + d = u + d + (0, 1) := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have eu : u + d = v + d + (0, -1) := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have d1 := diag_ok u d (0, 1) hd (Or.inr rfl)
        have d2 := diag_ok v d (0, -1) hd (Or.inl rfl)
        rw [← ev] at d1; rw [← eu] at d2; exact ⟨d1.1, d1.2, d2.1, d2.2⟩
      · have ev : v + d = u + d + (0, -1) := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have eu : u + d = v + d + (0, 1) := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have d1 := diag_ok u d (0, -1) hd (Or.inl rfl)
        have d2 := diag_ok v d (0, 1) hd (Or.inr rfl)
        rw [← ev] at d1; rw [← eu] at d2; exact ⟨d1.1, d1.2, d2.1, d2.2⟩
    have hH : ∀ (hd : d = (0, -1) ∨ d = (0, 1)) (y : ℤ)
        (huy : u.2 = y) (hvy : v.2 = y)
        (hx : (u.1 = p₁.1 ∧ v.1 = p₁.1 + 1) ∨ (u.1 = p₁.1 + 1 ∧ v.1 = p₁.1)),
        ¬ neighbors u (v + d) ∧ u ≠ v + d ∧ ¬ neighbors v (u + d) ∧ v ≠ u + d := by
      intro hd y huy hvy hx
      rcases hx with ⟨ux, vx⟩ | ⟨ux, vx⟩
      · have ev : v + d = u + (1, 0) + d := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have eu : u + d = v + (-1, 0) + d := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have d1 := diag_ok u (1, 0) d (Or.inr rfl) hd
        have d2 := diag_ok v (-1, 0) d (Or.inl rfl) hd
        rw [← ev] at d1; rw [← eu] at d2; exact ⟨d1.1, d1.2, d2.1, d2.2⟩
      · have ev : v + d = u + (-1, 0) + d := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have eu : u + d = v + (1, 0) + d := Prod.ext (by dsimp; omega) (by dsimp; omega)
        have d1 := diag_ok u (-1, 0) d (Or.inl rfl) hd
        have d2 := diag_ok v (1, 0) d (Or.inr rfl) hd
        rw [← ev] at d1; rw [← eu] at d2; exact ⟨d1.1, d1.2, d2.1, d2.2⟩
    have add0R : ∀ (x y dx : ℤ), (x, y) + (dx, (0 : ℤ)) = (x + dx, y) :=
      fun x y dx => Prod.ext rfl (add_zero y)
    have add0L : ∀ (x y dy : ℤ), (x, y) + ((0 : ℤ), dy) = (x, y + dy) :=
      fun x y dy => Prod.ext (add_zero x) rfl
    rcases hdir with ⟨hd, ux, vx, hy⟩ | ⟨hd, ux, vx, hy⟩ | ⟨hd, uy, vy, hx⟩ | ⟨hd, uy, vy, hx⟩
    · obtain ⟨n1, e1, n2, e2⟩ := hV (Or.inl hd) p₁.1 ux vx hy
      refine finish ?_ ⟨n1, e1⟩ ⟨n2, e2⟩
      rw [square_set_eq (p₁ + d), hd]
      have s1 : (p₁ + (-1, 0)).1 + 1 = p₁.1 := by show p₁.1 + -1 + 1 = p₁.1; omega
      have s2 : (p₁ + (-1, 0)).2 = p₁.2 := add_zero p₁.2
      have s0 : (p₁ + (-1, 0)).1 = p₁.1 + -1 := rfl
      rw [s1, s2, s0]
      rcases hy with ⟨uy, vy⟩ | ⟨uy, vy⟩
      · rw [eq_pt ux uy, eq_pt vx vy, add0R, add0R]; exact (perm1 _ _ _ _).symm
      · rw [eq_pt ux uy, eq_pt vx vy, add0R, add0R]; exact ((perm1 _ _ _ _).trans (perm2 _ _ _ _)).symm
    · obtain ⟨n1, e1, n2, e2⟩ := hV (Or.inr hd) (p₁.1 + 1) ux vx hy
      refine finish ?_ ⟨n1, e1⟩ ⟨n2, e2⟩
      rw [square_set_eq (p₁ + d), hd]
      have s0 : (p₁ + (1, 0)).1 = p₁.1 + 1 := rfl
      have s2 : (p₁ + (1, 0)).2 = p₁.2 := add_zero p₁.2
      rw [s0, s2]
      rcases hy with ⟨uy, vy⟩ | ⟨uy, vy⟩
      · rw [eq_pt ux uy, eq_pt vx vy, add0R, add0R]
      · rw [eq_pt ux uy, eq_pt vx vy, add0R, add0R]; exact (perm2 _ _ _ _).symm
    · obtain ⟨n1, e1, n2, e2⟩ := hH (Or.inl hd) p₁.2 uy vy hx
      refine finish ?_ ⟨n1, e1⟩ ⟨n2, e2⟩
      rw [square_set_eq (p₁ + d), hd]
      have s0 : (p₁ + (0, -1)).1 = p₁.1 := add_zero p₁.1
      have s1 : (p₁ + (0, -1)).2 + 1 = p₁.2 := by show p₁.2 + -1 + 1 = p₁.2; omega
      have s2 : (p₁ + (0, -1)).2 = p₁.2 + -1 := rfl
      rw [s0, s1, s2]
      rcases hx with ⟨ux, vx⟩ | ⟨ux, vx⟩
      · rw [eq_pt ux uy, eq_pt vx vy, add0L, add0L]; exact (perm3 _ _ _ _).trans (perm1 _ _ _ _).symm
      · rw [eq_pt ux uy, eq_pt vx vy, add0L, add0L]
        exact (perm3 _ _ _ _).trans ((perm1 _ _ _ _).symm.trans (perm2 _ _ _ _).symm)
    · obtain ⟨n1, e1, n2, e2⟩ := hH (Or.inr hd) (p₁.2 + 1) uy vy hx
      refine finish ?_ ⟨n1, e1⟩ ⟨n2, e2⟩
      rw [square_set_eq (p₁ + d), hd]
      have s0 : (p₁ + (0, 1)).1 = p₁.1 := add_zero p₁.1
      have s2 : (p₁ + (0, 1)).2 = p₁.2 + 1 := rfl
      rw [s0, s2]
      rcases hx with ⟨ux, vx⟩ | ⟨ux, vx⟩
      · rw [eq_pt ux uy, eq_pt vx vy, add0L, add0L]; exact perm3 _ _ _ _
      · rw [eq_pt ux uy, eq_pt vx vy, add0L, add0L]; exact (perm3 _ _ _ _).trans (perm2 _ _ _ _).symm
  rw [hp2] at htc ⊢
  exact ⟨htc, neighbors_unit_right p₁ hd4, hset_all.1, hset_all.2.1, hset_all.2.2.1,
    hset_all.2.2.2.1, hnu, hnv, hnuv, hset_all.2.2.2.2.1, hset_all.2.2.2.2.2.1,
    ne_of_nb huv, ne_of_nb hnu, hset_all.2.2.2.2.2.2.1, hset_all.2.2.2.2.2.2.2.1,
    ne_of_nb hnv, ne_of_nb hnuv, hset_all.2.2.2.2.2.2.2.2⟩

/-- Two distinct unit squares sharing an edge `{u, v}` determine the second square uniquely. -/
lemma square_shared_edge {p₁ p₂ u v : Point}
    (hu₁ : u ∈ square p₁) (hv₁ : v ∈ square p₁)
    (hu₂ : u ∈ square p₂) (hv₂ : v ∈ square p₂)
    (huv : neighbors u v) (hne : p₁ ≠ p₂) :
    let d : Point := u + v - twiceC p₁
    twiceC p₂ = twiceC p₁ + d + d ∧
      neighbors p₁ p₂ ∧
      u + d ∈ square p₂ ∧ v + d ∈ square p₂ ∧
      neighbors u (u + d) ∧ neighbors v (v + d) ∧
      ¬ neighbors u (v + d) ∧ ¬ neighbors v (u + d) ∧
      square p₂ = {u, v, u + d, v + d} := by
  have hp2_eq : p₂ = p₁ + (u + v - twiceC p₁) := by
    have same_bit : ∀ {a p q : ℤ}, (a = p ∨ a = p + 1) → (a = q ∨ a = q + 1) →
        ((a = p ∧ (q = p ∨ q = p - 1)) ∨ (a = p + 1 ∧ (q = p ∨ q = p + 1))) := by
      rintro a p q (rfl | rfl) (h | h)
      · exact Or.inl ⟨rfl, Or.inl h.symm⟩
      · exact Or.inl ⟨rfl, Or.inr (by omega)⟩
      · exact Or.inr ⟨rfl, Or.inr h.symm⟩
      · exact Or.inr ⟨rfl, Or.inl (by omega)⟩
    have two_bits : ∀ {a b p q : ℤ}, ((a = p ∧ b = p + 1) ∨ (a = p + 1 ∧ b = p)) →
        (a = q ∨ a = q + 1) → (b = q ∨ b = q + 1) → q = p := by
      rintro a b p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (h1 | h1) (h2 | h2) <;> omega
    rcases square_edge_dir hu₁ hv₁ huv with
      ⟨hd, ux, vx, hy⟩ | ⟨hd, ux, vx, hy⟩ | ⟨hd, uy, vy, hx⟩ | ⟨hd, uy, vy, hx⟩
    · have ey : p₂.2 = p₁.2 := two_bits hy hu₂.2 hv₂.2
      rw [hd]; rcases hu₂.1 with h | h
      · exact False.elim (hne (Prod.ext (h.symm.trans ux).symm ey.symm))
      · exact Prod.ext (by show p₂.1 = p₁.1 + -1; omega) (by show p₂.2 = p₁.2 + 0; omega)
    · have ey : p₂.2 = p₁.2 := two_bits hy hu₂.2 hv₂.2
      rw [hd]; rcases hu₂.1 with h | h
      · exact Prod.ext (by show p₂.1 = p₁.1 + 1; omega) (by show p₂.2 = p₁.2 + 0; omega)
      · exact False.elim (hne (Prod.ext (by omega) ey.symm))
    · have ex : p₂.1 = p₁.1 := two_bits hx hu₂.1 hv₂.1
      rw [hd]; rcases hu₂.2 with h | h
      · exact False.elim (hne (Prod.ext ex.symm (h.symm.trans uy).symm))
      · exact Prod.ext (by show p₂.1 = p₁.1 + 0; omega) (by show p₂.2 = p₁.2 + -1; omega)
    · have ex : p₂.1 = p₁.1 := two_bits hx hu₂.1 hv₂.1
      rw [hd]; rcases hu₂.2 with h | h
      · exact Prod.ext (by show p₂.1 = p₁.1 + 0; omega) (by show p₂.2 = p₁.2 + 1; omega)
      · exact False.elim (hne (Prod.ext ex.symm (by omega)))
  have hr := square_reflect hu₁ hv₁ huv
  dsimp only at hr ⊢
  rw [hp2_eq]
  exact ⟨hr.1, hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Every realized spanning tree is automatically `allowed`: no original tesseract edge can be
used by two distinct hinges without two distinct faces occupying the same grid square! -/
lemma realizesWith_allowed {g : SimpleGraph Face} {bonds : Bonds}
    (hr : realizesWith g bonds) : allowed g := by
  rcases hr with ⟨pos, corner, htree, hinj, hbij, hadj_c, hhinge, _⟩
  refine ⟨htree, ?_, ?_⟩
  · intro f h hfh
    obtain ⟨_, v, w, hvw, hvf, hvh, hwf, hwh, _, _⟩ := hhinge f h hfh
    exact ⟨v, w, hvw, hvf, hwf, hvh, hwh⟩
  · intro f h a b v w hfh hab hsfh hsab
    have hne_fh : f ≠ h := g.ne_of_adj hfh
    have hne_ab : a ≠ b := g.ne_of_adj hab
    -- All four of `f, h, a, b` lie in the 3-element `edgeTriple` of `edgeCellOf v w`!
    let e := wordOfCell (edgeCellOf v w)
    have he : e ∈ cellsOf 1 := edgeWordOf_mem hsfh.1
    obtain ⟨x, y, z, htr, _, _, _, _, _, _⟩ := edgeTriple_spec he
    have mem3 : ∀ q : Face, onFace v q → onFace w q → faceWord q ∈ [x, y, z] := by
      intro q hvq hwq
      rw [← htr, List.mem_filter]
      exact ⟨faceWord_mem q, containsWord_edgeCellOf.mpr ⟨hvq, hwq⟩⟩
    have mf := mem3 f hsfh.2.1 hsfh.2.2.1
    have mh := mem3 h hsfh.2.2.2.1 hsfh.2.2.2.2
    have ma := mem3 a hsab.2.1 hsab.2.2.1
    have mb := mem3 b hsab.2.2.2.1 hsab.2.2.2.2
    -- If two hinges `{p, q₁}` and `{p, q₂}` share `{v, w}` and are both in `g`, then `q₁ = q₂`!
    have same_nb : ∀ {p q₁ q₂ : Face}, g.Adj p q₁ → g.Adj p q₂ →
        shared p q₁ v w → shared p q₂ v w → q₁ = q₂ := by
      intro p q₁ q₂ hp1 hp2 hs1 hs2
      have hshare : ∀ {q : Face}, g.Adj p q → shared p q v w →
          corner p v = corner q v ∧ corner p w = corner q w := by
        intro q hpq hspq
        obtain ⟨_, v', w', hvw', hv'p, hv'q, hw'p, hw'q, hcv', hcw'⟩ := hhinge p q hpq
        have hs' : shared p q v' w' := ⟨hvw', hv'p, hw'p, hv'q, hw'q⟩
        have hpne : p ≠ q := g.ne_of_adj hpq
        obtain ⟨c₁, c₂, hl1, _, _, _, hpair1⟩ := shared_corners_eq hpne hspq
        obtain ⟨c₁', c₂', hl2, _, _, _, hpair2⟩ := shared_corners_eq hpne hs'
        have hcc : c₁ = c₁' ∧ c₂ = c₂' := by
          have := hl1.symm.trans hl2; simp at this; exact this
        rcases hcc with ⟨rfl, rfl⟩
        have heq_v : ∀ {s t : Vertex}, natOfVtx s = natOfVtx t → s = t := by
          intro s t h; rw [← vtxOfNat_natOfVtx s, ← vtxOfNat_natOfVtx t, h]
        rcases hpair1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases hpair2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · rw [heq_v (h1a.symm.trans h2a), heq_v (h1b.symm.trans h2b)]; exact ⟨hcv', hcw'⟩
        · rw [heq_v (h1a.symm.trans h2a), heq_v (h1b.symm.trans h2b)]; exact ⟨hcw', hcv'⟩
        · rw [heq_v (h1b.symm.trans h2b), heq_v (h1a.symm.trans h2a)]; exact ⟨hcw', hcv'⟩
        · rw [heq_v (h1a.symm.trans h2a), heq_v (h1b.symm.trans h2b)]; exact ⟨hcv', hcw'⟩
      obtain ⟨h1v, h1w⟩ := hshare hp1 hs1
      obtain ⟨h2v, h2w⟩ := hshare hp2 hs2
      have hnb : neighbors (corner p v) (corner p w) :=
        (hadj_c p v w hs1.2.1 hs1.2.2.1).mp hs1.1
      have t1 := (square_shared_edge
        ((hbij p).mapsTo hs1.2.1) ((hbij p).mapsTo hs1.2.2.1)
        (h1v.symm ▸ (hbij q₁).mapsTo hs1.2.2.2.1) (h1w.symm ▸ (hbij q₁).mapsTo hs1.2.2.2.2)
        hnb (fun he => g.ne_of_adj hp1 (hinj he))).1
      have t2 := (square_shared_edge
        ((hbij p).mapsTo hs2.2.1) ((hbij p).mapsTo hs2.2.2.1)
        (h2v.symm ▸ (hbij q₂).mapsTo hs2.2.2.2.1) (h2w.symm ▸ (hbij q₂).mapsTo hs2.2.2.2.2)
        hnb (fun he => g.ne_of_adj hp2 (hinj he))).1
      exact hinj (twiceC_injective (t1.trans t2.symm))
    -- Pigeonhole on `{f, h}, {a, b} ⊆ {x, y, z}`: they must share an element!
    have hoverlap : f = a ∨ f = b ∨ h = a ∨ h = b := by
      by_contra hno
      push Not at hno
      have wne : ∀ {p q : Face}, p ≠ q → faceWord p ≠ faceWord q :=
        fun h he => h (faceWord_injective he)
      have nfh := wne hne_fh; have nab := wne hne_ab
      have nfa := wne hno.1; have nfb := wne hno.2.1
      have nha := wne hno.2.2.1; have nhb := wne hno.2.2.2
      let S : Finset ℕ := {faceWord f, faceWord h, faceWord a, faceWord b}
      have hS4 : S.card = 4 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem (by simp [nfh, nfa, nfb]),
            Finset.card_insert_of_notMem (by simp [nha, nhb]),
            Finset.card_pair nab]
      have hsub : S ⊆ ([x, y, z] : List ℕ).toFinset := by
        intro t ht; simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
        rw [List.mem_toFinset]
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      have hle : S.card ≤ 3 :=
        le_trans (Finset.card_le_card hsub) (List.toFinset_card_le [x, y, z])
      omega
    rcases hoverlap with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, same_nb hfh hab hsfh hsab⟩
    · exact Or.inr ⟨rfl, same_nb hfh (g.adj_symm hab) hsfh (shared_symm hsab)⟩
    · exact Or.inr ⟨same_nb (g.adj_symm hfh) hab (shared_symm hsfh) hsab, rfl⟩
    · exact Or.inl ⟨same_nb (g.adj_symm hfh) (g.adj_symm hab) (shared_symm hsfh) (shared_symm hsab), rfl⟩

/-- A `Placed` value is geometrically valid if its face is in `cellsOf 2`, its `twiceCenter` is
`twiceC o` for an origin `o`, and `corner ∘ natOfVtx` maps the 4 corners of the face bijectively
and adjacency-preservingly to `square o`. -/
def ValidPlaced (p : Placed) : Prop :=
  ∃ (f : Face) (o : Point),
    p.face = faceWord f ∧
    p.twiceCenter = twiceC o ∧
    Set.BijOn (fun u => p.corner (natOfVtx u)) {u | onFace u f} (square o) ∧
    ∀ u w, onFace u f → onFace w f →
      (cubeAdjacent u w ↔ neighbors (p.corner (natOfVtx u)) (p.corner (natOfVtx w)))

lemma validPlaced_rootSquare : ValidPlaced rootSquare := by
  refine ⟨rootFace, (0, 0), faceWord_rootFace.symm, rfl, ?_, ?_⟩
  · have hon : ∀ u : Vertex, onFace u rootFace ↔ u 2 = false ∧ u 3 = false := by
      intro u
      refine ⟨fun h => ⟨h 2 false rfl, h 3 false rfl⟩, fun ⟨h2, h3⟩ i b hfi => ?_⟩
      fin_cases i
      · cases hfi
      · cases hfi
      · cases hfi; exact h2
      · cases hfi; exact h3
    refine ⟨?_, ?_, ?_⟩
    · intro u _
      dsimp [rootSquare, square]
      cases (natOfVtx u).testBit 0 <;> cases (natOfVtx u).testBit 1 <;> simp
    · intro u hu w hw heq
      change onFace u rootFace at hu; change onFace w rootFace at hw; rw [hon] at hu hw
      dsimp [rootSquare] at heq
      have hbit : ∀ i : Fin 4, (natOfVtx u).testBit i.val = u i :=
        fun i => congrFun (vtxOfNat_natOfVtx u) i
      have hbitw : ∀ i : Fin 4, (natOfVtx w).testBit i.val = w i :=
        fun i => congrFun (vtxOfNat_natOfVtx w) i
      rw [Prod.ext_iff] at heq; dsimp at heq
      have h0 : u 0 = w 0 := by
        rw [← hbit 0, ← hbitw 0]
        have hq1 := heq.1; cases hbu : (natOfVtx u).testBit 0 <;> cases hbw : (natOfVtx w).testBit 0 <;> simp_all
      have h1 : u 1 = w 1 := by
        rw [← hbit 1, ← hbitw 1]
        have hq2 := heq.2; cases hbu : (natOfVtx u).testBit 1 <;> cases hbw : (natOfVtx w).testBit 1 <;> simp_all
      funext i; fin_cases i
      · exact h0
      · exact h1
      · exact hu.1.trans hw.1.symm
      · exact hu.2.trans hw.2.symm
    · intro q hq
      simp only [square, Set.mem_ofPred] at hq
      let u : Vertex := fun i =>
        if i = 0 then (q.1 == 1) else if i = 1 then (q.2 == 1) else false
      refine ⟨u, (hon u).mpr ⟨rfl, rfl⟩, ?_⟩
      have h0 : (natOfVtx u).testBit 0 = u 0 := congrFun (vtxOfNat_natOfVtx u) 0
      have h1 : (natOfVtx u).testBit 1 = u 1 := congrFun (vtxOfNat_natOfVtx u) 1
      dsimp [rootSquare]; rw [h0, h1]; dsimp [u]
      rcases hq with ⟨h1' | h1', h2' | h2'⟩ <;> (ext <;> dsimp <;> simp_all)
  · intro u w hu hw
    have hon : ∀ z : Vertex, onFace z rootFace → z 2 = false ∧ z 3 = false := by
      intro z hz
      have h2 : rootFace.val 2 = some false := rfl
      have h3 : rootFace.val 3 = some false := rfl
      exact ⟨hz 2 false h2, hz 3 false h3⟩
    obtain ⟨u2, u3⟩ := hon u hu; obtain ⟨w2, w3⟩ := hon w hw
    have hu0 : (natOfVtx u).testBit 0 = u 0 := congrFun (vtxOfNat_natOfVtx u) 0
    have hu1 : (natOfVtx u).testBit 1 = u 1 := congrFun (vtxOfNat_natOfVtx u) 1
    have hw0 : (natOfVtx w).testBit 0 = w 0 := congrFun (vtxOfNat_natOfVtx w) 0
    have hw1 : (natOfVtx w).testBit 1 = w 1 := congrFun (vtxOfNat_natOfVtx w) 1
    dsimp [rootSquare, neighbors]; rw [hu0, hu1, hw0, hw1]
    unfold cubeAdjacent; rw [fin4_filter_card]
    simp only [u2, u3, w2, w3]
    cases u 0 <;> cases u 1 <;> cases w 0 <;> cases w 1 <;> simp

/-- Remaining two corners of a face `h` containing a cube-adjacent pair `{ua, ub}`. -/
lemma face_other_corners {h : Face} {ua ub : Vertex}
    (hab : cubeAdjacent ua ub) (ha : onFace ua h) (hb : onFace ub h) :
    ∃ uc ud : Vertex,
      onFace uc h ∧ onFace ud h ∧
      cubeAdjacent ua uc ∧ cubeAdjacent ub ud ∧ cubeAdjacent uc ud ∧
      ¬ cubeAdjacent ua ud ∧ ¬ cubeAdjacent ub uc ∧
      ua ≠ ub ∧ ua ≠ uc ∧ ua ≠ ud ∧ ub ≠ uc ∧ ub ≠ ud ∧ uc ≠ ud ∧
      ∀ z : Vertex, onFace z h → z = ua ∨ z = ub ∨ z = uc ∨ z = ud := by
  obtain ⟨i, j, hij, hi, hj, hrest⟩ := face_free_coords h
  have hne : i ≠ j := ne_of_lt hij
  have hua := eq_mkFaceVtx_of_onFace hrest ha
  have hub := eq_mkFaceVtx_of_onFace hrest hb
  have hadj : (ua i ≠ ub i ∧ ua j = ub j) ∨ (ua i = ub i ∧ ua j ≠ ub j) := by
    have h' : cubeAdjacent (mkFaceVtx h i j (ua i) (ua j)) (mkFaceVtx h i j (ub i) (ub j)) := by
      rwa [← hua, ← hub]
    exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mp h'
  have bool_ne : ∀ {x y : Bool}, x ≠ y → y = !x := by intro x y h; cases x <;> cases y <;> first | rfl | exact absurd rfl h
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · let uc := mkFaceVtx h i j (ua i) (!ua j)
    let ud := mkFaceVtx h i j (ub i) (!ub j)
    have hbi := bool_ne h1
    refine ⟨uc, ud, onFace_mkFaceVtx hi hj _ _, onFace_mkFaceVtx hi hj _ _, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hua]; exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mpr (Or.inr ⟨rfl, by simp⟩)
    · rw [hub]; exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mpr (Or.inr ⟨rfl, by simp⟩)
    · exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mpr (Or.inl ⟨h1, by simp [h2]⟩)
    · rw [hua]; simp [ud, cubeAdjacent_mkFaceVtx hne, h1, ← h2]
    · rw [hub]; simp [uc, cubeAdjacent_mkFaceVtx hne, Ne.symm h1, h2]
    · intro he; exact cubeAdjacent_irrefl ua (he ▸ hab)
    · intro he; have := congrFun he j; simp [uc, mkFaceVtx, hne.symm] at this
    · intro he; have := congrFun he j; simp [ud, mkFaceVtx, hne.symm, ← h2] at this
    · intro he; have := congrFun he j; simp [uc, mkFaceVtx, hne.symm, h2] at this
    · intro he; have := congrFun he j; simp [ud, mkFaceVtx, hne.symm] at this
    · intro he; have := congrFun he i; simp [uc, ud, mkFaceVtx, h1] at this
    · intro z hz
      have hze := eq_mkFaceVtx_of_onFace hrest hz
      rw [hze, hua, hub]; dsimp [uc, ud]; rw [hbi, ← h2]
      cases ua i <;> cases ua j <;> cases z i <;> cases z j <;> simp
  · let uc := mkFaceVtx h i j (!ua i) (ua j)
    let ud := mkFaceVtx h i j (!ub i) (ub j)
    have hbj := bool_ne h2
    refine ⟨uc, ud, onFace_mkFaceVtx hi hj _ _, onFace_mkFaceVtx hi hj _ _, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hua]; exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mpr (Or.inl ⟨by simp, rfl⟩)
    · rw [hub]; exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mpr (Or.inl ⟨by simp, rfl⟩)
    · exact (cubeAdjacent_mkFaceVtx hne _ _ _ _).mpr (Or.inr ⟨by simp [h1], h2⟩)
    · rw [hua]; simp [ud, cubeAdjacent_mkFaceVtx hne, ← h1, h2]
    · rw [hub]; simp [uc, cubeAdjacent_mkFaceVtx hne, h1, Ne.symm h2]
    · intro he; exact cubeAdjacent_irrefl ua (he ▸ hab)
    · intro he; have := congrFun he i; simp [uc, mkFaceVtx] at this
    · intro he; have := congrFun he i; simp [ud, mkFaceVtx, ← h1] at this
    · intro he; have := congrFun he i; simp [uc, mkFaceVtx, h1] at this
    · intro he; have := congrFun he i; simp [ud, mkFaceVtx] at this
    · intro he; have := congrFun he j; simp [uc, ud, mkFaceVtx, hne.symm, h2] at this
    · intro z hz
      have hze := eq_mkFaceVtx_of_onFace hrest hz
      rw [hze, hua, hub]; dsimp [uc, ud]; rw [hbj, ← h1]
      cases ua i <;> cases ua j <;> cases z i <;> cases z j <;> simp

/-- Soundness of `attach`: attaching an adjacent face `h` to a `ValidPlaced` face `p` always
succeeds and yields a `ValidPlaced` neighboring square agreeing on both shared corners. -/
lemma attach_sound {p : Placed} (hp : ValidPlaced p) {e : ℕ} (he : e ∈ cellsOf 1)
    (hpf : p.face ∈ (cellsOf 2).filter (fun x => containsWord x e))
    {hw : ℕ} (hhw : hw ∈ (cellsOf 2).filter (fun x => containsWord x e)) (hne : p.face ≠ hw) :
    ∃ q : Placed, attach p hw = some q ∧ q.face = hw ∧ ValidPlaced q ∧
      neighbors (origOf p.twiceCenter) (origOf q.twiceCenter) ∧
      ∃ ua ub : Vertex,
        shared (faceOfWord p.face (List.mem_filter.mp hpf).1)
               (faceOfWord hw (List.mem_filter.mp hhw).1) ua ub ∧
        p.corner (natOfVtx ua) = q.corner (natOfVtx ua) ∧
        p.corner (natOfVtx ub) = q.corner (natOfVtx ub) := by
  rcases hp with ⟨f, o, hpf_eq, hptc, hbij, hadj⟩
  have hf_eq : faceOfWord p.face (List.mem_filter.mp hpf).1 = f := by
    apply faceWord_injective; rw [faceWord_faceOfWord, hpf_eq]
  let h : Face := faceOfWord hw (List.mem_filter.mp hhw).1
  have hhw_eq : faceWord h = hw := faceWord_faceOfWord hw (List.mem_filter.mp hhw).1
  obtain ⟨a, b, hlist, ha, hb, hab, hstep, hcfa, hcha, hcfb, hchb⟩ :=
    sharedCorners_of_edge he hpf hhw hne
  let ua := vtxOfNat a; let ub := vtxOfNat b
  have hna : natOfVtx ua = a := natOfVtx_vtxOfNat ha
  have hnb : natOfVtx ub = b := natOfVtx_vtxOfNat hb
  have huaf : onFace ua f := (containsCorner_iff f a).mp (hpf_eq ▸ hcfa)
  have hubf : onFace ub f := (containsCorner_iff f b).mp (hpf_eq ▸ hcfb)
  have huah : onFace ua h := (containsCorner_iff h a).mp (hhw_eq ▸ hcha)
  have hubh : onFace ub h := (containsCorner_iff h b).mp (hhw_eq ▸ hchb)
  have hadj_ab : cubeAdjacent ua ub := (cubeStep_iff a b).mp hstep
  have hu_sq : p.corner a ∈ square o := hna ▸ hbij.mapsTo huaf
  have hv_sq : p.corner b ∈ square o := hnb ▸ hbij.mapsTo hubf
  have huv_nb : neighbors (p.corner a) (p.corner b) := by
    have := (hadj ua ub huaf hubf).mp hadj_ab; rwa [hna, hnb] at this
  have hrefl := square_reflect hu_sq hv_sq huv_nb
  dsimp only at hrefl
  rcases hrefl with ⟨htc₂, hnb_o, hu₂, hv₂, hud₂, hvd₂, hnu_ud, hnv_vd, hnud_vd,
    hnnu_vd, hnnv_ud, pne1, pne2, pne3, pne4, pne5, pne6, hsq₂⟩
  set d : Point := p.corner a + p.corner b - twiceC o
  set o₂ : Point := (o.1 + d.1, o.2 + d.2)
  obtain ⟨uc, ud, huch, hudh, hac, hbd, hcd, hnad, hnbc,
    vne1, vne2, vne3, vne4, vne5, vne6, hall4⟩ := face_other_corners hadj_ab huah hubh
  -- Unfold `attach p hw` using `hlist`:
  have hatt : ∃ q : Placed, attach p hw = some q ∧ q.face = hw ∧
      q.twiceCenter = twiceC o₂ ∧
      q.corner = (fun w =>
        if w == a then p.corner a else if w == b then p.corner b else
        if cubeStep w a then p.corner a + d else p.corner b + d) := by
    unfold attach
    simp only [hlist, hptc]
    exact ⟨_, rfl, rfl, htc₂.symm, rfl⟩
  rcases hatt with ⟨q, hq, hqf, hqtc, hqc⟩
  have hqa : q.corner (natOfVtx ua) = p.corner a := by simp [hqc, hna]
  have hqb : q.corner (natOfVtx ub) = p.corner b := by simp [hqc, hnb, hab.symm]
  have hqc_v : q.corner (natOfVtx uc) = p.corner a + d := by
    have n1 : natOfVtx uc ≠ a := fun e => vne2 (by rw [← vtxOfNat_natOfVtx uc, e])
    have n2 : natOfVtx uc ≠ b := fun e => vne4 (by rw [← vtxOfNat_natOfVtx uc, e])
    have hs : cubeStep (natOfVtx uc) a = true := by
      rw [cubeStep_iff, vtxOfNat_natOfVtx]; exact cubeAdjacent_symm hac
    simp [hqc, n1, n2, hs]
  have hqd_v : q.corner (natOfVtx ud) = p.corner b + d := by
    have n1 : natOfVtx ud ≠ a := fun e => vne3 (by rw [← vtxOfNat_natOfVtx ud, e])
    have n2 : natOfVtx ud ≠ b := fun e => vne5 (by rw [← vtxOfNat_natOfVtx ud, e])
    have hs : cubeStep (natOfVtx ud) a = false := by
      apply Bool.eq_false_iff.mpr; intro hc
      rw [cubeStep_iff, vtxOfNat_natOfVtx] at hc
      exact hnad (cubeAdjacent_symm hc)
    simp [hqc, n1, n2, hs]
  refine ⟨q, hq, hqf, ⟨h, o₂, hqf.trans hhw_eq.symm, hqtc, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro z hz
      change q.corner (natOfVtx z) ∈ square o₂
      rcases hall4 z hz with rfl | rfl | rfl | rfl
      · rwa [hqa]
      · rwa [hqb]
      · rwa [hqc_v]
      · rwa [hqd_v]
    · intro z₁ hz₁ z₂ hz₂ heq
      rcases hall4 z₁ hz₁ with rfl | rfl | rfl | rfl <;>
      rcases hall4 z₂ hz₂ with rfl | rfl | rfl | rfl <;>
      simp only [hqa, hqb, hqc_v, hqd_v] at heq <;>
      first | rfl | exact absurd heq pne1 | exact absurd heq pne1.symm
            | exact absurd heq pne2 | exact absurd heq pne2.symm
            | exact absurd heq pne3 | exact absurd heq pne3.symm
            | exact absurd heq pne4 | exact absurd heq pne4.symm
            | exact absurd heq pne5 | exact absurd heq pne5.symm
            | exact absurd heq pne6 | exact absurd heq pne6.symm
    · intro pt hpt
      rw [hsq₂] at hpt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpt
      rcases hpt with rfl | rfl | rfl | rfl
      · exact ⟨ua, huah, hqa⟩
      · exact ⟨ub, hubh, hqb⟩
      · exact ⟨uc, huch, hqc_v⟩
      · exact ⟨ud, hudh, hqd_v⟩
  · intro z₁ z₂ hz₁ hz₂
    rcases hall4 z₁ hz₁ with rfl | rfl | rfl | rfl <;>
    rcases hall4 z₂ hz₂ with rfl | rfl | rfl | rfl <;>
    simp only [hqa, hqb, hqc_v, hqd_v, cubeAdjacent_irrefl, neighbors_irrefl]
    · exact ⟨fun _ => huv_nb, fun _ => hadj_ab⟩
    · exact ⟨fun _ => hnu_ud, fun _ => hac⟩
    · exact ⟨fun h => absurd h hnad, fun h => absurd h hnnu_vd⟩
    · exact ⟨fun _ => neighbors_symm huv_nb, fun _ => cubeAdjacent_symm hadj_ab⟩
    · exact ⟨fun h => absurd h hnbc, fun h => absurd h hnnv_ud⟩
    · exact ⟨fun _ => hnv_vd, fun _ => hbd⟩
    · exact ⟨fun _ => neighbors_symm hnu_ud, fun _ => cubeAdjacent_symm hac⟩
    · exact ⟨fun h => absurd (cubeAdjacent_symm h) hnbc, fun h => absurd (neighbors_symm h) hnnv_ud⟩
    · exact ⟨fun _ => hnud_vd, fun _ => hcd⟩
    · exact ⟨fun h => absurd (cubeAdjacent_symm h) hnad, fun h => absurd (neighbors_symm h) hnnu_vd⟩
    · exact ⟨fun _ => neighbors_symm hnv_vd, fun _ => cubeAdjacent_symm hbd⟩
    · exact ⟨fun _ => neighbors_symm hnud_vd, fun _ => cubeAdjacent_symm hcd⟩
  · rwa [hptc, hqtc, origOf_twiceC, origOf_twiceC]
  · refine ⟨ua, ub, ?_, by rw [hqa, hna], by rw [hqb, hnb]⟩
    rw [hf_eq]; exact ⟨hadj_ab, huaf, hubf, huah, hubh⟩

/-- Completeness of `attach`: in any realizing `(pos, corner)`, attaching along an edge of `g`
reproduces the exact `twiceC (pos h)` and corner positions of `h`. -/
lemma attach_complete {pos : Face → Point} {corner : Face → Vertex → Point}
    (hinj : Function.Injective pos)
    (hbij : ∀ f, Set.BijOn (corner f) {v | onFace v f} (square (pos f)))
    (hadj : ∀ f v w, onFace v f → onFace w f →
      (cubeAdjacent v w ↔ neighbors (corner f v) (corner f w)))
    {f h : Face} (hfne : f ≠ h) {u w : Vertex} (hsh : shared f h u w)
    (hcu : corner f u = corner h u) (hcw : corner f w = corner h w)
    {p : Placed} (hpf : p.face = faceWord f) (hptc : p.twiceCenter = twiceC (pos f))
    (hpc : ∀ z, onFace z f → p.corner (natOfVtx z) = corner f z) :
    ∃ q : Placed, attach p (faceWord h) = some q ∧
      q.face = faceWord h ∧ q.twiceCenter = twiceC (pos h) ∧
      ∀ z, onFace z h → q.corner (natOfVtx z) = corner h z := by
  obtain ⟨a, b, hlist, ha, hb, hab, hpair⟩ := shared_corners_eq hfne hsh
  -- WLOG `ua = vtxOfNat a`, `ub = vtxOfNat b`:
  let ua := vtxOfNat a; let ub := vtxOfNat b
  have hna : natOfVtx ua = a := natOfVtx_vtxOfNat ha
  have hnb : natOfVtx ub = b := natOfVtx_vtxOfNat hb
  have hdata : shared f h ua ub ∧ corner f ua = corner h ua ∧ corner f ub = corner h ub := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [ua, ub, vtxOfNat_natOfVtx]; exact ⟨hsh, hcu, hcw⟩
    · simp only [ua, ub, vtxOfNat_natOfVtx]
      exact ⟨⟨cubeAdjacent_symm hsh.1, hsh.2.2.1, hsh.2.1, hsh.2.2.2.2, hsh.2.2.2.1⟩, hcw, hcu⟩
  rcases hdata with ⟨hsh', hcua, hcub⟩
  have hpa : p.corner a = corner f ua := by rw [← hna, hpc ua hsh'.2.1]
  have hpb : p.corner b = corner f ub := by rw [← hnb, hpc ub hsh'.2.2.1]
  have hnb_ab : neighbors (corner f ua) (corner f ub) :=
    (hadj f ua ub hsh'.2.1 hsh'.2.2.1).mp hsh'.1
  have hse := square_shared_edge
    ((hbij f).mapsTo hsh'.2.1) ((hbij f).mapsTo hsh'.2.2.1)
    (hcua.symm ▸ (hbij h).mapsTo hsh'.2.2.2.1) (hcub.symm ▸ (hbij h).mapsTo hsh'.2.2.2.2)
    hnb_ab (fun he => hfne (hinj he))
  dsimp only at hse
  rcases hse with ⟨htc₂, _, _, _, _, _, hnnu_vd, hnnv_ud, hsq₂⟩
  set d : Point := corner f ua + corner f ub - twiceC (pos f)
  unfold attach
  rw [hpf, hlist]
  refine ⟨_, rfl, rfl, by dsimp; rw [hpa, hpb, hptc, htc₂], ?_⟩
  obtain ⟨uc, ud, huch, hudh, hac, hbd, _, hnad, _,
    _, vne2, vne3, vne4, vne5, _, hall4⟩ :=
    face_other_corners hsh'.1 hsh'.2.2.2.1 hsh'.2.2.2.2
  have hcuc : corner h uc = corner f ua + d := by
    have hm := (hbij h).mapsTo huch
    rw [hsq₂] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with he | he | he | he
    · exfalso; exact vne2 ((hbij h).injOn hsh'.2.2.2.1 huch (hcua.symm.trans he.symm))
    · exfalso; exact vne4 ((hbij h).injOn hsh'.2.2.2.2 huch (hcub.symm.trans he.symm))
    · exact he
    · exfalso
      have hnb' := (hadj h ua uc hsh'.2.2.2.1 huch).mp hac
      rw [← hcua, he] at hnb'; exact hnnu_vd hnb'
  have hcud : corner h ud = corner f ub + d := by
    have hm := (hbij h).mapsTo hudh
    rw [hsq₂] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with he | he | he | he
    · exfalso; exact vne3 ((hbij h).injOn hsh'.2.2.2.1 hudh (hcua.symm.trans he.symm))
    · exfalso; exact vne5 ((hbij h).injOn hsh'.2.2.2.2 hudh (hcub.symm.trans he.symm))
    · exfalso
      have hnb' := (hadj h ub ud hsh'.2.2.2.2 hudh).mp hbd
      rw [← hcub, he] at hnb'; exact hnnv_ud hnb'
    · exact he
  intro z hz
  dsimp only
  rw [hpa, hpb, hptc]
  rcases hall4 z hz with rfl | rfl | rfl | rfl
  · simp [hna, hcua]
  · simp [hnb, hab.symm, hcub]
  · have n1 : natOfVtx z ≠ a := fun e => vne2 (by rw [← vtxOfNat_natOfVtx z, e])
    have n2 : natOfVtx z ≠ b := fun e => vne4 (by rw [← vtxOfNat_natOfVtx z, e])
    have hs : cubeStep (natOfVtx z) a = true := by
      rw [cubeStep_iff, vtxOfNat_natOfVtx]; exact cubeAdjacent_symm hac
    simp [n1, n2, hs, hcuc, d]
  · have n1 : natOfVtx z ≠ a := fun e => vne3 (by rw [← vtxOfNat_natOfVtx z, e])
    have n2 : natOfVtx z ≠ b := fun e => vne5 (by rw [← vtxOfNat_natOfVtx z, e])
    have hs : cubeStep (natOfVtx z) a = false := by
      apply Bool.eq_false_iff.mpr; intro hc
      rw [cubeStep_iff, vtxOfNat_natOfVtx] at hc
      exact hnad (cubeAdjacent_symm hc)
    simp [n1, n2, hs, hcud, d]

/-! ### Section 3: Grid isometries of `ℤ × ℤ`, `turn`, and `canonical ↔ congruent` -/

lemma turn_def (i : ℕ) (p : Point) :
    turn i p =
      let q := if i % 2 = 0 then p else (p.2, p.1)
      (if i.testBit 1 then -q.1 else q.1, if i.testBit 2 then -q.2 else q.2) := by
  unfold turn
  by_cases hs : i % 2 = 0 <;> simp [hs]

lemma turn_add {i : ℕ} (_ : i < 8) (p q : Point) :
    turn i (p + q) = turn i p + turn i q := by
  simp only [turn_def]
  by_cases hs : i % 2 = 0 <;> cases i.testBit 1 <;> cases i.testBit 2 <;>
    (ext <;> simp [hs] <;> omega)

lemma turn_sub {i : ℕ} (_ : i < 8) (p q : Point) :
    turn i (p - q) = turn i p - turn i q := by
  simp only [turn_def]
  by_cases hs : i % 2 = 0 <;> cases i.testBit 1 <;> cases i.testBit 2 <;>
    (ext <;> simp [hs] <;> omega)

lemma turn_neighbors {i : ℕ} (_ : i < 8) (p q : Point) :
    neighbors (turn i p) (turn i q) ↔ neighbors p q := by
  unfold neighbors
  rw [turn_def i p, turn_def i q]
  have hneg : ∀ a b : ℤ, |-a - -b| = |a - b| := fun a b => by
    rw [show -a - -b = -(a - b) by omega, abs_neg]
  by_cases hs : i % 2 = 0 <;> cases i.testBit 1 <;> cases i.testBit 2 <;>
    simp only [hs, ↓reduceIte, Bool.false_eq_true, hneg, add_comm]

def compTurn (i j : ℕ) : ℕ :=
  let s := (i + j) % 2
  let flipX := if i % 2 = 0 then j.testBit 1 else j.testBit 2
  let flipY := if i % 2 = 0 then j.testBit 2 else j.testBit 1
  s + (if xor (i.testBit 1) flipX then 2 else 0) + (if xor (i.testBit 2) flipY then 4 else 0)

lemma nat_testBit_eq (k m : ℕ) : k.testBit m = (k / 2 ^ m % 2 != 0) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]

lemma turn_comp {i j : ℕ} (_ : i < 8) (_ : j < 8) :
    ∃ k < 8, ∀ p : Point, turn i (turn j p) = turn k p := by
  refine ⟨compTurn i j, ?_, fun p => ?_⟩
  · dsimp only [compTurn]
    have hs : (i + j) % 2 < 2 := Nat.mod_lt _ (by omega)
    split_ifs <;> omega
  · let s := (i + j) % 2
    let b1 := xor (i.testBit 1) (if i % 2 = 0 then j.testBit 1 else j.testBit 2)
    let b2 := xor (i.testBit 2) (if i % 2 = 0 then j.testBit 2 else j.testBit 1)
    let k := s + (if b1 then 2 else 0) + (if b2 then 4 else 0)
    have hks : (k % 2 = 0) ↔ ((i % 2 = 0) ↔ (j % 2 = 0)) := by
      have hkmod : k % 2 = s := by
        show (s + (if b1 = true then 2 else 0) + (if b2 = true then 4 else 0)) % 2 = s
        split_ifs <;> omega
      rw [hkmod]; show (i + j) % 2 = 0 ↔ _; omega
    have hk1 : k.testBit 1 = b1 := by
      have hs2 : s < 2 := Nat.mod_lt _ (by omega)
      have hdiv : k / 2 % 2 = if b1 = true then 1 else 0 := by
        show (s + (if b1 = true then 2 else 0) + (if b2 = true then 4 else 0)) / 2 % 2 = _
        split_ifs <;> omega
      rw [nat_testBit_eq, pow_one, hdiv]
      cases hb1 : b1 <;> simp
    have hk2 : k.testBit 2 = b2 := by
      have hs2 : s < 2 := Nat.mod_lt _ (by omega)
      have hdiv : k / 4 % 2 = if b2 = true then 1 else 0 := by
        show (s + (if b1 = true then 2 else 0) + (if b2 = true then 4 else 0)) / 4 % 2 = _
        split_ifs <;> omega
      rw [nat_testBit_eq, show 2 ^ 2 = 4 from rfl, hdiv]
      cases hb2 : b2 <;> simp
    change turn i (turn j p) = turn k p
    rw [turn_def i, turn_def k, hk1, hk2]
    dsimp only [b1, b2]
    have hneg : ∀ (a b : Bool) (z : ℤ),
        (if a = true then -(if b = true then -z else z) else if b = true then -z else z) =
        (if (xor a b) = true then -z else z) := by
      intro a b z; cases a <;> cases b <;> simp
    by_cases hi0 : i % 2 = 0 <;> by_cases hj0 : j % 2 = 0
    · have hk0 : k % 2 = 0 := hks.mpr (by simp [hi0, hj0])
      simp [turn_def, hi0, hj0, hk0, hneg]
    · have hk0 : ¬ k % 2 = 0 := fun h => by have := hks.mp h; simp [hi0, hj0] at this
      simp [turn_def, hi0, hj0, hk0, hneg]
    · have hk0 : ¬ k % 2 = 0 := fun h => by have := hks.mp h; simp [hi0, hj0] at this
      simp [turn_def, hi0, hj0, hk0, hneg]
    · have hk0 : k % 2 = 0 := hks.mpr (by simp [hi0, hj0])
      simp [turn_def, hi0, hj0, hk0, hneg]

def invTurn (i : ℕ) : ℕ :=
  if i = 3 then 5 else if i = 5 then 3 else i

lemma invTurn_lt {i : ℕ} (hi : i < 8) : invTurn i < 8 := by
  unfold invTurn; split_ifs <;> omega

lemma turn_zero_pt (i : ℕ) : turn i (0, 0) = (0, 0) := by
  rw [turn_def]
  by_cases hs : i % 2 = 0 <;> cases i.testBit 1 <;> cases i.testBit 2 <;> simp [hs]

lemma lt8_cases {i : ℕ} (hi : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  omega

lemma turn_invTurn {i : ℕ} (hi : i < 8) (p : Point) :
    turn (invTurn i) (turn i p) = p := by
  have nn : ∀ z : ℤ, - -z = z := neg_neg
  rcases lt8_cases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact Prod.ext (nn p.1) rfl
  · exact Prod.ext rfl (nn p.2)
  · exact Prod.ext rfl (nn p.2)
  · exact Prod.ext (nn p.1) rfl
  · exact Prod.ext (nn p.1) (nn p.2)
  · exact Prod.ext (nn p.1) (nn p.2)

lemma invTurn_turn {i : ℕ} (hi : i < 8) (p : Point) :
    turn i (turn (invTurn i) p) = p := by
  have nn : ∀ z : ℤ, - -z = z := neg_neg
  rcases lt8_cases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact Prod.ext (nn p.1) rfl
  · exact Prod.ext (nn p.1) rfl
  · exact Prod.ext rfl (nn p.2)
  · exact Prod.ext rfl (nn p.2)
  · exact Prod.ext (nn p.1) (nn p.2)
  · exact Prod.ext (nn p.1) (nn p.2)

def affineIsom (i : ℕ) (hi : i < 8) (o : Point) : Point ≃ Point where
  toFun p := turn i p + o
  invFun q := turn (invTurn i) (q - o)
  left_inv p := by dsimp only; rw [add_sub_cancel_right, turn_invTurn hi]
  right_inv q := by dsimp only; rw [invTurn_turn hi, sub_add_cancel]

lemma affineIsom_neighbors {i : ℕ} (hi : i < 8) (o p q : Point) :
    neighbors p q ↔ neighbors (affineIsom i hi o p) (affineIsom i hi o q) :=
  (turn_neighbors hi p q).symm.trans (neighbors_add_right _ _ o).symm

lemma ladder_1d (a₁ a₂ b₂ c₁ p₁ p₂ q₁ q₂ : ℤ)
    (hb : b₂ = a₂ + 1 ∨ b₂ = a₂ - 1) (hc : c₁ = a₁ + 1 ∨ c₁ = a₁ - 1)
    (hn0 : (p₁ = a₁ + 1 ∧ p₂ = a₂) ∨ (p₁ = a₁ - 1 ∧ p₂ = a₂) ∨
           (p₁ = a₁ ∧ p₂ = a₂ + 1) ∨ (p₁ = a₁ ∧ p₂ = a₂ - 1))
    (hn1 : (q₁ = a₁ + 1 ∧ q₂ = b₂) ∨ (q₁ = a₁ - 1 ∧ q₂ = b₂) ∨
           (q₁ = a₁ ∧ q₂ = b₂ + 1) ∨ (q₁ = a₁ ∧ q₂ = b₂ - 1))
    (hnm : (q₁ = p₁ + 1 ∧ q₂ = p₂) ∨ (q₁ = p₁ - 1 ∧ q₂ = p₂) ∨
           (q₁ = p₁ ∧ q₂ = p₂ + 1) ∨ (q₁ = p₁ ∧ q₂ = p₂ - 1))
    (he0 : ¬ (p₁ = a₁ ∧ p₂ = b₂)) (he1 : ¬ (q₁ = a₁ ∧ q₂ = a₂))
    (hnc : ¬ (p₁ = c₁ ∧ p₂ = a₂)) :
    (p₁ = 2 * a₁ - c₁ ∧ p₂ = a₂) ∧ (q₁ = 2 * a₁ - c₁ ∧ q₂ = b₂) := by
  have flip : ∀ {u x v : ℤ}, (u = x + 1 ∨ u = x - 1) →
      (v = x + 1 ∨ v = x - 1) → v ≠ u → v = 2 * x - u := by
    rintro u x v (rfl | rfl) (rfl | rfl) hne <;> omega
  have no_vert : ∀ (s : ℤ), (s = 1 ∨ s = -1) → p₂ = a₂ + s → b₂ = a₂ - s → False := by
    intro s hs hp2 hb2
    have hqa : q₂ = a₂ := by
      rcases hs with rfl | rfl <;> (
        rcases hnm with ⟨_, m2⟩ | ⟨_, m2⟩ | ⟨_, m2⟩ | ⟨_, m2⟩ <;>
          rcases hn1 with ⟨_, k2⟩ | ⟨_, k2⟩ | ⟨_, k2⟩ | ⟨_, k2⟩ <;> omega)
    have hq1 : q₁ = a₁ := by
      rcases hs with rfl | rfl <;> (rcases hn1 with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> omega)
    exact he1 ⟨hq1, hqa⟩
  have hpa : p₂ = a₂ ∧ p₁ = 2 * a₁ - c₁ ∧ (p₁ = a₁ + 1 ∨ p₁ = a₁ - 1) := by
    rcases hn0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h2, flip hc (Or.inl h1) (fun e => hnc ⟨e, h2⟩), Or.inl h1⟩
    · exact ⟨h2, flip hc (Or.inr h1) (fun e => hnc ⟨e, h2⟩), Or.inr h1⟩
    · exfalso
      rcases hb with hb | hb
      · exact he0 ⟨h1, h2.trans hb.symm⟩
      · exact no_vert 1 (Or.inl rfl) h2 hb
    · exfalso
      rcases hb with hb | hb
      · exact no_vert (-1) (Or.inr rfl) h2 (by omega)
      · exact he0 ⟨h1, h2.trans hb.symm⟩
  rcases hpa with ⟨hp2, hp1, hps⟩
  have hqb : q₂ = b₂ ∧ q₁ = p₁ := by
    rcases hn1 with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · refine ⟨k2, ?_⟩
      rcases hps with h1 | h1
      · exact k1.trans h1.symm
      · exfalso; rcases hnm with ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ <;>
          (rcases hb with hb | hb <;> omega)
    · refine ⟨k2, ?_⟩
      rcases hps with h1 | h1
      · exfalso; rcases hnm with ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ <;>
          (rcases hb with hb | hb <;> omega)
      · exact k1.trans h1.symm
    · exfalso
      rcases hps with h1 | h1 <;> rcases hb with hb | hb <;>
        rcases hnm with ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ <;> omega
    · exfalso
      rcases hps with h1 | h1 <;> rcases hb with hb | hb <;>
        rcases hnm with ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ | ⟨m1, m2⟩ <;> omega
  exact ⟨⟨hp1, hp2⟩, ⟨hqb.2.trans hp1, hqb.1⟩⟩

lemma ladder_step {a b c0 p q : Point}
    (horth : (b.1 = a.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1) ∧
              c0.2 = a.2 ∧ (c0.1 = a.1 + 1 ∨ c0.1 = a.1 - 1)) ∨
             (b.2 = a.2 ∧ (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1) ∧
              c0.1 = a.1 ∧ (c0.2 = a.2 + 1 ∨ c0.2 = a.2 - 1)))
    (n0 : neighbors a p) (n1 : neighbors b q) (nm : neighbors p q)
    (e0 : p ≠ b) (e1 : q ≠ a) (hnc : p ≠ c0) :
    p = (2 * a.1 - c0.1, 2 * a.2 - c0.2) ∧
    q = (2 * a.1 - c0.1 + b.1 - a.1, 2 * a.2 - c0.2 + b.2 - a.2) := by
  rw [neighbors_iff] at n0 n1 nm
  have np : ∀ {u v : Point}, u ≠ v → ¬ (u.1 = v.1 ∧ u.2 = v.2) :=
    fun h ⟨h1, h2⟩ => h (Prod.ext h1 h2)
  have e0' := np e0; have e1' := np e1; have hnc' := np hnc
  rcases horth with ⟨hb1, hb2, hc2, hc1⟩ | ⟨hb2, hb1, hc1, hc2⟩
  · rw [hb1] at n1 e0'; rw [hc2] at hnc'
    obtain ⟨⟨r1, r2⟩, ⟨s1, s2⟩⟩ := ladder_1d a.1 a.2 b.2 c0.1 p.1 p.2 q.1 q.2 hb2 hc1 n0 n1 nm e0' e1' hnc'
    exact ⟨Prod.ext r1 (by omega), Prod.ext (by omega) (by omega)⟩
  · have sw : ∀ {x y : Point},
        ((y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 - 1 ∧ y.2 = x.2) ∨
         (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨ (y.1 = x.1 ∧ y.2 = x.2 - 1)) →
        ((y.2 = x.2 + 1 ∧ y.1 = x.1) ∨ (y.2 = x.2 - 1 ∧ y.1 = x.1) ∨
         (y.2 = x.2 ∧ y.1 = x.1 + 1) ∨ (y.2 = x.2 ∧ y.1 = x.1 - 1)) := by
      rintro x y (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    have n0' := sw n0; have n1' := sw n1; have nm' := sw nm
    rw [hb2] at n1' e0'; rw [hc1] at hnc'
    obtain ⟨⟨r2, r1⟩, ⟨s2, s1⟩⟩ := ladder_1d a.2 a.1 b.1 c0.2 p.2 p.1 q.2 q.1 hb1 hc2 n0' n1' nm'
      (fun h => e0' ⟨h.2, h.1⟩) (fun h => e1' ⟨h.2, h.1⟩) (fun h => hnc' ⟨h.2, h.1⟩)
    exact ⟨Prod.ext (by omega) r2, Prod.ext (by omega) (by omega)⟩

/-- Classification of all `neighbors`-preserving bijections `Point ≃ Point` as `D_4 ⋉ ℤ²`. -/
lemma grid_isom_classify (t : Point ≃ Point)
    (ht : ∀ p q, neighbors p q ↔ neighbors (t p) (t q)) :
    ∃ i < 8, ∃ o : Point, ∀ p : Point, t p = turn i p + o := by
  let o := t (0, 0)
  let s : Point → Point := fun p => t p - o
  have hsinj : Function.Injective s := fun p q h =>
    t.injective (by have := congrArg (· + o) h; simpa [s] using this)
  have hsnb : ∀ p q, neighbors p q ↔ neighbors (s p) (s q) := fun p q =>
    (ht p q).trans (neighbors_sub_right (t p) (t q) o).symm
  have hs0 : s (0, 0) = (0, 0) := sub_self o
  have rigid : ∀ (f : Point → Point), Function.Injective f →
      (∀ p q, neighbors p q ↔ neighbors (f p) (f q)) →
      f (0, 0) = (0, 0) → f (1, 0) = (1, 0) → f (0, 1) = (0, 1) →
      ∀ p : Point, f p = p := by
    intro f hfinj hfnb h00 h10 h01
    have mk_step : ∀ (a b c0 d0 d1 : Point),
        ((b.1 = a.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1) ∧
          c0.2 = a.2 ∧ (c0.1 = a.1 + 1 ∨ c0.1 = a.1 - 1)) ∨
         (b.2 = a.2 ∧ (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1) ∧
          c0.1 = a.1 ∧ (c0.2 = a.2 + 1 ∨ c0.2 = a.2 - 1))) →
        d0 = (2 * a.1 - c0.1, 2 * a.2 - c0.2) →
        d1 = (2 * a.1 - c0.1 + b.1 - a.1, 2 * a.2 - c0.2 + b.2 - a.2) →
        f a = a → f b = b → f c0 = c0 → f d0 = d0 ∧ f d1 = d1 := by
      intro a b c0 d0 d1 horth hd0 hd1 fa fb fc
      have nb_mk : ∀ (u v : Point),
          (v.1 = u.1 + 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 - 1 ∧ v.2 = u.2) ∨
          (v.1 = u.1 ∧ v.2 = u.2 + 1) ∨ (v.1 = u.1 ∧ v.2 = u.2 - 1) → neighbors u v :=
        fun u v h => (neighbors_iff u v).mpr h
      have n0 : neighbors a (f d0) := by
        have hd0_nb : neighbors a d0 := by
          rw [hd0]
          rcases horth with ⟨_, _, hc2, hc1 | hc1⟩ | ⟨_, _, hc1, hc2 | hc2⟩
          · exact nb_mk _ _ (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))
          · exact nb_mk _ _ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
          · exact nb_mk _ _ (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)))
          · exact nb_mk _ _ (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
        have h := (hfnb a d0).mp hd0_nb; rwa [fa] at h
      have n1 : neighbors b (f d1) := by
        have hd1_nb : neighbors b d1 := by
          rw [hd1]
          rcases horth with ⟨hb1, _, hc2, hc1 | hc1⟩ | ⟨hb2, _, hc1, hc2 | hc2⟩
          · exact nb_mk _ _ (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))
          · exact nb_mk _ _ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
          · exact nb_mk _ _ (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)))
          · exact nb_mk _ _ (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
        have h := (hfnb b d1).mp hd1_nb; rwa [fb] at h
      have nm : neighbors (f d0) (f d1) := by
        refine (hfnb d0 d1).mp ?_
        rw [hd0, hd1]
        rcases horth with ⟨hb1, hb2 | hb2, _, _⟩ | ⟨hb2, hb1 | hb1, _, _⟩
        · exact nb_mk _ _ (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
        · exact nb_mk _ _ (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)))
        · exact nb_mk _ _ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
        · exact nb_mk _ _ (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))
      have e0 : f d0 ≠ b := fun h => by
        obtain ⟨k1, k2⟩ := Prod.ext_iff.mp (hd0.symm.trans (hfinj (h.trans fb.symm)))
        dsimp only at k1 k2
        rcases horth with ⟨_, hb2 | hb2, _, _⟩ | ⟨_, hb1 | hb1, _, _⟩ <;> omega
      have e1 : f d1 ≠ a := fun h => by
        obtain ⟨k1, k2⟩ := Prod.ext_iff.mp (hd1.symm.trans (hfinj (h.trans fa.symm)))
        dsimp only at k1 k2
        rcases horth with ⟨_, hb2 | hb2, _, _⟩ | ⟨_, hb1 | hb1, _, _⟩ <;> omega
      have ec : f d0 ≠ c0 := fun h => by
        obtain ⟨k1, k2⟩ := Prod.ext_iff.mp (hd0.symm.trans (hfinj (h.trans fc.symm)))
        dsimp only at k1 k2
        rcases horth with ⟨_, _, _, hc1 | hc1⟩ | ⟨_, _, _, hc2 | hc2⟩ <;> omega
      have hres := ladder_step horth n0 n1 nm e0 e1 ec
      exact ⟨hres.1.trans hd0.symm, hres.2.trans hd1.symm⟩
    have hstep : ∀ x y : ℤ,
        f (x, y) = (x, y) → f (x, y + 1) = (x, y + 1) →
        f (x + 1, y) = (x + 1, y) → f (x + 1, y + 1) = (x + 1, y + 1) →
        f (x + 2, y) = (x + 2, y) ∧ f (x + 2, y + 1) = (x + 2, y + 1) := fun x y ha0 _ hb0 hb1 =>
      mk_step (x + 1, y) (x + 1, y + 1) (x, y) (x + 2, y) (x + 2, y + 1)
        (Or.inl (by dsimp; omega)) (by ext <;> dsimp <;> omega) (by ext <;> dsimp <;> omega)
        hb0 hb1 ha0
    have hstepL : ∀ x y : ℤ,
        f (x, y) = (x, y) → f (x, y + 1) = (x, y + 1) →
        f (x + 1, y) = (x + 1, y) → f (x + 1, y + 1) = (x + 1, y + 1) →
        f (x - 1, y) = (x - 1, y) ∧ f (x - 1, y + 1) = (x - 1, y + 1) := fun x y ha0 ha1 hb0 _ =>
      mk_step (x, y) (x, y + 1) (x + 1, y) (x - 1, y) (x - 1, y + 1)
        (Or.inl (by dsimp; omega)) (by ext <;> dsimp <;> omega) (by ext <;> dsimp <;> omega)
        ha0 ha1 hb0
    have hstepU : ∀ x y : ℤ,
        f (x, y) = (x, y) → f (x + 1, y) = (x + 1, y) →
        f (x, y + 1) = (x, y + 1) → f (x + 1, y + 1) = (x + 1, y + 1) →
        f (x, y + 2) = (x, y + 2) := fun x y ha0 _ ha1 hb1 =>
      (mk_step (x, y + 1) (x + 1, y + 1) (x, y) (x, y + 2) (x + 1, y + 2)
        (Or.inr (by dsimp; omega)) (by ext <;> dsimp <;> omega) (by ext <;> dsimp <;> omega)
        ha1 hb1 ha0).1
    have hstepD : ∀ x y : ℤ,
        f (x, y) = (x, y) → f (x + 1, y) = (x + 1, y) →
        f (x, y + 1) = (x, y + 1) → f (x + 1, y + 1) = (x + 1, y + 1) →
        f (x, y - 1) = (x, y - 1) := fun x y ha0 hb0 ha1 _ =>
      (mk_step (x, y) (x + 1, y) (x, y + 1) (x, y - 1) (x + 1, y - 1)
        (Or.inr (by dsimp; omega)) (by ext <;> dsimp <;> omega) (by ext <;> dsimp <;> omega)
        ha0 hb0 ha1).1
    have h11 : f (1, 1) = (1, 1) := by
      have n1 : neighbors (1, 0) (f (1, 1)) := h10 ▸ (hfnb (1, 0) (1, 1)).mp rfl
      have n2 : neighbors (0, 1) (f (1, 1)) := h01 ▸ (hfnb (0, 1) (1, 1)).mp rfl
      have e0 : f (1, 1) ≠ (0, 0) := h00 ▸ fun h => by
        have := congrArg Prod.fst (hfinj h); cases this
      rw [neighbors_iff] at n1 n2
      rcases n1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        rcases n2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
      all_goals (dsimp only at a1 a2 b1 b2; try omega)
      · exact False.elim (e0 (Prod.ext (by omega) (by omega)))
      · exact Prod.ext (by omega) (by omega)
    have hpair_pos : ∀ n : ℕ,
        f ((n : ℤ), 0) = ((n : ℤ), 0) ∧ f ((n : ℤ), 1) = ((n : ℤ), 1) ∧
        f ((n : ℤ) + 1, 0) = ((n : ℤ) + 1, 0) ∧ f ((n : ℤ) + 1, 1) = ((n : ℤ) + 1, 1) := by
      intro n; induction n with
      | zero => exact ⟨h00, h01, h10, h11⟩
      | succ n ih =>
          obtain ⟨c0, c1⟩ := hstep (n : ℤ) 0 ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
          have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
          have e2 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by omega
          rw [e2]; rw [e]; exact ⟨ih.2.2.1, ih.2.2.2, c0, c1⟩
    have hpair_neg : ∀ n : ℕ,
        f (-(n : ℤ), 0) = (-(n : ℤ), 0) ∧ f (-(n : ℤ), 1) = (-(n : ℤ), 1) ∧
        f (-(n : ℤ) + 1, 0) = (-(n : ℤ) + 1, 0) ∧ f (-(n : ℤ) + 1, 1) = (-(n : ℤ) + 1, 1) := by
      intro n; induction n with
      | zero => exact ⟨h00, h01, h10, h11⟩
      | succ n ih =>
          obtain ⟨c0, c1⟩ := hstepL (-(n : ℤ)) 0 ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
          have e1 : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
          have e2 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
          rw [e2, e1]; exact ⟨c0, c1, ih.1, ih.2.1⟩
    have hrow01 : ∀ x : ℤ, f (x, 0) = (x, 0) ∧ f (x, 1) = (x, 1) := by
      intro x
      by_cases hx : 0 ≤ x
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
        exact ⟨(hpair_pos n).1, (hpair_pos n).2.1⟩
      · have hn : x = -((-x).toNat : ℤ) := by omega
        rw [hn]; exact ⟨(hpair_neg (-x).toNat).1, (hpair_neg (-x).toNat).2.1⟩
    have hup : ∀ n : ℕ, ∀ x : ℤ,
        f (x, (n : ℤ)) = (x, (n : ℤ)) ∧ f (x, (n : ℤ) + 1) = (x, (n : ℤ) + 1) := by
      intro n; induction n with
      | zero => intro x; exact hrow01 x
      | succ n ih =>
          intro x
          have hc := hstepU x (n : ℤ) (ih x).1 (ih (x + 1)).1 (ih x).2 (ih (x + 1)).2
          have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
          have e2 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by omega
          rw [e2, e1]; exact ⟨(ih x).2, hc⟩
    have hdown : ∀ n : ℕ, ∀ x : ℤ,
        f (x, -(n : ℤ)) = (x, -(n : ℤ)) ∧ f (x, -(n : ℤ) + 1) = (x, -(n : ℤ) + 1) := by
      intro n; induction n with
      | zero => intro x; exact hrow01 x
      | succ n ih =>
          intro x
          have hc := hstepD x (-(n : ℤ)) (ih x).1 (ih (x + 1)).1 (ih x).2 (ih (x + 1)).2
          have e1 : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
          have e2 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
          rw [e2, e1]; exact ⟨hc, (ih x).1⟩
    rintro ⟨x, y⟩
    by_cases hy : 0 ≤ y
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hy; exact (hup n x).1
    · have hn : y = -((-y).toNat : ℤ) := by omega
      rw [hn]; exact (hdown (-y).toNat x).1
  have he1 : neighbors (0, 0) (s (1, 0)) :=
    hs0 ▸ (hsnb (0, 0) (1, 0)).mp (by rw [neighbors_iff]; omega)
  have he2 : neighbors (0, 0) (s (0, 1)) :=
    hs0 ▸ (hsnb (0, 0) (0, 1)).mp (by rw [neighbors_iff]; omega)
  have h12 : s (1, 0) ≠ s (0, 1) := fun h => by
    have := Prod.ext_iff.mp (hsinj h); dsimp at this; omega
  have hnotopp : s (1, 0) + s (0, 1) ≠ (0, 0) := by
    intro hopp
    have hc1 : neighbors (s (1, 0)) (s (1, 1)) :=
      (hsnb (1, 0) (1, 1)).mp (by rw [neighbors_iff]; omega)
    have hc2 : neighbors (s (0, 1)) (s (1, 1)) :=
      (hsnb (0, 1) (1, 1)).mp (by rw [neighbors_iff]; omega)
    have hc0 : s (1, 1) ≠ (0, 0) := hs0 ▸ fun h => by
      have := Prod.ext_iff.mp (hsinj h); dsimp at this; omega
    simp only [neighbors_iff] at he1 hc1 hc2
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, ne_eq] at hopp hc0
    rcases he1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · have hb : (s (0, 1)).1 = -1 ∧ (s (0, 1)).2 = 0 := by omega
      have h1 : (s (1, 1)).1 = 2 ∨ (s (1, 1)).1 = 0 ∨ (s (1, 1)).1 = 1 := by omega
      have h2 : (s (1, 1)).1 = -2 ∨ (s (1, 1)).1 = 0 ∨ (s (1, 1)).1 = -1 := by omega
      have hx0 : (s (1, 1)).1 = 0 := by omega
      have hy0 : (s (1, 1)).2 = 0 := by omega
      exact hc0 ⟨hx0, hy0⟩
    · have hb : (s (0, 1)).1 = 1 ∧ (s (0, 1)).2 = 0 := by omega
      have hx0 : (s (1, 1)).1 = 0 := by rcases hc1 with _ | _ | _ | _ <;> omega
      have hy0 : (s (1, 1)).2 = 0 := by omega
      exact hc0 ⟨hx0, hy0⟩
    · have hb : (s (0, 1)).1 = 0 ∧ (s (0, 1)).2 = -1 := by omega
      have hy0 : (s (1, 1)).2 = 0 := by rcases hc1 with _ | _ | _ | _ <;> omega
      have hx0 : (s (1, 1)).1 = 0 := by omega
      exact hc0 ⟨hx0, hy0⟩
    · have hb : (s (0, 1)).1 = 0 ∧ (s (0, 1)).2 = 1 := by omega
      have hy0 : (s (1, 1)).2 = 0 := by rcases hc1 with _ | _ | _ | _ <;> omega
      have hx0 : (s (1, 1)).1 = 0 := by omega
      exact hc0 ⟨hx0, hy0⟩
  obtain ⟨i, hi, hi1, hi2⟩ : ∃ i < 8, turn i (1, 0) = s (1, 0) ∧ turn i (0, 1) = s (0, 1) := by
    have l8 : ∀ {k : ℕ}, 8 - k = (7 - k) + 1 → k < 8 := fun h => Nat.lt_of_sub_eq_succ h
    have mk_t : ∀ (k : ℕ) (hk : k < 8) (p q : Point),
        turn k (1, 0) = p → p.1 = (s (1, 0)).1 ∧ p.2 = (s (1, 0)).2 →
        turn k (0, 1) = q → q.1 = (s (0, 1)).1 ∧ q.2 = (s (0, 1)).2 →
        ∃ i < 8, turn i (1, 0) = s (1, 0) ∧ turn i (0, 1) = s (0, 1) :=
      fun k hk _ _ e1 h1 e2 h2 =>
        ⟨k, hk, e1.trans (Prod.ext h1.1 h1.2), e2.trans (Prod.ext h2.1 h2.2)⟩
    have bad_eq : ∀ {x1 x2 y1 y2 : ℤ}, (s (1, 0)).1 = x1 → (s (1, 0)).2 = x2 →
        (s (0, 1)).1 = y1 → (s (0, 1)).2 = y2 → x1 = y1 → x2 = y2 → False :=
      fun a1 a2 b1 b2 e1 e2 => h12 (Prod.ext (a1.trans (e1.trans b1.symm)) (a2.trans (e2.trans b2.symm)))
    have bad_op : ∀ {x1 x2 y1 y2 : ℤ}, (s (1, 0)).1 = x1 → (s (1, 0)).2 = x2 →
        (s (0, 1)).1 = y1 → (s (0, 1)).2 = y2 → x1 + y1 = 0 → x2 + y2 = 0 → False :=
      fun a1 a2 b1 b2 e1 e2 => hnotopp (Prod.ext
        (show (s (1, 0)).1 + (s (0, 1)).1 = 0 by rw [a1, b1]; exact e1)
        (show (s (1, 0)).2 + (s (0, 1)).2 = 0 by rw [a2, b2]; exact e2))
    rw [neighbors_iff] at he1 he2
    dsimp only at he1 he2
    rcases he1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases he2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact False.elim (bad_eq a1 a2 b1 b2 rfl rfl)
    · exact False.elim (bad_op a1 a2 b1 b2 rfl rfl)
    · exact mk_t 0 (l8 rfl) (1, 0) (0, 1) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact mk_t 4 (l8 rfl) (1, 0) (0, -1) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact False.elim (bad_op a1 a2 b1 b2 rfl rfl)
    · exact False.elim (bad_eq a1 a2 b1 b2 rfl rfl)
    · exact mk_t 2 (l8 rfl) (-1, 0) (0, 1) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact mk_t 6 (l8 rfl) (-1, 0) (0, -1) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact mk_t 1 (l8 rfl) (0, 1) (1, 0) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact mk_t 3 (l8 rfl) (0, 1) (-1, 0) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact False.elim (bad_eq a1 a2 b1 b2 rfl rfl)
    · exact False.elim (bad_op a1 a2 b1 b2 rfl rfl)
    · exact mk_t 5 (l8 rfl) (0, -1) (1, 0) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact mk_t 7 (l8 rfl) (0, -1) (-1, 0) rfl ⟨a1.symm, a2.symm⟩ rfl ⟨b1.symm, b2.symm⟩
    · exact False.elim (bad_op a1 a2 b1 b2 rfl rfl)
    · exact False.elim (bad_eq a1 a2 b1 b2 rfl rfl)
  refine ⟨i, hi, o, fun p => ?_⟩
  let f : Point → Point := fun q => turn (invTurn i) (s q)
  have hfinj : Function.Injective f := fun a b h => hsinj (by
    have := congrArg (turn i) h; rwa [invTurn_turn hi, invTurn_turn hi] at this)
  have hfnb : ∀ a b, neighbors a b ↔ neighbors (f a) (f b) := fun a b =>
    (hsnb a b).trans (turn_neighbors (invTurn_lt hi) _ _).symm
  have hf00 : f (0, 0) = (0, 0) := by dsimp [f]; rw [hs0, turn_zero_pt]
  have hf10 : f (1, 0) = (1, 0) := by dsimp [f]; rw [← hi1, turn_invTurn hi]
  have hf01 : f (0, 1) = (0, 1) := by dsimp [f]; rw [← hi2, turn_invTurn hi]
  have hfp : turn (invTurn i) (s p) = p := rigid f hfinj hfnb hf00 hf10 hf01 p
  have hsp : s p = turn i p := by conv_rhs => rw [← hfp]; rw [invTurn_turn hi]
  ext <;> (have := Prod.ext_iff.mp hsp; simp only [s, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at this ⊢; omega)

lemma image_square_affine (i : ℕ) (hi : i < 8) (sh : Point) :
    ∃ δ : Point,
      (∀ p q : Point, q ∈ square p ↔ affineIsom i hi sh q ∈ square (affineIsom i hi sh p + δ)) ∧
      (∀ p q : Point, neighbors p q ↔
        neighbors (affineIsom i hi sh p + δ) (affineIsom i hi sh q + δ)) ∧
      Function.Injective (fun p : Point => affineIsom i hi sh p + δ) := by
  have hδ : ∃ δ : Point, ∀ p q : Point,
      q ∈ square p ↔ turn i q ∈ square (turn i p + δ) := by
    have msq : ∀ a b : Point, (b ∈ square a) ↔
        ((b.1 = a.1 ∨ b.1 = a.1 + 1) ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1)) := fun _ _ => Iff.rfl
    have hpos : ∀ z a : ℤ, (z = a ∨ z = a + 1) ↔ (z = a + 0 ∨ z = a + 0 + 1) := fun z a => by
      simp only [add_zero]
    have hneg : ∀ z a : ℤ, (z = a ∨ z = a + 1) ↔ (-z = -a + -1 ∨ -z = -a + -1 + 1) := fun z a =>
      ⟨fun h => by rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl (by omega),
       fun h => by rcases h with h | h; exact Or.inr (by omega); exact Or.inl (by omega)⟩
    simp only [msq, turn_def, Prod.fst_add, Prod.snd_add]
    by_cases hs : i % 2 = 0 <;> cases i.testBit 1 <;> cases i.testBit 2
    · exact ⟨(0, 0), fun p q => by simp only [hs, ↓reduceIte, Bool.false_eq_true, ← hpos]⟩
    · exact ⟨(0, -1), fun p q => by simp only [hs, ↓reduceIte, Bool.false_eq_true, ← hpos, ← hneg]⟩
    · exact ⟨(-1, 0), fun p q => by simp only [hs, ↓reduceIte, Bool.false_eq_true, ← hpos, ← hneg]⟩
    · exact ⟨(-1, -1), fun p q => by simp only [hs, ↓reduceIte, ← hneg]⟩
    · exact ⟨(0, 0), fun p q => by simp only [hs, ↓reduceIte, Bool.false_eq_true, ← hpos]; exact and_comm⟩
    · exact ⟨(0, -1), fun p q => by simp only [hs, ↓reduceIte, Bool.false_eq_true, ← hpos, ← hneg]; exact and_comm⟩
    · exact ⟨(-1, 0), fun p q => by simp only [hs, ↓reduceIte, Bool.false_eq_true, ← hpos, ← hneg]; exact and_comm⟩
    · exact ⟨(-1, -1), fun p q => by simp only [hs, ↓reduceIte, ← hneg]; exact and_comm⟩
  rcases hδ with ⟨δ, hδ⟩
  refine ⟨δ, fun p q => ?_, fun p q => ?_, fun p q h => ?_⟩
  · rw [hδ]
    have sh1 : ∀ z a s : ℤ, (z = a ∨ z = a + 1) ↔ (z + s = a + s ∨ z + s = a + s + 1) :=
      fun z a s => by rw [add_right_comm a s 1, add_left_inj, add_left_inj]
    exact and_congr
      ((sh1 _ _ sh.1).trans (by simp only [affineIsom, Equiv.coe_fn_mk, Prod.fst_add, add_right_comm _ δ.1 sh.1]))
      ((sh1 _ _ sh.2).trans (by simp only [affineIsom, Equiv.coe_fn_mk, Prod.snd_add, add_right_comm _ δ.2 sh.2]))
  · exact (affineIsom_neighbors hi sh p q).trans (neighbors_add_right _ _ δ).symm
  · apply (affineIsom i hi sh).injective; exact add_right_cancel h

/-- Normalize any valid placement of `rootFace` to `rootSquare` via a grid isometry! -/
lemma normalize_root {o : Point} {c : Vertex → Point}
    (hbij : Set.BijOn c {u | onFace u rootFace} (square o))
    (hadj : ∀ u w, onFace u rootFace → onFace w rootFace →
      (cubeAdjacent u w ↔ neighbors (c u) (c w))) :
    ∃ (t : Point ≃ Point) (tSq : Point ≃ Point),
      (∀ p q, neighbors p q ↔ neighbors (t p) (t q)) ∧
      (∀ p q, neighbors p q ↔ neighbors (tSq p) (tSq q)) ∧
      (∀ p q, q ∈ square p ↔ t q ∈ square (tSq p)) ∧
      tSq o = (0, 0) ∧
      ∀ u, onFace u rootFace → t (c u) = rootSquare.corner (natOfVtx u) := by
  let v00 : Vertex := vtxOfNat 0
  let v10 : Vertex := vtxOfNat 1
  let v01 : Vertex := vtxOfNat 2
  let v11 : Vertex := vtxOfNat 3
  have on00 : onFace v00 rootFace := (containsCorner_iff rootFace 0).mp (by rw [faceWord_rootFace]; rfl)
  have on10 : onFace v10 rootFace := (containsCorner_iff rootFace 1).mp (by rw [faceWord_rootFace]; rfl)
  have on01 : onFace v01 rootFace := (containsCorner_iff rootFace 2).mp (by rw [faceWord_rootFace]; rfl)
  have on11 : onFace v11 rootFace := (containsCorner_iff rootFace 3).mp (by rw [faceWord_rootFace]; rfl)
  have h00 := hbij.mapsTo on00; have h10 := hbij.mapsTo on10
  have h01 := hbij.mapsTo on01; have h11 := hbij.mapsTo on11
  have nb10 : neighbors (c v00) (c v10) := (hadj v00 v10 on00 on10).mp ((cubeStep_iff 0 1).mp rfl)
  have nb01 : neighbors (c v00) (c v01) := (hadj v00 v01 on00 on01).mp ((cubeStep_iff 0 2).mp rfl)
  have ne10_01 : c v10 ≠ c v01 := fun h => by
    have := hbij.injOn on10 on01 h
    have := congrFun this 0; dsimp [v10, v01, vtxOfNat] at this; cases this
  have ne11_00 : c v11 ≠ c v00 := fun h => by
    have := hbij.injOn on11 on00 h
    have := congrFun this 0; dsimp [v11, v00, vtxOfNat] at this; cases this
  -- Choose `i < 8` mapping `c v10 - c v00 ↦ (1, 0)` and `c v01 - c v00 ↦ (0, 1)`!
  obtain ⟨i, hi, hi10, hi01, hi11⟩ :
      ∃ i < 8,
        turn i (c v10 - c v00) = (1, 0) ∧
        turn i (c v01 - c v00) = (0, 1) ∧
        turn i (c v11 - c v00) = (1, 1) := by
    have sq_nb : ∀ {p : Point}, p ∈ square o → neighbors (c v00) p →
        (p.1 = (c v00).1 ∧ p.2 = 2 * o.2 + 1 - (c v00).2) ∨
        (p.2 = (c v00).2 ∧ p.1 = 2 * o.1 + 1 - (c v00).1) := by
      intro p hp hnb
      rcases square_edge_dir h00 hp hnb with
        ⟨_, ux, vx, ⟨uy, vy⟩ | ⟨uy, vy⟩⟩ | ⟨_, ux, vx, ⟨uy, vy⟩ | ⟨uy, vy⟩⟩ |
        ⟨_, uy, vy, ⟨ux, vx⟩ | ⟨ux, vx⟩⟩ | ⟨_, uy, vy, ⟨ux, vx⟩ | ⟨ux, vx⟩⟩
      · exact Or.inl ⟨vx.trans ux.symm, by omega⟩
      · exact Or.inl ⟨vx.trans ux.symm, by omega⟩
      · exact Or.inl ⟨vx.trans ux.symm, by omega⟩
      · exact Or.inl ⟨vx.trans ux.symm, by omega⟩
      · exact Or.inr ⟨vy.trans uy.symm, by omega⟩
      · exact Or.inr ⟨vy.trans uy.symm, by omega⟩
      · exact Or.inr ⟨vy.trans uy.symm, by omega⟩
      · exact Or.inr ⟨vy.trans uy.symm, by omega⟩
    have c10 := sq_nb h10 nb10
    have c01 := sq_nb h01 nb01
    have h11_eq : c v11 = (2 * o.1 + 1 - (c v00).1, 2 * o.2 + 1 - (c v00).2) := by
      have h10_ne : c v11 ≠ c v10 := fun h => by
        have := congrFun (hbij.injOn on11 on10 h) 1
        dsimp [v11, v10, vtxOfNat] at this; cases this
      have h01_ne : c v11 ≠ c v01 := fun h => by
        have := congrFun (hbij.injOn on11 on01 h) 0
        dsimp [v11, v01, vtxOfNat] at this; cases this
      have fourth : ∀ {x0 y0 x1 y1 : ℤ},
          (x0 = o.1 ∨ x0 = o.1 + 1) → (y0 = o.2 ∨ y0 = o.2 + 1) →
          (x1 = o.1 ∨ x1 = o.1 + 1) → (y1 = o.2 ∨ y1 = o.2 + 1) →
          ¬ (x1 = x0 ∧ y1 = y0) →
          ¬ (x1 = x0 ∧ y1 = 2 * o.2 + 1 - y0) →
          ¬ (x1 = 2 * o.1 + 1 - x0 ∧ y1 = y0) →
          x1 = 2 * o.1 + 1 - x0 ∧ y1 = 2 * o.2 + 1 - y0 := by
        rintro x0 y0 x1 y1 (rfl | rfl) (rfl | rfl) (rfl | rfl) (rfl | rfl) e0 e1 e2 <;> omega
      rcases c10 with ⟨x1, y1⟩ | ⟨y1, x1⟩
      · rcases c01 with ⟨u1, u2⟩ | ⟨u2, u1⟩
        · exact False.elim (ne10_01 (Prod.ext (x1.trans u1.symm) (y1.trans u2.symm)))
        · obtain ⟨r1, r2⟩ := fourth h00.1 h00.2 h11.1 h11.2
            (fun ⟨a, b⟩ => ne11_00 (Prod.ext a b))
            (fun ⟨a, b⟩ => h10_ne (Prod.ext (a.trans x1.symm) (b.trans y1.symm)))
            (fun ⟨a, b⟩ => h01_ne (Prod.ext (a.trans u1.symm) (b.trans u2.symm)))
          exact Prod.ext r1 r2
      · rcases c01 with ⟨u1, u2⟩ | ⟨u2, u1⟩
        · obtain ⟨r1, r2⟩ := fourth h00.1 h00.2 h11.1 h11.2
            (fun ⟨a, b⟩ => ne11_00 (Prod.ext a b))
            (fun ⟨a, b⟩ => h01_ne (Prod.ext (a.trans u1.symm) (b.trans u2.symm)))
            (fun ⟨a, b⟩ => h10_ne (Prod.ext (a.trans x1.symm) (b.trans y1.symm)))
          exact Prod.ext r1 r2
        · exact False.elim (ne10_01 (Prod.ext (x1.trans u1.symm) (y1.trans u2.symm)))
    have h01_d : ∀ {dx dy : ℤ}, c v10 - c v00 = (dx, dy) →
        ((c v01).1 = (c v00).1 ∧ (c v01).2 = 2 * o.2 + 1 - (c v00).2 → c v01 - c v00 = (0, 2 * o.2 + 1 - 2 * (c v00).2)) ∧
        ((c v01).2 = (c v00).2 ∧ (c v01).1 = 2 * o.1 + 1 - (c v00).1 → c v01 - c v00 = (2 * o.1 + 1 - 2 * (c v00).1, 0)) :=
      fun _ => ⟨fun ⟨u1, u2⟩ => Prod.ext (by show (c v01).1 - (c v00).1 = 0; omega)
                  (by show (c v01).2 - (c v00).2 = _; omega),
                fun ⟨u2, u1⟩ => Prod.ext (by show (c v01).1 - (c v00).1 = _; omega)
                  (by show (c v01).2 - (c v00).2 = 0; omega)⟩
    have d11 : c v11 - c v00 = (2 * o.1 + 1 - 2 * (c v00).1, 2 * o.2 + 1 - 2 * (c v00).2) :=
      Prod.ext (by show (c v11).1 - (c v00).1 = _; rw [h11_eq]; dsimp; omega)
               (by show (c v11).2 - (c v00).2 = _; rw [h11_eq]; dsimp; omega)
    have d10_d01 :
        (c v10 - c v00 = (0, 2 * o.2 + 1 - 2 * (c v00).2) ∧
         c v01 - c v00 = (2 * o.1 + 1 - 2 * (c v00).1, 0)) ∨
        (c v10 - c v00 = (2 * o.1 + 1 - 2 * (c v00).1, 0) ∧
         c v01 - c v00 = (0, 2 * o.2 + 1 - 2 * (c v00).2)) := by
      rcases c10 with ⟨x1, y1⟩ | ⟨y1, x1⟩
      · have e10 : c v10 - c v00 = (0, 2 * o.2 + 1 - 2 * (c v00).2) :=
          Prod.ext (by show (c v10).1 - (c v00).1 = 0; omega) (by show (c v10).2 - (c v00).2 = _; omega)
        rcases c01 with ⟨u1, u2⟩ | ⟨u2, u1⟩
        · exact False.elim (ne10_01 (Prod.ext (x1.trans u1.symm) (y1.trans u2.symm)))
        · exact Or.inl ⟨e10, (h01_d e10).2 ⟨u2, u1⟩⟩
      · have e10 : c v10 - c v00 = (2 * o.1 + 1 - 2 * (c v00).1, 0) :=
          Prod.ext (by show (c v10).1 - (c v00).1 = _; omega) (by show (c v10).2 - (c v00).2 = 0; omega)
        rcases c01 with ⟨u1, u2⟩ | ⟨u2, u1⟩
        · exact Or.inr ⟨e10, (h01_d e10).1 ⟨u1, u2⟩⟩
        · exact False.elim (ne10_01 (Prod.ext (x1.trans u1.symm) (y1.trans u2.symm)))
    have sx : 2 * o.1 + 1 - 2 * (c v00).1 = 1 ∨ 2 * o.1 + 1 - 2 * (c v00).1 = -1 := by
      change ((c v00).1 = o.1 ∨ (c v00).1 = o.1 + 1) ∧ _ at h00
      rcases h00.1 with h | h <;> rw [h] <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    have sy : 2 * o.2 + 1 - 2 * (c v00).2 = 1 ∨ 2 * o.2 + 1 - 2 * (c v00).2 = -1 := by
      change _ ∧ ((c v00).2 = o.2 ∨ (c v00).2 = o.2 + 1) at h00
      rcases h00.2 with h | h <;> rw [h] <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    have l8 : ∀ {k : ℕ}, 8 - k = (7 - k) + 1 → k < 8 := fun h => Nat.lt_of_sub_eq_succ h
    rcases sx with ex | ex <;> rcases sy with ey | ey <;>
      rcases d10_d01 with ⟨e10, e01⟩ | ⟨e10, e01⟩ <;>
      rw [e10, e01, d11, ex, ey]
    · exact ⟨1, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨0, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨3, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨4, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨5, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨2, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨7, l8 rfl, rfl, rfl, rfl⟩
    · exact ⟨6, l8 rfl, rfl, rfl, rfl⟩
  let t := affineIsom i hi (-turn i (c v00))
  have ht_apply : ∀ p : Point, t p = turn i (p - c v00) := by
    intro p; ext <;> simp only [t, affineIsom, Equiv.coe_fn_mk, turn_sub hi,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] <;> omega
  obtain ⟨δ, hsq, _hnbSq, _⟩ := image_square_affine i hi (-turn i (c v00))
  let tSq : Point ≃ Point := affineIsom i hi (-turn i (c v00) + δ)
  have htSq_eq : ∀ p, tSq p = t p + δ := fun p => by
    ext <;> simp only [tSq, t, affineIsom, Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add] <;> omega
  have hsq' : ∀ p q, q ∈ square p ↔ t q ∈ square (tSq p) := fun p q => by rw [htSq_eq]; exact hsq p q
  refine ⟨t, tSq, affineIsom_neighbors hi _, affineIsom_neighbors hi _, hsq', ?_, ?_⟩
  · have m00 : ((0 : ℤ), (0 : ℤ)) ∈ square (tSq o) := by
      have h1 := (hsq' o (c v00)).mp h00
      have h2 : t (c v00) = (0, 0) := by rw [ht_apply, sub_self]; exact turn_zero_pt i
      rwa [h2] at h1
    have m11 : ((1 : ℤ), (1 : ℤ)) ∈ square (tSq o) := by
      have h1 := (hsq' o (c v11)).mp h11
      have h2 : t (c v11) = (1, 1) := by rw [ht_apply, hi11]
      rwa [h2] at h1
    simp only [square, Set.mem_ofPred] at m00 m11
    ext <;> omega
  · intro u hu
    have hon : u 2 = false ∧ u 3 = false :=
      ⟨hu 2 false rfl, hu 3 false rfl⟩
    have hcases : u = v00 ∨ u = v10 ∨ u = v01 ∨ u = v11 := by
      rcases h0 : u 0 <;> rcases h1 : u 1
      · exact Or.inl (by funext k; fin_cases k <;> simp [v00, vtxOfNat, nat_testBit_eq, h0, h1, hon.1, hon.2])
      · exact Or.inr (Or.inr (Or.inl (by funext k; fin_cases k <;> simp [v01, vtxOfNat, nat_testBit_eq, h0, h1, hon.1, hon.2])))
      · exact Or.inr (Or.inl (by funext k; fin_cases k <;> simp [v10, vtxOfNat, nat_testBit_eq, h0, h1, hon.1, hon.2]))
      · exact Or.inr (Or.inr (Or.inr (by funext k; fin_cases k <;> simp [v11, vtxOfNat, nat_testBit_eq, h0, h1, hon.1, hon.2])))
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [ht_apply, sub_self, natOfVtx_vtxOfNat (by omega : 0 < 16)]; exact turn_zero_pt i
    · rw [ht_apply, hi10, natOfVtx_vtxOfNat (by omega : 1 < 16)]; rfl
    · rw [ht_apply, hi01, natOfVtx_vtxOfNat (by omega : 2 < 16)]; rfl
    · rw [ht_apply, hi11, natOfVtx_vtxOfNat (by omega : 3 < 16)]; rfl

lemma nodup_eraseDups_aux : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → l.eraseDups.Nodup
  | 0, l, hl => by cases l with | nil => exact List.nodup_nil | cons _ _ => simp at hl
  | n + 1, [], _ => List.nodup_nil
  | n + 1, a :: t, hl => by
      simp only [List.length_cons] at hl
      rw [List.eraseDups_cons, List.nodup_cons]
      have hlen : (t.filter (fun b => !b == a)).length ≤ n :=
        le_trans (List.length_filter_le _ _) (by omega)
      refine ⟨fun h => ?_, nodup_eraseDups_aux n _ hlen⟩
      have hsub : ∀ {x : ℕ} {xs : List ℕ}, x ∈ xs.eraseDups → x ∈ xs := fun h =>
        List.mem_eraseDups.mp h
      have := (List.mem_filter.mp (hsub h)).2
      simp at this

lemma nodup_eraseDups_nat (l : List ℕ) : l.eraseDups.Nodup :=
  nodup_eraseDups_aux l.length l le_rfl

lemma exists_min?_of_ne_nil {α : Type*} [LinearOrder α] {l : List α} (hl : l ≠ []) :
    ∃ m : α, l.min? = some m := by
  cases l with
  | nil => contradiction
  | cons a t => exact ⟨t.foldl min a, List.min?_cons'⟩

lemma min?_le_of_mem_gen {α : Type*} [LinearOrder α] {l : List α} {m x : α}
    (hm : l.min? = some m) (hx : x ∈ l) : m ≤ x := by
  have hfold : ∀ (ts : List α) (a : α),
      ts.foldl min a ≤ a ∧ ∀ y ∈ ts, ts.foldl min a ≤ y := by
    intro ts; induction ts with
    | nil => intro a; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons b rest ih =>
        intro a; simp only [List.foldl_cons, List.mem_cons]
        obtain ⟨h1, h2⟩ := ih (min a b)
        refine ⟨le_trans h1 (min_le_left a b), fun y hy => ?_⟩
        rcases hy with rfl | hy
        · exact le_trans h1 (min_le_right a y)
        · exact h2 y hy
  rcases l with _ | ⟨a, t⟩
  · cases hx
  · rw [List.min?_cons', Option.some.injEq] at hm
    rcases List.mem_cons.mp hx with hxa | hxt
    · rw [← hm, hxa]; exact (hfold t a).1
    · rw [← hm]; exact (hfold t a).2 x hxt

/-- Characterization of `eraseDups.mergeSort` equality on `List ℕ` by membership! -/
lemma eraseDups_mergeSort_eq_iff (l₁ l₂ : List ℕ) :
    l₁.eraseDups.mergeSort = l₂.eraseDups.mergeSort ↔ ∀ x : ℕ, x ∈ l₁ ↔ x ∈ l₂ := by
  have hmem : ∀ (l : List ℕ) (x : ℕ), x ∈ l.eraseDups.mergeSort ↔ x ∈ l := fun l x =>
    (List.mem_mergeSort).trans List.mem_eraseDups
  constructor
  · intro heq x
    rw [← hmem l₁ x, heq, hmem l₂ x]
  · intro h
    have hnd₁ : l₁.eraseDups.mergeSort.Nodup :=
      (List.mergeSort_perm l₁.eraseDups _).nodup_iff.mpr (nodup_eraseDups_nat l₁)
    have hnd₂ : l₂.eraseDups.mergeSort.Nodup :=
      (List.mergeSort_perm l₂.eraseDups _).nodup_iff.mpr (nodup_eraseDups_nat l₂)
    have hperm : l₁.eraseDups.mergeSort.Perm l₂.eraseDups.mergeSort :=
      (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun x => by rw [hmem, hmem, h]
    have hpw : ∀ l : List ℕ, l.mergeSort.Pairwise (· ≤ ·) := fun l => by
      have hp := List.pairwise_mergeSort (le := fun a b : ℕ => a ≤ b)
        (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b => by
          rw [Bool.or_eq_true]
          exact (le_total a b).imp decide_eq_true decide_eq_true) l
      exact hp.imp fun h => of_decide_eq_true h
    exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (hpw _) (hpw _)

lemma list_min?_shift (l : List ℤ) (hl : l ≠ []) (c : ℤ) :
    (l.map (· + c)).min?.getD 0 = l.min?.getD 0 + c := by
  cases l with
  | nil => contradiction
  | cons a t =>
      have hfold : ∀ (ts : List ℤ) (x : ℤ),
          (ts.map (· + c)).foldl min (x + c) = ts.foldl min x + c := by
        intro ts; induction ts with
        | nil => intro x; rfl
        | cons b rest ih =>
            intro x; simp only [List.map_cons, List.foldl_cons]
            have : min (x + c) (b + c) = min x b + c := by omega
            rw [this, ih]
      simp only [List.map_cons, List.min?_cons', Option.getD_some, hfold]

lemma list_min?_le_of_mem {l : List ℤ} {x : ℤ} (hx : x ∈ l) :
    l.min?.getD 0 ≤ x := by
  obtain ⟨m, hm⟩ := exists_min?_of_ne_nil (List.ne_nil_of_mem hx)
  rw [hm]; exact min?_le_of_mem_gen hm hx

def segCode (segs : List Segment) (i : ℕ) (p : Point) : ℕ :=
  let pts := (segs.map fun ⟨a, b⟩ => (turn i a, turn i b)).flatMap fun ⟨a, b⟩ => [a, b]
  let ox := (pts.map Prod.fst).min?.getD 0
  let oy := (pts.map Prod.snd).min?.getD 0
  Nat.pair (p.1 - ox).toNat (p.2 - oy).toNat

lemma normalizedKey_mem_iff (segs : List Segment) (i : ℕ) (k : ℕ) :
    k ∈ normalizedKey segs i ↔
      ∃ p q : Point, ((p, q) ∈ segs ∨ (q, p) ∈ segs) ∧
        k = Nat.pair (min (segCode segs i (turn i p)) (segCode segs i (turn i q)))
                     (max (segCode segs i (turn i p)) (segCode segs i (turn i q))) := by
  change k ∈ (List.map _ (segs.map fun ⟨p, q⟩ => (turn i p, turn i q))).eraseDups.mergeSort ↔ _
  rw [List.mem_mergeSort, List.mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [List.mem_map] at hab
    rcases hab with ⟨⟨p, q⟩, hpq, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨p, q, Or.inl hpq, rfl⟩
  · rintro ⟨p, q, hpq | hqp, rfl⟩
    · exact ⟨(turn i p, turn i q), List.mem_map_of_mem hpq, rfl⟩
    · refine ⟨(turn i q, turn i p), List.mem_map_of_mem hqp, ?_⟩
      dsimp only [segCode]; rw [min_comm, max_comm]

lemma normalizedKey_congr_sym {s₁ s₂ : List Segment}
    (hsym : ∀ p q : Point, (p, q) ∈ s₁ ∨ (q, p) ∈ s₁ ↔ (p, q) ∈ s₂ ∨ (q, p) ∈ s₂) (i : ℕ) :
    normalizedKey s₁ i = normalizedKey s₂ i := by
  have hpts : ∀ r : Point,
      (r ∈ (s₁.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap fun ⟨a, b⟩ => [a, b]) ↔
      (r ∈ (s₂.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap fun ⟨a, b⟩ => [a, b]) := by
    intro r
    have hm : ∀ s : List Segment,
        (r ∈ (s.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap fun ⟨a, b⟩ => [a, b]) ↔
        ∃ p q, ((p, q) ∈ s ∨ (q, p) ∈ s) ∧ r = turn i p := by
      intro s
      simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨⟨p, q⟩, hpq, heq⟩, hr⟩
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        rcases hr with rfl | rfl
        · exact ⟨p, q, Or.inl hpq, rfl⟩
        · exact ⟨q, p, Or.inr hpq, rfl⟩
      · rintro ⟨p, q, hpq | hqp, rfl⟩
        · exact ⟨(turn i p, turn i q), ⟨(p, q), hpq, rfl⟩, Or.inl rfl⟩
        · exact ⟨(turn i q, turn i p), ⟨(q, p), hqp, rfl⟩, Or.inr rfl⟩
    rw [hm s₁, hm s₂]
    exact exists_congr fun p => exists_congr fun q => and_congr_left fun _ => hsym p q
  have hmin_eq : ∀ (l₁ l₂ : List ℤ), (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.min? = l₂.min? := by
    intro l₁ l₂ h
    by_cases h1 : l₁ = []
    · have h2 : l₂ = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
        by have := (h x).mpr hx; simp [h1] at this
      simp [h1, h2]
    · have h2 : l₂ ≠ [] := fun he => h1 (List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
        by have := (h x).mp hx; simp [he] at this)
      obtain ⟨m₁, hm₁⟩ := exists_min?_of_ne_nil h1
      obtain ⟨m₂, hm₂⟩ := exists_min?_of_ne_nil h2
      rw [hm₁, hm₂]; congr 1
      have m1_in : m₁ ∈ l₁ := List.min?_mem hm₁
      have m2_in : m₂ ∈ l₂ := List.min?_mem hm₂
      have hle1 : m₁ ≤ m₂ := min?_le_of_mem_gen hm₁ ((h m₂).mpr m2_in)
      have hle2 : m₂ ≤ m₁ := min?_le_of_mem_gen hm₂ ((h m₁).mp m1_in)
      omega
  have hcode : segCode s₁ i = segCode s₂ i := by
    funext r; unfold segCode
    have hox : ((s₁.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap (fun ⟨a, b⟩ => [a, b])
        |>.map Prod.fst).min? =
        ((s₂.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap (fun ⟨a, b⟩ => [a, b])
        |>.map Prod.fst).min? :=
      hmin_eq _ _ fun x => by simp only [List.mem_map]; exact exists_congr fun r => and_congr_left fun _ => hpts r
    have hoy : ((s₁.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap (fun ⟨a, b⟩ => [a, b])
        |>.map Prod.snd).min? =
        ((s₂.map fun ⟨p, q⟩ => (turn i p, turn i q)).flatMap (fun ⟨a, b⟩ => [a, b])
        |>.map Prod.snd).min? :=
      hmin_eq _ _ fun y => by simp only [List.mem_map]; exact exists_congr fun r => and_congr_left fun _ => hpts r
    dsimp only; rw [hox, hoy]
  have hmk : ∀ k, k ∈ normalizedKey s₁ i ↔ k ∈ normalizedKey s₂ i := by
    intro k
    rw [normalizedKey_mem_iff s₁ i k, normalizedKey_mem_iff s₂ i k, hcode]
    exact exists_congr fun p => exists_congr fun q => and_congr_left fun _ => hsym p q
  unfold normalizedKey
  dsimp only
  apply (eraseDups_mergeSort_eq_iff _ _).mpr
  intro k
  have hk := hmk k
  unfold normalizedKey at hk; dsimp only at hk
  simpa only [List.mem_mergeSort, List.mem_eraseDups] using hk

lemma normalizedKey_translate {segs : List Segment} (hne : segs ≠ [])
    (i : ℕ) (hi : i < 8) (o : Point) :
    normalizedKey (segs.map fun ⟨p, q⟩ => (p + o, q + o)) i = normalizedKey segs i := by
  let c := turn i o
  let rot1 := segs.map fun ⟨p, q⟩ => (turn i p, turn i q)
  let rot2 := (segs.map fun ⟨p, q⟩ => (p + o, q + o)).map fun ⟨p, q⟩ => (turn i p, turn i q)
  have hrot : rot2 = rot1.map fun ⟨a, b⟩ => (a + c, b + c) := by
    simp [rot1, rot2, c, List.map_map, Function.comp, turn_add hi]
  let pts1 := rot1.flatMap fun ⟨a, b⟩ => [a, b]
  let pts2 := rot2.flatMap fun ⟨a, b⟩ => [a, b]
  have hpts_ne : pts1 ≠ [] := by
    rcases segs with _ | ⟨⟨p, q⟩, _⟩
    · contradiction
    · simp [pts1, rot1]
  have hpts2 : pts2 = pts1.map (· + c) := by
    dsimp [pts1, pts2]; rw [hrot]
    induction rot1 with
    | nil => rfl
    | cons ab rest ih => rcases ab with ⟨a, b⟩; simp [ih]
  have hox : (pts2.map Prod.fst).min?.getD 0 = (pts1.map Prod.fst).min?.getD 0 + c.1 := by
    have : pts2.map Prod.fst = (pts1.map Prod.fst).map (· + c.1) := by
      rw [hpts2, List.map_map, List.map_map]; rfl
    rw [this]; exact list_min?_shift _ (by simpa using hpts_ne) c.1
  have hoy : (pts2.map Prod.snd).min?.getD 0 = (pts1.map Prod.snd).min?.getD 0 + c.2 := by
    have : pts2.map Prod.snd = (pts1.map Prod.snd).map (· + c.2) := by
      rw [hpts2, List.map_map, List.map_map]; rfl
    rw [this]; exact list_min?_shift _ (by simpa using hpts_ne) c.2
  have hedges_eq :
      let ox1 := (pts1.map Prod.fst).min?.getD 0
      let oy1 := (pts1.map Prod.snd).min?.getD 0
      let ox2 := (pts2.map Prod.fst).min?.getD 0
      let oy2 := (pts2.map Prod.snd).min?.getD 0
      let c1 := fun p : Point => Nat.pair (p.1 - ox1).toNat (p.2 - oy1).toNat
      let c2 := fun p : Point => Nat.pair (p.1 - ox2).toNat (p.2 - oy2).toNat
      (rot2.map fun ⟨p, q⟩ => Nat.pair (min (c2 p) (c2 q)) (max (c2 p) (c2 q))) =
      (rot1.map fun ⟨p, q⟩ => Nat.pair (min (c1 p) (c1 q)) (max (c1 p) (c1 q))) := by
    dsimp only; rw [hox, hoy, hrot, List.map_map]
    congr 1; funext ⟨a, b⟩; dsimp only
    dsimp only [Function.comp]
    have h1 : (a + c).1 - ((pts1.map Prod.fst).min?.getD 0 + c.1) =
        a.1 - (pts1.map Prod.fst).min?.getD 0 := by dsimp; omega
    have h2 : (a + c).2 - ((pts1.map Prod.snd).min?.getD 0 + c.2) =
        a.2 - (pts1.map Prod.snd).min?.getD 0 := by dsimp; omega
    have h3 : (b + c).1 - ((pts1.map Prod.fst).min?.getD 0 + c.1) =
        b.1 - (pts1.map Prod.fst).min?.getD 0 := by dsimp; omega
    have h4 : (b + c).2 - ((pts1.map Prod.snd).min?.getD 0 + c.2) =
        b.2 - (pts1.map Prod.snd).min?.getD 0 := by dsimp; omega
    rw [h1, h2, h3, h4]
  unfold normalizedKey; dsimp only
  exact congrArg (fun l : List ℕ => l.eraseDups.mergeSort) hedges_eq

lemma normalizedKey_turn (segs : List Segment) {i j k : ℕ}
    (hijk : ∀ p, turn i (turn j p) = turn k p) :
    normalizedKey (segs.map fun ⟨p, q⟩ => (turn j p, turn j q)) i = normalizedKey segs k := by
  unfold normalizedKey; dsimp only
  have hrot : ((segs.map fun ⟨p, q⟩ => (turn j p, turn j q)).map
      fun ⟨p, q⟩ => (turn i p, turn i q)) =
      segs.map fun ⟨p, q⟩ => (turn k p, turn k q) := by
    simp [List.map_map, Function.comp, hijk]
  simp only [hrot]

/-- `canonical` is a complete invariant of `congruent` on nonempty edge lists! -/
lemma canonical_eq_iff_congruent {b₁ b₂ : Bonds} {e₁ e₂ : List Segment}
    (hne₁ : e₁ ≠ []) (_hne₂ : e₂ ≠ [])
    (hb₁ : ∀ p q, (p, q) ∈ b₁ ↔ (p, q) ∈ e₁ ∨ (q, p) ∈ e₁)
    (hb₂ : ∀ p q, (p, q) ∈ b₂ ↔ (p, q) ∈ e₂ ∨ (q, p) ∈ e₂) :
    canonical e₁ = canonical e₂ ↔ congruent b₁ b₂ := by
  have min_eq_of_mem : ∀ (l₁ l₂ : List Key),
      l₁ ≠ [] → (∀ k, k ∈ l₁ ↔ k ∈ l₂) → l₁.min?.getD [] = l₂.min?.getD [] := by
    intro l₁ l₂ h1 h
    have h2 : l₂ ≠ [] := fun he => h1 (List.eq_nil_iff_forall_not_mem.mpr fun k hk =>
      by have := (h k).mp hk; simp [he] at this)
    obtain ⟨m₁, hm₁⟩ := exists_min?_of_ne_nil h1
    obtain ⟨m₂, hm₂⟩ := exists_min?_of_ne_nil h2
    rw [hm₁, hm₂]; dsimp
    have le1 : m₁ ≤ m₂ := min?_le_of_mem_gen hm₁ ((h m₂).mpr (List.min?_mem hm₂))
    have le2 : m₂ ≤ m₁ := min?_le_of_mem_gen hm₂ ((h m₁).mp (List.min?_mem hm₁))
    exact le_antisymm le1 le2
  constructor
  · intro hcan
    have hneL : ∀ s : List Segment, (List.range 8).map (normalizedKey s) ≠ [] := by simp
    obtain ⟨m₁, hm₁⟩ := exists_min?_of_ne_nil (hneL e₁)
    obtain ⟨m₂, hm₂⟩ := exists_min?_of_ne_nil (hneL e₂)
    unfold canonical at hcan
    rw [hm₁, hm₂] at hcan; dsimp at hcan
    have mem₁ := List.min?_mem hm₁; have mem₂ := List.min?_mem hm₂
    rw [List.mem_map] at mem₁ mem₂
    rcases mem₁ with ⟨i₁, hi₁, hki₁⟩
    rcases mem₂ with ⟨i₂, hi₂, hki₂⟩
    rw [List.mem_range] at hi₁ hi₂
    have hnkeq : normalizedKey e₁ i₁ = normalizedKey e₂ i₂ := hki₁.trans (hcan.trans hki₂.symm)
    -- Extract the shifts `(ox₁, oy₁)` and `(ox₂, oy₂)` and construct the explicit `affineIsom`!
    let pts₁ := (e₁.map fun ⟨p, q⟩ => (turn i₁ p, turn i₁ q)).flatMap fun ⟨a, b⟩ => [a, b]
    let pts₂ := (e₂.map fun ⟨p, q⟩ => (turn i₂ p, turn i₂ q)).flatMap fun ⟨a, b⟩ => [a, b]
    let o₁ : Point := ((pts₁.map Prod.fst).min?.getD 0, (pts₁.map Prod.snd).min?.getD 0)
    let o₂ : Point := ((pts₂.map Prod.fst).min?.getD 0, (pts₂.map Prod.snd).min?.getD 0)
    let code₁ : Point → ℕ := fun p => Nat.pair (p.1 - o₁.1).toNat (p.2 - o₁.2).toNat
    let code₂ : Point → ℕ := fun p => Nat.pair (p.1 - o₂.1).toNat (p.2 - o₂.2).toNat
    have hi₂' := invTurn_lt hi₂
    obtain ⟨j, hj, hj_eq⟩ := turn_comp hi₂' hi₁
    let sh : Point := turn (invTurn i₂) (o₂ - o₁)
    let t : Point ≃ Point := affineIsom j hj sh
    have ht_rot : ∀ p : Point, turn i₂ (t p) - o₂ = turn i₁ p - o₁ := by
      intro p
      dsimp [t, affineIsom, sh]
      rw [turn_add hi₂, ← hj_eq, invTurn_turn hi₂, invTurn_turn hi₂]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> omega
    have hge₁ : ∀ {p q : Point}, (p, q) ∈ e₁ ∨ (q, p) ∈ e₁ →
        o₁.1 ≤ (turn i₁ p).1 ∧ o₁.2 ≤ (turn i₁ p).2 := by
      intro p q hpq
      have hmp : turn i₁ p ∈ pts₁ := by
        dsimp [pts₁]; rw [List.mem_flatMap]
        rcases hpq with h | h
        · exact ⟨(turn i₁ p, turn i₁ q), List.mem_map_of_mem h, by simp⟩
        · exact ⟨(turn i₁ q, turn i₁ p), List.mem_map_of_mem h, by simp⟩
      exact ⟨list_min?_le_of_mem (List.mem_map_of_mem (f := Prod.fst) hmp),
             list_min?_le_of_mem (List.mem_map_of_mem (f := Prod.snd) hmp)⟩
    have hge₂ : ∀ {p q : Point}, (p, q) ∈ e₂ ∨ (q, p) ∈ e₂ →
        o₂.1 ≤ (turn i₂ p).1 ∧ o₂.2 ≤ (turn i₂ p).2 := by
      intro p q hpq
      have hmp : turn i₂ p ∈ pts₂ := by
        dsimp [pts₂]; rw [List.mem_flatMap]
        rcases hpq with h | h
        · exact ⟨(turn i₂ p, turn i₂ q), List.mem_map_of_mem h, by simp⟩
        · exact ⟨(turn i₂ q, turn i₂ p), List.mem_map_of_mem h, by simp⟩
      exact ⟨list_min?_le_of_mem (List.mem_map_of_mem (f := Prod.fst) hmp),
             list_min?_le_of_mem (List.mem_map_of_mem (f := Prod.snd) hmp)⟩
    have minmax_eq : ∀ {a b c d : ℕ},
        Nat.pair (min a b) (max a b) = Nat.pair (min c d) (max c d) →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
      intro a b c d h
      have h1 := (Nat.pair_eq_pair.mp h).1; have h2 := (Nat.pair_eq_pair.mp h).2
      omega
    have code_eq : ∀ {p r : Point},
        o₁.1 ≤ (turn i₁ p).1 → o₁.2 ≤ (turn i₁ p).2 →
        o₂.1 ≤ (turn i₂ r).1 → o₂.2 ≤ (turn i₂ r).2 →
        code₁ (turn i₁ p) = code₂ (turn i₂ r) → t p = r := by
      intro p r x1 y1 x2 y2 hc
      obtain ⟨hx, hy⟩ := Nat.pair_eq_pair.mp hc
      have hsub : turn i₁ p - o₁ = turn i₂ r - o₂ := by ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> omega
      have htr : turn i₂ (t p) = turn i₂ r := by
        have := (ht_rot p).trans hsub
        ext <;> (rw [Prod.ext_iff] at this; dsimp at this; omega)
      have := congrArg (turn (invTurn i₂)) htr
      rwa [turn_invTurn hi₂, turn_invTurn hi₂] at this
    refine ⟨t, affineIsom_neighbors hj sh, fun p q => ?_⟩
    rw [hb₁, hb₂]
    constructor
    · intro hpq
      let k := Nat.pair (min (code₁ (turn i₁ p)) (code₁ (turn i₁ q)))
                        (max (code₁ (turn i₁ p)) (code₁ (turn i₁ q)))
      have hk1 : k ∈ normalizedKey e₁ i₁ :=
        (normalizedKey_mem_iff e₁ i₁ k).mpr ⟨p, q, hpq, rfl⟩
      rw [hnkeq, normalizedKey_mem_iff e₂ i₂ k] at hk1
      rcases hk1 with ⟨r, s, hrs, hk2⟩
      have gp := hge₁ hpq; have gq := hge₁ hpq.symm
      have gr := hge₂ hrs; have gs := hge₂ hrs.symm
      rcases minmax_eq hk2 with ⟨eA, eB⟩ | ⟨eA, eB⟩
      · rw [code_eq gp.1 gp.2 gr.1 gr.2 eA, code_eq gq.1 gq.2 gs.1 gs.2 eB]; exact hrs
      · rw [code_eq gp.1 gp.2 gs.1 gs.2 eA, code_eq gq.1 gq.2 gr.1 gr.2 eB]; exact hrs.symm
    · intro htpq
      let k := Nat.pair (min (code₂ (turn i₂ (t p))) (code₂ (turn i₂ (t q))))
                        (max (code₂ (turn i₂ (t p))) (code₂ (turn i₂ (t q))))
      have hk2 : k ∈ normalizedKey e₂ i₂ :=
        (normalizedKey_mem_iff e₂ i₂ k).mpr ⟨t p, t q, htpq, rfl⟩
      rw [← hnkeq, normalizedKey_mem_iff e₁ i₁ k] at hk2
      rcases hk2 with ⟨r, s, hrs, hk1⟩
      have gp := hge₂ htpq; have gq := hge₂ htpq.symm
      have gr := hge₁ hrs; have gs := hge₁ hrs.symm
      rcases minmax_eq hk1.symm with ⟨eA, eB⟩ | ⟨eA, eB⟩
      · have er := t.injective (code_eq gr.1 gr.2 gp.1 gp.2 eA)
        have es := t.injective (code_eq gs.1 gs.2 gq.1 gq.2 eB)
        subst er; subst es; exact hrs
      · have er := t.injective (code_eq gr.1 gr.2 gq.1 gq.2 eA)
        have es := t.injective (code_eq gs.1 gs.2 gp.1 gp.2 eB)
        subst er; subst es; exact hrs.symm
  · rintro ⟨t, htnb, htb⟩
    obtain ⟨j, hj, o, hto⟩ := grid_isom_classify t htnb
    let e₁' := (e₁.map fun ⟨p, q⟩ => (turn j p, turn j q)).map fun ⟨p, q⟩ => (p + o, q + o)
    have hsym : ∀ p q, (p, q) ∈ e₁' ∨ (q, p) ∈ e₁' ↔ (p, q) ∈ e₂ ∨ (q, p) ∈ e₂ := by
      intro p q
      rw [← hb₂]
      have hmem : ∀ a b, (a, b) ∈ e₁' ↔ (t.symm a, t.symm b) ∈ e₁ := by
        intro a b
        simp only [e₁', List.mem_map]
        constructor
        · rintro ⟨⟨x, y⟩, ⟨⟨u, v⟩, huv, he1⟩, he2⟩
          simp only [Prod.mk.injEq] at he1 he2
          have hu : u = t.symm a := t.injective (by rw [t.apply_symm_apply, hto, he1.1, he2.1])
          have hv : v = t.symm b := t.injective (by rw [t.apply_symm_apply, hto, he1.2, he2.2])
          rwa [← hu, ← hv]
        · intro h
          refine ⟨(turn j (t.symm a), turn j (t.symm b)),
            ⟨(t.symm a, t.symm b), h, rfl⟩, ?_⟩
          have ea : turn j (t.symm a) + o = a := by rw [← hto, t.apply_symm_apply]
          have eb : turn j (t.symm b) + o = b := by rw [← hto, t.apply_symm_apply]
          exact Prod.ext ea eb
      rw [hmem p q, hmem q p, ← hb₁, htb]; simp
    have hkey : ∀ i < 8, normalizedKey e₂ i = normalizedKey e₁' i :=
      fun i _ => (normalizedKey_congr_sym hsym i).symm
    unfold canonical
    refine min_eq_of_mem _ _ (by simp) fun k => ?_
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨r', hr', hr'_eq⟩ : ∃ r' < 8, ∀ p, turn r' (turn j p) = turn i p := by
        obtain ⟨m, hm, hm_eq⟩ := turn_comp hi (invTurn_lt hj)
        exact ⟨m, hm, fun p => by rw [← hm_eq, turn_invTurn hj]⟩
      refine ⟨r', hr', ?_⟩
      rw [hkey r' hr', normalizedKey_translate (by simpa using hne₁) r' hr' o,
        normalizedKey_turn e₁ hr'_eq]
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨r, hr, hr_eq⟩ := turn_comp hi hj
      refine ⟨r, hr, ?_⟩
      rw [hkey i hi, normalizedKey_translate (by simpa using hne₁) i hi o,
        normalizedKey_turn e₁ hr_eq]

open OMA.S_mo_428499

/-! ### Section 4: Hinge codes, soundness & completeness of `develop`, and `Mesh ≃ computedKeys` -/

def hingePairAt (e d : ℕ) : Option Pairing :=
  match (cellsOf 2).filter (fun f => containsWord f e) with
  | [a, b, c] =>
      match d with
      | 1 => some (a, b)
      | 2 => some (a, c)
      | 3 => some (b, c)
      | _ => none
  | _ => none

lemma hinges_eq (n : ℕ) :
    hinges n = (List.range (cellsOf 1).length).filterMap fun i =>
      hingePairAt ((cellsOf 1).getD i 0) (n / 4 ^ i % 4) := by
  unfold hinges hingePairAt
  have haux : ∀ (l : List ℕ) (k : ℕ),
      (l.zipIdx k).filterMap (fun ⟨e, i⟩ => hingePairAt e (n / 4 ^ i % 4)) =
      (List.range' k l.length).filterMap (fun i =>
        hingePairAt (l.getD (i - k) 0) (n / 4 ^ i % 4)) := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro k
        simp only [List.zipIdx_cons, List.filterMap_cons, List.length_cons, List.range'_succ,
          Nat.sub_self, List.getD_cons_zero, ih (k + 1)]
        have hfm : List.filterMap (fun i => hingePairAt (xs.getD (i - (k + 1)) 0) (n / 4 ^ i % 4))
            (List.range' (k + 1) xs.length) =
            List.filterMap (fun i => hingePairAt ((x :: xs).getD (i - k) 0) (n / 4 ^ i % 4))
            (List.range' (k + 1) xs.length) := by
          refine List.filterMap_congr fun i hi => ?_
          rw [List.mem_range'] at hi
          rw [show i - k = (i - (k + 1)) + 1 by omega, List.getD_cons_succ]
        rw [hfm]
  have h := haux (cellsOf 1) 0
  simp only [List.range'_eq_map_range, zero_add, List.map_id', Nat.sub_zero] at h
  exact h

lemma hingePairAt_mem {e d : ℕ} (he : e ∈ cellsOf 1) {pr : Pairing}
    (h : hingePairAt e d = some pr) :
    pr.1 ∈ (cellsOf 2).filter (fun f => containsWord f e) ∧
    pr.2 ∈ (cellsOf 2).filter (fun f => containsWord f e) ∧
    pr.1 ≠ pr.2 := by
  obtain ⟨a, b, c, htr, _, _, _, hab, hac, hbc⟩ := edgeTriple_spec he
  unfold hingePairAt at h
  rw [htr] at h
  match d with
  | 1 => cases h; exact ⟨by rw [htr]; simp, by rw [htr]; simp, hab⟩
  | 2 => cases h; exact ⟨by rw [htr]; simp, by rw [htr]; simp, hac⟩
  | 3 => cases h; exact ⟨by rw [htr]; simp, by rw [htr]; simp, hbc⟩
  | 0 => cases h
  | _ + 4 => cases h

lemma mem_hinges_edge {n : ℕ} {pr : Pairing} (hpr : pr ∈ hinges n) :
    ∃ i < (cellsOf 1).length,
      let e := (cellsOf 1).getD i 0
      e ∈ cellsOf 1 ∧
      hingePairAt e (n / 4 ^ i % 4) = some pr ∧
      pr.1 ∈ (cellsOf 2).filter (fun f => containsWord f e) ∧
      pr.2 ∈ (cellsOf 2).filter (fun f => containsWord f e) ∧
      pr.1 ≠ pr.2 := by
  rw [hinges_eq, List.mem_filterMap] at hpr
  rcases hpr with ⟨i, hi, hpa⟩
  rw [List.mem_range] at hi
  have he : (cellsOf 1).getD i 0 ∈ cellsOf 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  obtain ⟨h1, h2, hne⟩ := hingePairAt_mem he hpa
  exact ⟨i, hi, he, hpa, h1, h2, hne⟩

lemma hinges_nodup (n : ℕ) : (hinges n).Nodup := by
  rw [hinges_eq]
  have aux : ∀ {l : List ℕ}, l.Nodup →
      (∀ i ∈ l, i < (cellsOf 1).length) →
      (l.filterMap fun i => hingePairAt ((cellsOf 1).getD i 0) (n / 4 ^ i % 4)).Nodup := by
    intro l hl hlt
    induction l with
    | nil => exact List.nodup_nil
    | cons i xs ih =>
        rw [List.nodup_cons] at hl
        have hi : i < (cellsOf 1).length := hlt i List.mem_cons_self
        have hxs : ∀ j ∈ xs, j < (cellsOf 1).length := fun j hj => hlt j (List.mem_cons_of_mem _ hj)
        rw [List.filterMap_cons]
        cases hfi : hingePairAt ((cellsOf 1).getD i 0) (n / 4 ^ i % 4) with
        | none => exact ih hl.2 hxs
        | some pr =>
            rw [List.nodup_cons]
            refine ⟨?_, ih hl.2 hxs⟩
            rw [List.mem_filterMap]
            rintro ⟨j, hj, hfj⟩
            have hjl := hxs j hj
            have hei : (cellsOf 1).getD i 0 ∈ cellsOf 1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
            have hej : (cellsOf 1).getD j 0 ∈ cellsOf 1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]; exact List.getElem_mem hjl
            obtain ⟨p1, p2, pne⟩ := hingePairAt_mem hei hfi
            obtain ⟨q1, q2, _⟩ := hingePairAt_mem hej hfj
            rw [List.mem_filter] at p1 p2 q1 q2
            let f := faceOfWord pr.1 p1.1; let h := faceOfWord pr.2 p2.1
            have hfw : faceWord f = pr.1 := faceWord_faceOfWord _ _
            have hhw : faceWord h = pr.2 := faceWord_faceOfWord _ _
            have hfne : f ≠ h := fun e => pne (by rw [← hfw, ← hhw, e])
            have heeq := unique_edge_of_shared hfne hei hej
              (hfw.symm ▸ p1.2) (hhw.symm ▸ p2.2) (hfw.symm ▸ q1.2) (hhw.symm ▸ q2.2)
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
              List.getElem?_eq_getElem hjl, Option.getD_some] at heeq
            have hij : i = j := (nodup_cellsOf 1).getElem_inj_iff.mp heeq
            exact hl.1 (hij ▸ hj)
  exact aux List.nodup_range (fun _ h => List.mem_range.mp h)

lemma hinges_asym (n : ℕ) {a b : ℕ} (h : (a, b) ∈ hinges n) : (b, a) ∉ hinges n := by
  intro hba
  obtain ⟨i, hi, hei, hpi, p1, p2, pne⟩ := mem_hinges_edge h
  obtain ⟨j, hj, hej, hqj, q1, q2, _⟩ := mem_hinges_edge hba
  rw [List.mem_filter] at p1 p2 q1 q2
  let f := faceOfWord a p1.1; let fh := faceOfWord b p2.1
  have hfw : faceWord f = a := faceWord_faceOfWord _ _
  have hhw : faceWord fh = b := faceWord_faceOfWord _ _
  have hfne : f ≠ fh := fun e => pne (by rw [← hfw, ← hhw, e])
  have heeq := unique_edge_of_shared hfne hei hej
    (hfw.symm ▸ p1.2) (hhw.symm ▸ p2.2) (hfw.symm ▸ q2.2) (hhw.symm ▸ q1.2)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] at heeq
  have hij : i = j := (nodup_cellsOf 1).getElem_inj_iff.mp heeq
  subst hij
  rw [hpi] at hqj; simp only [Option.some.injEq, Prod.mk.injEq] at hqj
  exact pne hqj.1

lemma mem_hinges_faces {n : ℕ} {pr : Pairing} (h : pr ∈ hinges n) :
    pr.1 ∈ cellsOf 2 ∧ pr.2 ∈ cellsOf 2 ∧ pr.1 ≠ pr.2 := by
  obtain ⟨_, _, _, _, h1, h2, hne⟩ := mem_hinges_edge h
  exact ⟨(List.mem_filter.mp h1).1, (List.mem_filter.mp h2).1, hne⟩

def graphOfHinges (n : ℕ) : SimpleGraph Face where
  Adj f h := (faceWord f, faceWord h) ∈ hinges n ∨ (faceWord h, faceWord f) ∈ hinges n
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by
    rcases h with hm | hm <;> exact (mem_hinges_faces hm).2.2 rfl⟩

lemma card_edgeFinset_graphOfHinges (n : ℕ) [Fintype (graphOfHinges n).edgeSet] :
    (graphOfHinges n).edgeFinset.card = (hinges n).length := by
  let toEdge : {pr : Pairing // pr ∈ hinges n} → (graphOfHinges n).edgeFinset := fun ⟨pr, hpr⟩ => by
    have hf := mem_hinges_faces hpr
    have h1 : pr.1 ∈ cellsOf 2 := hf.1
    have h2 : pr.2 ∈ cellsOf 2 := hf.2.1
    refine ⟨s(faceOfWord pr.1 h1, faceOfWord pr.2 h2), ?_⟩
    rw [SimpleGraph.mem_edgeFinset]; change (graphOfHinges n).Adj _ _
    dsimp [graphOfHinges]
    rw [faceWord_faceOfWord, faceWord_faceOfWord]
    exact Or.inl hpr
  have hinj : Function.Injective toEdge := by
    rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
    apply Subtype.ext
    have hs := Subtype.ext_iff.mp heq
    dsimp [toEdge] at hs
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have ea := congrArg faceWord e1; have eb := congrArg faceWord e2
      simp only [faceWord_faceOfWord] at ea eb; exact Prod.ext ea eb
    · have ea := congrArg faceWord e1; have eb := congrArg faceWord e2
      simp only [faceWord_faceOfWord] at ea eb
      subst ea; subst eb
      exact absurd h₂ (hinges_asym n h₁)
  have hsurj : Function.Surjective toEdge := by
    rintro ⟨e, he⟩
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ f h =>
        rcases he with hm | hm
        · refine ⟨⟨(faceWord f, faceWord h), hm⟩, Subtype.ext ?_⟩
          dsimp [toEdge]; simp only [faceOfWord_faceWord]
        · refine ⟨⟨(faceWord h, faceWord f), hm⟩, Subtype.ext ?_⟩
          dsimp [toEdge]; simp only [faceOfWord_faceWord]; exact Sym2.eq_swap
  have hcard := Fintype.card_of_bijective ⟨hinj, hsurj⟩
  rw [Fintype.card_coe] at hcard
  have hl : Fintype.card {pr : Pairing // pr ∈ hinges n} = (hinges n).length := by
    have h1 : Fintype.card {pr : Pairing // pr ∈ hinges n} =
        Fintype.card {pr : Pairing // pr ∈ (hinges n).toFinset} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)
    rw [h1, Fintype.card_coe, List.toFinset_card_of_nodup (hinges_nodup n)]
  exact hcard.symm.trans hl

/-- Encode any `allowed` graph `g` as a base-4 number `n < 4 ^ 32` with `graphOfHinges n = g`. -/
noncomputable def codeDigit (g : SimpleGraph Face) (e : ℕ) : ℕ := by
  classical
  exact match (cellsOf 2).filter (fun f => containsWord f e) with
    | [a, b, c] =>
        if ha : a ∈ cellsOf 2 then
          if hb : b ∈ cellsOf 2 then
            if hc : c ∈ cellsOf 2 then
              if g.Adj (faceOfWord a ha) (faceOfWord b hb) then 1
              else if g.Adj (faceOfWord a ha) (faceOfWord c hc) then 2
              else if g.Adj (faceOfWord b hb) (faceOfWord c hc) then 3
              else 0
            else 0
          else 0
        else 0
    | _ => 0

lemma codeDigit_lt (g : SimpleGraph Face) (e : ℕ) : codeDigit g e < 4 := by
  unfold codeDigit
  split
  · split_ifs <;> omega
  · omega

noncomputable def packBase4 : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 4 * packBase4 ds

lemma packBase4_lt : ∀ {l : List ℕ}, (∀ d ∈ l, d < 4) → packBase4 l < 4 ^ l.length
  | [], _ => by simp [packBase4]
  | d :: ds, h => by
      have hd := h d List.mem_cons_self
      have hds := packBase4_lt (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [packBase4, List.length_cons, Nat.pow_succ]; omega

lemma packBase4_digit : ∀ (l : List ℕ) (i : ℕ),
    (∀ d ∈ l, d < 4) → i < l.length → packBase4 l / 4 ^ i % 4 = l.getD i 0
  | [], _, _, hi => by simp at hi
  | d :: ds, 0, h, _ => by
      have hd := h d List.mem_cons_self
      simp only [packBase4, pow_zero, Nat.div_one, List.getD_cons_zero]; omega
  | d :: ds, i + 1, h, hi => by
      have hd := h d List.mem_cons_self
      simp only [packBase4, List.length_cons] at hi ⊢
      have hdiv : (d + 4 * packBase4 ds) / 4 ^ (i + 1) = packBase4 ds / 4 ^ i := by
        rw [show 4 ^ (i + 1) = 4 * 4 ^ i by ring, ← Nat.div_div_eq_div_mul]
        have : (d + 4 * packBase4 ds) / 4 = packBase4 ds := by omega
        rw [this]
      rw [hdiv, List.getD_cons_succ]
      exact packBase4_digit ds i (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega)

noncomputable def codeOfAllowed (g : SimpleGraph Face) : ℕ :=
  packBase4 ((cellsOf 1).map (codeDigit g))

lemma codeOfAllowed_lt (g : SimpleGraph Face) : codeOfAllowed g < 4 ^ 32 := by
  have h := packBase4_lt (l := (cellsOf 1).map (codeDigit g)) (by
    intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨e, _, rfl⟩; exact codeDigit_lt g e)
  simpa [codeOfAllowed, cellsOf1_length] using h

lemma codeOfAllowed_digit (g : SimpleGraph Face) {i : ℕ} (hi : i < (cellsOf 1).length) :
    codeOfAllowed g / 4 ^ i % 4 = codeDigit g ((cellsOf 1).getD i 0) := by
  unfold codeOfAllowed
  rw [packBase4_digit _ i (by
    intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨e, _, rfl⟩; exact codeDigit_lt g e)
    (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

lemma graphOfHinges_codeOfAllowed {g : SimpleGraph Face} (hg : allowed g) :
    graphOfHinges (codeOfAllowed g) = g := by
  classical
  have edge_shared : ∀ {e a b : ℕ} (he : e ∈ cellsOf 1)
      (ha : a ∈ (cellsOf 2).filter (fun x => containsWord x e))
      (hb : b ∈ (cellsOf 2).filter (fun x => containsWord x e)) (hne : a ≠ b),
      ∃ u w : Vertex,
        shared (faceOfWord a (List.mem_filter.mp ha).1)
               (faceOfWord b (List.mem_filter.mp hb).1) u w := by
    intro e a b he ha hb hne
    obtain ⟨v₁, v₂, _, _, _, _, hst, c1a, c1b, c2a, c2b⟩ := sharedCorners_of_edge he ha hb hne
    refine ⟨vtxOfNat v₁, vtxOfNat v₂, (cubeStep_iff v₁ v₂).mp hst, ?_, ?_, ?_, ?_⟩ <;>
      (rw [← containsCorner_iff, faceWord_faceOfWord]; assumption)
  have common_shared : ∀ {e : ℕ} (he : e ∈ cellsOf 1) {a b c : ℕ}
      (htr : (cellsOf 2).filter (fun x => containsWord x e) = [a, b, c])
      (ha : a ∈ cellsOf 2) (hb : b ∈ cellsOf 2) (hc : c ∈ cellsOf 2)
      (hab : a ≠ b),
      ∃ u w : Vertex,
        shared (faceOfWord a ha) (faceOfWord b hb) u w ∧
        shared (faceOfWord a ha) (faceOfWord c hc) u w ∧
        shared (faceOfWord b hb) (faceOfWord c hc) u w := by
    intro e he a b c htr ha hb hc hab
    have ma : a ∈ (cellsOf 2).filter (fun x => containsWord x e) := by rw [htr]; simp
    have mb : b ∈ (cellsOf 2).filter (fun x => containsWord x e) := by rw [htr]; simp
    have mc : c ∈ (cellsOf 2).filter (fun x => containsWord x e) := by rw [htr]; simp
    obtain ⟨u, w, hsh⟩ := edge_shared he ma mb hab
    -- Show `u, w` also lie on `faceOfWord c hc` via `containsWord_iff`!
    have honc : ∀ z : Vertex, onFace z (faceOfWord a ha) → onFace z (faceOfWord b hb) →
        onFace z (faceOfWord c hc) := by
      intro z hza hzb i bv hci
      have hcw_c := (containsWord_iff c e).mp (List.mem_filter.mp mc).2 i bv hci
      -- Since `cellOfWord e` has only 1 `none` and `a ≠ b`, either `a` or `b` has `some bv` at `i`!
      by_cases hai : (faceOfWord a ha).val i = some bv
      · exact hza i bv hai
      · have hbi : (faceOfWord b hb).val i = some bv := by
          cases hfb : (faceOfWord b hb).val i with
          | some bv' =>
              have := (containsWord_iff b e).mp (List.mem_filter.mp mb).2 i bv' hfb
              rw [hcw_c] at this; exact this.symm
          | none =>
              have hfa : (faceOfWord a ha).val i = none := by
                cases hfa' : (faceOfWord a ha).val i with
                | none => rfl
                | some bv' =>
                    have := (containsWord_iff a e).mp (List.mem_filter.mp ma).2 i bv' hfa'
                    rw [hcw_c] at this; exact absurd (hfa'.trans this.symm) hai
              -- Then `e` has `none` at some `j ≠ i`, where both `a` and `b` also have `none`, forcing `a = b`!
              obtain ⟨j, hje⟩ : ∃ j : Fin 4, cellOfWord e j = none := by
                have hcard := ((mem_cellsOf_iff 1 e).mp he).2
                obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun j => cellOfWord e j = none).card)
                exact ⟨j, (Finset.mem_filter.mp hj).2⟩
              have hij : j ≠ i := fun h => by rw [h, hcw_c] at hje; cases hje
              have haj : cellOfWord a j = none := by
                cases h' : cellOfWord a j with
                | none => rfl
                | some v => have := (containsWord_iff a e).mp (List.mem_filter.mp ma).2 j v h'; rw [hje] at this; cases this
              have hbj : cellOfWord b j = none := by
                cases h' : cellOfWord b j with
                | none => rfl
                | some v => have := (containsWord_iff b e).mp (List.mem_filter.mp mb).2 j v h'; rw [hje] at this; cases this
              exfalso; apply hab
              have heq_cell : cellOfWord a = cellOfWord b := by
                funext k
                by_cases hki : k = i
                · subst hki; exact hfa.trans hfb.symm
                · by_cases hkj : k = j
                  · subst hkj; exact haj.trans hbj.symm
                  · have hka : cellOfWord a k ≠ none := by
                      intro hkn
                      have hsub : ({i, j, k} : Finset (Fin 4)) ⊆
                          Finset.univ.filter (fun r => cellOfWord a r = none) := by
                        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                        rw [Finset.mem_filter]
                        rcases hr with rfl | rfl | rfl
                        · exact ⟨Finset.mem_univ _, hfa⟩
                        · exact ⟨Finset.mem_univ _, haj⟩
                        · exact ⟨Finset.mem_univ _, hkn⟩
                      have hc3 : ({i, j, k} : Finset (Fin 4)).card = 3 := by
                        rw [Finset.card_insert_of_notMem (by simp [hij.symm, Ne.symm hki]),
                          Finset.card_insert_of_notMem (by simp [Ne.symm hkj]), Finset.card_singleton]
                      have hle := Finset.card_le_card hsub
                      rw [hc3, ((mem_cellsOf_iff 2 a).mp ha).2] at hle; omega
                    have hkb : cellOfWord b k ≠ none := by
                      intro hkn
                      have hsub : ({i, j, k} : Finset (Fin 4)) ⊆
                          Finset.univ.filter (fun r => cellOfWord b r = none) := by
                        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                        rw [Finset.mem_filter]
                        rcases hr with rfl | rfl | rfl
                        · exact ⟨Finset.mem_univ _, hfb⟩
                        · exact ⟨Finset.mem_univ _, hbj⟩
                        · exact ⟨Finset.mem_univ _, hkn⟩
                      have hc3 : ({i, j, k} : Finset (Fin 4)).card = 3 := by
                        rw [Finset.card_insert_of_notMem (by simp [hij.symm, Ne.symm hki]),
                          Finset.card_insert_of_notMem (by simp [Ne.symm hkj]), Finset.card_singleton]
                      have hle := Finset.card_le_card hsub
                      rw [hc3, ((mem_cellsOf_iff 2 b).mp hb).2] at hle; omega
                    obtain ⟨va, hva⟩ := Option.ne_none_iff_exists'.mp hka
                    obtain ⟨vb, hvb⟩ := Option.ne_none_iff_exists'.mp hkb
                    have ea := (containsWord_iff a e).mp (List.mem_filter.mp ma).2 k va hva
                    have eb := (containsWord_iff b e).mp (List.mem_filter.mp mb).2 k vb hvb
                    rw [hva, hvb, ea.symm.trans eb]
              rw [← wordOfCell_cellOfWord ((mem_cellsOf_iff 2 a).mp ha).1,
                  ← wordOfCell_cellOfWord ((mem_cellsOf_iff 2 b).mp hb).1, heq_cell]
        exact hzb i bv hbi
    have uc := honc u hsh.2.1 hsh.2.2.2.1
    have wc := honc w hsh.2.2.1 hsh.2.2.2.2
    exact ⟨u, w, hsh, ⟨hsh.1, hsh.2.1, hsh.2.2.1, uc, wc⟩,
      ⟨hsh.1, hsh.2.2.2.1, hsh.2.2.2.2, uc, wc⟩⟩
  ext f h
  dsimp [graphOfHinges]
  constructor
  · intro hor
    have check : ∀ {x y : Face}, (faceWord x, faceWord y) ∈ hinges (codeOfAllowed g) → g.Adj x y := by
      intro x y hm
      obtain ⟨i, hi, hei, hpa, _, _, _⟩ := mem_hinges_edge hm
      rw [codeOfAllowed_digit g hi] at hpa
      obtain ⟨a, b, c, htr, ha, hb, hc, _, _, _⟩ := edgeTriple_spec hei
      unfold hingePairAt codeDigit at hpa
      simp only [htr, ha, hb, hc, ↓reduceDIte] at hpa
      split_ifs at hpa with h1 h2 h3
      · simp only [Option.some.injEq, Prod.mk.injEq] at hpa
        have hx : x = faceOfWord a ha := faceWord_injective (hpa.1.symm.trans (faceWord_faceOfWord a ha).symm)
        have hy : y = faceOfWord b hb := faceWord_injective (hpa.2.symm.trans (faceWord_faceOfWord b hb).symm)
        rwa [hx, hy]
      · simp only [Option.some.injEq, Prod.mk.injEq] at hpa
        have hx : x = faceOfWord a ha := faceWord_injective (hpa.1.symm.trans (faceWord_faceOfWord a ha).symm)
        have hy : y = faceOfWord c hc := faceWord_injective (hpa.2.symm.trans (faceWord_faceOfWord c hc).symm)
        rwa [hx, hy]
      · simp only [Option.some.injEq, Prod.mk.injEq] at hpa
        have hx : x = faceOfWord b hb := faceWord_injective (hpa.1.symm.trans (faceWord_faceOfWord b hb).symm)
        have hy : y = faceOfWord c hc := faceWord_injective (hpa.2.symm.trans (faceWord_faceOfWord c hc).symm)
        rwa [hx, hy]
    rcases hor with hm | hm
    · exact check hm
    · exact g.adj_symm (check hm)
  · intro hadj
    obtain ⟨u, w, hsh⟩ := hg.2.1 f h hadj
    let e := wordOfCell (edgeCellOf u w)
    have he : e ∈ cellsOf 1 := edgeWordOf_mem hsh.1
    obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem he
    have hgd : (cellsOf 1).getD i 0 = e := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hgi]
    obtain ⟨a, b, c, htr, ha, hb, hc, hab, hac, hbc⟩ := edgeTriple_spec he
    obtain ⟨u', w', sab, sac, sbc⟩ := common_shared he htr ha hb hc hab
    have mf : faceWord f ∈ [a, b, c] := by
      rw [← htr, List.mem_filter]; exact ⟨faceWord_mem f, containsWord_edgeCellOf.mpr ⟨hsh.2.1, hsh.2.2.1⟩⟩
    have mh : faceWord h ∈ [a, b, c] := by
      rw [← htr, List.mem_filter]; exact ⟨faceWord_mem h, containsWord_edgeCellOf.mpr ⟨hsh.2.2.2.1, hsh.2.2.2.2⟩⟩
    have hne : faceWord f ≠ faceWord h := fun eq => g.ne_of_adj hadj (faceWord_injective eq)
    have mk_mem : ∀ pr, hingePairAt e (codeDigit g e) = some pr → pr ∈ hinges (codeOfAllowed g) := by
      intro pr hpr
      rw [hinges_eq, List.mem_filterMap]
      exact ⟨i, List.mem_range.mpr hi, by rwa [codeOfAllowed_digit g hi, hgd]⟩
    let fa := faceOfWord a ha; let fb := faceOfWord b hb; let fc := faceOfWord c hc
    have fa_ne_fc : fa ≠ fc := fun eq => hac (by have := congrArg faceWord eq; simpa [fa, fc, faceWord_faceOfWord] using this)
    have fb_ne_fc : fb ≠ fc := fun eq => hbc (by have := congrArg faceWord eq; simpa [fb, fc, faceWord_faceOfWord] using this)
    have fa_ne_fb : fa ≠ fb := fun eq => hab (by have := congrArg faceWord eq; simpa [fa, fb, faceWord_faceOfWord] using this)
    have not_ab_of_ac : g.Adj fa fc → ¬ g.Adj fa fb := fun h1 h2 => by
      rcases hg.2.2 fa fc fa fb u' w' h1 h2 sac sab with ⟨_, eq⟩ | ⟨eq, _⟩
      · exact fb_ne_fc eq.symm
      · exact fa_ne_fb eq
    have not_ab_of_bc : g.Adj fb fc → ¬ g.Adj fa fb := fun h1 h2 => by
      rcases hg.2.2 fb fc fa fb u' w' h1 h2 sbc sab with ⟨eq, _⟩ | ⟨_, eq⟩
      · exact fa_ne_fb eq.symm
      · exact fa_ne_fc eq.symm
    have not_ac_of_bc : g.Adj fb fc → ¬ g.Adj fa fc := fun h1 h2 => by
      rcases hg.2.2 fb fc fa fc u' w' h1 h2 sbc sac with ⟨eq, _⟩ | ⟨_, eq⟩
      · exact fa_ne_fb eq.symm
      · exact fa_ne_fc eq.symm
    have hp_ab : g.Adj fa fb → (a, b) ∈ hinges (codeOfAllowed g) := fun h1 =>
      mk_mem (a, b) (by
        have h1' : g.Adj (faceOfWord a ha) (faceOfWord b hb) := h1
        unfold hingePairAt codeDigit; simp [htr, ha, hb, hc, h1'])
    have hp_ac : g.Adj fa fc → (a, c) ∈ hinges (codeOfAllowed g) := fun h1 =>
      mk_mem (a, c) (by
        have h0' : ¬ g.Adj (faceOfWord a ha) (faceOfWord b hb) := not_ab_of_ac h1
        have h1' : g.Adj (faceOfWord a ha) (faceOfWord c hc) := h1
        unfold hingePairAt codeDigit; simp [htr, ha, hb, hc, h0', h1'])
    have hp_bc : g.Adj fb fc → (b, c) ∈ hinges (codeOfAllowed g) := fun h1 =>
      mk_mem (b, c) (by
        have h0' : ¬ g.Adj (faceOfWord a ha) (faceOfWord b hb) := not_ab_of_bc h1
        have h0'' : ¬ g.Adj (faceOfWord a ha) (faceOfWord c hc) := not_ac_of_bc h1
        have h1' : g.Adj (faceOfWord b hb) (faceOfWord c hc) := h1
        unfold hingePairAt codeDigit; simp [htr, ha, hb, hc, h0', h0'', h1'])
    have eqf : ∀ {x : Face} {w : ℕ} (hw : w ∈ cellsOf 2), faceWord x = w → x = faceOfWord w hw :=
      fun hw hx => faceWord_injective (hx.trans (faceWord_faceOfWord _ hw).symm)
    have cadj : ∀ {w₁ w₂ : ℕ} (h1 : w₁ ∈ cellsOf 2) (h2 : w₂ ∈ cellsOf 2),
        faceWord f = w₁ → faceWord h = w₂ → g.Adj (faceOfWord w₁ h1) (faceOfWord w₂ h2) := by
      intro w₁ w₂ h1 h2 e1 e2
      have hf' := eqf h1 e1; have hh' := eqf h2 e2
      rwa [← hf', ← hh']
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mf mh
    rcases mf with ef | ef | ef <;> rcases mh with eh | eh | eh
    · exact absurd (ef.trans eh.symm) hne
    · rw [ef, eh]; exact Or.inl (hp_ab (cadj ha hb ef eh))
    · rw [ef, eh]; exact Or.inl (hp_ac (cadj ha hc ef eh))
    · rw [ef, eh]; exact Or.inr (hp_ab (g.adj_symm (cadj hb ha ef eh)))
    · exact absurd (ef.trans eh.symm) hne
    · rw [ef, eh]; exact Or.inl (hp_bc (cadj hb hc ef eh))
    · rw [ef, eh]; exact Or.inr (hp_ac (g.adj_symm (cadj hc ha ef eh)))
    · rw [ef, eh]; exact Or.inr (hp_bc (g.adj_symm (cadj hc hb ef eh)))
    · exact absurd (ef.trans eh.symm) hne

lemma hinges_length_codeOfAllowed {g : SimpleGraph Face} (hg : allowed g) :
    (hinges (codeOfAllowed g)).length = 23 := by
  classical
  have hge := graphOfHinges_codeOfAllowed hg
  have hc := card_edgeFinset_graphOfHinges (codeOfAllowed g)
  have htree : (graphOfHinges (codeOfAllowed g)).IsTree := hge.symm ▸ hg.1
  have hcard := htree.card_edgeFinset
  rw [card_face] at hcard
  omega

/-! ### Completeness of `develop` -/

lemma find?_face_eq {l : List Placed} {p : Placed} {w : ℕ}
    (h : l.find? (fun r => r.face == w) = some p) : p.face = w := by
  have hs := List.find?_some h; exact beq_iff_eq.mp hs

lemma find?_face_of_mem {acc : List Placed} (hnd : (acc.map Placed.face).Nodup)
    {p : Placed} (hp : p ∈ acc) :
    acc.find? (fun q => q.face == p.face) = some p := by
  obtain ⟨q, hq⟩ : ∃ q, acc.find? (fun q => q.face == p.face) = some q :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨p, hp, by simp⟩)
  rw [hq]; congr 1
  have hqm : q ∈ acc := List.mem_of_find?_eq_some hq
  have hqf : q.face = p.face := find?_face_eq hq
  have hinj : ∀ {l : List Placed}, (l.map Placed.face).Nodup →
      ∀ {a b : Placed}, a ∈ l → b ∈ l → a.face = b.face → a = b := by
    intro l hnd' a b ha hb he
    induction l with
    | nil => cases ha
    | cons _ _ ih =>
        rw [List.map_cons, List.nodup_cons] at hnd'
        rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
        · rfl
        · exact absurd (he ▸ List.mem_map_of_mem mb) hnd'.1
        · exact absurd (he.symm ▸ List.mem_map_of_mem ma) hnd'.1
        · exact ih hnd'.2 ma mb
  exact hinj hnd hqm hp hqf

lemma extend_subset (acc : List Placed) (pr : Pairing) :
    ∀ p ∈ acc, p ∈ extend acc pr := by
  intro p hp
  unfold extend; dsimp only
  split
  · exact List.mem_append_right _ hp
  · exact List.mem_append_right _ hp
  · exact hp

lemma foldl_extend_subset (es : List Pairing) :
    ∀ (acc : List Placed) {p : Placed}, p ∈ acc → p ∈ es.foldl extend acc
  | acc, _, hp => by
      induction es generalizing acc with
      | nil => exact hp
      | cons pr rest ih => exact ih (extend acc pr) (extend_subset acc pr _ hp)

lemma list_mapM_eq_some {α β : Type} (l : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ l, f x = some (g x)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp [List.mapM_cons, hx, hxs]

lemma eraseDups_length_of_nodup {α : Type} [BEq α] [LawfulBEq α] {l : List α} (h : l.Nodup) :
    l.eraseDups.length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.nodup_cons] at h
      rw [List.eraseDups_cons, List.length_cons, List.length_cons]
      have hfilt : xs.filter (fun b => !b == x) = xs :=
        List.filter_eq_self.mpr fun y hy => by
          have : (y == x) = false := beq_eq_false_iff_ne.mpr fun e => h.1 (e ▸ hy)
          simp [this]
      rw [hfilt, ih h.2]

lemma eraseDups_len_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : ℕ) (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length
  | 0, l, hl => by cases l with | nil => simp | cons _ _ => simp at hl
  | n + 1, [], _ => by simp
  | n + 1, x :: xs, hl => by
      simp only [List.length_cons] at hl
      rw [List.eraseDups_cons, List.length_cons]
      have hfl : (xs.filter (fun b => !b == x)).length ≤ xs.length := List.length_filter_le _ _
      exact Nat.succ_le_succ (le_trans (eraseDups_len_le n _ (by omega)) hfl)

lemma nodup_aux_of_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : ℕ) {l : List α}, l.length ≤ n → l.eraseDups.length = l.length → l.Nodup
  | 0, l, hl, _ => by cases l with | nil => exact List.nodup_nil | cons _ _ => simp at hl
  | n + 1, [], _, _ => List.nodup_nil
  | n + 1, x :: xs, hl, h => by
      simp only [List.length_cons] at hl
      rw [List.eraseDups_cons, List.length_cons, List.length_cons] at h
      have hle1 : (xs.filter (fun b => !b == x)).eraseDups.length ≤
          (xs.filter (fun b => !b == x)).length := eraseDups_len_le _ _ le_rfl
      have hle2 : (xs.filter (fun b => !b == x)).length ≤ xs.length := List.length_filter_le _ _
      have hnot : x ∉ xs := fun hx => by
        have hlt : (xs.filter (fun b => !b == x)).length < xs.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simp⟩
        omega
      have hfilt : xs.filter (fun b => !b == x) = xs :=
        List.filter_eq_self.mpr fun y hy => by
          have : (y == x) = false := beq_eq_false_iff_ne.mpr fun e => hnot (e ▸ hy)
          simp [this]
      rw [hfilt] at h
      exact List.nodup_cons.mpr ⟨hnot, nodup_aux_of_eraseDups n (by omega) (by omega)⟩

lemma nodup_of_eraseDups_length {α : Type} [BEq α] [LawfulBEq α]
    {l : List α} (h : l.eraseDups.length = l.length) : l.Nodup :=
  nodup_aux_of_eraseDups l.length le_rfl h

theorem develop_complete {b : Bonds} (hb : realizes b) :
    ∃ (n : Fin (4 ^ 32)) (k : Key),
      develop n.val = some k ∧
      encodes ⟨Quot.mk congruent b, b, hb, rfl⟩ k := by
  rcases hb with ⟨g, hgb⟩
  have hg : allowed g := realizesWith_allowed hgb
  rcases hgb with ⟨pos₀, corner₀, htree, hinj₀, hbij₀, hadj₀, hhinge₀, hbonds₀⟩
  obtain ⟨t, tSq, htnb, htSqnb, hsq, htSq0, htroot⟩ :=
    normalize_root (hbij₀ rootFace) (hadj₀ rootFace)
  let pos : Face → Point := fun f => tSq (pos₀ f)
  let corner : Face → Vertex → Point := fun f u => t (corner₀ f u)
  let b' : Bonds := {pq | ∃ f h, g.Adj f h ∧ pos f = pq.1 ∧ pos h = pq.2}
  have hinj : Function.Injective pos := tSq.injective.comp hinj₀
  have hbij : ∀ f, Set.BijOn (corner f) {u | onFace u f} (square (pos f)) := by
    intro f
    refine ⟨fun u hu => (hsq _ _).mp ((hbij₀ f).mapsTo hu),
      fun u hu w hw he => (hbij₀ f).injOn hu hw (t.injective he),
      fun q hq => ?_⟩
    have hq' : t.symm q ∈ square (pos₀ f) := (hsq _ _).mpr (by simpa using hq)
    obtain ⟨u, hu, hcu⟩ := (hbij₀ f).surjOn hq'
    exact ⟨u, hu, by dsimp [corner]; rw [hcu]; simp⟩
  have hadj : ∀ f u w, onFace u f → onFace w f →
      (cubeAdjacent u w ↔ neighbors (corner f u) (corner f w)) :=
    fun f u w hu hw => (hadj₀ f u w hu hw).trans (htnb _ _)
  have hhinge : ∀ f h, g.Adj f h → neighbors (pos f) (pos h) ∧
      ∃ u w, cubeAdjacent u w ∧ onFace u f ∧ onFace u h ∧ onFace w f ∧ onFace w h ∧
        corner f u = corner h u ∧ corner f w = corner h w := by
    intro f h hfh
    obtain ⟨hnb, u, w, h1, h2, h3, h4, h5, c1, c2⟩ := hhinge₀ f h hfh
    exact ⟨(htSqnb _ _).mp hnb, u, w, h1, h2, h3, h4, h5, congrArg t c1, congrArg t c2⟩
  have hreal' : realizesWith g b' :=
    ⟨pos, corner, htree, hinj, hbij, hadj, hhinge, fun _ _ => Iff.rfl⟩
  have hcong : congruent b b' := by
    refine ⟨tSq, htSqnb, fun p q => ?_⟩
    rw [hbonds₀]; change _ ↔ (∃ f h, g.Adj f h ∧ tSq (pos₀ f) = tSq p ∧ tSq (pos₀ h) = tSq q)
    simp [tSq.injective.eq_iff]
  let nval := codeOfAllowed g
  let n : Fin (4 ^ 32) := ⟨nval, codeOfAllowed_lt g⟩
  let es := hinges nval
  have hlen : es.length = 23 := hinges_length_codeOfAllowed hg
  have hges : graphOfHinges nval = g := graphOfHinges_codeOfAllowed hg
  let Agree : List Placed → Prop := fun acc =>
    (acc.map Placed.face).Nodup ∧
    ∀ p ∈ acc, ∃ f : Face, p.face = faceWord f ∧ p.twiceCenter = twiceC (pos f) ∧
      ∀ u, onFace u f → p.corner (natOfVtx u) = corner f u
  have hagree0 : Agree [rootSquare] := by
    refine ⟨by simp, fun p hp => ?_⟩
    rw [List.mem_singleton] at hp; subst hp
    exact ⟨rootFace, faceWord_rootFace.symm, by dsimp [pos]; rw [htSq0]; rfl,
      fun u hu => (htroot u hu).symm⟩
  have hagree_ext : ∀ {acc : List Placed} {pr : Pairing},
      Agree acc → pr ∈ es → Agree (extend acc pr) ∧
      ((∃ p ∈ acc, p.face = pr.1) → ∃ q ∈ extend acc pr, q.face = pr.2) ∧
      ((∃ p ∈ acc, p.face = pr.2) → ∃ q ∈ extend acc pr, q.face = pr.1) := by
    intro acc ⟨w₁, w₂⟩ hacc hpr
    have hm := mem_hinges_edge hpr
    have hw₁ : w₁ ∈ cellsOf 2 := (mem_hinges_faces hpr).1
    have hw₂ : w₂ ∈ cellsOf 2 := (mem_hinges_faces hpr).2.1
    let f₁ := faceOfWord w₁ hw₁; let f₂ := faceOfWord w₂ hw₂
    have hfw₁ : faceWord f₁ = w₁ := faceWord_faceOfWord w₁ hw₁
    have hfw₂ : faceWord f₂ = w₂ := faceWord_faceOfWord w₂ hw₂
    have hadj12 : g.Adj f₁ f₂ := by
      rw [← hges]; change (faceWord f₁, faceWord f₂) ∈ es ∨ _
      rw [hfw₁, hfw₂]; exact Or.inl hpr
    have step : ∀ (x y : Face) (p : Placed),
        g.Adj x y → p ∈ acc → p.face = faceWord x →
        acc.find? (fun r => r.face == faceWord y) = none →
        Agree ((attach p (faceWord y)).toList ++ acc) ∧
          ∃ q ∈ (attach p (faceWord y)).toList ++ acc, q.face = faceWord y := by
      intro x y p hxy hpin hpf hnone
      obtain ⟨x', hpx', htc, hpc⟩ := hacc.2 p hpin
      have hxx' : x' = x := faceWord_injective (hpx'.symm.trans hpf)
      rw [hxx'] at htc hpc
      obtain ⟨_, u, w, huw, hux, huy, hwx, hwy, hcu, hcw⟩ := hhinge x y hxy
      obtain ⟨q, hq, hqf, hqtc, hqc⟩ :=
        attach_complete hinj hbij hadj (g.ne_of_adj hxy) ⟨huw, hux, hwx, huy, hwy⟩
          hcu hcw hpf htc hpc
      rw [hq]; dsimp only [Option.toList]
      have hnotin : faceWord y ∉ acc.map Placed.face := by
        rw [List.mem_map]; rintro ⟨r, hr, hrf⟩
        have := List.find?_eq_none.mp hnone r hr; simp [hrf] at this
      refine ⟨⟨List.nodup_cons.mpr ⟨hqf ▸ hnotin, hacc.1⟩, fun r hr => ?_⟩,
        q, List.mem_cons_self, hqf⟩
      rcases List.mem_cons.mp hr with rfl | mr
      · exact ⟨y, hqf, hqtc, hqc⟩
      · exact hacc.2 r mr
    unfold extend; dsimp only
    cases hf1 : acc.find? (fun r => r.face == w₁) with
    | some p =>
        have hpm := List.mem_of_find?_eq_some hf1
        have hpf : p.face = w₁ := find?_face_eq hf1
        cases hf2 : acc.find? (fun r => r.face == w₂) with
        | none =>
            have hpf' : p.face = faceWord f₁ := hpf.trans hfw₁.symm
            have hf2' : acc.find? (fun r => r.face == faceWord f₂) = none := by rwa [hfw₂]
            obtain ⟨hag, hq2⟩ := step f₁ f₂ p hadj12 hpm hpf' hf2'
            have hattach : (attach p w₂).toList ++ acc = (attach p (faceWord f₂)).toList ++ acc := by
              rw [hfw₂]
            dsimp only; rw [hattach]
            exact ⟨hag, fun _ => by simpa [hfw₂] using hq2, fun ⟨r, hr, hrf⟩ => by
              have := List.find?_eq_none.mp hf2 r hr; simp [hrf] at this⟩
        | some q =>
            have hqm := List.mem_of_find?_eq_some hf2
            have hqf : q.face = w₂ := find?_face_eq hf2
            exact ⟨hacc, fun _ => ⟨q, hqm, hqf⟩, fun _ => ⟨p, hpm, hpf⟩⟩
    | none =>
        cases hf2 : acc.find? (fun r => r.face == w₂) with
        | some p =>
            have hpm := List.mem_of_find?_eq_some hf2
            have hpf : p.face = w₂ := find?_face_eq hf2
            have hpf' : p.face = faceWord f₂ := hpf.trans hfw₂.symm
            have hf1' : acc.find? (fun r => r.face == faceWord f₁) = none := by rwa [hfw₁]
            obtain ⟨hag, hq1⟩ := step f₂ f₁ p (g.adj_symm hadj12) hpm hpf' hf1'
            have hattach : (attach p w₁).toList ++ acc = (attach p (faceWord f₁)).toList ++ acc := by
              rw [hfw₁]
            dsimp only; rw [hattach]
            exact ⟨hag, fun ⟨r, hr, hrf⟩ => by
              have := List.find?_eq_none.mp hf1 r hr; simp [hrf] at this,
              fun _ => by simpa [hfw₁] using hq1⟩
        | none =>
            refine ⟨hacc, fun ⟨r, hr, hrf⟩ => ?_, fun ⟨r, hr, hrf⟩ => ?_⟩
            · have := List.find?_eq_none.mp hf1 r hr; simp [hrf] at this
            · have := List.find?_eq_none.mp hf2 r hr; simp [hrf] at this
  have hpass : ∀ (acc : List Placed), Agree acc →
      Agree (es.foldl extend acc) ∧
      ∀ f h : Face, g.Adj f h → (∃ p ∈ acc, p.face = faceWord f) →
        ∃ q ∈ es.foldl extend acc, q.face = faceWord h := by
    intro acc hacc
    have haux : ∀ (l : List Pairing) (cur : List Placed),
        (∀ pr ∈ l, pr ∈ es) → Agree cur →
        Agree (l.foldl extend cur) ∧
        ∀ pr ∈ l,
          ((∃ p ∈ cur, p.face = pr.1) → ∃ q ∈ l.foldl extend cur, q.face = pr.2) ∧
          ((∃ p ∈ cur, p.face = pr.2) → ∃ q ∈ l.foldl extend cur, q.face = pr.1) := by
      intro l; induction l with
      | nil => intro cur _ hc; exact ⟨hc, fun _ h => by cases h⟩
      | cons pr ls ih =>
          intro cur hsub hc
          obtain ⟨hc', s1, s2⟩ := hagree_ext hc (hsub pr List.mem_cons_self)
          obtain ⟨hfin, srest⟩ := ih (extend cur pr) (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hc'
          refine ⟨hfin, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | mx
          · exact ⟨fun h => let ⟨q, hq, hqf⟩ := s1 h; ⟨q, foldl_extend_subset ls _ hq, hqf⟩,
                   fun h => let ⟨q, hq, hqf⟩ := s2 h; ⟨q, foldl_extend_subset ls _ hq, hqf⟩⟩
          · exact ⟨fun ⟨p, hp, hpf⟩ => (srest x mx).1 ⟨p, extend_subset cur pr p hp, hpf⟩,
                   fun ⟨p, hp, hpf⟩ => (srest x mx).2 ⟨p, extend_subset cur pr p hp, hpf⟩⟩
    obtain ⟨hfin, hall⟩ := haux es acc (fun _ h => h) hacc
    refine ⟨hfin, fun f h hfh hf => ?_⟩
    rw [← hges] at hfh
    rcases hfh with hm | hm
    · exact (hall _ hm).1 hf
    · exact (hall _ hm).2 hf
  let round : List Placed → List Placed := fun acc => es.foldl extend acc
  let ps := (List.range 23).foldl (fun acc _ => round acc) [rootSquare]
  have hiter : ∀ d : ℕ,
      let cur := (List.range d).foldl (fun acc _ => round acc) [rootSquare]
      Agree cur ∧ ∀ (f : Face) (w : g.Walk rootFace f), w.length ≤ d →
        ∃ p ∈ cur, p.face = faceWord f := by
    intro d; induction d with
    | zero =>
        refine ⟨hagree0, fun f w hw => ?_⟩
        cases w with
        | nil => exact ⟨rootSquare, List.mem_singleton_self _, faceWord_rootFace.symm⟩
        | cons _ _ => simp at hw
    | succ d ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hag, hstep⟩ := hpass _ ih.1
        refine ⟨hag, fun f w hw => ?_⟩
        rcases eq_or_lt_of_le hw with hlen_eq | hlt
        · -- Split off the last edge of `w`!
          have hlast : ∀ {a x : Face} (u : g.Walk a x) (m : ℕ), u.length = m + 1 →
              ∃ y : Face, ∃ u' : g.Walk a y, u'.length = m ∧ g.Adj y x := by
            intro a x u; induction u with
            | nil => intro _ h; cases h
            | @cons a b c hab rest ihr =>
                cases rest with
                | nil =>
                    intro m h; simp at h; subst h
                    exact ⟨a, .nil, rfl, hab⟩
                | cons hbc rest' =>
                    intro m h
                    have h' : (SimpleGraph.Walk.cons hbc rest').length = m := by simpa using h
                    cases m with
                    | zero => simp at h'
                    | succ d' =>
                        obtain ⟨y, u', hu', hyx⟩ := ihr d' h'
                        exact ⟨y, .cons hab u', by simp [hu'], hyx⟩
          obtain ⟨y, w', hw', hyf⟩ := hlast w d hlen_eq
          exact hstep y f hyf (ih.2 y w' (le_of_eq hw'))
        · obtain ⟨p, hp, hpf⟩ := ih.2 f w (by omega)
          exact ⟨p, foldl_extend_subset es _ hp, hpf⟩
  obtain ⟨hps_ag, hps_reach⟩ := hiter 23
  have hps_all : ∀ f : Face, ∃ p ∈ ps, p.face = faceWord f := by
    intro f
    obtain ⟨w⟩ := htree.1 rootFace f
    classical
    let wp := w.bypass
    have hbp : wp.IsPath := w.bypass_isPath
    have hlt : wp.support.length ≤ Fintype.card Face :=
      List.Nodup.length_le_card hbp.support_nodup
    rw [SimpleGraph.Walk.length_support, card_face] at hlt
    exact hps_reach f wp (by omega)
  have hps_len : ps.length = 24 := by
    have hperm : (ps.map Placed.face).Perm (cellsOf 2) := by
      refine (List.perm_ext_iff_of_nodup hps_ag.1 (nodup_cellsOf 2)).mpr fun w => ?_
      rw [List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨f, hpf, _, _⟩ := hps_ag.2 p hp
        rw [hpf]; exact faceWord_mem f
      · intro hw
        obtain ⟨p, hp, hpf⟩ := hps_all (faceOfWord w hw)
        rw [faceWord_faceOfWord] at hpf
        exact ⟨p, hp, hpf⟩
    have := hperm.length_eq; rwa [List.length_map, cellsOf2_length] at this
  have htc_nd : (ps.map Placed.twiceCenter).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.Nodup.of_map Placed.face hps_ag.1)]
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨f₁, hf₁, htc₁, _⟩ := hps_ag.2 p₁ hp₁
    obtain ⟨f₂, hf₂, htc₂, _⟩ := hps_ag.2 p₂ hp₂
    have hff : f₁ = f₂ := hinj (twiceC_injective (htc₁.symm.trans (heq.trans htc₂)))
    subst hff
    have h1 := find?_face_of_mem hps_ag.1 hp₁
    have h2 := find?_face_of_mem hps_ag.1 hp₂
    rw [hf₁] at h1; rw [hf₂] at h2
    exact Option.some.inj (h1.symm.trans h2)
  have htc_len : (ps.map Placed.twiceCenter).eraseDups.length = 24 := by
    rw [eraseDups_length_of_nodup htc_nd, List.length_map, hps_len]
  have horig : ∀ f : Face,
      (ps.find? (fun p => p.face == faceWord f)).map
        (fun p => ((p.twiceCenter.1 - 1) / 2, (p.twiceCenter.2 - 1) / 2)) = some (pos f) := by
    intro f
    obtain ⟨p, hp, hpf⟩ := hps_all f
    have hfind := find?_face_of_mem hps_ag.1 hp
    rw [hpf] at hfind; rw [hfind]
    obtain ⟨f', hf', htc', _⟩ := hps_ag.2 p hp
    have hff' : f' = f := faceWord_injective (hf'.symm.trans hpf)
    rw [hff'] at htc'
    change some (origOf p.twiceCenter) = some (pos f)
    rw [htc', origOf_twiceC]
  let segOf : Pairing → Segment := fun pr =>
    if h1 : pr.1 ∈ cellsOf 2 then
      if h2 : pr.2 ∈ cellsOf 2 then (pos (faceOfWord pr.1 h1), pos (faceOfWord pr.2 h2))
      else ((0, 0), (0, 0))
    else ((0, 0), (0, 0))
  have hmapM : (es.mapM fun ⟨w₁, w₂⟩ => do
      let a ← (ps.find? (fun p => p.face == w₁)).map
        (fun p => ((p.twiceCenter.1 - 1) / 2, (p.twiceCenter.2 - 1) / 2))
      let b ← (ps.find? (fun p => p.face == w₂)).map
        (fun p => ((p.twiceCenter.1 - 1) / 2, (p.twiceCenter.2 - 1) / 2))
      pure (a, b)) = some (es.map segOf) := by
    refine list_mapM_eq_some es _ segOf fun ⟨w₁, w₂⟩ hpr => ?_
    have hm := mem_hinges_edge hpr
    have h1 : w₁ ∈ cellsOf 2 := (mem_hinges_faces hpr).1
    have h2 : w₂ ∈ cellsOf 2 := (mem_hinges_faces hpr).2.1
    have o1 := horig (faceOfWord w₁ h1); rw [faceWord_faceOfWord] at o1
    have o2 := horig (faceOfWord w₂ h2); rw [faceWord_faceOfWord] at o2
    simp [segOf, h1, h2, o1, o2]
  let segs := es.map segOf
  have hdev : develop n.val = some (canonical segs) := by
    unfold develop
    change (do
      guard (es.length == 23)
      guard (ps.length == 24)
      guard ((ps.map Placed.twiceCenter).eraseDups.length == 24)
      let s ← es.mapM _
      pure (canonical s)) = some (canonical segs)
    simp only [hlen, hps_len, htc_len, beq_self_eq_true, guard_true, pure_bind]
    rw [hmapM]; rfl
  refine ⟨n, canonical segs, hdev, b', segs, (Quot.sound hcong).symm, ⟨g, hreal'⟩, ?_, rfl⟩
  intro p q
  change (∃ f h, g.Adj f h ∧ pos f = p ∧ pos h = q) ↔ (p, q) ∈ segs ∨ (q, p) ∈ segs
  constructor
  · rintro ⟨f, h, hfh, rfl, rfl⟩
    rw [← hges] at hfh
    rcases hfh with hm | hm
    · left
      refine List.mem_map.mpr ⟨(faceWord f, faceWord h), hm, ?_⟩
      simp [segOf, faceWord_mem f, faceWord_mem h, faceOfWord_faceWord]
    · right
      refine List.mem_map.mpr ⟨(faceWord h, faceWord f), hm, ?_⟩
      simp [segOf, faceWord_mem f, faceWord_mem h, faceOfWord_faceWord]
  · have unpack : ∀ {a b : Point}, (a, b) ∈ segs → ∃ f h, g.Adj f h ∧ pos f = a ∧ pos h = b := by
      intro a b hab
      rw [List.mem_map] at hab
      rcases hab with ⟨⟨w₁, w₂⟩, hpr, heq⟩
      have hm := mem_hinges_edge hpr
      have h1 : w₁ ∈ cellsOf 2 := (mem_hinges_faces hpr).1
      have h2 : w₂ ∈ cellsOf 2 := (mem_hinges_faces hpr).2.1
      simp only [segOf, h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
      refine ⟨faceOfWord w₁ h1, faceOfWord w₂ h2, ?_, heq.1, heq.2⟩
      rw [← hges]; change _ ∈ es ∨ _; simp [faceWord_faceOfWord, hpr]
    rintro (hpq | hqp)
    · exact unpack hpq
    · obtain ⟨h, f, hhf, hq, hp⟩ := unpack hqp
      exact ⟨f, h, g.adj_symm hhf, hp, hq⟩

/-! ### Soundness of `develop` -/

theorem develop_sound (n : ℕ) {k : Key} (hdev : develop n = some k) :
    ∃ (b : Bonds) (segs : List Segment),
      segs ≠ [] ∧ realizes b ∧
      (∀ p q, (p, q) ∈ b ↔ (p, q) ∈ segs ∨ (q, p) ∈ segs) ∧
      canonical segs = k := by
  let es := hinges n
  let ps := (List.range 23).foldl (fun acc _ => es.foldl extend acc) [rootSquare]
  unfold develop at hdev
  change (do
    guard (es.length == 23)
    guard (ps.length == 24)
    guard ((ps.map Placed.twiceCenter).eraseDups.length == 24)
    let s ← es.mapM _
    pure (canonical s)) = some k at hdev
  have hlen : es.length = 23 := by
    by_contra hne
    have : (es.length == 23) = false := beq_eq_false_iff_ne.mpr hne
    simp [this] at hdev
  simp only [hlen, beq_self_eq_true, guard_true, pure_bind] at hdev
  have hps_len : ps.length = 24 := by
    by_contra hne
    have : (ps.length == 24) = false := beq_eq_false_iff_ne.mpr hne
    simp [this] at hdev
  simp only [hps_len, beq_self_eq_true, guard_true, pure_bind] at hdev
  have htc_len : (ps.map Placed.twiceCenter).eraseDups.length = 24 := by
    by_contra hne
    have : ((ps.map Placed.twiceCenter).eraseDups.length == 24) = false :=
      beq_eq_false_iff_ne.mpr hne
    simp [this] at hdev
  simp only [htc_len, beq_self_eq_true, guard_true, pure_bind] at hdev
  -- Track the exact list of fired hinges `fired ⊆ es` alongside `acc`!
  let G := graphOfHinges n
  let GoodEdge : List Placed → Pairing → Prop := fun acc pr =>
    ∃ p ∈ acc, ∃ q ∈ acc, p.face = pr.1 ∧ q.face = pr.2 ∧
      neighbors (origOf p.twiceCenter) (origOf q.twiceCenter) ∧
      ∃ (h1 : pr.1 ∈ cellsOf 2) (h2 : pr.2 ∈ cellsOf 2) (u w : Vertex),
        shared (faceOfWord pr.1 h1) (faceOfWord pr.2 h2) u w ∧
        p.corner (natOfVtx u) = q.corner (natOfVtx u) ∧
        p.corner (natOfVtx w) = q.corner (natOfVtx w)
  let Inv : List Placed → Prop := fun acc =>
    (acc.map Placed.face).Nodup ∧
    (∀ p ∈ acc, p.face ∈ cellsOf 2 ∧ ValidPlaced p ∧
      ∀ h : p.face ∈ cellsOf 2, G.Reachable rootFace (faceOfWord p.face h)) ∧
    ∃ fired : List Pairing, fired.Nodup ∧ (∀ pr ∈ fired, pr ∈ es ∧ GoodEdge acc pr) ∧
      acc.length = fired.length + 1
  have hinv0 : Inv [rootSquare] := by
    refine ⟨by simp, fun p hp => ?_, [], List.nodup_nil, by simp, rfl⟩
    rw [List.mem_singleton] at hp; subst hp
    refine ⟨mem36_cellsOf2, validPlaced_rootSquare, fun _ => SimpleGraph.Reachable.refl _⟩
  have hgood_mono : ∀ {a₁ a₂ : List Placed} {pr : Pairing},
      (∀ p ∈ a₁, p ∈ a₂) → GoodEdge a₁ pr → GoodEdge a₂ pr := by
    rintro a₁ a₂ pr hsub ⟨p, hp, q, hq, rest⟩
    exact ⟨p, hsub p hp, q, hsub q hq, rest⟩
  have hinv_ext : ∀ {acc : List Placed} {pr : Pairing},
      Inv acc → pr ∈ es → Inv (extend acc pr) := by
    rintro acc ⟨w₁, w₂⟩ ⟨hnd, hvp, fired, hfnd, hfired, haflen⟩ hpr
    obtain ⟨_, _, he, _, hw₁f, hw₂f, hne⟩ := mem_hinges_edge hpr
    have hw₁ : w₁ ∈ cellsOf 2 := (List.mem_filter.mp hw₁f).1
    have hw₂ : w₂ ∈ cellsOf 2 := (List.mem_filter.mp hw₂f).1
    have hnot_fired : (acc.find? (fun r => r.face == w₁) = none ∨
        acc.find? (fun r => r.face == w₂) = none) → (w₁, w₂) ∉ fired := by
      intro hnone hmf
      obtain ⟨_, p, hp, q, hq, hpf, hqf, _⟩ := hfired _ hmf
      rcases hnone with hn | hn
      · have := List.find?_eq_none.mp hn p hp; simp [hpf] at this
      · have := List.find?_eq_none.mp hn q hq; simp [hqf] at this
    unfold extend; dsimp only
    cases hf1 : acc.find? (fun r => r.face == w₁) with
    | some p =>
        cases hf2 : acc.find? (fun r => r.face == w₂) with
        | none =>
            have hpm := List.mem_of_find?_eq_some hf1
            have hpf : p.face = w₁ := find?_face_eq hf1
            obtain ⟨_, hpv, hpr_reach⟩ := hvp p hpm
            obtain ⟨q, hq, hqf, hqv, hnb, u, w, hsh, hcu, hcw⟩ :=
              attach_sound hpv he (hpf.symm ▸ hw₁f) hw₂f (hpf.symm ▸ hne)
            dsimp only; rw [hq]; dsimp only [Option.toList]
            have hnotin : q.face ∉ acc.map Placed.face := by
              rw [hqf, List.mem_map]; rintro ⟨r, hr, hrf⟩
              have := List.find?_eq_none.mp hf2 r hr; simp [hrf] at this
            have hadj : G.Adj (faceOfWord w₁ hw₁) (faceOfWord w₂ hw₂) := by
              change _ ∈ es ∨ _; simp [faceWord_faceOfWord, hpr]
            refine ⟨List.nodup_cons.mpr ⟨hnotin, hnd⟩, fun r hr => ?_,
              (w₁, w₂) :: fired, List.nodup_cons.mpr ⟨hnot_fired (Or.inr hf2), hfnd⟩,
              fun x hx => ?_, by simp [haflen]⟩
            · rcases List.mem_cons.mp hr with rfl | mr
              · refine ⟨hqf.symm ▸ hw₂, hqv, fun h => ?_⟩
                have hr1 := hpr_reach (hpf.symm ▸ hw₁)
                have heq1 : faceOfWord p.face (hpf.symm ▸ hw₁) = faceOfWord w₁ hw₁ := by
                  apply faceWord_injective; simp [faceWord_faceOfWord, hpf]
                have heq2 : faceOfWord r.face h = faceOfWord w₂ hw₂ := by
                  apply faceWord_injective; simp [faceWord_faceOfWord, hqf]
                rw [heq1] at hr1; rw [heq2]
                exact hr1.trans hadj.reachable
              · exact hvp r mr
            · rcases List.mem_cons.mp hx with rfl | mx
              · refine ⟨hpr, p, List.mem_cons_of_mem _ hpm, q, List.mem_cons_self,
                  hpf, hqf, hnb, hw₁, hw₂, u, w, ?_, hcu, hcw⟩
                have heq1 : faceOfWord p.face (hpf.symm ▸ hw₁) = faceOfWord w₁ hw₁ := by
                  apply faceWord_injective; simp [faceWord_faceOfWord, hpf]
                rwa [← heq1]
              · exact ⟨(hfired x mx).1, hgood_mono (fun y hy => List.mem_cons_of_mem _ hy) (hfired x mx).2⟩
        | some _ => exact ⟨hnd, hvp, fired, hfnd, hfired, haflen⟩
    | none =>
        cases hf2 : acc.find? (fun r => r.face == w₂) with
        | some p =>
            have hpm := List.mem_of_find?_eq_some hf2
            have hpf : p.face = w₂ := find?_face_eq hf2
            obtain ⟨_, hpv, hpr_reach⟩ := hvp p hpm
            obtain ⟨q, hq, hqf, hqv, hnb, u, w, hsh, hcu, hcw⟩ :=
              attach_sound hpv he (hpf.symm ▸ hw₂f) hw₁f (hpf.symm ▸ hne.symm)
            dsimp only; rw [hq]; dsimp only [Option.toList]
            have hnotin : q.face ∉ acc.map Placed.face := by
              rw [hqf, List.mem_map]; rintro ⟨r, hr, hrf⟩
              have := List.find?_eq_none.mp hf1 r hr; simp [hrf] at this
            have hadj : G.Adj (faceOfWord w₂ hw₂) (faceOfWord w₁ hw₁) := by
              change _ ∈ es ∨ _; right; simpa [faceWord_faceOfWord] using hpr
            refine ⟨List.nodup_cons.mpr ⟨hnotin, hnd⟩, fun r hr => ?_,
              (w₁, w₂) :: fired, List.nodup_cons.mpr ⟨hnot_fired (Or.inl hf1), hfnd⟩,
              fun x hx => ?_, by simp [haflen]⟩
            · rcases List.mem_cons.mp hr with rfl | mr
              · refine ⟨hqf.symm ▸ hw₁, hqv, fun h => ?_⟩
                have hr2 := hpr_reach (hpf.symm ▸ hw₂)
                have heq2 : faceOfWord p.face (hpf.symm ▸ hw₂) = faceOfWord w₂ hw₂ := by
                  apply faceWord_injective; simp [faceWord_faceOfWord, hpf]
                have heq1 : faceOfWord r.face h = faceOfWord w₁ hw₁ := by
                  apply faceWord_injective; simp [faceWord_faceOfWord, hqf]
                rw [heq2] at hr2; rw [heq1]
                exact hr2.trans hadj.reachable
              · exact hvp r mr
            · rcases List.mem_cons.mp hx with rfl | mx
              · refine ⟨hpr, q, List.mem_cons_self, p, List.mem_cons_of_mem _ hpm,
                  hqf, hpf, neighbors_symm hnb, hw₁, hw₂, u, w, ?_, hcu.symm, hcw.symm⟩
                have heq2 : faceOfWord p.face (hpf.symm ▸ hw₂) = faceOfWord w₂ hw₂ := by
                  apply faceWord_injective; simp [faceWord_faceOfWord, hpf]
                rw [← heq2]; exact shared_symm hsh
              · exact ⟨(hfired x mx).1, hgood_mono (fun y hy => List.mem_cons_of_mem _ hy) (hfired x mx).2⟩
        | none => exact ⟨hnd, hvp, fired, hfnd, hfired, haflen⟩
  have hinv_pass : ∀ {acc : List Placed}, Inv acc → Inv (es.foldl extend acc) := by
    intro acc hacc
    have : ∀ l : List Pairing, (∀ pr ∈ l, pr ∈ es) → ∀ cur, Inv cur → Inv (l.foldl extend cur) := by
      intro l; induction l with
      | nil => intro _ _ hc; exact hc
      | cons pr ls ih =>
          intro hs cur hc
          exact ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) _
            (hinv_ext hc (hs pr List.mem_cons_self))
    exact this es (fun _ h => h) acc hacc
  have hinv_ps : Inv ps := by
    have : ∀ l : List ℕ, ∀ cur, Inv cur →
        Inv (l.foldl (fun acc _ => es.foldl extend acc) cur) := by
      intro l; induction l with
      | nil => intro _ hc; exact hc
      | cons _ ls ih => intro cur hc; exact ih _ (hinv_pass hc)
    exact this (List.range 23) [rootSquare] hinv0
  rcases hinv_ps with ⟨hnd, hvp, fired, hfnd, hfired, haflen⟩
  -- Since `ps.length = 24`, `fired.length = 23 = es.length`, and `fired ⊆ es` both `Nodup`,
  -- EVERY `pr ∈ es` is in `fired`, hence satisfies `GoodEdge ps pr`!
  have hfired_len : fired.length = 23 := by omega
  have hall_good : ∀ pr ∈ es, GoodEdge ps pr := by
    have hperm : fired.Perm es := by
      have hsub : fired.toFinset ⊆ es.toFinset := fun x hx =>
        List.mem_toFinset.mpr (hfired x (List.mem_toFinset.mp hx)).1
      have heq_fs : fired.toFinset = es.toFinset := Finset.eq_of_subset_of_card_le hsub (by
        rw [List.toFinset_card_of_nodup hfnd, List.toFinset_card_of_nodup (hinges_nodup n),
          hfired_len, hlen])
      exact (List.perm_ext_iff_of_nodup hfnd (hinges_nodup n)).mpr fun x => by
        rw [← List.mem_toFinset, ← List.mem_toFinset, heq_fs]
    exact fun pr hpr => (hfired pr (hperm.mem_iff.mpr hpr)).2
  -- Every `f : Face` appears uniquely in `ps`!
  have hps_all : ∀ f : Face, ∃ p ∈ ps, p.face = faceWord f := by
    have hsub : (ps.map Placed.face).toFinset ⊆ (cellsOf 2).toFinset := fun w hw => by
      rw [List.mem_toFinset, List.mem_map] at hw
      rcases hw with ⟨p, hp, rfl⟩
      exact List.mem_toFinset.mpr (hvp p hp).1
    have heq : (ps.map Placed.face).toFinset = (cellsOf 2).toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup (nodup_cellsOf 2),
          List.length_map, hps_len, cellsOf2_length])
    intro f
    have : faceWord f ∈ ps.map Placed.face :=
      List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr (faceWord_mem f))
    exact List.mem_map.mp this
  -- `G` is connected and has `23 = 24 - 1` edges, hence `G.IsTree`!
  have hconn : G.Connected :=
    { preconnected := fun f h => by
        obtain ⟨pf, hpf, hff⟩ := hps_all f
        obtain ⟨ph, hph, hfh⟩ := hps_all h
        have rf := (hvp pf hpf).2.2 (hff.symm ▸ faceWord_mem f)
        have rh := (hvp ph hph).2.2 (hfh.symm ▸ faceWord_mem h)
        have ef : faceOfWord pf.face (hff.symm ▸ faceWord_mem f) = f :=
          faceWord_injective (by simp [faceWord_faceOfWord, hff])
        have eh : faceOfWord ph.face (hfh.symm ▸ faceWord_mem h) = h :=
          faceWord_injective (by simp [faceWord_faceOfWord, hfh])
        rw [ef] at rf; rw [eh] at rh
        exact rf.symm.trans rh
      nonempty := ⟨rootFace⟩ }
  have htree : G.IsTree := by
    classical
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hge : Nat.card G.edgeSet = G.edgeFinset.card := by
      let e : G.edgeSet ≃ G.edgeFinset :=
        ⟨fun x => ⟨x.1, G.mem_edgeFinset.mpr x.2⟩,
         fun x => ⟨x.1, G.mem_edgeFinset.mp x.2⟩,
         fun _ => rfl, fun _ => rfl⟩
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hge, card_edgeFinset_graphOfHinges, hlen, Nat.card_eq_fintype_card, card_face]
  -- Define `placedOf f`, `pos f`, `corner f`!
  let placedOf : Face → Placed := fun f =>
    (ps.find? (fun p => p.face == faceWord f)).getD rootSquare
  have hplaced_spec : ∀ f : Face,
      placedOf f ∈ ps ∧ (placedOf f).face = faceWord f ∧
      ps.find? (fun p => p.face == faceWord f) = some (placedOf f) := by
    intro f
    obtain ⟨p, hp, hpf⟩ := hps_all f
    have hf := find?_face_of_mem hnd hp
    rw [hpf] at hf
    have heq : placedOf f = p := by dsimp [placedOf]; rw [hf]; rfl
    rw [heq]; exact ⟨hp, hpf, hf⟩
  let pos : Face → Point := fun f => origOf (placedOf f).twiceCenter
  let corner : Face → Vertex → Point := fun f u => (placedOf f).corner (natOfVtx u)
  have htc_nd : (ps.map Placed.twiceCenter).Nodup :=
    nodup_of_eraseDups_length (by rw [htc_len, List.length_map, hps_len])
  have hinj : Function.Injective pos := by
    intro f h heq
    obtain ⟨f', o₁, hff', htc₁, _, _⟩ := (hvp _ (hplaced_spec f).1).2.1
    obtain ⟨h', o₂, hhh', htc₂, _, _⟩ := (hvp _ (hplaced_spec h).1).2.1
    have ho : o₁ = o₂ := by
      dsimp [pos] at heq; rwa [htc₁, htc₂, origOf_twiceC, origOf_twiceC] at heq
    have htceq : (placedOf f).twiceCenter = (placedOf h).twiceCenter := by rw [htc₁, htc₂, ho]
    have hpeq : placedOf f = placedOf h :=
      (List.nodup_map_iff_inj_on (List.Nodup.of_map Placed.face hnd)).mp htc_nd
        _ (hplaced_spec f).1 _ (hplaced_spec h).1 htceq
    exact faceWord_injective ((hplaced_spec f).2.1.symm.trans (congrArg Placed.face hpeq |>.trans (hplaced_spec h).2.1))
  have hbij_adj : ∀ f : Face,
      Set.BijOn (corner f) {u | onFace u f} (square (pos f)) ∧
      ∀ u w, onFace u f → onFace w f →
        (cubeAdjacent u w ↔ neighbors (corner f u) (corner f w)) := by
    intro f
    obtain ⟨f', o, hff', htc, hb, ha⟩ := (hvp _ (hplaced_spec f).1).2.1
    have heqf : f' = f := faceWord_injective (hff'.symm.trans (hplaced_spec f).2.1)
    rw [heqf] at hb ha
    have heqo : pos f = o := by dsimp [pos]; rw [htc, origOf_twiceC]
    rw [heqo]; exact ⟨hb, ha⟩
  have hhinge : ∀ f h, G.Adj f h → neighbors (pos f) (pos h) ∧
      ∃ u w, cubeAdjacent u w ∧ onFace u f ∧ onFace u h ∧ onFace w f ∧ onFace w h ∧
        corner f u = corner h u ∧ corner f w = corner h w := by
    intro f h hfh
    have uniq_p : ∀ {p : Placed} {x : Face}, p ∈ ps → p.face = faceWord x → p = placedOf x := by
      intro p x hp hpx
      have h1 := find?_face_of_mem hnd hp; rw [hpx] at h1
      rw [(hplaced_spec x).2.2] at h1; exact Option.some.inj h1.symm
    rcases hfh with hm | hm
    · obtain ⟨p, hp, q, hq, hpf, hqf, hnb, h1, h2, u, w, hsh, hcu, hcw⟩ := hall_good _ hm
      have ep := uniq_p hp hpf; have eq := uniq_p hq hqf
      subst ep; subst eq
      simp only [faceOfWord_faceWord] at hsh
      exact ⟨hnb, u, w, hsh.1, hsh.2.1, hsh.2.2.2.1, hsh.2.2.1, hsh.2.2.2.2, hcu, hcw⟩
    · obtain ⟨q, hq, p, hp, hqf, hpf, hnb, h2, h1, u, w, hsh, hcu, hcw⟩ := hall_good _ hm
      have ep := uniq_p hp hpf; have eq := uniq_p hq hqf
      subst ep; subst eq
      simp only [faceOfWord_faceWord] at hsh
      exact ⟨neighbors_symm hnb, u, w, hsh.1, hsh.2.2.2.1, hsh.2.1, hsh.2.2.2.2, hsh.2.2.1,
        hcu.symm, hcw.symm⟩
  let segOf : Pairing → Segment := fun pr =>
    if h1 : pr.1 ∈ cellsOf 2 then
      if h2 : pr.2 ∈ cellsOf 2 then (pos (faceOfWord pr.1 h1), pos (faceOfWord pr.2 h2))
      else ((0, 0), (0, 0))
    else ((0, 0), (0, 0))
  let segs := es.map segOf
  have hmapM : (es.mapM fun ⟨w₁, w₂⟩ => do
      let a ← (ps.find? (fun p => p.face == w₁)).map
        (fun p => ((p.twiceCenter.1 - 1) / 2, (p.twiceCenter.2 - 1) / 2))
      let b ← (ps.find? (fun p => p.face == w₂)).map
        (fun p => ((p.twiceCenter.1 - 1) / 2, (p.twiceCenter.2 - 1) / 2))
      pure (a, b)) = some segs := by
    refine list_mapM_eq_some es _ segOf fun ⟨w₁, w₂⟩ hpr => ?_
    have hm := mem_hinges_edge hpr
    have h1 : w₁ ∈ cellsOf 2 := (mem_hinges_faces hpr).1
    have h2 : w₂ ∈ cellsOf 2 := (mem_hinges_faces hpr).2.1
    have f1 := (hplaced_spec (faceOfWord w₁ h1)).2.2; rw [faceWord_faceOfWord] at f1
    have f2 := (hplaced_spec (faceOfWord w₂ h2)).2.2; rw [faceWord_faceOfWord] at f2
    simp [segOf, h1, h2, f1, f2, pos, origOf]
  rw [hmapM] at hdev
  have hcan_eq : canonical segs = k := Option.some.inj hdev
  let b : Bonds := {pq | (pq.1, pq.2) ∈ segs ∨ (pq.2, pq.1) ∈ segs}
  have hbonds : ∀ p q, (p, q) ∈ b ↔ ∃ f h, G.Adj f h ∧ pos f = p ∧ pos h = q := by
    intro p q
    change (p, q) ∈ segs ∨ (q, p) ∈ segs ↔ _
    constructor
    · have unpack : ∀ {x y}, (x, y) ∈ segs → ∃ f h, G.Adj f h ∧ pos f = x ∧ pos h = y := by
        intro x y hxy
        rw [List.mem_map] at hxy
        rcases hxy with ⟨⟨w₁, w₂⟩, hpr, heq⟩
        have hm := mem_hinges_edge hpr
        have h1 : w₁ ∈ cellsOf 2 := (mem_hinges_faces hpr).1
        have h2 : w₂ ∈ cellsOf 2 := (mem_hinges_faces hpr).2.1
        simp only [segOf, h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
        refine ⟨faceOfWord w₁ h1, faceOfWord w₂ h2, ?_, heq.1, heq.2⟩
        change _ ∈ es ∨ _; simp [faceWord_faceOfWord, hpr]
      rintro (hpq | hqp)
      · exact unpack hpq
      · obtain ⟨h, f, hhf, hq, hp⟩ := unpack hqp; exact ⟨f, h, G.adj_symm hhf, hp, hq⟩
    · rintro ⟨f, h, hm | hm, rfl, rfl⟩
      · left; refine List.mem_map.mpr ⟨(faceWord f, faceWord h), hm, ?_⟩
        simp [segOf, faceWord_mem f, faceWord_mem h, faceOfWord_faceWord]
      · right; refine List.mem_map.mpr ⟨(faceWord h, faceWord f), hm, ?_⟩
        simp [segOf, faceWord_mem f, faceWord_mem h, faceOfWord_faceWord]
  have hsegs_ne : segs ≠ [] := by
    intro he; have := congrArg List.length he; simp [segs, hlen] at this
  exact ⟨b, segs, hsegs_ne,
    ⟨G, pos, corner, htree, hinj, fun f => (hbij_adj f).1, fun f => (hbij_adj f).2, hhinge, hbonds⟩,
    fun _ _ => Iff.rfl, hcan_eq⟩

/-! ### Exact equivalence `Mesh ≃ computedKeys` -/

lemma realizes_edges_nonempty {b : Bonds} {segs : List Segment}
    (hb : realizes b) (hiff : ∀ p q, (p, q) ∈ b ↔ (p, q) ∈ segs ∨ (q, p) ∈ segs) :
    segs ≠ [] := by
  rcases hb with ⟨g, pos, _, htree, _, _, _, _, hbonds⟩
  let f12 : Face := faceOfWord 12 (by rw [mem_cellsOf_iff]; exact ⟨by omega, by rw [noneCount_eq]; rfl⟩)
  have hne_f : rootFace ≠ f12 := by
    intro h; have := congrArg faceWord h; rw [faceWord_rootFace, faceWord_faceOfWord] at this; omega
  obtain ⟨w⟩ := htree.1 rootFace f12
  have hex : ∀ {a c : Face}, g.Walk a c → a ≠ c → ∃ x y, g.Adj x y := by
    intro a c u hne; cases u with
    | nil => exact absurd rfl hne
    | cons hxy _ => exact ⟨a, _, hxy⟩
  obtain ⟨x, y, hxy⟩ := hex w hne_f
  have hm : (pos x, pos y) ∈ b := (hbonds _ _).mpr ⟨x, y, hxy, rfl, rfl⟩
  rw [hiff] at hm
  rcases hm with h | h <;> exact List.ne_nil_of_mem h

lemma congruent_equiv : Equivalence congruent := by
  refine ⟨?_, ?_, ?_⟩
  · intro b; exact ⟨Equiv.refl Point, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  · rintro a b ⟨t, hnb, hb⟩
    refine ⟨t.symm, fun p q => by simpa using (hnb (t.symm p) (t.symm q)).symm,
      fun p q => by simpa using (hb (t.symm p) (t.symm q)).symm⟩
  · rintro a b c ⟨t₁, hnb₁, hb₁⟩ ⟨t₂, hnb₂, hb₂⟩
    exact ⟨t₁.trans t₂, fun p q => (hnb₁ p q).trans (hnb₂ _ _),
      fun p q => (hb₁ p q).trans (hb₂ _ _)⟩

lemma quot_congruent_exact {a b : Bonds} (h : Quot.mk congruent a = Quot.mk congruent b) :
    congruent a b := by
  let s : Setoid Bonds := ⟨congruent, congruent_equiv⟩
  have h' : Quotient.mk s a = Quotient.mk s b := h
  exact Quotient.exact h'

lemma encodes_unique {m : Mesh} {k₁ k₂ : Key}
    (h₁ : encodes m k₁) (h₂ : encodes m k₂) : k₁ = k₂ := by
  rcases h₁ with ⟨b₁, e₁, hq₁, hr₁, hb₁, rfl⟩
  rcases h₂ with ⟨b₂, e₂, hq₂, hr₂, hb₂, rfl⟩
  have hcong : congruent b₁ b₂ := quot_congruent_exact (hq₁.trans hq₂.symm)
  exact (canonical_eq_iff_congruent
    (realizes_edges_nonempty hr₁ hb₁) (realizes_edges_nonempty hr₂ hb₂) hb₁ hb₂).mpr hcong

def IsComputedKey (k : Key) : Prop :=
  ∃ n : ℕ, n < 4 ^ 32 ∧ develop n = some k

lemma mem_computedKeys_iff (k : Key) : k ∈ computedKeys ↔ IsComputedKey k := by
  unfold computedKeys IsComputedKey
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨n, _, hk⟩
    exact ⟨n.val, n.isLt, Option.mem_def.mp (Option.mem_toFinset.mp hk)⟩
  · rintro ⟨n, hn, hk⟩
    exact ⟨⟨n, hn⟩, Finset.mem_univ _, Option.mem_toFinset.mpr (Option.mem_def.mpr hk)⟩

lemma encodes_exists_key (m : Mesh) : ∃ k : Key, IsComputedKey k ∧ encodes m k := by
  rcases m with ⟨q, b, hb, rfl⟩
  obtain ⟨n, k, hdev, henc⟩ := develop_complete hb
  exact ⟨k, ⟨n.val, n.isLt, hdev⟩, henc⟩

lemma encodes_inj {m₁ m₂ : Mesh} {k : Key}
    (h₁ : encodes m₁ k) (h₂ : encodes m₂ k) : m₁ = m₂ := by
  rcases h₁ with ⟨b₁, e₁, hq₁, hr₁, hb₁, hk₁⟩
  rcases h₂ with ⟨b₂, e₂, hq₂, hr₂, hb₂, hk₂⟩
  have hcong : congruent b₁ b₂ :=
    (canonical_eq_iff_congruent
      (realizes_edges_nonempty hr₁ hb₁) (realizes_edges_nonempty hr₂ hb₂) hb₁ hb₂).mp
      (hk₁.trans hk₂.symm)
  exact Subtype.ext (hq₁.symm.trans ((Quot.sound hcong).trans hq₂))

noncomputable def meshEquivIsComputed : Mesh ≃ {k : Key // IsComputedKey k} :=
  Equiv.ofBijective
    (fun m => ⟨Classical.choose (encodes_exists_key m),
               (Classical.choose_spec (encodes_exists_key m)).1⟩)
    ⟨fun m₁ m₂ heq => by
      have h1 := (Classical.choose_spec (encodes_exists_key m₁)).2
      have h2 := (Classical.choose_spec (encodes_exists_key m₂)).2
      have hk : Classical.choose (encodes_exists_key m₁) =
          Classical.choose (encodes_exists_key m₂) := congrArg Subtype.val heq
      rw [hk] at h1
      exact encodes_inj h1 h2,
    fun ⟨k, n, _, hkn⟩ => by
      obtain ⟨b, segs, _, hrb, hb, hcan⟩ := develop_sound n hkn
      let m : Mesh := ⟨Quot.mk congruent b, b, hrb, rfl⟩
      have hm : encodes m k := ⟨b, segs, rfl, hrb, hb, hcan⟩
      exact ⟨m, Subtype.ext (encodes_unique (Classical.choose_spec (encodes_exists_key m)).2 hm)⟩⟩

noncomputable def isComputedEquivFinset (S : Finset Key)
    (hS : ∀ k, k ∈ S ↔ IsComputedKey k) : {k : Key // IsComputedKey k} ≃ {k : Key // k ∈ S} where
  toFun x := ⟨x.1, (hS x.1).mpr x.2⟩
  invFun x := ⟨x.1, (hS x.1).mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma finite_and_card_of_finset (S : Finset Key) (hS : ∀ k, k ∈ S ↔ IsComputedKey k) :
    Finite Mesh ∧ Nat.card Mesh = S.card := by
  let e : Mesh ≃ {k : Key // k ∈ S} := meshEquivIsComputed.trans (isComputedEquivFinset S hS)
  refine ⟨Finite.of_equiv {k : Key // k ∈ S} e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private noncomputable instance instFintypeMesh : Fintype Mesh := by
  have hf : Finite Mesh := (finite_and_card_of_finset computedKeys mem_computedKeys_iff).1
  exact Fintype.ofFinite Mesh

open OMA.S_mo_428499

/-! ### Section 5: Upper bound `Nat.card Mesh ≤ 66487028062294` -/

/-! #### 5.1 Hyperoctahedral group `B_4` (order 384) and action on realizing trees -/

abbrev B4 := (Fin 4 → Bool) × Equiv.Perm (Fin 4)

private noncomputable instance (priority := 2000) instFintypeB4 : Fintype B4 :=
  Fintype.ofFinite B4

abbrev RealTree := {g : SimpleGraph Face // ∃ b : Bonds, realizesWith g b}

private noncomputable instance (priority := 2000) instFintypeRealTree : Fintype RealTree := by
  have : Finite (SimpleGraph Face) :=
    Finite.of_injective (fun g : SimpleGraph Face => g.Adj) (fun _ _ h => SimpleGraph.ext h)
  exact Fintype.ofFinite RealTree

/-! #### 5.2 Transitivity of `B_4` on faces and `#{σ | σ • f = rootFace} = 16` -/

/-! #### 5.3 Partition `Mesh = S_free ⊔ S_sym` and symmetric bound `S_sym.card ≤ 101001693930` -/

/-! #### 5.4 Root-degree weight `352` on `sFree` and 8-even-star Corner-4 decomposition -/

/-! #### 5.5 Orientation toward `rootFace` and the 8 even-vertex stars -/

/-! #### 5.6 Functional-forest `starCheck` predicate, Corner-4 Lemma, and exact `bm` / `bmi` counts -/

/-! #### 5.7 `K_{2,2}` face-direction assignment and matrix-trace evaluation of `W_TRUE` -/

/-! #### 5.8 Exact evaluation `∑ d : FaceDir, dirWeight d = 22886151739571712` -/

-- Fast pure-`List ℕ` `16 × 16` matrix-trace evaluator for `cellSum m01 m23`!
-- The 4 canonical `rowFast` orbit sums (covering all 20 `(m01, m23)` orbits), by pure kernel `rfl`!
end Mo428499

open OMA.S_mo_428499 in
theorem OMA.solution : OMA.R_mo_428499_R1.H3 := by
  unfold OMA.R_mo_428499_R1.H3
  have hiff := Mo428499.mem_computedKeys_iff
  have hsurj := Mo428499.meshEquivIsComputed.surjective
  revert hiff
  generalize computedKeys = K
  intro hiff
  refine ⟨fun m => ?_, fun k => ?_⟩
  · obtain ⟨k, hk, henc⟩ := Mo428499.encodes_exists_key m
    refine ⟨⟨k, (hiff k).mpr hk⟩, henc, ?_⟩
    rintro ⟨k', hk'⟩ henc'
    exact Subtype.ext (Mo428499.encodes_unique henc' henc)
  · obtain ⟨k, hk⟩ := k
    have hc : Mo428499.IsComputedKey k := (hiff k).mp hk
    obtain ⟨m, hm⟩ := hsurj ⟨k, hc⟩
    have hv : Classical.choose (Mo428499.encodes_exists_key m) = k := congrArg Subtype.val hm
    have henc : encodes m k := by
      have h := (Classical.choose_spec (Mo428499.encodes_exists_key m)).2
      rwa [hv] at h
    exact ⟨m, henc, fun m' h' => Mo428499.encodes_inj h' henc⟩
