import OMAStatements.S_mo_239382

/-!
For a finite projective plane, the line through two distinct points is the
set of points collinear with that pair. A point isomorphism of ternary
collinearity therefore determines exactly one incidence isomorphism.
The remaining algorithmic task is on a single sort of vertices.
-/

namespace OMA.R_mo_239382_R1

open OMA.S_mo_239382
open Configuration

private def colBit (A : IncidenceTable) (p q r : Fin A.pointCount) : Bool :=
  (List.ofFn fun l : Fin A.lineCount => (A.entry p l && A.entry q l) && A.entry r l).any id

private def colCode (A : IncidenceTable) : List Bool :=
  List.replicate A.pointCount true ++ [false] ++
    (List.ofFn fun p : Fin A.pointCount =>
      (List.ofFn fun q : Fin A.pointCount => List.ofFn (colBit A p q)).flatten).flatten

/-- The unary header and dense collinearity table have cubic total size. -/
theorem colCode_length (A : IncidenceTable) :
    (colCode A).length = A.pointCount + 1 + A.pointCount ^ 3 := by
  simp [colCode, List.length_flatten, List.map_ofFn, Function.comp_def,
    List.ofFn_const, pow_succ, Nat.mul_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem colBit_spec (A : IncidenceTable) (p q r : Fin A.pointCount) :
    colBit A p q r = true ↔ ∃ l, A.entry p l = true ∧ A.entry q l = true ∧ A.entry r l = true := by
  simp only [colBit, List.any_eq_true, id_eq, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨l, rfl⟩, h⟩
    refine ⟨l, ?_⟩
    simpa only [Bool.and_eq_true, and_assoc] using h
  · rintro ⟨l, h⟩
    exact ⟨_, ⟨l, rfl⟩, by simpa only [Bool.and_eq_true, and_assoc] using h⟩

private theorem line_has_two {P L : Type} [Membership P L] [Finite P]
    [Finite L] [ProjectivePlane P L] (l : L) : ∃ p q : P, p ≠ q ∧ p ∈ l ∧ q ∈ l := by
  have h := ProjectivePlane.two_lt_pointCount P l
  change 2 < Nat.card {p : P // p ∈ l} at h
  letI := Fintype.ofFinite {p : P // p ∈ l}
  rw [Nat.card_eq_fintype_card] at h
  have : Nontrivial {p : P // p ∈ l} := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne {p : P // p ∈ l}
  exact ⟨p, q, fun e => hpq (Subtype.ext e), p.property, q.property⟩

private theorem line_image {P L Q M : Type} [Membership P L] [Membership Q M]
    [Finite P] [Finite L] [ProjectivePlane P L] [ProjectivePlane Q M]
    (f : P ≃ Q)
    (h : ∀ p q r : P, (∃ l : L, p ∈ l ∧ q ∈ l ∧ r ∈ l) ↔
      ∃ m : M, f p ∈ m ∧ f q ∈ m ∧ f r ∈ m)
    (l : L) : ∃! m : M, ∀ r : P, r ∈ l ↔ f r ∈ m := by
  obtain ⟨p, q, hpq, hp, hq⟩ := line_has_two l
  obtain ⟨m, ⟨hpm, hqm⟩, hm⟩ := HasLines.existsUnique_line Q M (f p) (f q) (f.injective.ne hpq)
  refine ⟨m, ?_, fun m' hm' => hm m' ⟨(hm' p).mp hp, (hm' q).mp hq⟩⟩
  intro r
  constructor
  · intro hr
    obtain ⟨m', hp', hq', hr'⟩ := (h p q r).mp ⟨l, hp, hq, hr⟩
    exact hm m' ⟨hp', hq'⟩ ▸ hr'
  · intro hr
    obtain ⟨l', hp', hq', hr'⟩ := (h p q r).mpr ⟨m, hpm, hqm, hr⟩
    have heq := (Nondegenerate.eq_or_eq hp' hq' hp hq).resolve_left hpq
    exact heq ▸ hr'

/-- Every collinearity-preserving point bijection has exactly one line bijection. -/
theorem extend_points {P L Q M : Type} [Membership P L] [Membership Q M]
    [Finite P] [Finite L] [Finite Q] [Finite M] [ProjectivePlane P L] [ProjectivePlane Q M]
    (f : P ≃ Q)
    (h : ∀ p q r : P, (∃ l : L, p ∈ l ∧ q ∈ l ∧ r ∈ l) ↔
      ∃ m : M, f p ∈ m ∧ f q ∈ m ∧ f r ∈ m) :
    ∃! g : L ≃ M, ∀ p l, p ∈ l ↔ f p ∈ g l := by
  classical
  let forward l := (line_image f h l).exists.choose
  have hforward (l : L) (p : P) : p ∈ l ↔ f p ∈ forward l :=
    (line_image f h l).exists.choose_spec p
  have hrev (p q r : Q) : (∃ m : M, p ∈ m ∧ q ∈ m ∧ r ∈ m) ↔
      ∃ l : L, f.symm p ∈ l ∧ f.symm q ∈ l ∧ f.symm r ∈ l := by
    simpa using (h (f.symm p) (f.symm q) (f.symm r)).symm
  let backward m := (line_image f.symm hrev m).exists.choose
  have hbackward (m : M) (q : Q) : q ∈ m ↔ f.symm q ∈ backward m :=
    (line_image f.symm hrev m).exists.choose_spec q
  have hleft (l : L) : backward (forward l) = l := by
    apply (line_image f.symm hrev (forward l)).unique
    · exact hbackward _
    · intro q
      simpa using (hforward l (f.symm q)).symm
  have hright (m : M) : forward (backward m) = m := by
    apply (line_image f h (backward m)).unique
    · exact hforward _
    · intro p
      simpa using (hbackward m (f p)).symm
  let g : L ≃ M := ⟨forward, backward, hleft, hright⟩
  refine ⟨g, fun p l => hforward l p, ?_⟩
  intro g' hg'
  ext l
  exact (line_image f h l).unique (fun p => hg' p l) (hforward l)

private theorem iso_iff_col (A B : IncidenceTable) (hA : IsPlane A) (hB : IsPlane B) :
    Isomorphic A B ↔ ∃ f : Fin A.pointCount ≃ Fin B.pointCount,
      ∀ p q r, colBit A p q r = colBit B (f p) (f q) (f r) := by
  constructor
  · rintro ⟨f, g, h⟩
    refine ⟨f, fun p q r => Bool.eq_iff_iff.mpr ?_⟩
    rw [colBit_spec, colBit_spec]
    constructor
    · rintro ⟨l, hp, hq, hr⟩
      exact ⟨g l, h p l ▸ hp, h q l ▸ hq, h r l ▸ hr⟩
    · rintro ⟨l, hp, hq, hr⟩
      obtain ⟨l, rfl⟩ := g.surjective l
      exact ⟨l, h p l ▸ hp, h q l ▸ hq, h r l ▸ hr⟩
  · rintro ⟨f, h⟩
    obtain ⟨instA⟩ := hA
    obtain ⟨instB⟩ := hB
    have hc (p q r : Fin A.pointCount) :
        (∃ l, A.entry p l = true ∧ A.entry q l = true ∧ A.entry r l = true) ↔
          ∃ l, B.entry (f p) l = true ∧ B.entry (f q) l = true ∧ B.entry (f r) l = true := by
      rw [← colBit_spec, ← colBit_spec, h]
    obtain ⟨g, hg, _⟩ := @extend_points _ _ _ _
      ⟨fun l p => A.entry p l = true⟩ ⟨fun l p => B.entry p l = true⟩
      _ _ _ _ instA instB f hc
    exact ⟨f, g, fun p l => Bool.eq_iff_iff.mpr (hg p l)⟩

/-- Decide isomorphism of the point-only ternary collinearity tables of projective planes. -/
def H1 : Prop :=
  ∃ test : List Bool → Bool,
    (∃ M : Turing.TM2ComputableInPolyTime (fun w : List Bool => w)
        (fun b : Bool => [b]) test, ∀ k : M.tm.K, Finite (M.tm.Γ k)) ∧
    ∀ A B : IncidenceTable, IsPlane A → IsPlane B →
      let col := fun (C : IncidenceTable) (p q r : Fin C.pointCount) =>
        (List.ofFn fun l : Fin C.lineCount => (C.entry p l && C.entry q l) && C.entry r l).any id
      let code := fun C : IncidenceTable =>
        List.replicate C.pointCount true ++ [false] ++
          (List.ofFn fun p : Fin C.pointCount =>
            (List.ofFn fun q : Fin C.pointCount => List.ofFn (col C p q)).flatten).flatten
      (test (code A ++ code B) = true ↔
        ∃ f : Fin A.pointCount ≃ Fin B.pointCount,
          ∀ p q r, col A p q r = col B (f p) (f q) (f r))

/-- Scan the columns of each incidence table for every point triple, then run a
polynomial-time bit machine on the two resulting unary-header tables. -/
def H2 : Prop :=
  ∀ test : List Bool → Bool,
    (∃ M : Turing.TM2ComputableInPolyTime (fun w : List Bool => w)
      (fun b : Bool => [b]) test, ∀ k : M.tm.K, Finite (M.tm.Γ k)) →
    ∃ run : List Bool → Bool,
      (∃ M : Turing.TM2ComputableInPolyTime (fun w : List Bool => w)
        (fun b : Bool => [b]) run, ∀ k : M.tm.K, Finite (M.tm.Γ k)) ∧
      ∀ A B : IncidenceTable,
        let code := fun C : IncidenceTable =>
          List.replicate C.pointCount true ++ [false] ++
            (List.ofFn fun p : Fin C.pointCount =>
              (List.ofFn fun q : Fin C.pointCount => List.ofFn fun r : Fin C.pointCount =>
                (List.ofFn fun l : Fin C.lineCount =>
                  (C.entry p l && C.entry q l) && C.entry r l).any id).flatten).flatten
        run (encode A ++ encode B) = test (code A ++ code B)

theorem main : H1 → H2 → type_of% @OMA.S_mo_239382.main := by
  intro h1 h2
  obtain ⟨test, ht, hiso⟩ := h1
  obtain ⟨run, hr, heval⟩ := h2 test ht
  obtain ⟨machine, hfinite⟩ := hr
  refine ⟨run, machine, hfinite, ?_⟩
  intro A B hA hB
  have he : run (encode A ++ encode B) = test (colCode A ++ colCode B) := heval A B
  rw [he, iso_iff_col A B hA hB]
  exact hiso A B hA hB

end OMA.R_mo_239382_R1
