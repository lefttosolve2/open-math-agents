import OMAReductions.R_oeis_a288249_R1_H2_R1

-- Credit: @void-mian
/-!
For each size from 23 through 30, start at the prescribed seven edges and insert one
lattice point at a time. The first component of an instruction is the current
zero-based edge index. The verifier checks the determinant before every cut,
reconstructs the vertices, and tests all requirements of the original polygon.
The eight certificates were found by enumerating unit cuts.
-/
namespace A288249FiniteFillings

open OMA.S_oeis_a288249

abbrev Point := ℤ × ℤ
abbrev Edge := Point × Point
abbrev Instruction := ℕ × Point

def wedge (p q : Point) : ℤ := p.1 * q.2 - q.1 * p.2

def UnitCut (l l' : List Edge) : Prop :=
  ∃ pre post p q r, l = pre ++ [(p, q)] ++ post ∧
    l' = pre ++ [(p, r), (r, q)] ++ post ∧ wedge p q - wedge p r - wedge r q = 1

def initial (n : ℕ) : List Edge :=
  let k : ℤ := n
  let a : Point := (2, 3)
  let b : Point := (4, 4)
  let c : Point := (3, 2)
  let d : Point := (k-1, 1)
  let e : Point := (k, k-2)
  let f : Point := (k-2, k)
  let g : Point := (1, k-1)
  [(a,b),(b,c),(c,d),(d,e),(e,f),(f,g),(g,a)]

def insert (l : List Edge) (s : Instruction) : Option (List Edge) :=
  match l.drop s.1 with
  | [] => none
  | (p, q) :: rest =>
    if wedge p q - wedge p s.2 - wedge s.2 q = 1 then
      some (l.take s.1 ++ [(p,s.2), (s.2,q)] ++ rest)
    else none

theorem insert_sound {l l' : List Edge} {s : Instruction} (ok : insert l s = some l') :
    UnitCut l l' := by
  unfold insert at ok
  cases hd : l.drop s.1 with
  | nil => simp [hd] at ok
  | cons e rest =>
    rcases e with ⟨p, q⟩
    rw [hd] at ok
    dsimp only at ok
    split at ok
    · rename_i det
      injection ok with he
      exact ⟨l.take s.1, rest, p, q, s.2, by simpa [hd] using (List.take_append_drop s.1 l).symm, he.symm, det⟩
    · contradiction

def walk (l : List Edge) : List Instruction → Option (List Edge)
  | [] => some l
  | s :: ss => (insert l s).bind (fun l' => walk l' ss)

theorem walk_sound {l l' : List Edge} {ss : List Instruction} (ok : walk l ss = some l') :
    Relation.ReflTransGen UnitCut l l' := by
  induction ss generalizing l with
  | nil =>
    have he : l = l' := Option.some.inj ok
    exact he ▸ Relation.ReflTransGen.refl
  | cons s ss ih =>
    cases h : insert l s with
    | none => simp [walk, h] at ok
    | some m =>
      have hr := ih (l := m) (by simpa [walk, h] using ok)
      exact (Relation.ReflTransGen.single (insert_sound h)).trans hr

def polygon (n : ℕ) (x y : ℕ → ℕ) : List Edge :=
  let v (i : ℕ) : Point := (x i, y i)
  (List.range n).map (fun i => (v i, v ((i+1)%n)))

def target (n : ℕ) : Prop := ∃ x y : ℕ → ℕ, Valid n x y ∧
  Relation.ReflTransGen UnitCut (initial n) (polygon n x y)


theorem bijOn_of_finite {n : ℕ} {f : ℕ → ℕ}
    (hb : ∀ i : Fin n, 1 ≤ f i ∧ f i ≤ n)
    (hi : ∀ i j : Fin n, f i = f j → i = j)
    (hs : ∀ k : Fin n, ∃ i : Fin n, f i = (k : ℕ) + 1) :
    Set.BijOn f (Set.Iio n) (Set.Icc 1 n) := by
  refine ⟨fun a ha => hb ⟨a, ha⟩, ?_, ?_⟩
  · intro a ha b hb hab
    exact congrArg Fin.val (hi ⟨a, ha⟩ ⟨b, hb⟩ hab)
  · intro b hb
    obtain ⟨hb₁, hb₂⟩ := hb
    obtain ⟨i, he⟩ := hs ⟨b-1, by omega⟩
    exact ⟨i, i.isLt, by dsimp at he; omega⟩

def bijCheck (n : ℕ) (f : ℕ → ℕ) :=
  (∀ i : Fin n, 1 ≤ f i ∧ f i ≤ n) ∧
  (∀ i j : Fin n, f i = f j → i = j) ∧
  (∀ k : Fin n, ∃ i : Fin n, f i = (k : ℕ) + 1)

theorem bijCheck_iff (n : ℕ) (f : ℕ → ℕ) :
    bijCheck n f ↔ Set.BijOn f (Set.Iio n) (Set.Icc 1 n) := by
  constructor
  · rintro ⟨b, i, s⟩
    exact bijOn_of_finite b i s
  · rintro ⟨b, i, s⟩
    refine ⟨fun a => b a.isLt, fun a c e => Fin.ext (i a.isLt c.isLt e), ?_⟩
    intro k
    have hk := k.isLt
    obtain ⟨i, hi, he⟩ := s (show ((k : ℕ)+1) ∈ Set.Icc 1 n from ⟨by omega, by omega⟩)
    exact ⟨⟨i, hi⟩, he⟩

private def decBij (n : ℕ) (f : ℕ → ℕ) : Decidable (Set.BijOn f (Set.Iio n) (Set.Icc 1 n)) :=
  letI : Decidable (bijCheck n f) := by unfold bijCheck; infer_instance
  decidable_of_iff _ (bijCheck_iff n f)

private def decBound (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : Decidable (∀ i < n, P i) :=
  decidable_of_iff (∀ i : Fin n, P i) ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩

def validDec (n : ℕ) (x y : ℕ → ℕ) : Decidable (Valid n x y) := by
  unfold Valid
  letI (f : ℕ → ℕ) : Decidable (Set.BijOn f (Set.Iio n) (Set.Icc 1 n)) := decBij n f
  letI (P : ℕ → Prop) [DecidablePred P] : Decidable (∀ i < n, P i) := decBound n P
  infer_instance

def xOf (es : List Edge) (i : ℕ) := ((es.getD i default).1.1).toNat
def yOf (es : List Edge) (i : ℕ) := ((es.getD i default).1.2).toNat

def verify (n : ℕ) (cuts : List Instruction) : Bool :=
  match walk (initial n) cuts with
  | none => false
  | some es => @decide _ (validDec n (xOf es) (yOf es)) && decide (es = polygon n (xOf es) (yOf es))

theorem verified_witness {n : ℕ} {cuts : List Instruction} (hv : verify n cuts = true) :
    target n := by
  cases hw : walk (initial n) cuts with
  | none => simp [verify, hw] at hv
  | some es =>
    let _ := validDec n (xOf es) (yOf es)
    have both : Valid n (xOf es) (yOf es) ∧ es = polygon n (xOf es) (yOf es) := by
      simpa [verify, hw] using hv
    exact ⟨xOf es, yOf es, both.1, both.2 ▸ walk_sound hw⟩

private def cuts23 : List Instruction := [
    (1, 6, 7), (1, 5, 6), (2, 14, 16), (3, 7, 8),
    (3, 8, 9), (4, 17, 17), (4, 18, 18), (4, 19, 19),
    (5, 16, 15), (5, 20, 20), (5, 12, 13), (8, 9, 5),
    (10, 15, 14), (13, 10, 10), (14, 13, 12), (13, 11, 11)]

set_option maxRecDepth 20000 in
private theorem filled23 : target 23 := by
  apply verified_witness (cuts := cuts23)
  decide +kernel

private def cuts24 : List Instruction := [
    (1, 5, 5), (1, 13, 14), (1, 12, 13), (2, 15, 17),
    (3, 16, 18), (4, 17, 19), (3, 8, 11), (7, 6, 6),
    (8, 9, 8), (9, 20, 16), (8, 10, 9), (8, 7, 7),
    (8, 19, 20), (11, 14, 12), (11, 11, 10), (12, 18, 15),
    (11, 21, 21)]

set_option maxRecDepth 20000 in
private theorem filled24 : target 24 := by
  apply verified_witness (cuts := cuts24)
  decide +kernel

private def cuts25 : List Instruction := [
    (1, 6, 7), (1, 5, 6), (1, 12, 21), (3, 9, 11),
    (3, 16, 20), (5, 7, 8), (5, 8, 9), (6, 17, 17),
    (8, 10, 10), (8, 14, 13), (9, 13, 12), (9, 20, 18),
    (9, 21, 19), (9, 15, 14), (9, 22, 22), (12, 18, 15),
    (12, 19, 16), (14, 11, 5)]

set_option maxRecDepth 20000 in
private theorem filled25 : target 25 := by
  apply verified_witness (cuts := cuts25)
  decide +kernel

private def cuts26 : List Instruction := [
    (1, 5, 5), (1, 21, 22), (1, 20, 21), (1, 19, 20),
    (1, 18, 19), (3, 8, 10), (5, 12, 14), (5, 11, 13),
    (6, 6, 9), (8, 22, 23), (9, 15, 15), (9, 16, 16),
    (9, 17, 17), (10, 13, 12), (11, 9, 7), (11, 10, 8),
    (12, 14, 11), (13, 23, 18), (16, 7, 6)]

set_option maxRecDepth 20000 in
private theorem filled26 : target 26 := by
  apply verified_witness (cuts := cuts26)
  decide +kernel

private def cuts27 : List Instruction := [
    (1, 6, 7), (1, 5, 6), (2, 10, 12), (2, 14, 17),
    (4, 7, 8), (5, 20, 20), (5, 8, 9), (6, 9, 10),
    (6, 22, 24), (5, 13, 15), (10, 19, 19), (11, 18, 18),
    (11, 17, 16), (12, 11, 5), (12, 16, 14), (12, 15, 11),
    (10, 24, 23), (11, 23, 22), (10, 21, 21), (10, 12, 13)]

set_option maxRecDepth 20000 in
private theorem filled27 : target 27 := by
  apply verified_witness (cuts := cuts27)
  decide +kernel

private def cuts28 : List Instruction := [
    (1, 5, 5), (1, 9, 10), (2, 6, 6), (2, 7, 7),
    (2, 12, 14), (2, 11, 13), (2, 10, 12), (2, 14, 21),
    (4, 17, 20), (6, 22, 25), (9, 23, 22), (9, 8, 8),
    (10, 24, 23), (11, 20, 18), (11, 21, 19), (11, 25, 24),
    (11, 15, 15), (14, 19, 16), (14, 16, 11), (17, 13, 9),
    (20, 18, 17)]

set_option maxRecDepth 20000 in
private theorem filled28 : target 28 := by
  apply verified_witness (cuts := cuts28)
  decide +kernel

private def cuts29 : List Instruction := [
    (1, 6, 7), (1, 5, 6), (2, 10, 12), (2, 14, 17),
    (4, 7, 8), (5, 20, 20), (5, 8, 9), (6, 9, 10),
    (6, 24, 26), (5, 13, 15), (10, 19, 19), (11, 18, 18),
    (11, 17, 16), (12, 11, 5), (12, 16, 14), (12, 15, 11),
    (10, 25, 24), (10, 21, 21), (10, 12, 13), (11, 22, 22),
    (12, 26, 25), (12, 23, 23)]

set_option maxRecDepth 20000 in
private theorem filled29 : target 29 := by
  apply verified_witness (cuts := cuts29)
  decide +kernel

private def cuts30 : List Instruction := [
    (1, 6, 7), (1, 5, 6), (2, 8, 10), (3, 7, 8),
    (3, 13, 19), (5, 25, 25), (5, 26, 26), (6, 19, 18),
    (6, 27, 27), (6, 20, 21), (7, 21, 22), (8, 10, 13),
    (12, 24, 24), (13, 23, 23), (13, 12, 11), (12, 17, 16),
    (12, 18, 17), (13, 22, 20), (15, 16, 15), (16, 15, 14),
    (16, 11, 9), (15, 14, 12), (15, 9, 5)]

set_option maxRecDepth 20000 in
private theorem filled30 : target 30 := by
  apply verified_witness (cuts := cuts30)
  decide +kernel

end A288249FiniteFillings

open A288249FiniteFillings

theorem OMA.solution : OMA.R_oeis_a288249_R1_H2_R1.H2 := by
  intro n hn hlo
  interval_cases n
  · exact filled23
  · exact filled24
  · exact filled25
  · exact filled26
  · exact filled27
  · exact filled28
  · exact filled29
  · exact filled30
