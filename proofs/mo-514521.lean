import OMAStatements.S_mo_514521

open OMA.S_mo_514521
namespace DrawCertificate

instance (p : Pos) : Decidable p.over :=
  inferInstanceAs (Decidable (p.mover = (0,0) ∨ p.other = (0,0)))

instance (a b c d : ZMod 5) : Decidable (({a,b} : Set (ZMod 5)) = {c,d}) :=
  decidable_of_iff ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) Set.pair_eq_pair_iff.symm

def attackList (p : Pos) (i j : Fin 2) : List Pos :=
  if ¬ p.over ∧ hand p.mover i ≠ 0 ∧ hand p.other j ≠ 0 then
    [⟨hit p.other j (hand p.mover i), p.mover, p.otherUsedSpecial, false⟩]
  else []

def specialList (p : Pos) (c d : ZMod 5) : List Pos :=
  if ¬ p.over ∧ p.moverUsedSpecial = false ∧
      c + d = p.mover.1 + p.mover.2 ∧
      ({c, d} : Set (ZMod 5)) ≠ {p.mover.1, p.mover.2} then
    [⟨p.other, (c, d), p.otherUsedSpecial, true⟩]
  else []

def residues : List (ZMod 5) := [0,1,2,3,4]

lemma mem_residues (c : ZMod 5) : c ∈ residues := by
  fin_cases c
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

def moves (p : Pos) : List Pos :=
  ((List.finRange 2).flatMap fun i => (List.finRange 2).flatMap fun j => attackList p i j) ++
  (residues.flatMap fun c => residues.flatMap fun d => specialList p c d)

lemma mem_attackList (p q : Pos) (i j : Fin 2) :
    q ∈ attackList p i j ↔ ¬ p.over ∧ hand p.mover i ≠ 0 ∧ hand p.other j ≠ 0 ∧
      q = ⟨hit p.other j (hand p.mover i), p.mover, p.otherUsedSpecial, false⟩ := by
  unfold attackList
  split_ifs <;> simp_all

lemma mem_specialList (p q : Pos) (c d : ZMod 5) :
    q ∈ specialList p c d ↔ ¬ p.over ∧ p.moverUsedSpecial = false ∧
      c + d = p.mover.1 + p.mover.2 ∧
      ({c, d} : Set (ZMod 5)) ≠ {p.mover.1, p.mover.2} ∧
      q = ⟨p.other, (c, d), p.otherUsedSpecial, true⟩ := by
  unfold specialList
  split_ifs <;> simp_all

lemma mem_moves (p q : Pos) : q ∈ moves p ↔ Move p q := by
  simp only [moves, List.mem_append, List.mem_flatMap, List.mem_finRange, mem_residues,
    true_and, mem_attackList, mem_specialList]
  constructor
  · rintro (⟨i,j,ho,hi,hj,rfl⟩ | ⟨c,d,ho,hu,hs,hn,rfl⟩)
    · exact Move.attack p i j ho hi hj
    · exact Move.special p c d ho hu hs hn
  · intro h
    cases h with
    | attack i j ho hi hj => exact Or.inl ⟨i,j,ho,hi,hj,rfl⟩
    | special c d ho hu hs hn => exact Or.inr ⟨c,d,ho,hu,hs,hn,rfl⟩

def code (p : Pos) : Nat :=
  (((p.mover.1.val * 5 + p.mover.2.val) * 5 + p.other.1.val) * 5 + p.other.2.val) * 4 +
    (if p.moverUsedSpecial then 2 else 0) + (if p.otherUsedSpecial then 1 else 0)

def win (p : Pos) : Bool := Nat.testBit 0xa000a00000a0a0afa0aff00002000000000f0000f20fff000000000f000020000f0f2ff0000f00000000000000ff00ff0000a000a2000000a00fa20ff00002000000000f0000f20fff0000a0000a00aaf00a00aaf0f000000000f0000f000000ff0f0000f000020000f00000f2f0f000000000a000af00a020af2f000000000f000020000f0f2ff000000000f0000f000000ff0f0a000aa00f0000a0000a0faaf0000f0000f0000000002ff02f0a002a000f0000a000002fa0f0000f00000000000000ff00ff0000f000020000f00000f2f0f0000f0000f0000000002ff02fa0a0f0000aa00000000afa0af00a0f00000a00020000af02af0000a000a2000000a00fa20ff000000000a000af00a020af2f0a002a000f0000a000002fa0f00a0f00000a00020000af02af0000000000000000000000000 (code p)

def loss (p : Pos) : Bool := Nat.testBit 0xc0c000c000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000c0000000c0000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000cc000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000c00c00000000000c000000000000000c0c000c000c00c000c0000000c0000000c0000000000c00000000000cc000c0c00000c00c00000000000c000fffffffffffffffffffffffff (code p)

def Certificate (p : Pos) : Prop :=
  (p.other = (0,0) → p.mover ≠ (0,0) → win p = true) ∧
  (p.mover = (0,0) → loss p = true) ∧
  ((moves p).all (fun q => !loss q || win p) = true) ∧
  (¬p.over → (moves p).all win = true → loss p = true)
instance (p : Pos) : Decidable (Certificate p) := by
  unfold Certificate
  infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert0 : ∀ b c d : ZMod 5, ∀ u v : Bool,
    Certificate ⟨(0,b),(c,d),u,v⟩ := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert1 : ∀ b c d : ZMod 5, ∀ u v : Bool,
    Certificate ⟨(1,b),(c,d),u,v⟩ := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert2 : ∀ b c d : ZMod 5, ∀ u v : Bool,
    Certificate ⟨(2,b),(c,d),u,v⟩ := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert3 : ∀ b c d : ZMod 5, ∀ u v : Bool,
    Certificate ⟨(3,b),(c,d),u,v⟩ := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cert4 : ∀ b c d : ZMod 5, ∀ u v : Bool,
    Certificate ⟨(4,b),(c,d),u,v⟩ := by decide +kernel
lemma certificate (p : Pos) : Certificate p := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩,u,v⟩
  fin_cases a
  · exact cert0 b c d u v
  · exact cert1 b c d u v
  · exact cert2 b c d u v
  · exact cert3 b c d u v
  · exact cert4 b c d u v

lemma classified {b : Bool} {p : Pos} (h : Forced b p) :
    (if b then win p else loss p) = true := by
  induction h with
  | otherLost p hz hn => exact (certificate p).1 hz hn
  | moverLost p hz => exact (certificate p).2.1 hz
  | move p q hm hf ih =>
    have hc := List.all_eq_true.mp (certificate p).2.2.1 q ((mem_moves p q).mpr hm)
    change loss q = true at ih
    simpa [ih] using hc
  | allMoves p hn hh ih =>
    exact (certificate p).2.2.2 hn (List.all_eq_true.mpr fun q hq =>
      ih q ((mem_moves p q).mp hq))

end DrawCertificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514521.main) := by
  have hw : DrawCertificate.win start = false := by decide +kernel
  have hl : DrawCertificate.loss start = false := by decide +kernel
  rintro (h | h)
  · have hc := DrawCertificate.classified h
    simp [hw] at hc
  · have hc := DrawCertificate.classified h
    simp [hl] at hc
