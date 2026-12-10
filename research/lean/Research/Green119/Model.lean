import Research.Green119.Propagation

/-! The zero-indexed endpoint problem for the gap preceding the red point 119. -/

namespace Green119

abbrev Coloring := Fin 217 → Bool

def NoRedThree (r : Coloring) : Prop :=
  ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
    ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true

def NoBlueFifteen (r : Coloring) : Prop :=
  ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
    ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false

/-- A blue point at 217 would finish a fifteen-term arithmetic progression. -/
def BlueEndpoint (r : Coloring) : Prop :=
  ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
    r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

structure FixedCells (r : Coloring) : Prop where
  red106 : r 106 = true
  red119 : r 119 = true
  red120 : r 120 = true
  blueGap : ∀ i : Fin 217, 108 ≤ i.val → i.val < 119 → r i = false

/-- A search case fixes every earlier candidate blue and its stated first point red. -/
def FirstRedCase (earlier : List Nat) (p : Nat) : Prop :=
  ∀ r : Coloring, FixedCells r → (∀ q ∈ earlier, r (Fin.ofNat 217 q) = false) →
    r (Fin.ofNat 217 p) = true → NoRedThree r → NoBlueFifteen r → BlueEndpoint r

theorem firstRedCase_of_certificate (p : Nat) (earlier : List Nat) {redMask blueMask : Nat}
    (hbound : ∀ q ∈ [106, 120, p] ++ earlier, q < 217)
    (hred : ∀ x : Fin 218, Certificate.Bit redMask x.val →
      x.val = 119 ∨ x.val ∈ [106, 120, p])
    (hblue : ∀ x : Fin 218, Certificate.Bit blueMask x.val →
      (108 ≤ x.val ∧ x.val < 119) ∨ x.val = 217 ∨ x.val ∈ earlier)
    (closed : Certificate.ClosedState 218 (redMask, blueMask)) : FirstRedCase earlier p := by
  intro r fixed blueFirst redFirst noThree noFifteen
  apply Certificate.closed_to 119 (by decide) [106, 120, p] earlier hbound hred hblue closed
    r (fixed.blueGap 108 (by decide) (by decide)) fixed.red119
    (fun i hi hi' => fixed.blueGap i (Nat.le_of_lt hi) hi') _ blueFirst noThree noFifteen
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact fixed.red106
  · exact fixed.red120
  · exact redFirst

end Green119
