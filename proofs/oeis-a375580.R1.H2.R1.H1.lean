import OMAReductions.R_oeis_a375580_R1_H2_R1

private instance {m : ℕ} [NeZero m] (a : ZMod m) : Decidable (IsSquare a) := by
  unfold IsSquare
  infer_instance

private structure CubePartition where
  x : ℕ
  y : ℕ
  z : ℕ
  k : ℕ

private def partition : ℕ → CubePartition
  | 227  => ⟨26, 32, 169, 52⟩
  | 347  => ⟨2, 45, 300, 30⟩
  | 467  => ⟨5, 12, 450, 30⟩
  | 587  => ⟨2, 169, 416, 52⟩
  | 683  => ⟨20, 325, 338, 130⟩
  | 947  => ⟨2, 245, 700, 70⟩
  | 1283 => ⟨40, 275, 968, 220⟩
  | 1427 => ⟨1, 54, 1372, 42⟩
  | 1619 => ⟨9, 23, 1587, 69⟩
  | 1667 => ⟨25, 270, 1372, 210⟩
  | 1787 => ⟨2, 21, 1764, 42⟩
  | 1811 => ⟨9, 68, 1734, 102⟩
  | 1907 => ⟨32, 750, 1125, 300⟩
  | 2003 => ⟨2, 972, 1029, 126⟩
  | 2027 => ⟨25, 242, 1760, 220⟩
  | 2243 => ⟨26, 169, 2048, 208⟩
  | 2339 => ⟨8, 1000, 1331, 220⟩
  | 2939 => ⟨2, 121, 2816, 88⟩
  | _    => ⟨0, 0, 0, 0⟩

-- Enumerate only the residue class 11 modulo 24.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem checkedPartitions :
    ∀ i : Fin 125,
      let p := 24 * i.val + 11
      let w := partition p
      176 < p → p.Prime →
      (¬ IsSquare (p : ZMod 5) ∨ ¬ IsSquare (p : ZMod 11)) →
      IsSquare (p : ZMod 53) →
      0 < w.x ∧ w.x ≤ w.y ∧ w.y ≤ w.z ∧ w.x + w.y + w.z = p ∧
        w.x * w.y * w.z = w.k ^ 3 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a375580_R1_H2_R1.H1 := by
  intro p hbound hprime hlarge hmod hnon hsq
  let i : Fin 125 := ⟨p / 24, by omega⟩
  have hi : 24 * i.val + 11 = p := by
    dsimp [i]
    omega
  have h := checkedPartitions i
  dsimp only at h
  rw [hi] at h
  obtain ⟨hx, hxy, hyz, ht, hk⟩ := h hlarge hprime hnon hsq
  exact CubeParts.of_sorted hx hxy hyz ht hk
