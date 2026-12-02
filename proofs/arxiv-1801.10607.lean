import OMAStatements.S_arxiv_1801_10607

open OMA.S_arxiv_1801_10607

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_10607.main := by
  intro n k l hn hl hlk
  classical
  let zero : Fin n := ⟨0, hn⟩
  let directions : Finset (Fin (k + 1)) := Finset.univ.map (Fin.castLEEmb hlk)
  have hdirs : directions.card = l := by simp [directions]
  have hz : (0 : Fin (k + 1)) ∈ directions := by
    let z : Fin l := ⟨0, hl⟩
    exact Finset.mem_map.mpr ⟨z, Finset.mem_univ _, Fin.ext rfl⟩
  let face (x : Fin k → Fin n) : Fin (k + 1) → Fin n := Fin.cons zero x
  let S := Finset.univ.image face
  have hS : S.card = n ^ k := by
    rw [Finset.card_image_of_injective _]
    · simp
    · intro x y h
      funext i
      simpa [face] using congrFun h i.succ
  have hcover : Covers l S (fun _ => directions) := by
    refine ⟨fun _ _ => hdirs, ?_⟩
    intro y
    refine ⟨face (Fin.tail y), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
      Or.inr ⟨0, hz, y 0, ?_⟩⟩
    change y = Function.update (Fin.cons zero (Fin.tail y)) 0 (y 0)
    rw [Fin.update_cons_zero, Fin.cons_self_tail]
  let feasible := {m | ∃ S directions, Covers (n := n) (k := k + 1) l S directions ∧ S.card = m}
  have hex : ∃ m, m ∈ feasible := ⟨n ^ k, S, _, hcover, hS⟩
  let m := Nat.find hex
  have hleast : IsLeast feasible m := ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩
  refine ⟨m, hleast, ?_, hleast.2 ⟨S, _, hcover, hS⟩⟩
  obtain ⟨T, dims, hT, hcard⟩ := hleast.1
  let line (x : Fin (k + 1) → Fin n) (i : Fin (k + 1)) :=
    (Finset.univ.erase (x i)).image (Function.update x i)
  let cells (x : Fin (k + 1) → Fin n) := insert x ((dims x).biUnion (line x))
  have hline x i : (line x i).card ≤ n - 1 := by
    apply Finset.card_image_le.trans
    simp
  have hcells x (hx : x ∈ T) : (cells x).card ≤ l * (n - 1) + 1 := by
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
    calc
      ((dims x).biUnion (line x)).card ≤ ∑ i ∈ dims x, (line x i).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ dims x, (n - 1) := Finset.sum_le_sum (fun i _ => hline x i)
      _ = _ := by simp [hT.1 x hx]
  have hall : Finset.univ ⊆ T.biUnion cells := by
    intro y _
    obtain ⟨x, hx, rfl | ⟨i, hi, a, rfl⟩⟩ := hT.2 y
    · exact Finset.mem_biUnion.mpr ⟨y, hx, Finset.mem_insert_self _ _⟩
    · refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
      by_cases ha : a = x i
      · simp [cells, ha]
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨i, hi, Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩, rfl⟩⟩)
  calc
    n ^ (k + 1) = (Finset.univ : Finset (Fin (k + 1) → Fin n)).card := by simp
    _ ≤ (T.biUnion cells).card := Finset.card_le_card hall
    _ ≤ ∑ x ∈ T, (cells x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ T, (l * (n - 1) + 1) := Finset.sum_le_sum hcells
    _ = _ := by simp [hcard]
