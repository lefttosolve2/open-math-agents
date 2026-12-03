import OMAStatements.S_mo_200550
import Mathlib

theorem OMA.W244.red_map_some (l : List Bool) : (l.map some).reduceOption = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.reduceOption_cons_of_some, ih]

theorem OMA.W244.pad (l : List Bool) (b : ℕ) (hb : l.length ≤ b) :
    ∃ w : Fin b → Option Bool, (List.ofFn w).reduceOption = l := by
  set L : List (Option Bool) := l.map some ++ List.replicate (b - l.length) none with hLdef
  have hL : L.length = b := by simp [hLdef]; omega
  refine ⟨fun i => L[i.val]'(by omega), ?_⟩
  have : List.ofFn (fun i : Fin b => L[i.val]'(by omega)) = L := by
    apply List.ext_getElem
    · simp [hL]
    · intro n h1 h2; simp
  rw [this, hLdef, List.reduceOption_append, List.reduceOption_replicate_none,
    List.append_nil, OMA.W244.red_map_some]

theorem OMA.solution : type_of% @OMA.S_mo_200550.main := by
  intro data ⟨c0, hc0⟩
  refine ⟨?_, ?_⟩
  · intro b c hc x hx
    simp only [OMA.S_mo_200550.search, Finset.mem_filter] at hc
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp (hc.2 hx)
    exact ⟨_, hw⟩
  · choose! wf hwf using hc0
    let B : ℕ := data.sup (fun x => (wf x).length) +
      Finset.univ.sup (fun i : Fin 7 => Finset.univ.sup (fun j : Fin 3 => (c0 i j).natAbs))
    refine ⟨B, c0, ?_⟩
    simp only [OMA.S_mo_200550.search, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Fintype.mem_piFinset]
      intro j
      have h1 : (c0 i j).natAbs ≤ B := by
        have a1 : (c0 i j).natAbs ≤ Finset.univ.sup (fun j : Fin 3 => (c0 i j).natAbs) :=
          Finset.le_sup (f := fun j : Fin 3 => (c0 i j).natAbs) (Finset.mem_univ j)
        have a2 : Finset.univ.sup (fun j : Fin 3 => (c0 i j).natAbs) ≤
            Finset.univ.sup (fun i : Fin 7 => Finset.univ.sup (fun j : Fin 3 => (c0 i j).natAbs)) :=
          Finset.le_sup (f := fun i : Fin 7 => Finset.univ.sup (fun j : Fin 3 => (c0 i j).natAbs))
            (Finset.mem_univ i)
        omega
      rw [Finset.mem_image]
      refine ⟨(c0 i j + B).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    · intro x hx
      have hl : (wf x).length ≤ B := by
        have := Finset.le_sup (f := fun x => (wf x).length) hx
        omega
      obtain ⟨w, hw⟩ := OMA.W244.pad (wf x) B hl
      rw [Finset.mem_image]
      exact ⟨w, Finset.mem_univ _, by rw [hw]; exact hwf x hx⟩
