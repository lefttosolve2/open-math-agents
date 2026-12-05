import OMAStatements.S_mo_200550

namespace OMA.P_mo_200550

open OMA.S_mo_200550 Finset

private lemma exists_ofFn_reduceOption (bound : ℕ) (w : List Bool) (hw : w.length ≤ bound) :
    ∃ f : Fin bound → Option Bool, (List.ofFn f).reduceOption = w := by
  let f : Fin bound → Option Bool := fun i =>
    if h : i.val < w.length then some (w[i.val]'h) else none
  refine ⟨f, ?_⟩
  have htake : ∀ n (hn : n ≤ bound),
      ((List.ofFn f).take n).reduceOption = w.take n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm_lt : m < bound := Nat.lt_of_succ_le hm
      rw [List.take_add_one, List.take_add_one]
      have hlen_f : (List.ofFn f).length = bound := List.length_ofFn
      rw [List.getElem?_eq_getElem (by omega : m < (List.ofFn f).length),
        List.getElem_ofFn]
      by_cases hmw : m < w.length
      · rw [List.getElem?_eq_getElem hmw]
        simp only [f, hmw, ↓reduceDIte, Option.toList_some, List.reduceOption_append,
          List.reduceOption_cons_of_some, List.reduceOption_nil, ih (Nat.le_of_succ_le hm)]
      · rw [List.getElem?_eq_none (by omega)]
        simp only [f, hmw, ↓reduceDIte, Option.toList_some, Option.toList_none,
          List.reduceOption_append, List.reduceOption_cons_of_none, List.reduceOption_nil,
          List.append_nil, ih (Nat.le_of_succ_le hm)]
  have hfull := htake bound le_rfl
  rw [List.take_of_length_le (by simp), List.take_of_length_le hw] at hfull
  exact hfull

theorem solution :
    ∀ data : Finset Vec,
      (∃ c : Candidate, ∀ x ∈ data, ∃ w : List Bool, recover c w = x) →
      (∀ b c, c ∈ search data b → ∀ x ∈ data, ∃ w : List Bool, recover c w = x) ∧
      ∃ b, (search data b).Nonempty := by
  intro data ⟨c, hc⟩
  constructor
  · intro b c' hc' x hx
    simp only [search, mem_filter] at hc'
    have hx' := hc'.2 hx
    rcases mem_image.mp hx' with ⟨w, -, rfl⟩
    exact ⟨(List.ofFn w).reduceOption, rfl⟩
  · choose w hw using fun x : data => hc x.1 x.2
    let b1 : ℕ := univ.sup (fun i : Fin 7 => univ.sup (fun j : Fin 3 => (c i j).natAbs))
    let b2 : ℕ := data.attach.sup (fun x => (w x).length)
    let b : ℕ := max b1 b2
    refine ⟨b, c, ?_⟩
    simp only [search, mem_filter]
    constructor
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Fintype.mem_piFinset]
      intro j
      rw [mem_image]
      have hle_b1 : (c i j).natAbs ≤ b1 := by
        calc (c i j).natAbs ≤ univ.sup (fun j' : Fin 3 => (c i j').natAbs) :=
              le_sup (f := fun j' : Fin 3 => (c i j').natAbs) (mem_univ j)
          _ ≤ b1 := le_sup (f := fun i' : Fin 7 => univ.sup (fun j' : Fin 3 => (c i' j').natAbs))
              (mem_univ i)
      have hle_b : (c i j).natAbs ≤ b := hle_b1.trans (le_max_left _ _)
      have hge : -(b : ℤ) ≤ c i j := by
        have := neg_abs_le (c i j)
        have : (c i j).natAbs = |c i j| := Int.natCast_natAbs (c i j)
        omega
      have hle : c i j ≤ (b : ℤ) := by
        have := le_abs_self (c i j)
        have : (c i j).natAbs = |c i j| := Int.natCast_natAbs (c i j)
        omega
      refine ⟨(c i j + b).toNat, ?_, ?_⟩
      · rw [mem_range]
        omega
      · omega
    · intro x hx
      rw [mem_image]
      have hw_len : (w ⟨x, hx⟩).length ≤ b := by
        calc (w ⟨x, hx⟩).length ≤ b2 :=
              le_sup (f := fun y : data => (w y).length) (mem_attach data ⟨x, hx⟩)
          _ ≤ b := le_max_right _ _
      obtain ⟨f, hf⟩ := exists_ofFn_reduceOption b (w ⟨x, hx⟩) hw_len
      exact ⟨f, mem_univ f, by rw [hf, hw ⟨x, hx⟩]⟩

end OMA.P_mo_200550

theorem OMA.solution : type_of% @OMA.S_mo_200550.main := OMA.P_mo_200550.solution
