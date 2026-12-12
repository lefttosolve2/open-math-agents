import OMAStatements.S_mo_160530

open OMA.S_mo_160530

private lemma sgn_triple (a b c : Bool) :
    sgn (Bool.xor (Bool.xor a b) c) = sgn a * sgn b * sgn c := by
  cases a <;> cases b <;> cases c <;> decide

private lemma sgn_sq (a : Bool) : sgn a * sgn a = 1 := by
  cases a <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_160530.main := by
  let H : Fin 4 → Fin 4 → Bool :=
    ![![true, true, true, true], ![true, false, true, false],
      ![true, true, false, false], ![true, false, false, true]]
  have hH_ortho : Ortho H := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [H, dot, sgn, Fin.sum_univ_four]
  have hH_no : ¬ ∃ r : Fin 4 → Bool, ∀ i, dot r (H i) = 0 := by
    rintro ⟨r, hr⟩
    have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
    simp only [H, dot, Fin.sum_univ_four] at h0 h1 h2 h3
    cases h0' : r 0 <;> cases h1' : r 1 <;> cases h2' : r 2 <;> cases h3' : r 3 <;>
      simp [h0', h1', h2', h3', sgn] at h0 h1 h2 h3
  refine ⟨⟨H, hH_ortho, hH_no⟩, ?_⟩
  rintro m ⟨M, hO, hno⟩
  by_contra hlt
  have hm : m ≤ 3 := by omega
  interval_cases m
  · exact hno ⟨fun _ => true, fun i => Fin.elim0 i⟩
  · have h1 : ∀ u : Fin 4 → Bool, ∃ r : Fin 4 → Bool, dot r u = 0 := by decide
    obtain ⟨r, hr⟩ := h1 (M 0)
    exact hno ⟨r, fun i => by fin_cases i; exact hr⟩
  · have h2 : ∀ u v : Fin 4 → Bool, dot u v = 0 → ∃ r : Fin 4 → Bool, dot r u = 0 ∧ dot r v = 0 := by decide
    obtain ⟨r, hr0, hr1⟩ := h2 (M 0) (M 1) (hO 0 1 (by decide))
    exact hno ⟨r, fun i => by fin_cases i <;> assumption⟩
  · refine hno ⟨fun k => Bool.xor (Bool.xor (M 0 k) (M 1 k)) (M 2 k), fun i => ?_⟩
    fin_cases i
    · change dot (fun k => Bool.xor (Bool.xor (M 0 k) (M 1 k)) (M 2 k)) (M 0) = 0
      calc dot (fun k => Bool.xor (Bool.xor (M 0 k) (M 1 k)) (M 2 k)) (M 0)
          = ∑ k, sgn (M 0 k) * sgn (M 1 k) * sgn (M 2 k) * sgn (M 0 k) := by
            simp only [dot, sgn_triple]
        _ = dot (M 1) (M 2) := Finset.sum_congr rfl fun k _ => by
            calc sgn (M 0 k) * sgn (M 1 k) * sgn (M 2 k) * sgn (M 0 k)
                = (sgn (M 0 k) * sgn (M 0 k)) * (sgn (M 1 k) * sgn (M 2 k)) := by ring
              _ = sgn (M 1 k) * sgn (M 2 k) := by rw [sgn_sq, one_mul]
        _ = 0 := hO 1 2 (by decide)
    · change dot (fun k => Bool.xor (Bool.xor (M 0 k) (M 1 k)) (M 2 k)) (M 1) = 0
      calc dot (fun k => Bool.xor (Bool.xor (M 0 k) (M 1 k)) (M 2 k)) (M 1)
          = ∑ k, sgn (M 0 k) * sgn (M 1 k) * sgn (M 2 k) * sgn (M 1 k) := by
            simp only [dot, sgn_triple]
        _ = dot (M 0) (M 2) := Finset.sum_congr rfl fun k _ => by
            calc sgn (M 0 k) * sgn (M 1 k) * sgn (M 2 k) * sgn (M 1 k)
                = (sgn (M 1 k) * sgn (M 1 k)) * (sgn (M 0 k) * sgn (M 2 k)) := by ring
              _ = sgn (M 0 k) * sgn (M 2 k) := by rw [sgn_sq, one_mul]
        _ = 0 := hO 0 2 (by decide)
    · change dot (fun k => Bool.xor (Bool.xor (M 0 k) (M 1 k)) (M 2 k)) (M 2) = 0
      calc dot (fun k => Bool.xor (Bool.xor (M 0 k) (M 1 k)) (M 2 k)) (M 2)
          = ∑ k, sgn (M 0 k) * sgn (M 1 k) * sgn (M 2 k) * sgn (M 2 k) := by
            simp only [dot, sgn_triple]
        _ = dot (M 0) (M 1) := Finset.sum_congr rfl fun k _ => by
            calc sgn (M 0 k) * sgn (M 1 k) * sgn (M 2 k) * sgn (M 2 k)
                = (sgn (M 2 k) * sgn (M 2 k)) * (sgn (M 0 k) * sgn (M 1 k)) := by ring
              _ = sgn (M 0 k) * sgn (M 1 k) := by rw [sgn_sq, one_mul]
        _ = 0 := hO 0 1 (by decide)
