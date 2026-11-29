import OMAStatements.S_mo_490052

open OMA.S_mo_490052

set_option maxHeartbeats 800000 in

theorem OMA.solution : type_of% @OMA.S_mo_490052.main := by
  classical
  intro k r N T hT
  suffices aux : ∃ rows : List (Fin k → Set ℚ), rows.length = N ∧ compatible r T rows ∧
      ∃ P : Finset ℚ, 1 ∈ P ∧ 0 ∉ P ∧ ∀ y ∈ prefixProducts rows, y ∈ P by
    obtain ⟨rows, hlen, hrows, _⟩ := aux
    exact ⟨rows, hlen, hrows⟩
  induction N with
  | zero =>
    refine ⟨[], rfl, trivial, {1}, by simp, by simp, ?_⟩
    intro y hy
    simpa [prefixProducts] using hy
  | succ N ih =>
    obtain ⟨rows, hlen, hrows, P, h1, h0, hP⟩ := ih
    let nums := Finset.Icc 1 r
    let F := Finset.image₂ (fun (n : ℕ) (y : ℚ) => n * y) nums P
    have hF : (0 : ℚ) ∉ F := by
      intro h
      obtain ⟨n, hn, y, hy, hz⟩ := Finset.mem_image₂.mp h
      have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
      exact (mul_ne_zero (by exact_mod_cast hn'.ne') (fun he => h0 (he ▸ hy))) hz
    choose t ht htT using fun c => (hT c).2 F hF
    let A (c : Fin k) := nums.image (fun n : ℕ => (n : ℚ) * t c)
    let row (c : Fin k) : Set ℚ := ↑(A c)
    have valid (c : Fin k) (x : ℚ) (hx : x ∈ row c) (y : ℚ) (hy : y ∈ P) :
        x * y ∈ T c := by
      change x ∈ nums.image (fun n : ℕ => (n : ℚ) * t c) at hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      have h := htT c ((n : ℚ) * y) (Finset.mem_image₂.mpr ⟨n, hn, y, hy, rfl⟩)
      convert h using 1 <;> ring
    let all := Finset.univ.biUnion A
    let next := insert 1 (Finset.image₂ (· * ·) all P)
    refine ⟨row :: rows, by simp [hlen], ⟨?_, hrows⟩, next, by simp [next], ?_, ?_⟩
    · intro c
      refine ⟨⟨fun _ => t c, ?_⟩, ?_, ?_⟩
      · intro I hI
        change (∑ _i ∈ I, t c) ∈ nums.image (fun n : ℕ => (n : ℚ) * t c)
        apply Finset.mem_image.mpr
        refine ⟨I.card, Finset.mem_Icc.mpr ⟨hI.card_pos, ?_⟩, ?_⟩
        · simpa using I.card_le_univ
        · simp
      · intro x hx
        simpa using valid c x hx 1 h1
      · intro x hx y hy
        exact valid c x hx y (hP y hy)
    · intro hz
      rcases Finset.mem_insert.mp hz with he | he
      · norm_num at he
      obtain ⟨x, hx, y, hy, heq⟩ := Finset.mem_image₂.mp he
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hx
      rcases mul_eq_zero.mp heq with h | h
      · exact (hT c).1 (by simpa [h] using valid c x hc 1 h1)
      · exact h0 (h ▸ hy)
    · intro z hz
      rcases hz with rfl | ⟨c, x, hx, y, hy, rfl⟩
      · exact Finset.mem_insert_self ..
      · apply Finset.mem_insert_of_mem
        exact Finset.mem_image₂_of_mem (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hx⟩) (hP y hy)
