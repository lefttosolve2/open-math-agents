import OMAReductions.R_oeis_a230040_R1

open OMA.S_oeis_a230040

private def xList : List ℕ := [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 60, 1, 1, 1, 1, 1, 1, 1, 1, 1, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def yList : List ℕ := [0, 0, 0, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2, 5, 4, 5, 1, 1, 2, 4, 4, 1, 2, 7, 1, 2, 2, 4, 5, 9, 7, 1, 1, 2, 1, 2, 5, 4, 5, 9, 7, 1, 1, 2, 1, 2, 5, 4, 5, 1, 2, 1, 2, 5, 4, 5, 15, 7, 15, 9, 19, 30, 1, 2, 14, 4, 5, 19, 7, 19, 9, 30, 1, 2, 1, 2, 1, 2, 5, 4, 5, 40, 7, 22, 1, 2, 15, 1, 2, 14, 4, 5, 9, 7, 19, 9, 4, 14, 15, 49, 14, 1, 2, 30, 4, 5, 42, 7, 22, 1, 2, 1, 1, 2, 4, 4, 1, 2, 7, 4, 5, 60, 1, 2, 9, 4, 1, 2, 7, 1, 2, 60, 4, 5, 9, 7, 15, 1, 2, 14, 4, 5, 14, 7, 19, 9, 60, 19, 40, 39, 14]
private def sgPrimes : List ℕ := [5, 11, 23, 29, 41, 53, 83, 89, 113, 131, 173, 179, 191, 233, 239, 251, 281, 293, 359, 419, 431, 443, 491, 509, 593, 641, 653, 659, 683, 719, 743, 761, 809, 1439, 3779, 4409, 11519]

private lemma sgPrimes_ok : ∀ p ∈ sgPrimes, IsSophieGermain p := by
  intro p hp
  simp only [sgPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩

private lemma check_all :
    ∀ n : Fin 151, 2 < n.val →
      let x := xList.getD n.val 0
      let y := yList.getD n.val 0
      let z := n.val - x - y
      x + y + z = n.val ∧ y ≤ z ∧
        (6 * x - 1) ∈ sgPrimes ∧ (6 * y - 1) ∈ sgPrimes ∧
        (6 * z - 1) ∈ sgPrimes ∧ (6 * x * y - 1) ∈ sgPrimes ∧
        (6 * x * z - 1) ∈ sgPrimes := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a230040_R1.H1 := by
  intro n hhi hlo
  have h := check_all ⟨n, by omega⟩ hlo
  dsimp only at h
  rcases h with ⟨hsum, hle, h1, h2, h3, h4, h5⟩
  exact ⟨xList.getD n 0, yList.getD n 0, n - xList.getD n 0 - yList.getD n 0,
    hsum, hle, sgPrimes_ok _ h1, sgPrimes_ok _ h2, sgPrimes_ok _ h3,
    sgPrimes_ok _ h4, sgPrimes_ok _ h5⟩
