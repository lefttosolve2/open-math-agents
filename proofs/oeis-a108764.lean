import OMAStatements.S_oeis_a108764
open OMA.S_oeis_a108764

private theorem encode_eq (r : ℕ × ℕ) (p : ℕ)
    (hp : validNumerator r p) (hmin : ∀ n < p, ¬ validNumerator r n)
    (hne : p ≠ 0) : encode r = p * partner r p := by
  have hs : sInf {n : ℕ | validNumerator r n} = p := by
    apply le_antisymm
    · exact Nat.sInf_le hp
    · apply le_csInf ⟨p, hp⟩
      intro n hn
      by_contra h
      exact hmin n (by omega) hn
  simp [encode, hs, hne]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
 theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108764.main) := by
  have h1 : encode (1,1) = 4 := by
    rw [encode_eq (1,1) 2 (by decide) (by decide) (by decide)]
    rfl
  have h2 : encode (2,1) = 10 := by
    rw [encode_eq (2,1) 5 (by decide) (by decide) (by decide)]
    rfl
  have h3 : encode (3,2) = 15 := by
    rw [encode_eq (3,2) 5 (by decide) (by decide) (by decide)]
    rfl
  have h4 : encode (3,1) = 33 := by
    rw [encode_eq (3,1) 11 (by decide) (by decide) (by decide)]
    rfl
  have h5 : encode (4,3) = 6 := by
    rw [encode_eq (4,3) 3 (by decide) (by decide) (by decide)]
    rfl
  have h6 : encode (5,2) = 133 := by
    rw [encode_eq (5,2) 19 (by decide) (by decide) (by decide)]
    rfl
  have h7 : encode (5,3) = 209 := by
    rw [encode_eq (5,3) 19 (by decide) (by decide) (by decide)]
    rfl
  have h8 : encode (4,1) = 22 := by
    rw [encode_eq (4,1) 11 (by decide) (by decide) (by decide)]
    rfl
  have h9 : encode (5,4) = 667 := by
    rw [encode_eq (5,4) 29 (by decide) (by decide) (by decide)]
    rfl
  have h10 : encode (7,3) = 65 := by
    rw [encode_eq (7,3) 13 (by decide) (by decide) (by decide)]
    rfl
  have h11 : encode (8,5) = 589 := by
    rw [encode_eq (8,5) 31 (by decide) (by decide) (by decide)]
    rfl
  have h12 : encode (7,2) = 39 := by
    rw [encode_eq (7,2) 13 (by decide) (by decide) (by decide)]
    rfl
  have h13 : encode (7,5) = 1189 := by
    rw [encode_eq (7,5) 41 (by decide) (by decide) (by decide)]
    rfl
  have h14 : encode (8,3) = 14 := by
    rw [encode_eq (8,3) 7 (by decide) (by decide) (by decide)]
    rfl
  have h15 : encode (7,4) = 91 := by
    rw [encode_eq (7,4) 13 (by decide) (by decide) (by decide)]
    rfl
  have h16 : encode (5,1) = 57 := by
    rw [encode_eq (5,1) 19 (by decide) (by decide) (by decide)]
    rfl
  have pairs : positivePairs = [(1,1),(2,1),(3,2),(3,1),(4,3),(5,2),(5,3),(4,1),(5,4),(7,3),(8,5),(7,2),(7,5),(8,3),(7,4),(5,1)] := by decide
  rw [pairs]
  simp only [List.filter_cons, List.filter_nil, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  decide
