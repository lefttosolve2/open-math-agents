import OMAReductions.R_oeis_a271510_R1_H2_R1

namespace A271510ScaleFactors

open OMA.S_oeis_a271510 OMA.R_oeis_a271510_R1

private theorem pair_of_representations {n : ℕ} (x y z w u x' y' z' w' u' : ℕ)
    (h : y ≤ x ∧ x^2+8*y^2+16*z^2=u*u ∧ x^2+y^2+z^2+w^2=n)
    (h' : y' ≤ x' ∧ x'^2+8*y'^2+16*z'^2=u'*u' ∧ x'^2+y'^2+z'^2+w'^2=n)
    (distinct : (x,y,z,w) ≠ (x',y',z',w')) : 1 < a n := by
  have sub : ({(x,y,z,w),(x',y',z',w')} : Set (ℕ × ℕ × ℕ × ℕ)) ⊆
      {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact ⟨h.1,⟨u,h.2.1⟩,h.2.2⟩
    · exact ⟨h'.1,⟨u',h'.2.1⟩,h'.2.2⟩
  have lower := Set.ncard_le_ncard sub (representations_finite n)
  rw [Set.ncard_pair distinct] at lower
  exact lower

private theorem factor_2 (k : ℕ) (hk : k ∈ ({7,23,71,77,105,191,215,311,335,2903} : Finset ℕ)) :
    1 < a (2^2*k) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair_of_representations 1 1 1 5 5 2 2 2 4 10 (by decide) (by decide) (by decide)
  · exact pair_of_representations 6 2 4 6 18 9 3 1 1 13 (by decide) (by decide) (by decide)
  · exact pair_of_representations 7 3 15 1 61 9 1 11 9 45 (by decide) (by decide) (by decide)
  · exact pair_of_representations 7 3 15 5 61 10 8 12 0 54 (by decide) (by decide) (by decide)
  · exact pair_of_representations 5 5 9 17 39 12 4 8 14 36 (by decide) (by decide) (by decide)
  · exact pair_of_representations 18 6 2 20 26 21 9 11 11 55 (by decide) (by decide) (by decide)
  · exact pair_of_representations 5 5 9 27 39 13 5 15 21 63 (by decide) (by decide) (by decide)
  · exact pair_of_representations 7 3 15 31 61 21 15 7 23 55 (by decide) (by decide) (by decide)
  · exact pair_of_representations 9 5 35 3 141 11 7 21 27 87 (by decide) (by decide) (by decide)
  · exact pair_of_representations 19 1 15 105 63 33 33 5 97 101 (by decide) (by decide) (by decide)

private theorem factor_3 (k : ℕ) (hk : k ∈ ({6,7,15,23,47,71,77,105,138,191,215,311,335,2903} : Finset ℕ)) :
    1 < a (3^2*k) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair_of_representations 3 2 5 4 21 3 3 0 6 9 (by decide) (by decide) (by decide)
  · exact pair_of_representations 3 1 2 7 9 3 2 5 5 21 (by decide) (by decide) (by decide)
  · exact pair_of_representations 3 1 2 11 9 5 5 2 9 17 (by decide) (by decide) (by decide)
  · exact pair_of_representations 3 2 5 13 21 9 1 11 2 45 (by decide) (by decide) (by decide)
  · exact pair_of_representations 7 1 7 18 29 7 2 3 19 15 (by decide) (by decide) (by decide)
  · exact pair_of_representations 3 1 2 25 9 11 5 13 18 55 (by decide) (by decide) (by decide)
  · exact pair_of_representations 7 4 22 12 89 10 10 18 13 78 (by decide) (by decide) (by decide)
  · exact pair_of_representations 10 10 4 27 34 11 2 6 28 27 (by decide) (by decide) (by decide)
  · exact pair_of_representations 7 2 10 33 41 9 2 14 31 57 (by decide) (by decide) (by decide)
  · exact pair_of_representations 3 2 5 41 21 15 5 10 37 45 (by decide) (by decide) (by decide)
  · exact pair_of_representations 7 5 31 30 125 11 7 1 42 23 (by decide) (by decide) (by decide)
  · exact pair_of_representations 7 5 31 42 125 15 10 25 43 105 (by decide) (by decide) (by decide)
  · exact pair_of_representations 7 1 7 54 29 11 7 6 53 33 (by decide) (by decide) (by decide)
  · exact pair_of_representations 11 7 6 161 33 21 2 59 149 237 (by decide) (by decide) (by decide)

private theorem factor_5 (k : ℕ) (hk : k ∈ ({6,7,15,23,47,71,77,105,138,191,215,311,335,2903} : Finset ℕ)) :
    1 < a (5^2*k) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair_of_representations 5 5 0 10 15 7 4 7 6 31 (by decide) (by decide) (by decide)
  · exact pair_of_representations 5 5 2 11 17 5 5 5 10 25 (by decide) (by decide) (by decide)
  · exact pair_of_representations 3 1 2 19 9 11 7 6 13 33 (by decide) (by decide) (by decide)
  · exact pair_of_representations 9 3 1 22 13 15 5 1 18 21 (by decide) (by decide) (by decide)
  · exact pair_of_representations 15 10 25 15 105 15 15 7 26 53 (by decide) (by decide) (by decide)
  · exact pair_of_representations 19 10 15 33 69 19 17 6 33 57 (by decide) (by decide) (by decide)
  · exact pair_of_representations 11 2 6 42 27 16 12 9 38 52 (by decide) (by decide) (by decide)
  · exact pair_of_representations 11 8 26 42 107 12 4 8 49 36 (by decide) (by decide) (by decide)
  · exact pair_of_representations 15 10 25 50 105 17 4 52 21 209 (by decide) (by decide) (by decide)
  · exact pair_of_representations 3 1 2 69 9 13 5 15 66 63 (by decide) (by decide) (by decide)
  · exact pair_of_representations 9 7 59 42 237 27 21 58 29 241 (by decide) (by decide) (by decide)
  · exact pair_of_representations 11 7 6 87 33 19 3 54 67 217 (by decide) (by decide) (by decide)
  · exact pair_of_representations 21 18 41 77 173 23 14 87 9 351 (by decide) (by decide) (by decide)
  · exact pair_of_representations 37 21 3 266 71 59 3 21 262 103 (by decide) (by decide) (by decide)

private theorem factor_7 (k : ℕ) (hk : k ∈ ({6,7,15,23,47,71,77,105,138,191,215,311,335,2903} : Finset ℕ)) :
    1 < a (7^2*k) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair_of_representations 3 2 5 16 21 7 7 0 14 21 (by decide) (by decide) (by decide)
  · exact pair_of_representations 3 3 10 15 41 5 5 2 17 17 (by decide) (by decide) (by decide)
  · exact pair_of_representations 11 7 6 23 33 13 1 22 9 89 (by decide) (by decide) (by decide)
  · exact pair_of_representations 3 2 5 33 21 9 3 19 26 77 (by decide) (by decide) (by decide)
  · exact pair_of_representations 11 11 45 6 183 13 3 30 35 121 (by decide) (by decide) (by decide)
  · exact pair_of_representations 13 3 30 49 121 13 6 57 5 229 (by decide) (by decide) (by decide)
  · exact pair_of_representations 10 10 18 57 78 12 2 5 60 24 (by decide) (by decide) (by decide)
  · exact pair_of_representations 21 20 40 52 171 26 20 10 63 74 (by decide) (by decide) (by decide)
  · exact pair_of_representations 3 2 5 82 21 19 8 36 71 147 (by decide) (by decide) (by decide)
  · exact pair_of_representations 13 3 30 91 121 19 6 81 49 325 (by decide) (by decide) (by decide)
  · exact pair_of_representations 5 5 9 102 39 25 15 9 98 61 (by decide) (by decide) (by decide)
  · exact pair_of_representations 13 3 30 119 121 19 6 81 91 325 (by decide) (by decide) (by decide)
  · exact pair_of_representations 27 21 58 109 241 35 30 39 113 181 (by decide) (by decide) (by decide)
  · exact pair_of_representations 3 3 10 377 41 45 11 374 15 1497 (by decide) (by decide) (by decide)

private theorem lift_factor {r scale kernel : ℕ}
    (hs : 0 < scale) (divisor : r ∣ scale) (base : 1 < a (r^2*kernel)) :
    1 < a (scale^2*kernel) := by
  obtain ⟨k,rfl⟩ := divisor
  have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hs)
  have lifted := count_le_scale k (r^2*kernel) hk
  rw [show k^2*(r^2*kernel)=(r*k)^2*kernel by ring] at lifted
  exact base.trans_le lifted

theorem result : OMA.R_oeis_a271510_R1_H2_R1.H1 := by
  intro scale kernel hs h
  rcases h with ⟨d,hk⟩ | ⟨d,hk⟩
  · exact lift_factor hs d (factor_2 kernel hk)
  · have all : kernel ∈ ({6,7,15,23,47,71,77,105,138,191,215,311,335,2903} : Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk ⊢
      tauto
    rcases d with d | d | d
    · exact lift_factor hs d (factor_3 kernel all)
    · exact lift_factor hs d (factor_5 kernel all)
    · exact lift_factor hs d (factor_7 kernel all)

end A271510ScaleFactors

theorem OMA.solution : OMA.R_oeis_a271510_R1_H2_R1.H1 := A271510ScaleFactors.result
