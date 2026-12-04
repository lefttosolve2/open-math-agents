import OMAReductions.R_oeis_a247867_R1

namespace OMA.R_oeis_a247867_R1

def witnessRows : List (ℕ × ℕ) :=
  [(5, 13), (11, 37), (17, 71), (29, 157), (41, 263), (59, 457), (71, 599),
   (101, 1019), (107, 1109), (137, 1607), (149, 1823), (179, 2399), (191, 2647),
   (197, 2767), (227, 3433), (239, 3697), (269, 4421), (281, 4721), (311, 5501),
   (347, 6469), (419, 8581), (431, 8951), (461, 9901), (521, 11897), (569, 13577),
   (599, 14669), (617, 15329), (641, 16229), (659, 16921), (809, 23011),
   (821, 23531), (827, 23789), (857, 25097), (881, 26153)]

def hasSmallFactor (n : ℕ) : Bool :=
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).any
    fun d => decide (2 ≤ d ∧ d < n ∧ d ∣ n)

theorem hasSmallFactor_eq_false {n : ℕ} (hn : n.Prime) : hasSmallFactor n = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  unfold hasSmallFactor at h
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  obtain ⟨hTwo, hLt, hDvd⟩ : 2 ≤ d ∧ d < n ∧ d ∣ n := of_decide_eq_true hd
  exact (Nat.ne_of_lt hLt) ((Nat.dvd_prime_two_le hn hTwo).mp hDvd)

-- Thirteen blocks of 77 cover the integers from 0 through 1000.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem witnessRows_cover :
    ∀ (i : Fin 13) (j : Fin 77),
      let k := (i : ℕ) * 77 + (j : ℕ)
      5 ≤ k → hasSmallFactor k = false → hasSmallFactor (k + 2) = false →
        k ∈ witnessRows.map Prod.fst := by
  decide +kernel

theorem witnessRows_valid :
    ∀ row ∈ witnessRows,
      row.2.Prime ∧ row.1 ^ 3 ≤ row.2 ^ 2 ∧ row.2 ^ 2 ≤ row.1 ^ 2 * (row.1 + 2) := by
  simp only [witnessRows, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num

end OMA.R_oeis_a247867_R1

theorem OMA.solution : OMA.R_oeis_a247867_R1.H1 := by
  open OMA.R_oeis_a247867_R1 in
  intro k hle hp hp' h5
  have h := witnessRows_cover ⟨k / 77, by omega⟩ ⟨k % 77, by omega⟩
  dsimp only at h
  rw [show k / 77 * 77 + k % 77 = k by omega] at h
  obtain ⟨⟨q, p⟩, hrow, hq⟩ :=
    List.mem_map.mp (h h5 (hasSmallFactor_eq_false hp) (hasSmallFactor_eq_false hp'))
  change q = k at hq
  subst q
  exact ⟨p, witnessRows_valid (k, p) hrow⟩
