import OMAReductions.R_oeis_a074063_R1_H2_R1

def lst_sol : List ℕ :=
  [98, 163, 188, 33, 138, 153, 198, 23, 148, 43, 118, 103, 158, 133, 38, 193, 178, 83, 78, 113, 108, 183, 128, 139, 190, 115, 10, 95, 100, 175, 160, 145, 110, 45, 180, 155, 150, 185, 40, 65, 130, 125, 114, 177, 72, 137, 172, 107, 82, 197, 132, 47, 52, 187, 142, 167, 102, 87, 152, 159, 66, 81, 144, 161, 106, 199, 146, 121, 116, 21, 56, 31, 104, 61, 46, 79, 8, 3, 48, 89, 18, 63, 164, 111, 36, 99, 156, 149, 12, 57, 122, 127, 112, 67, 182, 27, 42, 119, 186, 179, 166, 59, 136, 41, 16, 91, 184, 151, 76, 191, 6, 71, 126, 11, 54, 123, 24, 77, 162, 117, 194, 141, 96, 131, 174, 171, 176, 49, 62, 39, 68, 93, 168, 53, 58, 173, 88, 143, 28, 73, 154, 101, 124, 5, 0, 129, 50, 75, 90, 165, 60, 105, 20, 189, 32, 157, 134, 15, 30, 29, 192, 17, 84, 195, 74, 135, 140, 69, 120, 9, 86, 51, 26, 109, 196, 181, 44, 147, 92, 97, 4, 35, 70, 25, 34, 7, 22, 169, 80, 19, 2, 37, 64, 13, 94, 1, 14, 85, 170, 55]

def isP_sol (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 290).all (fun m => decide (m < 2) || decide (n < m * m) || decide (n % m ≠ 0))

theorem isP_prime_sol (n : ℕ) (hn : n < 82000) (h : isP_sol n = true) : n.Prime := by
  unfold isP_sol at h
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hs hd => ?_⟩
  rw [Nat.le_sqrt] at hs
  have hm290 : m < 290 := by
    by_contra hc
    have : 290 * 290 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    omega
  have := h.2 m (List.mem_range.2 hm290)
  simp only [Bool.or_eq_true, decide_eq_true_iff] at this
  rcases this with (h1 | h1) | h1
  · omega
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hd)

def f_sol (i : Fin 200) : Fin 200 := ⟨lst_sol.getD i.val 0 % 200, Nat.mod_lt _ (by omega)⟩

set_option maxRecDepth 100000 in
theorem f_inj_sol : Function.Injective f_sol := by
  unfold Function.Injective
  decide +kernel

set_option maxRecDepth 100000 in
theorem f_path_sol : ∀ i : Fin 199,
    isP_sol (((f_sol i.castSucc : ℕ) + 1) + ((f_sol i.succ : ℕ) + 1)) = true ∧
    isP_sol (((f_sol i.castSucc : ℕ) + 1) ^ 2 + ((f_sol i.succ : ℕ) + 1) ^ 2) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a074063_R1_H2_R1.H1 := by
  refine ⟨Equiv.ofBijective f_sol (Finite.injective_iff_bijective.1 f_inj_sol), ?_⟩
  intro i j hij
  have hi : i.val < 199 := by omega
  have e1 : (⟨i.val, hi⟩ : Fin 199).castSucc = i := Fin.ext rfl
  have e2 : (⟨i.val, hi⟩ : Fin 199).succ = j := Fin.ext (by simp [hij])
  have h := f_path_sol ⟨i.val, hi⟩
  rw [e1, e2] at h
  have b1 := (f_sol i).isLt
  have b2 := (f_sol j).isLt
  have c1 : ((f_sol i : ℕ) + 1) ^ 2 ≤ 200 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have c2 : ((f_sol j : ℕ) + 1) ^ 2 ≤ 200 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact ⟨isP_prime_sol (((f_sol i : ℕ) + 1) + ((f_sol j : ℕ) + 1)) (by omega) h.1,
    isP_prime_sol (((f_sol i : ℕ) + 1) ^ 2 + ((f_sol j : ℕ) + 1) ^ 2) (by omega) h.2⟩
