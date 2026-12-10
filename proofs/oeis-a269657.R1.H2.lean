import OMAReductions.R_oeis_a269657_R1
open OMA.S_oeis_a269657
def f (n : ℕ) (x : Fin n) : Fin 4 → Fin (n + 1) :=
  fun i => if (i : ℕ) % 2 = 0 then x.castSucc else x.succ
theorem rep_iff (n : ℕ) (v : Fin 4 → Fin (n + 1)) :
    repeated (fun i => (v i : ℕ)) ↔ ∃ x : Fin n, f n x = v := by
  constructor
  · rintro ⟨i, j, hij, h1, h2, h3⟩
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij h1 h2 h3 ⊢
    all_goals first
      | omega
      | (refine ⟨⟨v 0, by have := (v 1).isLt; omega⟩, ?_⟩
         funext k; fin_cases k <;> simp [f, Fin.ext_iff] <;> omega)
  · rintro ⟨x, rfl⟩
    refine ⟨0, 2, by decide, ?_, ?_, ?_⟩ <;> simp [f]
theorem a_eq (n : ℕ) : a n = (n + 1) ^ 4 - n := by
  unfold a
  have hR : (Finset.univ.filter fun v : Fin 4 → Fin (n + 1) => repeated (fun i => (v i : ℕ))) =
      Finset.univ.image (f n) := by
    ext v; simp [rep_iff]
  have hinj : Function.Injective (f n) := by
    intro x y h
    have := congrFun h 0
    simpa [f] using this
  have hc : (Finset.univ.filter fun v : Fin 4 → Fin (n + 1) => repeated (fun i => (v i : ℕ))).card = n := by
    rw [hR, Finset.card_image_of_injective _ hinj]; simp
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4 → Fin (n + 1))))
    (fun v => repeated (fun i => (v i : ℕ)))
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at htot
  omega
theorem a_int (k : ℕ) : (a k : ℤ) = ((k : ℤ) + 1) ^ 4 - k := by
  rw [a_eq]
  have : k ≤ (k + 1) ^ 4 := le_trans (Nat.le_succ k) (Nat.le_self_pow (by norm_num) (k + 1))
  push_cast [this]; ring
theorem OMA.solution : OMA.R_oeis_a269657_R1.H2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega,
    a_int]
  push_cast; ring
