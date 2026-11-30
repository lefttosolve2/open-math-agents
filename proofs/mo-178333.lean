import OMAStatements.S_mo_178333

namespace MO178333

variable {R : Type*} [CommRing R] {n : ℕ}

abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

private def Represented (k : ℕ) (A : Mat n R) : Prop :=
  ∃ c : Fin k → R, ∃ E : Fin k → Mat n R,
    (∀ i, E i * E i = E i) ∧ A = ∑ i, c i • E i

private theorem represented_one (E : Mat n R) (hE : E * E = E) (c : R) :
    Represented 1 (c • E) :=
  ⟨fun _ => c, fun _ => E, fun _ => hE, by simp⟩

private theorem represented_add {k l : ℕ} {A B : Mat n R}
    (hA : Represented k A) (hB : Represented l B) : Represented (k + l) (A + B) := by
  obtain ⟨c, E, hE, rfl⟩ := hA
  obtain ⟨d, F, hF, rfl⟩ := hB
  refine ⟨Fin.append c d, Fin.append E F, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using hE j
    · intro j
      simpa using hF j
  · simp [Fin.sum_univ_add]

private theorem represented_neg {k : ℕ} {A : Mat n R}
    (hA : Represented k A) : Represented k (-A) := by
  obtain ⟨c, E, hE, rfl⟩ := hA
  exact ⟨fun i => -c i, E, hE, by simp [Finset.sum_neg_distrib]⟩

private theorem represented_sub {k l : ℕ} {A B : Mat n R}
    (hA : Represented k A) (hB : Represented l B) :
    Represented (k + l) (A - B) := by
  simpa only [sub_eq_add_neg] using represented_add hA (represented_neg hB)

private theorem idempotent_add (E U : Mat n R)
    (hE : E * E = E) (hEU : E * U = U) (hUE : U * E = 0) :
    (E + U) * (E + U) = E + U := by
  have hUU : U * U = 0 := by
    calc
      U * U = U * (E * U) := by rw [hEU]
      _ = 0 := by rw [← mul_assoc, hUE, zero_mul]
  simp [add_mul, mul_add, hE, hEU, hUE, hUU]

private theorem represented_offdiag (E U : Mat n R)
    (hE : E * E = E) (hEU : E * U = U) (hUE : U * E = 0) :
    Represented 2 U := by
  have h := represented_sub (represented_one _ (idempotent_add E U hE hEU hUE) 1)
    (represented_one E hE 1)
  simpa using h

private theorem represented_commutator (E A : Mat n R) (hE : E * E = E) :
    Represented 2 (E * A - A * E) := by
  let U := E * A * (1 - E)
  let V := (1 - E) * A * E
  have h₁ : E * (1 - E) = 0 := by simp [mul_sub, hE]
  have h₂ : (1 - E) * E = 0 := by simp [sub_mul, hE]
  have hU : (E + U) * (E + U) = E + U := by
    apply idempotent_add E U hE
    · dsimp [U]
      simp [← mul_assoc, hE]
    · dsimp [U]
      simp [mul_assoc, h₂]
  have hV : (E + V) * (E + V) = E + V := by
    have hEV : E * V = 0 := by
      dsimp [V]
      simp [← mul_assoc, h₁]
    have hVE : V * E = V := by
      dsimp [V]
      rw [mul_assoc ((1 - E) * A) E E, hE]
    have hVV : V * V = 0 := by
      calc
        V * V = (V * E) * V := by rw [hVE]
        _ = 0 := by rw [mul_assoc, hEV, mul_zero]
    simp [add_mul, mul_add, hE, hEV, hVE, hVV]
  have h := represented_sub (represented_one _ hU 1) (represented_one _ hV 1)
  simp only [one_smul] at h
  convert h using 1
  dsimp [U, V]
  noncomm_ring

private theorem represented_offdiag_commutator (E U A : Mat n R)
    (hE : E * E = E) (hEU : E * U = U) (hUE : U * E = 0) :
    Represented 4 (U * A - A * U) := by
  have h := represented_sub (represented_commutator (E + U) A (idempotent_add E U hE hEU hUE))
    (represented_commutator E A hE)
  convert h using 1
  noncomm_ring

private def projection (p : Fin n → Prop) [DecidablePred p] : Mat n R :=
  Matrix.diagonal fun i => if p i then 1 else 0

private theorem projection_idempotent (p : Fin n → Prop) [DecidablePred p] :
    (projection p : Mat n R) * projection p = projection p := by
  unfold projection
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : p i <;> simp [h]

private def shift (n : ℕ) : Mat n R :=
  fun i j => if j.val = i.val + 1 then 1 else 0

-- Split the superdiagonal shift into its even and odd rows.
private theorem represented_shift_commutator (A : Mat n R) :
    Represented 8 (shift n * A - A * shift n) := by
  let E (b : ℕ) : Mat n R := projection fun i => i.val % 2 = b
  let J (b : ℕ) : Mat n R := E b * shift n
  have hE (b : ℕ) : E b * E b = E b := projection_idempotent _
  have hJ (b : ℕ) : E b * J b = J b := by
    dsimp [J]
    rw [← mul_assoc, hE]
  have hJE (b : ℕ) : J b * E b = 0 := by
    ext i j
    simp only [J, E, projection, Matrix.mul_diagonal, Matrix.diagonal_mul, shift,
      Matrix.zero_apply]
    split <;> split <;> split <;> simp_all
    omega
  have hsum : J 0 + J 1 = shift n := by
    ext i j
    simp only [Matrix.add_apply, J, E, projection, Matrix.diagonal_mul, shift]
    split <;> split <;> simp_all
  have h := represented_add (represented_offdiag_commutator _ _ A (hE 0) (hJ 0) (hJE 0))
    (represented_offdiag_commutator _ _ A (hE 1) (hJ 1) (hJE 1))
  convert h using 1
  rw [← hsum]
  noncomm_ring

private def index (n i : ℕ) : Fin (n + 1) := ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private theorem index_val {n i : ℕ} (h : i < n + 1) : (index n i).val = i :=
  Nat.mod_eq_of_lt h

private theorem index_coe (i : Fin (n + 1)) : index n i.val = i :=
  Fin.ext (index_val i.isLt)

private theorem shift_mul_at (A : Mat (n + 1) R) (i j : Fin (n + 1)) (hi : i.val < n) :
    ((shift (n + 1) : Mat (n + 1) R) * A) i j = A (index n (i.val + 1)) j := by
  have h (k : Fin (n + 1)) : k.val = i.val + 1 ↔ k = index n (i.val + 1) := by
    rw [← Fin.val_inj, index_val (by omega)]
  simp [Matrix.mul_apply, shift, h, ite_mul]

private theorem mul_shift_at_zero (A : Mat (n + 1) R) (i j : Fin (n + 1)) (hj : j.val = 0) :
    (A * (shift (n + 1) : Mat (n + 1) R)) i j = 0 := by
  simp [Matrix.mul_apply, shift, hj]

private theorem mul_shift_at_succ (A : Mat (n + 1) R) (i j : Fin (n + 1)) (k : ℕ)
    (hj : j.val = k + 1) :
    (A * (shift (n + 1) : Mat (n + 1) R)) i j = A i (index n k) := by
  have h (l : Fin (n + 1)) : j.val = l.val + 1 ↔ l = index n k := by
    have hj' := j.isLt
    rw [← Fin.val_inj, index_val (by omega)]
    omega
  simp [Matrix.mul_apply, shift, h, mul_ite]

-- Choose rows of A so that the shift commutator agrees with M before the last row.
private def auxiliary (M : ℕ → ℕ → R) : ℕ → ℕ → R
  | 0, _ => 0
  | i + 1, 0 => M i 0
  | i + 1, j + 1 => M i (j + 1) + auxiliary M i j

private theorem represented_matrix (M : Mat (n + 1) R) : Represented 11 M := by
  let A : Mat (n + 1) R := fun i j =>
    auxiliary (fun p q => M (index n p) (index n q)) i.val j.val
  let J : Mat (n + 1) R := shift (n + 1)
  let B := M - (J * A - A * J)
  have hB (i j : Fin (n + 1)) (hi : i ≠ Fin.last n) : B i j = 0 := by
    have hil : i.val < n := by
      have hh : i.val ≠ n := by
        intro he
        exact hi (Fin.ext he)
      have := i.isLt
      omega
    dsimp [B]
    simp only [J, shift_mul_at A i j hil]
    rcases hj : j.val with _ | k
    · rw [mul_shift_at_zero A i j hj]
      simp [A, hj, auxiliary, index_coe, index_val (show i.val + 1 < n + 1 by omega),
        show index n 0 = j from Fin.ext (by rw [index_val (by omega), hj])]
    · rw [mul_shift_at_succ A i j k hj]
      simp [A, hj, auxiliary, index_coe, index_val (show i.val + 1 < n + 1 by omega),
        index_val (show k < n + 1 by have := j.isLt; omega),
        show index n (k + 1) = j from Fin.ext (by rw [index_val (by have := j.isLt; omega), hj])]
  let E : Mat (n + 1) R := projection fun i => i = Fin.last n
  let c := B (Fin.last n) (Fin.last n)
  let U := B - c • E
  have hE : E * E = E := projection_idempotent _
  have hEU : E * U = U := by
    ext i j
    by_cases hi : i = Fin.last n
    · simp [E, projection, Matrix.diagonal_mul, hi]
    · simp [E, projection, Matrix.diagonal_mul, U, hi, hB i j hi, Matrix.diagonal_apply]
  have hUE : U * E = 0 := by
    ext i j
    by_cases hj : j = Fin.last n
    · subst j
      by_cases hi : i = Fin.last n
      · subst i
        simp [E, projection, Matrix.mul_diagonal, U, c]
      · simp [E, projection, Matrix.mul_diagonal, U, hi, hB i _ hi]
    · simp [E, projection, Matrix.mul_diagonal, hj]
  have h := represented_add (represented_shift_commutator A)
    (represented_add (represented_offdiag E U hE hEU hUE) (represented_one E hE c))
  convert h using 1
  dsimp [U, B, J]
  abel

end MO178333

theorem OMA.solution : type_of% @OMA.S_mo_178333.main := by
  refine ⟨11, by decide, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact MO178333.represented_matrix (OMA.S_mo_178333.genericMatrix (n + 1))
