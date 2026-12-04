import OMAStatements.S_mo_300511
namespace OMA.X_mo_300511
open OMA.S_mo_300511 Finset

theorem schur_one (L : Fin 1 → ℝ) (q : Fin 1 → ℕ) : tableauSchur 1 L q = L 0 ^ q 0 := by
  rw [tableauSchur]
  simp [tableauSchur]

theorem schur_snoc (r : ℕ) (L : Fin (r + 2) → ℝ) (p : Fin (r + 3) → ℕ) :
    tableauSchur (r + 3) (Fin.snoc L 1) p = ∑ c : Extensions p, tableauSchur (r + 2) L (child p c) := by
  rw [tableauSchur]
  apply sum_congr rfl
  intro c _
  simp only [Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one]

theorem child_antitone {n : ℕ} (p : Fin (n + 1) → ℕ) (hp : Antitone p) (c : Extensions p) :
    Antitone (child p c) := by
  intro i j hij
  rcases hij.lt_or_eq with h | h
  · have h1 : child p c j ≤ p j.castSucc := by
      have := (c j).2
      have := hp (Fin.castSucc_le_succ j)
      unfold child; omega
    have h2 : p i.succ ≤ child p c i := by unfold child; omega
    have h3 : p j.castSucc ≤ p i.succ := hp (Fin.succ_le_castSucc_iff.mpr h)
    omega
  · rw [h]

theorem child_le {n : ℕ} (p : Fin (n + 2) → ℕ) (hp : Antitone p) (c : Extensions p) :
    child p c 0 ≤ p 0 := by
  have := (c 0).2
  have := hp (Fin.castSucc_le_succ (0 : Fin (n + 1)))
  unfold child
  simp only [Fin.castSucc_zero] at *
  omega

noncomputable def g (d : ℕ) (x : ℝ) : ℝ := ∑ c ∈ range (d + 1), x ^ ((2 * c : ℤ) - d)

theorem schur_two (x : ℝ) (hx : x ≠ 0) (p : Fin 2 → ℕ) (hp : p 1 ≤ p 0) :
    tableauSchur 2 (letters x x⁻¹ 0) p = g (p 0 - p 1) x := by
  rw [tableauSchur]
  simp only [schur_one]
  let e : Fin (p 0 - p 1 + 1) ≃ Extensions p :=
    { toFun := fun c i => Fin.cast (by rw [Subsingleton.elim i 0]; rfl) c
      invFun := fun f => f 0
      left_inv := fun c => Fin.ext rfl
      right_inv := fun f => by funext i; fin_cases i; exact Fin.ext rfl }
  rw [← e.sum_comp]
  unfold g
  rw [← Fin.sum_univ_eq_sum_range (fun c => x ^ ((2 * c : ℤ) - (p 0 - p 1 : ℕ)))]
  apply sum_congr rfl
  intro c _
  simp [letters, child, Fin.sum_univ_two]
  have hc := c.2
  rw [show ((e c 0 : ℕ)) = (c : ℕ) from rfl]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hx]
  congr 1
  have h1 : p 0 + p 1 - (p 1 + c) = p 0 - c := by omega
  rw [h1]
  push_cast [Nat.cast_sub hp, Nat.cast_sub (show (c : ℕ) ≤ p 0 by omega)]
  ring

theorem schur_formula (x : ℝ) (hx : x ≠ 0) : ∀ (r : ℕ) (p : Fin (r + 2) → ℕ), Antitone p →
    ∀ B, p 0 ≤ B →
    tableauSchur (r + 2) (letters x x⁻¹ r) p =
      ∑ d ∈ range (B + 1), (OMA.S_mo_300511.multiplicity d r p : ℝ) * g d x := by
  intro r
  induction r with
  | zero =>
    intro p hp B hB
    have h10 : p 1 ≤ p 0 := hp (Fin.zero_le 1)
    rw [schur_two x hx p h10]
    simp only [OMA.S_mo_300511.multiplicity, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (mem_range.mpr (by omega))]
  | succ r ih =>
    intro p hp B hB
    rw [show letters x x⁻¹ (r + 1) = Fin.snoc (letters x x⁻¹ r) 1 from rfl, schur_snoc]
    have : ∀ c : Extensions p, tableauSchur (r + 2) (letters x x⁻¹ r) (child p c) =
        ∑ d ∈ range (B + 1), (OMA.S_mo_300511.multiplicity d r (child p c) : ℝ) * g d x := fun c =>
      ih (child p c) (child_antitone p hp c) B ((child_le p hp c).trans hB)
    simp only [this]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    simp only [OMA.S_mo_300511.multiplicity, Nat.cast_sum, sum_mul]

theorem hasDerivAt_g (d : ℕ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (g d) (∑ c ∈ range (d + 1),
      (((2 * c : ℤ) - d : ℤ) : ℝ) * x ^ (((2 * c : ℤ) - d) - 1)) x := by
  unfold g
  exact HasDerivAt.fun_sum (fun c _ => hasDerivAt_zpow _ x (Or.inl hx))

theorem hasDerivAt_h (d : ℕ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y => ∑ c ∈ range (d + 1), (((2 * c : ℤ) - d : ℤ) : ℝ) * y ^ ((2 * c : ℤ) - d))
      (∑ c ∈ range (d + 1), (((2 * c : ℤ) - d : ℤ) : ℝ) *
        ((((2 * c : ℤ) - d : ℤ) : ℝ) * x ^ (((2 * c : ℤ) - d) - 1))) x :=
  HasDerivAt.fun_sum (fun c _ => (hasDerivAt_zpow _ x (Or.inl hx)).const_mul _)

theorem euler2 (D : Finset ℕ) (m : ℕ → ℝ) (f : ℝ → ℝ)
    (hf : f =ᶠ[nhds 1] fun x => ∑ d ∈ D, m d * g d x) :
    euler (euler f) 1 = ∑ d ∈ D, m d * ∑ c ∈ range (d + 1), ((((2 * c : ℤ) - d : ℤ) : ℝ)) ^ 2 := by
  have hG : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => ∑ d ∈ D, m d * g d x)
      (∑ d ∈ D, m d * ∑ c ∈ range (d + 1),
        (((2 * c : ℤ) - d : ℤ) : ℝ) * x ^ (((2 * c : ℤ) - d) - 1)) x := fun x hx =>
    HasDerivAt.fun_sum (fun d _ => (hasDerivAt_g d x hx).const_mul (m d))
  let H : ℝ → ℝ := fun y => ∑ d ∈ D, m d *
    ∑ c ∈ range (d + 1), (((2 * c : ℤ) - d : ℤ) : ℝ) * y ^ ((2 * c : ℤ) - d)
  have hE : euler f =ᶠ[nhds 1] H := by
    filter_upwards [hf.deriv, eventually_ne_nhds one_ne_zero] with y hy hy0
    unfold euler
    rw [hy, (hG y hy0).deriv, mul_sum]
    apply sum_congr rfl
    intro d _
    rw [mul_left_comm, mul_sum]
    congr 1
    apply sum_congr rfl
    intro c _
    rw [zpow_sub_one₀ hy0]
    field_simp
  have hH : HasDerivAt H (∑ d ∈ D, m d * ∑ c ∈ range (d + 1), (((2 * c : ℤ) - d : ℤ) : ℝ) *
      ((((2 * c : ℤ) - d : ℤ) : ℝ) * (1 : ℝ) ^ (((2 * c : ℤ) - d) - 1))) 1 :=
    HasDerivAt.fun_sum (fun d _ => (hasDerivAt_h d 1 one_ne_zero).const_mul (m d))
  rw [show euler (euler f) 1 = 1 * deriv (euler f) 1 from rfl]
  rw [one_mul, hE.deriv_eq, hH.deriv]
  simp only [one_zpow, mul_one, sq]

theorem sq_sum (d : ℕ) :
    ∑ c ∈ range (d + 1), ((((2 * c : ℤ) - d : ℤ) : ℝ)) ^ 2 = 2 * ((d + 2).choose 3 : ℝ) := by
  have s1 : ∀ n : ℕ, ∑ c ∈ range n, (c : ℝ) = n * (n - 1) / 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have s2 : ∀ n : ℕ, ∑ c ∈ range n, (c : ℝ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have hexp : ∀ c : ℕ, ((((2 * c : ℤ) - d : ℤ) : ℝ)) ^ 2 = 4 * (c : ℝ) ^ 2 - 4 * d * c + d ^ 2 := by
    intro c; push_cast; ring
  simp only [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, s1, s2]
  have h2 : (d + 2).choose 2 * 2 = (d + 2) * (d + 1) := by
    have := Nat.choose_succ_right_eq (d + 2) 1
    simpa using this
  have h3 : (d + 2).choose 3 * 3 = (d + 2).choose 2 * d := by
    have := Nat.choose_succ_right_eq (d + 2) 2
    simpa using this
  have h2r : ((d + 2).choose 2 : ℝ) * 2 = (d + 2) * (d + 1) := by exact_mod_cast h2
  have h3r : ((d + 2).choose 3 : ℝ) * 3 = (d + 2).choose 2 * d := by exact_mod_cast h3
  push_cast
  linear_combination (-2 / 3 : ℝ) * h3r + (-(d : ℝ) / 3) * h2r

end OMA.X_mo_300511

open OMA.X_mo_300511 in
theorem OMA.solution : type_of% @OMA.S_mo_300511.main := by
  intro r p hp
  have hf : (fun x : ℝ => OMA.S_mo_300511.tableauSchur (r + 2) (OMA.S_mo_300511.letters x x⁻¹ r) p)
      =ᶠ[nhds 1] fun x => ∑ d ∈ Finset.range (p 0 + 1),
        (OMA.S_mo_300511.multiplicity d r p : ℝ) * g d x := by
    filter_upwards [eventually_ne_nhds one_ne_zero] with x hx
    exact schur_formula x hx r p hp (p 0) le_rfl
  rw [euler2 _ _ _ hf, Finset.sum_div, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [sq_sum]
  push_cast
  ring
