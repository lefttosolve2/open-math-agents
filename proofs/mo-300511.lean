import OMAStatements.S_mo_300511
import Mathlib

/-!
# mo-300511: second Euler derivative of a Schur polynomial at the identity

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/300511

Proof. The alphabet is `(x, x⁻¹, 1, …, 1)`. Stripping a letter `1` gives the same branching
recursion as `multiplicity`, so for `x ≠ 0` the Schur polynomial equals
`∑ d, multiplicity d r p * ∑ c ≤ d, x ^ (2c - d)` (the two-letter case is the `SL₂` character).
The Euler operator multiplies `x ^ m` by `m`, so applying it twice at `x = 1` gives
`∑ d, multiplicity d r p * ∑ c ≤ d, (2c - d)²`, and `∑ c ≤ d, (2c - d)² = 2 * C(d+2, 3)`.
-/

namespace OMA.P300511
open Finset OMA.S_mo_300511

/-- A finite Laurent sum. -/
noncomputable def L {ι : Type} (s : Finset ι) (a : ι → ℝ) (k : ι → ℤ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, a i * x ^ (k i)

lemma euler_L {ι : Type} (s : Finset ι) (a : ι → ℝ) (k : ι → ℤ) (f : ℝ → ℝ)
    (hf : ∀ x, x ≠ 0 → f x = L s a k x) :
    ∀ x, x ≠ 0 → euler f x = L s (fun i => a i * k i) k x := by
  intro x hx
  have h1 : HasDerivAt (L s a k) (∑ i ∈ s, a i * ((k i : ℝ) * x ^ (k i - 1))) x := by
    unfold L
    apply HasDerivAt.fun_sum
    intro i _
    exact (hasDerivAt_zpow (k i) x (Or.inl hx)).const_mul (a i)
  have h2 : f =ᶠ[nhds x] L s a k := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using hf y hy
  unfold euler
  rw [h2.deriv_eq, h1.deriv, Finset.mul_sum]
  unfold L
  apply Finset.sum_congr rfl
  intro i _
  have h3 : x * x ^ (k i - 1) = x ^ (k i) := by
    rw [zpow_sub_one₀ hx]; field_simp
  rw [← h3]; ring

lemma schur_succ (x y : ℝ) (r : ℕ) (p : Fin (r+3) → ℕ) :
    tableauSchur (r+3) (letters x y (r+1)) p =
      ∑ c : Extensions p, tableauSchur (r+2) (letters x y r) (child p c) := by
  rw [tableauSchur]
  have h1 : (fun i : Fin (r+2) => letters x y (r+1) i.castSucc) = letters x y r := by
    funext i; simp [letters]
  have h2 : letters x y (r+1) (Fin.last (r+2)) = 1 := by simp [letters]
  simp only [h1, h2, one_pow, mul_one]

lemma base (x : ℝ) (hx : x ≠ 0) (q : Fin 2 → ℕ) (h : q 1 ≤ q 0) :
    tableauSchur 2 (letters x x⁻¹ 0) q =
      ∑ c ∈ range (q 0 - q 1 + 1), x ^ (2 * (c : ℤ) - ((q 0 - q 1 : ℕ) : ℤ)) := by
  have h1 : ∀ (z : Fin 1 → ℝ) (s : Fin 1 → ℕ), tableauSchur 1 z s = z 0 ^ (s 0) := by
    intro z s; simp [tableauSchur]
  rw [show letters x x⁻¹ 0 = ![x, x⁻¹] from rfl, tableauSchur]
  simp only [h1]
  rw [← Fin.sum_univ_eq_sum_range (fun c => x ^ (2 * (c : ℤ) - ((q 0 - q 1 : ℕ) : ℤ)))
    (q 0 - q 1 + 1)]
  refine Fintype.sum_equiv (Equiv.piUnique _) _ _ ?_
  intro c
  have hm : (c 0).val < q 0 - q 1 + 1 := (c 0).isLt
  show x ^ (q 1 + (c 0).val) * (x⁻¹) ^ ((∑ i, q i) - ∑ i : Fin 1, child q c i) =
    x ^ (2 * (((c 0).val : ℕ) : ℤ) - ((q 0 - q 1 : ℕ) : ℤ))
  have h4 : (∑ i, q i) - ∑ i : Fin 1, child q c i = q 0 - (c 0).val := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, child]
    show q 0 + q 1 - (q 1 + (c 0).val) = _
    omega
  rw [h4, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hx]
  congr 1
  omega

lemma child_le {n : ℕ} (p : Fin (n+1) → ℕ) (hp : Antitone p) (c : Extensions p) (i : Fin n) :
    child p c i ≤ p i.castSucc := by
  have h1 := (c i).isLt
  have h2 : p i.succ ≤ p i.castSucc := hp (Fin.le_iff_val_le_val.mpr (by simp))
  unfold child
  omega

lemma antitone_child {n : ℕ} (p : Fin (n+1) → ℕ) (hp : Antitone p) (c : Extensions p) :
    Antitone (child p c) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with h | h
  · rw [h]
  · have h1 := child_le p hp c j
    have h2 : p j.castSucc ≤ p i.succ := hp (Fin.le_iff_val_le_val.mpr (by
      have := Fin.lt_def.mp h
      simp; omega))
    have h3 : p i.succ ≤ child p c i := by unfold child; omega
    omega

/-- The `SL₂` character of highest weight `d`. -/
noncomputable def Ld (d : ℕ) (x : ℝ) : ℝ := ∑ c ∈ range (d+1), x ^ (2 * (c : ℤ) - (d : ℤ))

lemma schur_eq (x : ℝ) (hx : x ≠ 0) : ∀ (r : ℕ) (p : Fin (r+2) → ℕ), Antitone p →
    ∀ N, p 0 ≤ N → tableauSchur (r+2) (letters x x⁻¹ r) p =
      ∑ d ∈ range (N+1), (S_mo_300511.multiplicity d r p : ℝ) * Ld d x
  | 0, p, hp, N, hN => by
    have hs : ∑ d ∈ range (N+1), (S_mo_300511.multiplicity d 0 p : ℝ) * Ld d x =
        Ld (p 0 - p 1) x := by
      rw [Finset.sum_eq_single (p 0 - p 1)]
      · simp [S_mo_300511.multiplicity]
      · intro d _ hd
        simp [S_mo_300511.multiplicity, Ne.symm hd]
      · intro h
        exfalso; apply h
        rw [mem_range]; omega
    rw [hs, base x hx p (hp (by simp : (0 : Fin 2) ≤ 1))]
    rfl
  | r+1, p, hp, N, hN => by
    rw [schur_succ]
    have h0 : ∀ c : Extensions p, child p c 0 ≤ N := by
      intro c
      have h0 := child_le p hp c 0
      rw [Fin.castSucc_zero] at h0
      exact le_trans h0 hN
    have key : ∀ c : Extensions p, tableauSchur (r+2) (letters x x⁻¹ r) (child p c) =
        ∑ d ∈ range (N+1), (S_mo_300511.multiplicity d r (child p c) : ℝ) * Ld d x :=
      fun c => schur_eq x hx r (child p c) (antitone_child p hp c) N (h0 c)
    simp only [key, S_mo_300511.multiplicity]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro d _
    rw [Nat.cast_sum, Finset.sum_mul]

lemma sumsq (d n : ℕ) : ∑ c ∈ range (n+1), (2 * (c : ℝ) - (d : ℝ)) ^ 2 =
    4 * ((n : ℝ) * (n+1) * (2*n+1) / 6) - 2 * (d : ℝ) * n * (n+1) + ((n : ℝ)+1) * (d : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma choose3 (d : ℕ) : ((d+2).choose 3 : ℝ) = d * (d+1) * (d+2) / 6 := by
  induction d with
  | zero => simp [Nat.choose]
  | succ d ih =>
    have h : (d+3).choose 3 = (d+2).choose 2 + (d+2).choose 3 := Nat.choose_succ_succ' (d+2) 2
    show (((d+3).choose 3 : ℕ) : ℝ) = _
    rw [h]; push_cast; rw [ih, Nat.cast_choose_two]; push_cast; ring

end OMA.P300511

open Finset OMA.S_mo_300511 OMA.P300511 in
theorem OMA.solution : type_of% @OMA.S_mo_300511.main := by
  intro r p hp
  let a : (Σ _ : ℕ, ℕ) → ℝ := fun i => (S_mo_300511.multiplicity i.1 r p : ℝ)
  let k : (Σ _ : ℕ, ℕ) → ℤ := fun i => 2 * (i.2 : ℤ) - (i.1 : ℤ)
  have hf : ∀ x : ℝ, x ≠ 0 → (fun x : ℝ => tableauSchur (r+2) (letters x x⁻¹ r) p) x =
      L ((range (p 0 + 1)).sigma (fun d => range (d+1))) a k x := by
    intro x hx
    show tableauSchur (r+2) (letters x x⁻¹ r) p = _
    rw [schur_eq x hx r p hp (p 0) le_rfl]
    unfold L
    rw [Finset.sum_sigma]
    apply sum_congr rfl
    intro d _
    simp only [Ld, a, k, Finset.mul_sum]
  have h1 := euler_L _ a k _ hf
  have h2 := euler_L _ _ k _ h1
  rw [h2 1 one_ne_zero]
  unfold L
  simp only [one_zpow, mul_one]
  rw [Finset.sum_sigma, Finset.sum_div, Nat.cast_sum]
  apply sum_congr rfl
  intro d _
  have h3 : ∀ c ∈ range (d+1), a ⟨d, c⟩ * (k ⟨d, c⟩ : ℝ) * (k ⟨d, c⟩ : ℝ) =
      (S_mo_300511.multiplicity d r p : ℝ) * (2 * (c : ℝ) - d) ^ 2 := by
    intro c _
    simp only [a, k]; push_cast; ring
  rw [sum_congr rfl h3, ← Finset.mul_sum, sumsq, Nat.cast_mul, choose3]
  ring
