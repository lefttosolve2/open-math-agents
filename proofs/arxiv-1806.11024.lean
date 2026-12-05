import OMAStatements.S_arxiv_1806_11024
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_11024.main := by
  intro p _ k _ _ m σ f g d e hf hg hd he hde
  let D : MvPolynomial (Fin m) k →ₗ[k] MvPolynomial (Fin m) k := σ.toLinearMap - LinearMap.id
  have hDa : ∀ h, D h = σ h - h := fun h => rfl
  have hit : ∀ i, (fun h => σ h - h)^[i] = ⇑(D ^ i) := by
    intro i; rw [Module.End.coe_pow]; rfl
  simp only [hit] at hd he ⊢
  have hDmul : ∀ x y, D (x * y) = D x * σ y + x * D y := by
    intro x y; simp only [hDa, map_mul]; ring
  have hD1 : ∀ x, D (σ x) = σ (D x) := by intro x; rw [hDa, hDa, map_sub]
  have hDσ : ∀ n x, (D ^ n) (σ x) = σ ((D ^ n) x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, hD1, ih]
  have hDD : ∀ n x, (D ^ n) (D x) = (D ^ (n + 1)) x := by
    intro n x; rw [pow_succ, Module.End.mul_apply]
  have hσσ : ∀ n x, (σ ^ n) (σ x) = (σ ^ (n + 1)) x := by
    intro n x; rw [pow_succ, AlgEquiv.mul_apply]
  have hvan : ∀ n a b, a + b = n → ∀ x y, (D ^ (a + 1)) x = 0 → (D ^ (b + 1)) y = 0 →
      (D ^ (n + 1)) (x * y) = 0 := by
    intro n
    induction n with
    | zero =>
      intro a b hab x y hx hy
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp only [zero_add, pow_one] at hx hy ⊢
      rw [hDmul, hx, hy]; simp
    | succ n ih =>
      intro a b hab x y hx hy
      rw [← hDD, hDmul, map_add]
      have t1 : (D ^ (n + 1)) (D x * σ y) = 0 := by
        rcases a with _ | a
        · simp only [zero_add, pow_one] at hx; rw [hx, zero_mul, map_zero]
        · exact ih a b (by omega) _ _ (by rw [hDD]; exact hx) (by rw [hDσ, hy, map_zero])
      have t2 : (D ^ (n + 1)) (x * D y) = 0 := by
        rcases b with _ | b
        · simp only [zero_add, pow_one] at hy; rw [hy, mul_zero, map_zero]
        · exact ih a b (by omega) _ _ hx (by rw [hDD]; exact hy)
      rw [t1, t2, add_zero]
  have hlead : ∀ n a b, a + b = n → ∀ x y, (D ^ (a + 1)) x = 0 → (D ^ (b + 1)) y = 0 →
      (D ^ n) (x * y) = (n.choose a) • ((D ^ a) x * (σ ^ a) ((D ^ b) y)) := by
    intro n
    induction n with
    | zero =>
      intro a b hab x y hx hy
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp
    | succ n ih =>
      intro a b hab x y hx hy
      rw [← hDD, hDmul, map_add]
      rcases a with _ | a
      · have hx' : D x = 0 := by simpa using hx
        obtain rfl : b = n + 1 := by omega
        rw [hx', zero_mul, map_zero, zero_add,
          ih 0 n (by omega) x (D y) hx (by rw [hDD]; exact hy), hDD]
        simp
      · rcases b with _ | b
        · have hy' : D y = 0 := by simpa using hy
          obtain rfl : a = n := by omega
          rw [hy', mul_zero, map_zero, add_zero,
            ih a 0 (by omega) (D x) (σ y) (by rw [hDD]; exact hx) (by rw [hDσ, hy, map_zero]),
            hDD, pow_zero, Module.End.one_apply, Module.End.one_apply, hσσ]
          simp
        · rw [ih a (b + 1) (by omega) (D x) (σ y) (by rw [hDD]; exact hx)
              (by rw [hDσ, hy, map_zero]),
            ih (a + 1) b (by omega) x (D y) hx (by rw [hDD]; exact hy),
            hDσ, hDD, hσσ, hDD, ← add_smul, ← Nat.choose_succ_succ]
  obtain ⟨⟨hd0, hdz⟩, hdl⟩ := hd
  obtain ⟨⟨he0, hez⟩, hel⟩ := he
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 1 := ⟨d - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, e = b + 1 := ⟨e - 1, by omega⟩
  have hfa : (D ^ a) f ≠ 0 := by
    rcases a with _ | a
    · simpa using hf
    · intro h; have := hdl ⟨by omega, h⟩; omega
  have hgb : (D ^ b) g ≠ 0 := by
    rcases b with _ | b
    · simpa using hg
    · intro h; have := hel ⟨by omega, h⟩; omega
  have hch : (((a + b).choose a : ℕ) : MvPolynomial (Fin m) k) ≠ 0 := by
    intro h
    have h2 : (((a + b).choose a : ℕ) : k) = 0 := by
      rw [← MvPolynomial.C_eq_zero (σ := Fin m), map_natCast]; exact h
    rw [CharP.cast_eq_zero_iff k p] at h2
    have h3 : p ∣ (a + b).factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h2 _) _
    rw [Nat.Prime.dvd_factorial (Fact.out)] at h3
    omega
  rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega]
  refine ⟨⟨by omega, hvan (a + b) a b rfl f g hdz hez⟩, fun i hi => ?_⟩
  obtain ⟨hi0, hi⟩ := hi
  by_contra hlt
  have h0 : (D ^ (a + b)) (f * g) = 0 := by
    rw [show a + b = (a + b - i) + i by omega, pow_add, Module.End.mul_apply, hi, map_zero]
  rw [hlead (a + b) a b rfl f g hdz hez, nsmul_eq_mul] at h0
  exact mul_ne_zero hch (mul_ne_zero hfa (fun h => hgb ((σ ^ a).injective (by rw [h, map_zero])))) h0
