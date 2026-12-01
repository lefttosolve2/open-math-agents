import OMAStatements.S_mo_101797

theorem OMA.solution : type_of% @OMA.S_mo_101797.main := by
  intro A B _ _ _ b t e he ht m c
  have scalarMul (d x y : A) :
      algebraMap A B d * e (x, y) = e (d * x, d * y) := by
    simp only [he, map_mul, mul_add]
    ring
  have rootMul (x y : A) : t * e (x, y) = e (b * y, x) := by
    simp only [he, mul_add, ← mul_assoc, ← pow_two, ht, map_mul]
    exact add_comm _ _
  have evenPow (k : ℕ) : t ^ (2 * k) = algebraMap A B (b ^ k) := by
    rw [pow_mul, ht, map_pow]
  have evenMul (k : ℕ) (x y : A) :
      t ^ (2 * k) * e (x, y) = e (b ^ k * x, b ^ k * y) := by
    rw [evenPow, scalarMul]
  have oddMul (k : ℕ) (x y : A) :
      t ^ (2 * k + 1) * e (x, y) = e (b ^ (k + 1) * y, b ^ k * x) := by
    rw [pow_add, evenPow, pow_one, mul_assoc, rootMul, scalarMul, pow_succ, mul_assoc]
  have pointwise (n : ℕ) (p : A × A) :
      (∃ a : B, t ^ n * a = e p) ↔ b ^ ((n + 1) / 2) ∣ p.1 ∧ b ^ (n / 2) ∣ p.2 := by
    obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 :=
      ⟨n / 2, by omega⟩
    · have h₀ : (2 * k) / 2 = k := by omega
      have h₁ : (2 * k + 1) / 2 = k := by omega
      rw [h₀, h₁]
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective a
        rw [evenMul] at ha
        have h := e.injective ha.symm
        exact ⟨⟨x, congrArg Prod.fst h⟩, ⟨y, congrArg Prod.snd h⟩⟩
      · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        exact ⟨e (x, y), (evenMul k x y).trans (congrArg e (Prod.ext hx.symm hy.symm))⟩
    · have h₁ : (2 * k + 1) / 2 = k := by omega
      have h₂ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [h₁, h₂]
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective a
        rw [oddMul] at ha
        have h := e.injective ha.symm
        exact ⟨⟨y, congrArg Prod.fst h⟩, ⟨x, congrArg Prod.snd h⟩⟩
      · rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
        exact ⟨e (x, y), (oddMul k x y).trans (congrArg e (Prod.ext hy.symm hx.symm))⟩
  constructor
  · rintro ⟨a, ha⟩ i
    exact (pointwise (i : ℕ) (c i)).mp ⟨a i, ha i⟩
  · intro hc
    have preimages (i : Fin (m + 1)) := (pointwise (i : ℕ) (c i)).mpr (hc i)
    choose a ha using preimages
    exact ⟨a, ha⟩
