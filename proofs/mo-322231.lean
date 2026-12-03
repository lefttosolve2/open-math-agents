import OMAStatements.S_mo_322231

open OMA.S_mo_322231

namespace P322231

lemma fin2 (n : ℕ) : (R2 n).Finite := by
  apply ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n)).subset
  rintro ⟨x, y⟩ h
  simp only [R2, Set.mem_setOf_eq] at h
  simp only [Set.mem_prod, Set.mem_Icc]
  have hx := Int.le_self_sq x
  have hx' := Int.le_self_sq (-x)
  have hy := Int.le_self_sq y
  have hy' := Int.le_self_sq (-y)
  rw [neg_sq] at hx' hy'
  have := sq_nonneg x
  have := sq_nonneg y
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma fin25 (n : ℕ) : (R25 n).Finite := by
  apply ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n)).subset
  rintro ⟨x, y⟩ h
  simp only [R25, Set.mem_setOf_eq] at h
  simp only [Set.mem_prod, Set.mem_Icc]
  have hx := Int.le_self_sq x
  have hx' := Int.le_self_sq (-x)
  have hy := Int.le_self_sq y
  have hy' := Int.le_self_sq (-y)
  rw [neg_sq] at hx' hy'
  have := sq_nonneg x
  have := sq_nonneg y
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma castz (x y c : ℤ) (n : ℕ) (h : x ^ 2 + c * y ^ 2 = n) :
    (x : ZMod 5) ^ 2 + (c : ZMod 5) * (y : ZMod 5) ^ 2 = ((n % 5 : ℕ) : ZMod 5) := by
  rw [ZMod.natCast_mod]
  have := congrArg (fun z : ℤ => (z : ZMod 5)) h
  push_cast at this
  exact this

lemma dvd5 (x : ℤ) : (5 : ℤ) ∣ x ↔ (x : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).symm

lemma z1 : ∀ a b : ZMod 5, a ^ 2 + 1 * b ^ 2 = 1 ∨ a ^ 2 + 1 * b ^ 2 = 4 →
    (a = 0 ∨ b = 0) ∧ ¬ (a = 0 ∧ b = 0) := by decide

lemma z2 : ∀ a b : ZMod 5, a ^ 2 + 25 * b ^ 2 ≠ 2 ∧ a ^ 2 + 25 * b ^ 2 ≠ 3 := by decide

lemma z3 : ∀ a b : ZMod 5, a ^ 2 + 25 * b ^ 2 = 0 → a = 0 := by decide

lemma part2 (n : ℕ) (hn : n % 5 = 1 ∨ n % 5 = 4) : 2 * (R25 n).ncard = (R2 n).ncard := by
  let f : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, 5 * p.2)
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [f, Prod.mk.injEq] at h
    ext <;> simp only <;> omega
  have hs : Function.Injective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_injective
  have hmod : ∀ p ∈ R2 n, ((5 : ℤ) ∣ p.1 ∨ (5 : ℤ) ∣ p.2) ∧ ¬ ((5 : ℤ) ∣ p.1 ∧ (5 : ℤ) ∣ p.2) := by
    rintro ⟨x, y⟩ hp
    simp only [R2, Set.mem_setOf_eq] at hp
    have e := castz x y 1 n (by rw [one_mul]; exact hp)
    rw [dvd5, dvd5]
    apply z1
    push_cast at e
    rcases hn with h | h <;> rw [h] at e <;> simp only [Nat.cast_one, Nat.cast_ofNat] at e
    · exact Or.inl e
    · exact Or.inr e
  have himg : f '' R25 n = {p | p ∈ R2 n ∧ (5 : ℤ) ∣ p.2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, R25, R2, Set.mem_setOf_eq, f, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
      simp only at hab
      exact ⟨by rw [← hab]; ring, ⟨b, rfl⟩⟩
    · rintro ⟨hxy, ⟨b, rfl⟩⟩
      exact ⟨⟨x, b⟩, by simp only; rw [← hxy]; ring, rfl, rfl⟩
  have himg2 : Prod.swap '' {p | p ∈ R2 n ∧ (5 : ℤ) ∣ p.2} = {p | p ∈ R2 n ∧ (5 : ℤ) ∣ p.1} := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, R2, Set.mem_setOf_eq, Prod.swap, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hab, hd⟩, rfl, rfl⟩
      exact ⟨by simp only at hab; linarith, hd⟩
    · rintro ⟨hxy, hd⟩
      exact ⟨⟨y, x⟩, ⟨by simp only; linarith, hd⟩, rfl, rfl⟩
  have hunion : R2 n = {p | p ∈ R2 n ∧ (5 : ℤ) ∣ p.2} ∪ {p | p ∈ R2 n ∧ (5 : ℤ) ∣ p.1} := by
    ext p
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hp
      rcases (hmod p hp).1 with h | h
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl ⟨hp, h⟩
    · rintro (⟨hp, -⟩ | ⟨hp, -⟩) <;> exact hp
  have hdisj : Disjoint {p | p ∈ R2 n ∧ (5 : ℤ) ∣ p.2} {p | p ∈ R2 n ∧ (5 : ℤ) ∣ p.1} := by
    rw [Set.disjoint_left]
    rintro p ⟨hp, h2⟩ ⟨-, h1⟩
    exact (hmod p hp).2 ⟨h1, h2⟩
  have hfinA : ({p | p ∈ R2 n ∧ (5 : ℤ) ∣ p.2} : Set (ℤ × ℤ)).Finite :=
    (fin2 n).subset fun p hp => hp.1
  have hfinB : ({p | p ∈ R2 n ∧ (5 : ℤ) ∣ p.1} : Set (ℤ × ℤ)).Finite :=
    (fin2 n).subset fun p hp => hp.1
  rw [hunion, Set.ncard_union_eq hdisj hfinA hfinB, ← himg2, Set.ncard_image_of_injective _ hs,
    ← himg, Set.ncard_image_of_injective _ hf]
  ring

lemma part3 (n : ℕ) (hn : n % 5 = 2 ∨ n % 5 = 3) : R25 n = ∅ := by
  ext ⟨x, y⟩
  simp only [R25, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro hp
  have e := castz x y 25 n hp
  push_cast at e
  rcases hn with h | h <;> rw [h] at e <;> simp only [Nat.cast_ofNat] at e
  · exact (z2 _ _).1 e
  · exact (z2 _ _).2 e

lemma x5 (x y : ℤ) (n : ℕ) (h5 : 5 ∣ n) (hp : x ^ 2 + 25 * y ^ 2 = n) : (5 : ℤ) ∣ x := by
  have e := castz x y 25 n hp
  push_cast at e
  rw [Nat.eq_zero_of_dvd_of_lt (by omega : 5 ∣ n % 5) (Nat.mod_lt _ (by norm_num)) |> fun h => h] at e
  · rw [dvd5]; exact z3 _ _ (by simpa using e)

lemma part4 (n : ℕ) (h5 : 5 ∣ n) (h25 : ¬ 25 ∣ n) : R25 n = ∅ := by
  ext ⟨x, y⟩
  simp only [R25, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro hp
  obtain ⟨a, rfl⟩ := x5 x y n h5 hp
  apply h25
  have : (n : ℤ) = 25 * (a ^ 2 + y ^ 2) := by rw [← hp]; ring
  have h' : (25 : ℤ) ∣ (n : ℤ) := ⟨_, this⟩
  exact_mod_cast h'

lemma part5 (n : ℕ) (h25 : 25 ∣ n) : (R25 n).ncard = (R2 (n / 25)).ncard := by
  let g : ℤ × ℤ → ℤ × ℤ := fun p => (5 * p.1, p.2)
  have hg : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [g, Prod.mk.injEq] at h
    ext <;> simp only <;> omega
  obtain ⟨m, rfl⟩ := h25
  have hm : 25 * m / 25 = m := by omega
  rw [hm]
  have himg : g '' R2 m = R25 (25 * m) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, R25, R2, Set.mem_setOf_eq, g, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
      simp only at hab
      push_cast
      rw [← hab]; ring
    · intro hxy
      obtain ⟨a, rfl⟩ := x5 x y (25 * m) (Dvd.dvd.mul_right (by norm_num) _) hxy
      refine ⟨⟨a, y⟩, ?_, rfl, rfl⟩
      simp only
      push_cast at hxy
      linarith
  rw [← himg, Set.ncard_image_of_injective _ hg]

end P322231

open P322231

theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro n
  exact ⟨fin25 n, fin2 n, part2 n, part3 n, part4 n, part5 n⟩
