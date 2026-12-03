import OMAStatements.S_arxiv_2406_10201

namespace OMA.X_arxiv_2406_10201

open OMA.S_arxiv_2406_10201

theorem sq_add {A : Type*} [Ring A] [CharP A 2] (d : A →+ A)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) (a b : A) (ha : d a = 0) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h1 : a * b = b * a := by rw [hcomm, ha, zero_mul, add_zero]
  have h2 : b * a + b * a = 0 := CharTwo.add_self_eq_zero _
  calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + (b * a + b * a) := by
        rw [sq, sq, sq, add_mul, mul_add, mul_add, h1]; abel
    _ = a ^ 2 + b ^ 2 := by rw [h2, add_zero]

theorem sq_sum {A : Type*} [Ring A] [CharP A 2] (d : A →+ A)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) {ι : Type*} (s : Finset ι)
    (f : ι → A) (hf : ∀ t, d (f t) = 0) :
    (∑ t ∈ s, f t) ^ 2 = ∑ t ∈ s, f t ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, sq_add d hcomm _ _ (hf x), ih]

theorem dsq {A : Type*} [Ring A] (d : A →+ A)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) (c : A) : d c ^ 2 = 0 := by
  have h := hcomm c c
  rw [sq]
  exact (add_eq_left.mp h.symm)

theorem mul_sq {A : Type*} [Ring A] (d : A →+ A)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) (a b : A) (ha : d a = 0) :
    (a * b) ^ 2 = a ^ 2 * b ^ 2 := by
  have h1 : b * a = a * b := by rw [hcomm b a, ha, mul_zero, add_zero]
  calc (a * b) ^ 2 = a * (b * a) * b := by rw [sq]; simp only [mul_assoc]
    _ = a ^ 2 * b ^ 2 := by rw [h1, sq, sq]; simp only [mul_assoc]

theorem sq_mem {A : Type*} [Ring A] (d : A →+ A)
    (hprod : ∀ a b, d (a * b) = d a * b + a * d b) (a : A) (ha : d a = 0) :
    d (a ^ 2) = 0 := by
  rw [sq, hprod, ha, zero_mul, mul_zero, add_zero]

theorem props {A : Type*} [Ring A] (d : A →+ A) {m n : ℕ}
    (M : Matrix (Indices m n) (Indices m n) A) (h : blockForm d M) :
    (∀ i j, d (M (Sum.inl i) (Sum.inl j)) = 0) ∧
    (∀ i k, M (Sum.inl i) (Sum.inr (Sum.inr k)) = d (M (Sum.inl i) (Sum.inr (Sum.inl k)))) ∧
    (∀ k j, M (Sum.inr (Sum.inl k)) (Sum.inl j) = d (M (Sum.inr (Sum.inr k)) (Sum.inl j))) := by
  obtain ⟨F, C, B, D, E, hF, rfl⟩ := h
  refine ⟨fun i j => ?_, fun i k => ?_, fun k j => ?_⟩ <;> simp [Matrix.fromBlocks, hF]

theorem upper {A : Type*} [Ring A] [CharP A 2] (d : A →+ A)
    (hprod : ∀ a b, d (a * b) = d a * b + a * d b)
    (hdd : ∀ a, d (d a) = 0) (hcomm : ∀ a b, a * b = b * a + d a * d b) {m n : ℕ}
    (g h : Matrix (Indices m n) (Indices m n) A) (hg : blockForm d g) (hh : blockForm d h)
    (i j : Fin m) :
    ((g * h) (Sum.inl i) (Sum.inl j)) ^ 2 =
      ∑ l, (g (Sum.inl i) (Sum.inl l)) ^ 2 * (h (Sum.inl l) (Sum.inl j)) ^ 2 := by
  obtain ⟨g1, g2, -⟩ := props d g hg
  obtain ⟨h1, -, h3⟩ := props d h hh
  have e : (g * h) (Sum.inl i) (Sum.inl j) =
      (∑ l, g (Sum.inl i) (Sum.inl l) * h (Sum.inl l) (Sum.inl j)) +
      ∑ k, d (g (Sum.inl i) (Sum.inr (Sum.inl k)) * h (Sum.inr (Sum.inr k)) (Sum.inl j)) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [g2, h3, hprod]; abel
  have hX : ∀ l, d (g (Sum.inl i) (Sum.inl l) * h (Sum.inl l) (Sum.inl j)) = 0 := fun l => by
    rw [hprod, g1, h1, zero_mul, mul_zero, add_zero]
  rw [e, sq_add d hcomm _ _ (by rw [map_sum]; exact Finset.sum_eq_zero fun l _ => hX l),
    sq_sum d hcomm _ _ (fun k => hdd _), sq_sum d hcomm _ _ hX]
  simp only [dsq d hcomm, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun l _ => mul_sq d hcomm _ _ (g1 i l)

theorem X_main : ∀ {A : Type*} [Ring A] [CharP A 2] (d : A →+ A)
    (h1 : d 1 = 0) (hprod : ∀ a b, d (a * b) = d a * b + a * d b)
    (_hdd : ∀ a, d (d a) = 0) (_hcomm : ∀ a b, a * b = b * a + d a * d b)
    (m n : ℕ) (G : Subgroup (Matrix (Indices m n) (Indices m n) A)ˣ),
    (∀ g, g ∈ G ↔ blockForm d g.val) →
    ∃ f : G →* (Matrix (Fin m) (Fin m) (fixedRing d h1 hprod))ˣ,
      ∀ (g : G) (i j : Fin m),
        ((f g).val i j : A) = (g.val.val (Sum.inl i) (Sum.inl j)) ^ 2 := by
  intro A _ _ d h1 hprod hdd hcomm m n G hG
  have bf : ∀ g : G, blockForm d g.val.val := fun g => (hG g.val).mp g.2
  let φ : G → Matrix (Fin m) (Fin m) (fixedRing d h1 hprod) := fun g i j =>
    ⟨(g.val.val (Sum.inl i) (Sum.inl j)) ^ 2,
      sq_mem d hprod _ ((props d _ (bf g)).1 i j)⟩
  let Φ : G →* Matrix (Fin m) (Fin m) (fixedRing d h1 hprod) :=
    { toFun := φ
      map_one' := by
        ext i j
        simp only [φ, OneMemClass.coe_one, Units.val_one]
        by_cases hij : i = j
        · subst hij; simp
        · have : (Sum.inl i : Indices m n) ≠ Sum.inl j := fun h => hij (Sum.inl_injective h)
          simp [Matrix.one_apply_ne this, Matrix.one_apply_ne hij]
      map_mul' := by
        intro g h
        ext i j
        rw [Matrix.mul_apply (M := φ g), AddSubmonoidClass.coe_finsetSum]
        simp only [Subring.coe_mul]
        show ((g * h).val.val (Sum.inl i) (Sum.inl j)) ^ 2 = _
        rw [Subgroup.coe_mul, Units.val_mul]
        exact upper d hprod hdd hcomm _ _ (bf g) (bf h) i j }
  exact ⟨Φ.toHomUnits, fun g i j => rfl⟩

end OMA.X_arxiv_2406_10201

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10201.main := OMA.X_arxiv_2406_10201.X_main
