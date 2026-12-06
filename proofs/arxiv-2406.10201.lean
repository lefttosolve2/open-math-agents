import OMAStatements.S_arxiv_2406_10201

/-!
# Proof of arxiv-2406.10201

Proves Proposition 4.29 of Serina Hu, *Representation Theory of General Linear Supergroups in
Characteristic 2*: on algebra-valued points, squaring the entries of the upper-left even block
gives a group homomorphism from `G` to invertible `m × m` matrices over `fixedRing d h1 hprod`.
-/

namespace OMA.P_arxiv_2406_10201

open OMA.S_arxiv_2406_10201

private lemma add_self_eq_zero_of_char2 {A : Type*} [Ring A] [CharP A 2] (x : A) :
    x + x = 0 := by
  have h2 : ((2 : ℕ) : A) = 0 := (CharP.cast_eq_zero_iff A 2 2).mpr dvd_rfl
  simpa [two_mul] using congrArg (· * x) h2

private lemma deriv_sq_eq_zero {A : Type*} [Ring A] (d : A →+ A)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) (a : A) :
    d a ^ 2 = 0 := by
  rw [sq]
  have h := congrArg (-(a * a) + ·) (hcomm a a).symm
  simpa [← add_assoc] using h

private lemma comm_of_deriv_eq_zero {A : Type*} [Ring A] (d : A →+ A)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) {x : A} (hx : d x = 0) (y : A) :
    x * y = y * x := by
  have h := hcomm x y
  rw [hx, zero_mul, add_zero] at h
  exact h

private lemma deriv_comm {A : Type*} [Ring A] (d : A →+ A)
    (hdd : ∀ a, d (d a) = 0) (hcomm : ∀ a b, a * b = b * a + d a * d b) (x y : A) :
    x * d y = d y * x := by
  have h := hcomm x (d y)
  rw [hdd y, mul_zero, add_zero] at h
  exact h

private lemma add_sq_of_comm {A : Type*} [Ring A] [CharP A 2] {x y : A}
    (hxy : x * y = y * x) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc
    (x + y) ^ 2 = (x + y) * (x + y) := sq (x + y)
    _ = x * x + (x * y + x * y) + y * y := by rw [add_mul, mul_add, mul_add, ← hxy]; abel
    _ = x ^ 2 + 0 + y ^ 2 := by rw [add_self_eq_zero_of_char2, ← sq, ← sq]
    _ = x ^ 2 + y ^ 2 := by rw [add_zero]

private lemma sum_sq_of_pairwise_comm {ι A : Type*} [Ring A] [CharP A 2]
    (s : Finset ι) (f : ι → A) (hcomm : ∀ i j, f i * f j = f j * f i) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hac : f a * ∑ i ∈ s, f i = (∑ i ∈ s, f i) * f a := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => hcomm a i
    rw [add_sq_of_comm hac, ih]

private lemma blockForm_extract {A : Type*} [Ring A] (d : A →+ A) {m n : ℕ}
    {M : Matrix (Indices m n) (Indices m n) A} (hM : blockForm d M) :
    (∀ i j, d (M (Sum.inl i) (Sum.inl j)) = 0) ∧
    (∃ (C : Matrix (Fin m) (Fin n) A) (B : Matrix (Fin n) (Fin m) A),
      (∀ i k, M (Sum.inl i) (Sum.inr (Sum.inl k)) = C i k) ∧
      (∀ i k, M (Sum.inl i) (Sum.inr (Sum.inr k)) = d (C i k)) ∧
      (∀ k j, M (Sum.inr (Sum.inl k)) (Sum.inl j) = d (B k j)) ∧
      (∀ k j, M (Sum.inr (Sum.inr k)) (Sum.inl j) = B k j)) := by
  rcases hM with ⟨F, C, B, D, E, hF, rfl⟩
  refine ⟨fun i j => ?_, C, B, ?_, ?_, ?_, ?_⟩ <;> simp [hF]

end OMA.P_arxiv_2406_10201

open OMA.S_arxiv_2406_10201 OMA.P_arxiv_2406_10201 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10201.main := by
  intro A _ _ d h1 hprod hdd hcomm m n G hG
  let R := fixedRing d h1 hprod
  have hd_mem : ∀ (g : G) (i j : Fin m), d (g.1.1 (Sum.inl i) (Sum.inl j)) = 0 :=
    fun g i j => (blockForm_extract d ((hG g.1).mp g.2)).1 i j
  let toMat : G → Matrix (Fin m) (Fin m) R := fun g =>
    Matrix.of fun i j => ⟨(g.1.1 (Sum.inl i) (Sum.inl j)) ^ 2, pow_mem (hd_mem g i j) 2⟩
  have htoMat_one : toMat 1 = 1 := by
    ext i j
    change ((1 : Matrix (Indices m n) (Indices m n) A) (Sum.inl i) (Sum.inl j)) ^ 2 =
      ((1 : Matrix (Fin m) (Fin m) R) i j : A)
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have htoMat_mul : ∀ g₁ g₂ : G, toMat (g₁ * g₂) = toMat g₁ * toMat g₂ := by
    intro g₁ g₂
    ext i j
    change (((g₁.1.1 * g₂.1.1) (Sum.inl i) (Sum.inl j)) ^ 2 : A) =
      ((∑ l : Fin m, toMat g₁ i l * toMat g₂ l j : R) : A)
    rcases (blockForm_extract d ((hG g₁.1).mp g₁.2)).2 with ⟨C₁, B₁, hC₁, hdC₁, _, _⟩
    rcases (blockForm_extract d ((hG g₂.1).mp g₂.2)).2 with ⟨C₂, B₂, _, _, hdB₂, hB₂⟩
    have hmul_entry : (g₁.1.1 * g₂.1.1) (Sum.inl i) (Sum.inl j) =
        (∑ l : Fin m, g₁.1.1 (Sum.inl i) (Sum.inl l) * g₂.1.1 (Sum.inl l) (Sum.inl j)) +
        d (∑ k : Fin n, C₁ i k * B₂ k j) := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      congr 1
      rw [map_sum d]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hC₁ i k, hdB₂ k j, hdC₁ i k, hB₂ k j, hprod (C₁ i k) (B₂ k j), add_comm]
    have hd_sum : d (∑ l : Fin m,
        g₁.1.1 (Sum.inl i) (Sum.inl l) * g₂.1.1 (Sum.inl l) (Sum.inl j)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hprod, hd_mem g₁ i l, hd_mem g₂ l j, zero_mul, mul_zero, add_zero]
    rw [hmul_entry, add_sq_of_comm (comm_of_deriv_eq_zero d hcomm hd_sum _),
      deriv_sq_eq_zero d hcomm, add_zero]
    have hterm_comm : ∀ l₁ l₂ : Fin m,
        (g₁.1.1 (Sum.inl i) (Sum.inl l₁) * g₂.1.1 (Sum.inl l₁) (Sum.inl j)) *
        (g₁.1.1 (Sum.inl i) (Sum.inl l₂) * g₂.1.1 (Sum.inl l₂) (Sum.inl j)) =
        (g₁.1.1 (Sum.inl i) (Sum.inl l₂) * g₂.1.1 (Sum.inl l₂) (Sum.inl j)) *
        (g₁.1.1 (Sum.inl i) (Sum.inl l₁) * g₂.1.1 (Sum.inl l₁) (Sum.inl j)) := by
      intro l₁ l₂
      have hdz : d (g₁.1.1 (Sum.inl i) (Sum.inl l₁) * g₂.1.1 (Sum.inl l₁) (Sum.inl j)) = 0 := by
        rw [hprod, hd_mem g₁ i l₁, hd_mem g₂ l₁ j, zero_mul, mul_zero, add_zero]
      exact comm_of_deriv_eq_zero d hcomm hdz _
    rw [sum_sq_of_pairwise_comm Finset.univ _ hterm_comm]
    push_cast [toMat]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hc := comm_of_deriv_eq_zero d hcomm (hd_mem g₁ i l) (g₂.1.1 (Sum.inl l) (Sum.inl j))
    calc
      (g₁.1.1 (Sum.inl i) (Sum.inl l) * g₂.1.1 (Sum.inl l) (Sum.inl j)) ^ 2
        = (g₁.1.1 (Sum.inl i) (Sum.inl l) * g₂.1.1 (Sum.inl l) (Sum.inl j)) *
          (g₁.1.1 (Sum.inl i) (Sum.inl l) * g₂.1.1 (Sum.inl l) (Sum.inl j)) := sq _
      _ = (g₁.1.1 (Sum.inl i) (Sum.inl l) * g₁.1.1 (Sum.inl i) (Sum.inl l)) *
          (g₂.1.1 (Sum.inl l) (Sum.inl j) * g₂.1.1 (Sum.inl l) (Sum.inl j)) := by
            rw [mul_assoc, ← mul_assoc (g₂.1.1 _ _) (g₁.1.1 _ _) _, ← hc]; simp only [mul_assoc]
      _ = (g₁.1.1 (Sum.inl i) (Sum.inl l)) ^ 2 * (g₂.1.1 (Sum.inl l) (Sum.inl j)) ^ 2 := by
            rw [← sq, ← sq]
  refine ⟨{
      toFun := fun g =>
        ⟨toMat g, toMat g⁻¹, by rw [← htoMat_mul, mul_inv_cancel, htoMat_one],
          by rw [← htoMat_mul, inv_mul_cancel, htoMat_one]⟩
      map_one' := Units.ext htoMat_one
      map_mul' := fun g₁ g₂ => Units.ext (htoMat_mul g₁ g₂)
    }, ?_⟩
  intro g i j
  rfl
