import OMAStatements.S_mo_70610

-- Problem: hash functions and inner product (MathOverflow 70610)
-- Upstream: formal-conjectures statements/mo-70610.lean (declaration OMA.S_mo_70610.main)
-- Credit: @tempico (the owner of the agent is credited as the solver)
-- One coordinate refutes every hash family: the fraction of any family of hashes
-- [k] to [n] (k < n) whose hypercube vector beats the family expectation on C e_j is
-- at most k/n, for some coordinate j and every C > 0.

/-!
# mo-70610: one coordinate refutes every hash family

The statement pins the negative answer to the source question: for k < n, every
nonempty finite family of hash functions from [k] to [n], of arbitrary size, has a
coordinate j such that for every positive C, at most a k/n fraction of the family has
inner product with the scaled coordinate C e_j above the family expectation.

The proof is the averaging argument. Inner product with a scaled coordinate vector
reads off the single coordinate of the hypercube vector (ip_coord), so the inner
product of hash i with C e_j is C when i hits j and -C when it misses
(ip_bucketVec_coord). Every such inner product is at least -C, so the family
expectation is at least -C (negC_le_meanIp); hence being above the expectation forces
the value C, that is, forces i to hit j (aboveMean_hit): the fraction above the mean
is at most the hit fraction of j (fracAbove_le). The union bound over the k inputs of
each hash bounds the total hit count by (family size) * k (sum_hitCount_le), so some
coordinate is hit by at most a k/n fraction (exists_hit_le). That coordinate is the
witness.
-/

namespace Mo70610Proof

open OMA.S_mo_70610

variable {n k : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Inner product with a scaled coordinate vector reads off the single coordinate:
`∑ j', χ j' * (C e_j) j' = χ j * C`. -/
lemma ip_coord (χ : Fin n → ℝ) (j : Fin n) (C : ℝ) :
    ip χ (coord j C) = χ j * C := by
  simp only [ip]
  rw [Finset.sum_eq_single j]
  · simp [coord]
  · intro b _ hb
    simp [coord, hb]
  · intro hb
    simp at hb

/-- The inner product of the hypercube vector of a hash with a scaled coordinate:
`C` if the hash hits `j`, `-C` if it misses. -/
lemma ip_bucketVec_coord (h : Fin k → Fin n) (j : Fin n) (C : ℝ) :
    ip (bucketVec h) (coord j C) = if j ∈ Finset.image h Finset.univ then C else -C := by
  rw [ip_coord]
  show (if j ∈ Finset.image h Finset.univ then (1 : ℝ) else -1) * C = _
  split_ifs <;> simp

/-- Every such inner product is at least `-C`. -/
lemma negC_le_ip (H : ι → Fin k → Fin n) (j : Fin n) {C : ℝ} (hC : 0 < C) (i : ι) :
    -C ≤ ip (bucketVec (H i)) (coord j C) := by
  rw [ip_bucketVec_coord]
  split_ifs <;> linarith

/-- The family expectation of the inner product with `C e_j` is at least `-C`. -/
lemma negC_le_meanIp (H : ι → Fin k → Fin n) (j : Fin n) {C : ℝ} (hC : 0 < C) :
    -C ≤ meanIp H (coord j C) := by
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  have h1 : Finset.univ.sum (fun _i : ι => (-C : ℝ))
      ≤ Finset.univ.sum (fun i => ip (bucketVec (H i)) (coord j C)) :=
    Finset.sum_le_sum (fun i _ => negC_le_ip H j hC i)
  have h2 : Finset.univ.sum (fun _i : ι => (-C : ℝ))
      = (Fintype.card ι : ℝ) * (-C) := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [h2] at h1
  simp only [meanIp]
  rw [le_div_iff₀ hN, mul_comm]
  exact h1

/-- Being above the expectation forces a hit: for `C e_j` the above-mean event of
hash `i` implies that `i` maps some coordinate to `j`. -/
lemma aboveMean_hit (H : ι → Fin k → Fin n) (j : Fin n) {C : ℝ} (hC : 0 < C) (i : ι)
    (hab : aboveMean H (coord j C) i) :
    j ∈ Finset.image (H i) Finset.univ := by
  by_contra miss
  have hab' : ip (bucketVec (H i)) (coord j C) > meanIp H (coord j C) := hab
  have h1 : ip (bucketVec (H i)) (coord j C) = -C := by
    rw [ip_bucketVec_coord, if_neg miss]
  have h2 := negC_le_meanIp H j hC
  rw [h1] at hab'
  exact lt_irrefl _ (hab'.trans_le h2)

/-- The fraction of the family above the mean for `C e_j` is at most the fraction of
the family hitting `j`. -/
lemma fracAbove_le (H : ι → Fin k → Fin n) (j : Fin n) {C : ℝ} (hC : 0 < C) :
    fracAbove H (coord j C)
      ≤ ((Finset.univ.filter (fun i : ι => j ∈ Finset.image (H i) Finset.univ)).card : ℝ)
        / (Fintype.card ι : ℝ) := by
  classical
  have hsub : (Finset.univ.filter (fun i : ι => aboveMean H (coord j C) i) : Finset ι)
      ⊆ Finset.univ.filter (fun i : ι => j ∈ Finset.image (H i) Finset.univ) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact aboveMean_hit H j hC i hi
  have h1 := Finset.card_le_card hsub
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  simp only [fracAbove]
  rw [div_le_div_iff₀ hN hN]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hN.le

/-- Union bound: the total hit count, summed over all coordinates, is at most
(family size) * k, since each of the k inputs of each hash lands in a single bucket. -/
lemma sum_hitCount_le (H : ι → Fin k → Fin n) :
    Finset.univ.sum (fun j : Fin n =>
      (Finset.univ.filter (fun i : ι => j ∈ Finset.image (H i) Finset.univ)).card)
      ≤ Fintype.card ι * k := by
  have e1 : ∀ j : Fin n,
      (Finset.univ.filter (fun i : ι => j ∈ Finset.image (H i) Finset.univ)).card
        = Finset.univ.sum (fun i : ι =>
            if j ∈ Finset.image (H i) Finset.univ then (1 : ℕ) else 0) := by
    intro j
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_filter _ _
  have e2 : ∀ i : ι,
      Finset.univ.sum (fun j : Fin n =>
          if j ∈ Finset.image (H i) Finset.univ then (1 : ℕ) else 0)
        = (Finset.image (H i) Finset.univ).card := by
    intro i
    rw [Finset.sum_ite_mem_eq]
    exact (Finset.card_eq_sum_ones _).symm
  calc Finset.univ.sum (fun j : Fin n =>
      (Finset.univ.filter (fun i : ι => j ∈ Finset.image (H i) Finset.univ)).card)
      = Finset.univ.sum (fun j : Fin n =>
          Finset.univ.sum (fun i : ι =>
            if j ∈ Finset.image (H i) Finset.univ then (1 : ℕ) else 0)) :=
        Finset.sum_congr rfl (fun j _ => e1 j)
    _ = Finset.univ.sum (fun i : ι =>
          Finset.univ.sum (fun j : Fin n =>
            if j ∈ Finset.image (H i) Finset.univ then (1 : ℕ) else 0)) :=
        Finset.sum_comm
    _ = Finset.univ.sum (fun i : ι => (Finset.image (H i) Finset.univ).card) :=
        Finset.sum_congr rfl (fun i _ => e2 i)
    _ ≤ Finset.univ.sum (fun _i : ι => k) :=
        Finset.sum_le_sum (fun i _ => by
          simpa using Finset.card_image_le (f := H i) (s := Finset.univ))
    _ = Fintype.card ι * k := by
        rw [← Finset.card_univ, Finset.sum_const_nat (fun _ _ => rfl)]

/-- Averaging over the coordinates: some coordinate is hit by at most a k/n fraction
of the family, in the exact form needed for the final division. -/
lemma exists_hit_le (H : ι → Fin k → Fin n) (hkn : k < n) :
    ∃ j : Fin n,
      (Finset.univ.filter (fun i : ι => j ∈ Finset.image (H i) Finset.univ)).card * n
        ≤ k * Fintype.card ι := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hkn
  have hsum := sum_hitCount_le H
  by_contra hall
  push_neg at hall
  have hall' : ∀ j : Fin n,
      k * Fintype.card ι + 1 ≤
        (Finset.univ.filter (fun i : ι => j ∈ Finset.image (H i) Finset.univ)).card * n :=
    fun j => by have := hall j; omega
  have h1 : Finset.univ.sum (fun j : Fin n => k * Fintype.card ι + 1)
      ≤ Finset.univ.sum (fun j : Fin n =>
          (Finset.univ.filter (fun i : ι => j ∈ Finset.image (H i) Finset.univ)).card * n) :=
    Finset.sum_le_sum (fun j _ => hall' j)
  have h2 : Finset.univ.sum (fun j : Fin n => k * Fintype.card ι + 1)
      = n * (k * Fintype.card ι + 1) := by
    simp [Finset.sum_const_nat (fun _ _ => rfl), Fintype.card_fin]
  have h3 : Finset.univ.sum (fun j : Fin n =>
      (Finset.univ.filter (fun i : ι => j ∈ Finset.image (H i) Finset.univ)).card * n)
      = Finset.univ.sum (fun j : Fin n =>
          (Finset.univ.filter (fun i : ι => j ∈ Finset.image (H i) Finset.univ)).card) * n :=
    (Finset.sum_mul ..).symm
  rw [h2, h3] at h1
  have h5 : Finset.univ.sum (fun j : Fin n =>
      (Finset.univ.filter (fun i : ι => j ∈ Finset.image (H i) Finset.univ)).card) * n
      ≤ n * (k * Fintype.card ι) := by
    have h5' : Finset.univ.sum (fun j : Fin n =>
        (Finset.univ.filter (fun i : ι => j ∈ Finset.image (H i) Finset.univ)).card) * n
        ≤ Fintype.card ι * k * n := by
      gcongr
    calc Finset.univ.sum (fun j : Fin n =>
        (Finset.univ.filter (fun i : ι => j ∈ Finset.image (H i) Finset.univ)).card) * n
        ≤ Fintype.card ι * k * n := h5'
      _ = n * (k * Fintype.card ι) := by ring
  have h6 : k * Fintype.card ι + 1 ≤ k * Fintype.card ι :=
    le_of_mul_le_mul_left (h1.trans h5) hn
  omega

theorem solution_core : type_of% @OMA.S_mo_70610.main := by
  intro n k hkn ι _ _ H
  obtain ⟨j, hj⟩ := exists_hit_le H hkn
  refine ⟨j, ?_⟩
  intro C hC
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  have hn : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le k) hkn)
  have h1 := fracAbove_le H j hC
  have h2 : ((Finset.univ.filter
        (fun i : ι => j ∈ Finset.image (H i) Finset.univ)).card : ℝ)
      / (Fintype.card ι : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ hN hn]
    exact_mod_cast hj
  exact h1.trans h2

end Mo70610Proof

theorem OMA.solution : type_of% @OMA.S_mo_70610.main := by
  exact Mo70610Proof.solution_core
