import OMAStatements.S_arxiv_2406_10201
import Mathlib

open OMA.S_arxiv_2406_10201

namespace OMA.Aux2406

variable {A : Type*} [Ring A] [CharP A 2]

lemma add_sq_of_comm (a b : A) (h : a * b = b * a) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : b * a + b * a = 0 := CharTwo.add_self_eq_zero _
  calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + (b * a + b * a) := by
        rw [pow_two, pow_two, pow_two, add_mul, mul_add, mul_add, h]; abel
    _ = a ^ 2 + b ^ 2 := by rw [h2, add_zero]

lemma comm_of_d (d : A →+ A) (hcomm : ∀ a b, a * b = b * a + d a * d b) {a : A}
    (ha : d a = 0) (b : A) : a * b = b * a := by
  have := hcomm a b
  rw [ha, zero_mul, add_zero] at this
  exact this

lemma sum_sq {ι : Type*} (d : A →+ A) (hcomm : ∀ a b, a * b = b * a + d a * d b)
    (s : Finset ι) (x : ι → A) (hx : ∀ k ∈ s, d (x k) = 0) :
    (∑ k ∈ s, x k) ^ 2 = ∑ k ∈ s, (x k) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : x a * (∑ k ∈ s, x k) = (∑ k ∈ s, x k) * x a :=
      comm_of_d d hcomm (hx a (Finset.mem_insert_self a s)) _
    have h2 := ih (fun k hk => hx k (Finset.mem_insert_of_mem hk))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq_of_comm _ _ h1, h2]

lemma key (d : A →+ A) (hprod : ∀ a b, d (a * b) = d a * b + a * d b)
    (hdd : ∀ a, d (d a) = 0) (hcomm : ∀ a b, a * b = b * a + d a * d b)
    {m n : ℕ} (M N : Matrix (Indices m n) (Indices m n) A)
    (hM : blockForm d M) (hN : blockForm d N) (i j : Fin m) :
    ((M * N) (Sum.inl i) (Sum.inl j)) ^ 2
      = ∑ k, (M (Sum.inl i) (Sum.inl k)) ^ 2 * (N (Sum.inl k) (Sum.inl j)) ^ 2 := by
  obtain ⟨F, C, B, D, E, hF, rfl⟩ := hM
  obtain ⟨F', C', B', D', E', hF', rfl⟩ := hN
  have hentry : ∀ (X Y : Matrix (Indices m n) (Indices m n) A),
      (X * Y) (Sum.inl i) (Sum.inl j)
        = ∑ k, X (Sum.inl i) (Sum.inl k) * Y (Sum.inl k) (Sum.inl j)
          + (∑ k, X (Sum.inl i) (Sum.inr (Sum.inl k)) * Y (Sum.inr (Sum.inl k)) (Sum.inl j)
          + ∑ k, X (Sum.inl i) (Sum.inr (Sum.inr k)) * Y (Sum.inr (Sum.inr k)) (Sum.inl j)) := by
    intro X Y
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [hentry]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have hz : ∑ k, C i k * d (B' k j) + ∑ k, d (C i k) * B' k j = d (∑ k, C i k * B' k j) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hprod, add_comm]
  rw [hz, add_comm]
  have hc : d (∑ k, C i k * B' k j) * (∑ k, F i k * F' k j)
      = (∑ k, F i k * F' k j) * d (∑ k, C i k * B' k j) :=
    comm_of_d d hcomm (hdd _) _
  have hsq : d (∑ k, C i k * B' k j) ^ 2 = 0 := by
    have := hcomm (∑ k, C i k * B' k j) (∑ k, C i k * B' k j)
    rw [pow_two]
    simpa using this
  rw [add_sq_of_comm _ _ hc, hsq, zero_add, sum_sq d hcomm]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    exact Commute.mul_pow (comm_of_d d hcomm (hF i k) _) 2
  · intro k _
    rw [hprod, hF, hF', zero_mul, mul_zero, add_zero]

end OMA.Aux2406

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10201.main := by
  intro A _ _ d h1 hprod hdd hcomm m n G hG
  have hmem : ∀ (g : G) (i j : Fin m),
      g.val.val (Sum.inl i) (Sum.inl j) ∈ fixedRing d h1 hprod := by
    intro g i j
    obtain ⟨F, C, B, D, E, hF, hM⟩ := (hG g.val).1 g.2
    rw [hM, Matrix.fromBlocks_apply₁₁]
    exact hF i j
  let φ : G →* Matrix (Fin m) (Fin m) (fixedRing d h1 hprod) :=
    { toFun := fun g => Matrix.of fun i j =>
        ⟨(g.val.val (Sum.inl i) (Sum.inl j)) ^ 2, pow_mem (hmem g i j) 2⟩
      map_one' := by
        ext i j
        simp only [Matrix.of_apply, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      map_mul' := by
        intro g h
        ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply]
        rw [AddSubmonoidClass.coe_finset_sum]
        simp only [Subring.coe_mul]
        exact OMA.Aux2406.key d hprod hdd hcomm g.val.val h.val.val
          ((hG g.val).1 g.2) ((hG h.val).1 h.2) i j }
  refine ⟨φ.toHomUnits, fun g i j => ?_⟩
  rw [MonoidHom.coe_toHomUnits]
  rfl
