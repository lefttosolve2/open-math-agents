import OMAStatements.S_mo_470969
import Mathlib

lemma OMA.count_eq_one_470969 (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) :
    @OMA.S_mo_470969.count p ⟨hp⟩ = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    simp [h3]
  have key : ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by
    intro x y h
    have hy : y = 0 := by
      by_contra hy
      apply hns
      refine ⟨x * y⁻¹, ?_⟩
      have hx : x ^ 2 = -y ^ 2 := by linear_combination h
      have hyy : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
      calc (-1 : ZMod p) = -(y * y⁻¹) ^ 2 := by rw [hyy]; ring
        _ = (-y ^ 2) * y⁻¹ ^ 2 := by ring
        _ = x ^ 2 * y⁻¹ ^ 2 := by rw [hx]
        _ = x * y⁻¹ * (x * y⁻¹) := by ring
    subst hy
    refine ⟨?_, rfl⟩
    simpa using h
  unfold OMA.S_mo_470969.count
  rw [Finset.card_eq_one]
  refine ⟨(0, 0, 0), ?_⟩
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, -, h2⟩
    obtain ⟨hx, hy⟩ := key x y h1
    obtain ⟨-, hz⟩ := key y z h2
    exact ⟨hx, hy, hz⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

lemma OMA.count_two_470969 : @OMA.S_mo_470969.count 2 ⟨Nat.prime_two⟩ = 2 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_470969.main := by
  intro P
  by_contra hcon
  push_neg at hcon
  have hinf : Set.Infinite {x : ℚ | Polynomial.IsRoot (P - 1) x} := by
    have h1 : Set.Infinite {p : ℕ | p.Prime ∧ p % 4 = 3} := by
      apply Set.infinite_of_forall_exists_gt
      intro n
      obtain ⟨p, hpn, hpp, hmod⟩ :=
        Nat.forall_exists_prime_gt_and_modEq n (q := 4) (a := 3) (by norm_num) (by decide)
      exact ⟨p, ⟨hpp, hmod⟩, hpn⟩
    refine Set.Infinite.mono ?_ (Set.Infinite.image (Nat.cast_injective.injOn) h1)
    rintro _ ⟨p, ⟨hpp, hmod⟩, rfl⟩
    have h := hcon p hpp
    rw [OMA.count_eq_one_470969 p hpp hmod] at h
    simp [Polynomial.IsRoot, h]
  have hP : P - 1 = 0 := Polynomial.eq_zero_of_infinite_isRoot _ hinf
  have hP1 : P = 1 := sub_eq_zero.mp hP
  have h2 := hcon 2 Nat.prime_two
  rw [OMA.count_two_470969, hP1] at h2
  norm_num at h2
