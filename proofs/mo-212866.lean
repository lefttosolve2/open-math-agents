import OMAStatements.S_mo_212866
import Mathlib

/-!
All parts are identities in an associative algebra with a bilinear map μ.
The associator of x * y + μ x y equals gerstComp μ μ - hochDiff2 μ (part 1, and part 4b
after transporting the multiplication by g). Over the dual numbers the second
component of the associator (resp. of the morphism condition) is -hochDiff2 μ
(resp. μ - μ' - hochDiff1 φ). For part 3 the Teichmüller (pentagon) identity of the
associator, trilinearity and the vanishing hypotheses give the 3-cocycle condition,
and the cross terms of assocDefect (μ + η) vanish. Part 4a is the geometric series.
-/

open OMA.S_mo_212866 in
theorem OMA.solution : type_of% @OMA.S_mo_212866.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S _ _ _ μ
    have hkey : ∀ x y z : S,
        assocDefect μ x y z = gerstComp μ μ x y z - hochDiff2 μ x y z := by
      intro x y z
      simp only [assocDefect, gerstComp, hochDiff2, add_mul, mul_add, map_add,
        LinearMap.add_apply, mul_assoc]
      abel
    exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun z => by
      rw [hkey, sub_eq_zero, eq_comm]
  · intro R S _ _ _ μ μ'
    have key : ∀ a₀ a₁ b₀ b₁ c₀ c₁ : S,
        a₀ * b₀ * c₁ + (a₀ * b₁ + a₁ * b₀ + μ a₀ b₀) * c₀ + μ (a₀ * b₀) c₀ -
          (a₀ * (b₀ * c₁ + b₁ * c₀ + μ b₀ c₀) + a₁ * (b₀ * c₀) + μ a₀ (b₀ * c₀)) =
          -hochDiff2 μ a₀ b₀ c₀ := by
      intro a₀ a₁ b₀ b₁ c₀ c₁
      simp only [hochDiff2]
      noncomm_ring
    refine ⟨⟨fun h x y z => ?_, fun h a₀ a₁ b₀ b₁ c₀ c₁ => ?_⟩, fun φ => ?_⟩
    · have h2 : x * y * 0 + (x * 0 + 0 * y + μ x y) * z + μ (x * y) z =
          x * (y * 0 + 0 * z + μ y z) + 0 * (y * z) + μ x (y * z) :=
        congrArg Prod.snd (h x 0 y 0 z 0)
      rw [← neg_eq_zero, ← key x 0 y 0 z 0, sub_eq_zero]
      exact h2
    · intro mul₁
      refine Prod.ext (mul_assoc a₀ b₀ c₀) ?_
      show a₀ * b₀ * c₁ + (a₀ * b₁ + a₁ * b₀ + μ a₀ b₀) * c₀ + μ (a₀ * b₀) c₀ =
        a₀ * (b₀ * c₁ + b₁ * c₀ + μ b₀ c₀) + a₁ * (b₀ * c₀) + μ a₀ (b₀ * c₀)
      rw [← sub_eq_zero, key, h, neg_zero]
    · have key2 : ∀ a₀ a₁ b₀ b₁ : S,
          a₀ * b₁ + a₁ * b₀ + μ a₀ b₀ + φ (a₀ * b₀) -
            (a₀ * (b₁ + φ b₀) + (a₁ + φ a₀) * b₀ + μ' a₀ b₀) =
            μ a₀ b₀ - μ' a₀ b₀ - hochDiff1 φ a₀ b₀ := by
        intro a₀ a₁ b₀ b₁
        simp only [hochDiff1]
        noncomm_ring
      constructor
      · intro h x y
        have h2 : x * 0 + 0 * y + μ x y + φ (x * y) =
            x * (0 + φ y) + (0 + φ x) * y + μ' x y :=
          congrArg Prod.snd (h x 0 y 0)
        rw [← sub_eq_zero, ← key2 x 0 y 0, sub_eq_zero]
        exact h2
      · intro h a₀ a₁ b₀ b₁ f mul₁ mul₂
        refine Prod.ext rfl ?_
        show a₀ * b₁ + a₁ * b₀ + μ a₀ b₀ + φ (a₀ * b₀) =
          a₀ * (b₁ + φ b₀) + (a₁ + φ a₀) * b₀ + μ' a₀ b₀
        rw [← sub_eq_zero, key2, h, sub_self]
  · intro R S _ _ _ J M hJM μ hμM hAJ hμJ hAM
    have hadd1 : ∀ a b z w : S,
        assocDefect μ (a + b) z w = assocDefect μ a z w + assocDefect μ b z w := by
      intro a b z w
      simp only [assocDefect, map_add, LinearMap.add_apply, add_mul, mul_add]
      abel
    have hadd2 : ∀ x a b w : S,
        assocDefect μ x (a + b) w = assocDefect μ x a w + assocDefect μ x b w := by
      intro x a b w
      simp only [assocDefect, map_add, LinearMap.add_apply, add_mul, mul_add]
      abel
    have hadd3 : ∀ x y a b : S,
        assocDefect μ x y (a + b) = assocDefect μ x y a + assocDefect μ x y b := by
      intro x y a b
      simp only [assocDefect, map_add, LinearMap.add_apply, add_mul, mul_add]
      abel
    have pent : ∀ x y z w : S,
        (x * assocDefect μ y z w + μ x (assocDefect μ y z w)) -
          assocDefect μ (x * y + μ x y) z w + assocDefect μ x (y * z + μ y z) w -
          assocDefect μ x y (z * w + μ z w) +
          (assocDefect μ x y z * w + μ (assocDefect μ x y z) w) = 0 := by
      intro x y z w
      simp only [assocDefect, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
      abel
    have hA : ∀ x y z w : S, hochDiff3 (assocDefect μ) x y z w = 0 := by
      intro x y z w
      have h := pent x y z w
      rw [hadd1, hadd2, hadd3, (hμJ x _ (hAJ y z w)).1, (hAM _ (hμM x y) z w).1,
        (hAM _ (hμM y z) x w).2.1, (hAM _ (hμM z w) x y).2.2, (hμJ w _ (hAJ x y z)).2] at h
      simp only [add_zero] at h
      exact h
    have hB : ∀ η : S →ₗ[R] S →ₗ[R] S, (∀ x y : S, η x y ∈ J) →
        (∀ x : S, ∀ m ∈ M, η x m = 0 ∧ η m x = 0) →
        ∀ x y z : S, assocDefect (μ + η) x y z = assocDefect μ x y z - hochDiff2 η x y z := by
      intro η hηJ hηM x y z
      have z1 : μ (η x y) z = 0 := (hμJ z _ (hηJ x y)).2
      have z2 : η (μ x y) z = 0 := (hηM z _ (hμM x y)).2
      have z3 : η (η x y) z = 0 := (hηM z _ (hJM (hηJ x y))).2
      have z4 : μ x (η y z) = 0 := (hμJ x _ (hηJ y z)).1
      have z5 : η x (μ y z) = 0 := (hηM x _ (hμM y z)).1
      have z6 : η x (η y z) = 0 := (hηM x _ (hJM (hηJ y z))).1
      simp only [assocDefect, hochDiff2, LinearMap.add_apply, map_add, add_mul, mul_add,
        z1, z2, z3, z4, z5, z6]
      abel
    refine ⟨hA, hB, ⟨fun ⟨η, h1, h2, h3⟩ => ⟨η, h1, h2, fun x y z => ?_⟩,
      fun ⟨η, h1, h2, h3⟩ => ⟨η, h1, h2, fun x y z => ?_⟩⟩⟩
    · have := hB η h1 h2 x y z
      rw [h3 x y z] at this
      exact sub_eq_zero.mp this.symm
    · rw [hB η h1 h2 x y z, h3 x y z, sub_self]
  · refine ⟨?_, ?_, ?_⟩
    · intro R S _ _ _ φ N hN g gInv
      have h0 : (-φ) ^ N = 0 := by
        calc (-φ) ^ N = (-1) ^ N * φ ^ N := neg_pow φ N
          _ = 0 := by rw [hN, mul_zero]
      constructor
      · show (1 + φ) * ∑ r ∈ Finset.range N, (-φ) ^ r = 1
        rw [← sub_neg_eq_add, mul_neg_geom_sum, h0, sub_zero]
      · show (∑ r ∈ Finset.range N, (-φ) ^ r) * (1 + φ) = 1
        rw [← sub_neg_eq_add, geom_sum_mul_neg, h0, sub_zero]
    · intro R S _ _ _ g μ hμ
      have hkey : ∀ (ν : S →ₗ[R] S →ₗ[R] S) (x y z : S),
          assocDefect ν x y z = gerstComp ν ν x y z - hochDiff2 ν x y z := by
        intro ν x y z
        simp only [assocDefect, gerstComp, hochDiff2, add_mul, mul_add, map_add,
          LinearMap.add_apply, mul_assoc]
        abel
      let μ' : S →ₗ[R] S →ₗ[R] S := LinearMap.mk₂ R
        (fun x y => g (g.symm x * g.symm y + μ (g.symm x) (g.symm y)) - x * y)
        (fun m₁ m₂ n => by simp only [map_add, add_mul, LinearMap.add_apply]; abel)
        (fun c m n => by
          simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, ← smul_add, smul_sub])
        (fun m n₁ n₂ => by simp only [map_add, mul_add]; abel)
        (fun c m n => by simp only [map_smul, mul_smul_comm, ← smul_add, smul_sub])
      have hstar : ∀ a b : S,
          a * b + μ' a b = g (g.symm a * g.symm b + μ (g.symm a) (g.symm b)) := fun a b => by
        show a * b + (g (g.symm a * g.symm b + μ (g.symm a) (g.symm b)) - a * b) = _
        abel
      have hA' : ∀ x y z : S, assocDefect μ' x y z = 0 := by
        intro x y z
        have h := hμ (g.symm x) (g.symm y) (g.symm z)
        unfold assocDefect at h ⊢
        rw [hstar x y, hstar y z, hstar, hstar, LinearEquiv.symm_apply_apply,
          LinearEquiv.symm_apply_apply, ← map_sub, h, map_zero]
      exact ⟨μ', fun x y => rfl, fun x y z => by
        have := hkey μ' x y z
        rw [hA' x y z] at this
        exact (sub_eq_zero.mp this.symm).symm⟩
    · intro R L₁ L₂ M₁ M₂ _ _ _ _ _ _ _ _ _ dL brL dM brM f₁ f₂ hd hbr x hx
      have hx' : (2 : R) • dL x + brL x x = 0 := hx
      show (2 : R) • dM (f₁ x) + brM (f₁ x) (f₁ x) = 0
      rw [← hd, ← hbr, ← map_smul, ← map_add, hx', map_zero]
