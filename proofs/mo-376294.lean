import OMAStatements.S_mo_376294
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376294.main := by
  intro L M _ _ f br ha hb hc hd
  -- Step 1: br 1 k = 1
  have h1 : ∀ k : M, br 1 k = 1 := by
    intro k
    have h := hd 1 1 k
    simpa using h
  -- Step 2: (E)
  have hE : ∀ x m k : M,
      br (x * m * x⁻¹) (x * k * x⁻¹) = br x (m * k * m⁻¹) * br m k * br k x := by
    intro x m k
    have h := hd m (m⁻¹ * x * m) k
    have e1 : m * (m⁻¹ * x * m) = x * m := by group
    have e2 : m * (m⁻¹ * x * m) * m⁻¹ = x := by group
    rw [e2, e1] at h
    have h2 := hd x m k
    rw [h] at h2
    rw [hc x k, h2, mul_inv_cancel_right]
  -- Step 3: (D')
  have hD : ∀ m m' k : M, br (m * m') k = br m (m' * k * m'⁻¹) * br m' k := by
    intro m m' k
    rw [hd m m' k, hE m m' k, mul_assoc, hc m k, inv_mul_cancel, mul_one]
  -- Step 4: equivariance
  have hf4 : ∀ (m : M) (l : L), f (br m (f l) * l) = m * f l * m⁻¹ := by
    intro m l
    rw [map_mul, ha, inv_mul_cancel_right]
  -- Step 5: action is multiplicative in m
  have h5 : ∀ (m m' : M) (l : L),
      br (m * m') (f l) * l = br m (f (br m' (f l) * l)) * (br m' (f l) * l) := by
    intro m m' l
    rw [hf4 m' l, hD m m' (f l), mul_assoc]
  -- Step 6: identity acts trivially
  have h6 : ∀ l : L, br 1 (f l) * l = l := by
    intro l
    rw [h1, one_mul]
  -- Step 7: (S)
  have hS : ∀ m n n' : M, br m (n * n') = br m n * br (n * m * n⁻¹) (n * n' * n⁻¹) := by
    intro m n n'
    rw [hc (n * n') m, hd n n' m, mul_inv_rev, ← hc n m,
      ← hc (n * n' * n⁻¹) (n * m * n⁻¹)]
  -- Step 8: each map is multiplicative in l
  have h8 : ∀ (m : M) (l l' : L),
      br m (f (l * l')) * (l * l') = (br m (f l) * l) * (br m (f l') * l') := by
    intro m l l'
    rw [map_mul, hS m (f l) (f l'), hE (f l) m (f l'), ← hf4 m l',
      hb l (br m (f l') * l'), hb l' l]
    generalize br m (f l) = B
    generalize br m (f l') = c
    group
  -- Step 9: build the homomorphism
  have hex : ∃ φ : M →* MulAut L, ∀ m l, φ m l = br m (f l) * l := by
    refine ⟨{ toFun := fun m =>
                { toFun := fun l => br m (f l) * l
                  invFun := fun l => br m⁻¹ (f l) * l
                  left_inv := fun l => by
                    show br m⁻¹ (f (br m (f l) * l)) * (br m (f l) * l) = l
                    rw [← h5, inv_mul_cancel, h6]
                  right_inv := fun l => by
                    show br m (f (br m⁻¹ (f l) * l)) * (br m⁻¹ (f l) * l) = l
                    rw [← h5, mul_inv_cancel, h6]
                  map_mul' := fun l l' => h8 m l l' }
              map_one' := by
                ext l
                exact h6 l
              map_mul' := fun m m' => by
                ext l
                exact h5 m m' l }, fun m l => rfl⟩
  -- Step 10: conclude
  obtain ⟨φ, hφ⟩ := hex
  refine ⟨φ, hφ, fun m l => by rw [hφ]; exact hf4 m l, fun l l' => ?_⟩
  rw [hφ, hb, inv_mul_cancel_right]
