import OMAStatements.S_mo_193845
import Mathlib

/-!
Part 1 is a finite check plus the inverse of the unimodular matrix [[1,2],[2,3]].  Part 2: with
`τ = σ = 1` the relators give `y = [a,b]` and `x [a,b] = [c,d]`; since `a, b` commute with
`c, d`, `x` and `y` commute, so the two `P`-relators read `x y^2 = 1`, `x^2 y^3 = 1`, forcing
`x = y = 1`.  Part 3: a function invariant under translation by an element of infinite order is
constant on an infinite orbit, which cannot lie in a finite support.  Parts 4 and 5 are linear
algebra over the integers done coordinate by coordinate.
-/

open OMA.S_mo_193845 in
theorem OMA.solution : type_of% @OMA.S_mo_193845.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · intro w
      refine ⟨fun i => if i = ⟨0, by decide⟩ then -3 * w ⟨0, by decide⟩ + 2 * w ⟨1, by decide⟩
        else 2 * w ⟨0, by decide⟩ - w ⟨1, by decide⟩, ?_⟩
      funext i
      fin_cases i
      · show (-3 * w ⟨0, by decide⟩ + 2 * w ⟨1, by decide⟩) +
          2 * (2 * w ⟨0, by decide⟩ - w ⟨1, by decide⟩) = w ⟨0, by decide⟩
        ring
      · show 2 * (-3 * w ⟨0, by decide⟩ + 2 * w ⟨1, by decide⟩) +
          3 * (2 * w ⟨0, by decide⟩ - w ⟨1, by decide⟩) = w ⟨1, by decide⟩
        ring
    · intro c₁ c₂ h
      have h0 : c₁ ⟨0, by decide⟩ + 2 * c₁ ⟨1, by decide⟩ =
          c₂ ⟨0, by decide⟩ + 2 * c₂ ⟨1, by decide⟩ := congrFun h ⟨0, by decide⟩
      have h1 : 2 * c₁ ⟨0, by decide⟩ + 3 * c₁ ⟨1, by decide⟩ =
          2 * c₂ ⟨0, by decide⟩ + 3 * c₂ ⟨1, by decide⟩ := congrFun h ⟨1, by decide⟩
      funext i
      fin_cases i
      · show c₁ ⟨0, by decide⟩ = c₂ ⟨0, by decide⟩
        omega
      · show c₁ ⟨1, by decide⟩ = c₂ ⟨1, by decide⟩
        omega
  · intro G _
    have hc : ∀ u v : G, comm u v = 1 → u * v = v * u := by
      intro u v h
      have h' : u * v * u⁻¹ * v⁻¹ = 1 := h
      calc u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
        _ = v * u := by rw [h', one_mul]
    have hc' : ∀ u v : G, u * v = v * u → comm u v = 1 := by
      intro u v h
      show u * v * u⁻¹ * v⁻¹ = 1
      rw [h]
      group
    have hY : ∀ (x y a b c d τ σ : G), SatisfiesYRelators x y a b c d τ σ ↔
        (x = 1 ∧ y = 1 ∧ τ = 1 ∧ σ = 1 ∧
          a * b = b * a ∧ a * c = c * a ∧ a * d = d * a ∧
          b * c = c * b ∧ b * d = d * b ∧ c * d = d * c) := by
      intro x y a b c d τ σ
      constructor
      · rintro ⟨r1, r2, ac, ad, bc, bd, r7, r8, hτ, hσ⟩
        subst hτ hσ
        have hac : Commute a c := hc a c ac
        have had : Commute a d := hc a d ad
        have hbc : Commute b c := hc b c bc
        have hbd : Commute b d := hc b d bd
        have hy : y = comm a b := by
          have h : y * comm a b = comm a b * comm a b := by
            calc y * comm a b
                = (1⁻¹ * y * comm a b * 1 * (comm a b * comm a b)⁻¹) *
                    (comm a b * comm a b) := by group
              _ = comm a b * comm a b := by rw [r8, one_mul]
          exact mul_right_cancel h
        have hx : x * comm a b = comm c d := by
          calc x * comm a b
              = (1⁻¹ * x * comm a b * 1 * (comm c d)⁻¹) * comm c d := by group
            _ = comm c d := by rw [r7, one_mul]
        have haQ : Commute a (c * d * c⁻¹ * d⁻¹) :=
          ((hac.mul_right had).mul_right hac.inv_right).mul_right had.inv_right
        have hbQ : Commute b (c * d * c⁻¹ * d⁻¹) :=
          ((hbc.mul_right hbd).mul_right hbc.inv_right).mul_right hbd.inv_right
        have hPQ : Commute (comm a b) (comm c d) :=
          ((haQ.mul_left hbQ).mul_left haQ.inv_left).mul_left hbQ.inv_left
        have hx' : x = comm c d * (comm a b)⁻¹ := eq_mul_inv_of_mul_eq hx
        have hxy : Commute x y := by
          rw [hx', hy]
          exact hPQ.symm.mul_left (Commute.refl (comm a b)).inv_left
        have hxyeq : x * y = y * x := hxy.eq
        have e1 : x * y * y = 1 := by
          calc x * y * y = x * (y * x) * x⁻¹ * y := by group
            _ = x * (x * y) * x⁻¹ * y := by rw [hxyeq]
            _ = x * x * y * x⁻¹ * y := by group
            _ = 1 := r1
        have h4 : x * (x * y * y * y * y) = (x * y * y * y * y) * x :=
          (((((Commute.refl x).mul_right hxy).mul_right hxy).mul_right hxy).mul_right hxy).eq
        have e2 : x * x * y * y * y = 1 := by
          calc x * x * y * y * y = (x * (x * y * y * y * y)) * y⁻¹ := by group
            _ = (x * y * y * y * y * x) * y⁻¹ := by rw [h4]
            _ = 1 := r2
        have hxe : x = (y * y)⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact e1)
        rw [hxe] at e2
        have hy1 : y = 1 := by
          calc y = ((y * y)⁻¹ * (y * y)⁻¹ * y * y * y)⁻¹ := by group
            _ = 1 := by rw [e2, inv_one]
        have hx1 : x = 1 := by
          rw [hxe, hy1]
          group
        have hP : comm a b = 1 := hy.symm.trans hy1
        have hQ : comm c d = 1 := by rw [← hx, hx1, hP, one_mul]
        exact ⟨hx1, hy1, rfl, rfl, hc a b hP, hac, had, hbc, hbd, hc c d hQ⟩
      · rintro ⟨rfl, rfl, rfl, rfl, ab, ac, ad, bc, bd, cd⟩
        refine ⟨by simp, by simp, hc' a c ac, hc' a d ad, hc' b c bc, hc' b d bd, ?_, ?_,
          rfl, rfl⟩
        · rw [hc' a b ab, hc' c d cd]
          simp
        · rw [hc' a b ab]
          simp
    intro x y a b c d τ σ
    refine ⟨hY x y a b c d τ σ, ?_⟩
    constructor
    · rintro ⟨h, rfl, rfl, rfl, rfl⟩
      obtain ⟨hx, hy, hτ, hσ, -⟩ := (hY _ _ _ _ _ _ _ _).mp h
      exact ⟨hx, hy, rfl, rfl, rfl, rfl, hτ, hσ⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨(hY _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl, rfl, rfl, rfl⟩
  · rintro G _ h hinf f ⟨supp, hsupp⟩ hinv g
    by_contra hne
    have hpow : ∀ n : ℕ, f (g * h ^ n) = f g := by
      intro n
      induction n with
      | zero => rw [pow_zero, mul_one]
      | succ n ih =>
        have h1 := hinv (g * h ^ (n + 1))
        rw [show g * h ^ (n + 1) * h⁻¹ = g * h ^ n by
          rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]] at h1
        rw [← h1, ih]
    have hmem : ∀ n : ℕ, g * h ^ n ∈ supp := fun n => hsupp _ (by rw [hpow n]; exact hne)
    have hk : ∀ m n : ℕ, m < n → h ^ m = h ^ n → False := by
      intro m n hlt hmn
      apply hinf (n - m) (by omega)
      have h3 : h ^ m * h ^ (n - m) = h ^ m * 1 := by
        rw [← pow_add, mul_one, Nat.add_sub_cancel' hlt.le]
        exact hmn.symm
      exact mul_left_cancel h3
    have hinj : Function.Injective (fun n : ℕ => g * h ^ n) := by
      intro m n hmn
      have hmn' : h ^ m = h ^ n := mul_left_cancel (show g * h ^ m = g * h ^ n from hmn)
      by_contra hneq
      rcases Nat.lt_or_gt_of_ne hneq with hlt | hlt
      · exact hk m n hlt hmn'
      · exact hk n m hlt hmn'.symm
    exact (Set.infinite_range_of_injective hinj)
      ((List.finite_toSet supp).subset (by
        rintro _ ⟨n, rfl⟩
        exact hmem n))
  · intro M _ c₁ c₂ h1 h2
    have hc2 : c₂ = 0 := by
      calc c₂ = (c₁ + (c₂ + c₂)) + (c₁ + (c₂ + c₂)) - (c₁ + c₁ + (c₂ + c₂ + c₂)) := by abel
        _ = 0 := by rw [h1, h2]; simp
    refine ⟨?_, hc2⟩
    rw [hc2, add_zero, add_zero] at h1
    exact h1
  · have hZ : ∀ v : Fin 14 → Int, (∀ i : Fin 8, bdZ v i = 0) ↔
        ∃ u : Fin 6 → Int, v = kerZParam u := by
      intro v
      constructor
      · intro hv
        have h0 : v ⟨0, by decide⟩ + 2 * v ⟨1, by decide⟩ + v ⟨6, by decide⟩ = 0 :=
          hv ⟨0, by decide⟩
        have h1 : 2 * v ⟨0, by decide⟩ + 3 * v ⟨1, by decide⟩ + v ⟨7, by decide⟩ = 0 :=
          hv ⟨1, by decide⟩
        have h2 : v ⟨10, by decide⟩ = 0 := hv ⟨2, by decide⟩
        have h3 : v ⟨11, by decide⟩ = 0 := hv ⟨3, by decide⟩
        have h4 : v ⟨12, by decide⟩ = 0 := hv ⟨4, by decide⟩
        have h5 : v ⟨13, by decide⟩ = 0 := hv ⟨5, by decide⟩
        have h6 : v ⟨8, by decide⟩ = 0 := hv ⟨6, by decide⟩
        have h7 : v ⟨9, by decide⟩ = 0 := hv ⟨7, by decide⟩
        refine ⟨fun i => v ⟨i.val, by omega⟩, ?_⟩
        funext j
        fin_cases j
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · show v ⟨6, by decide⟩ = -(v ⟨0, by decide⟩ + 2 * v ⟨1, by decide⟩)
          omega
        · show v ⟨7, by decide⟩ = -(2 * v ⟨0, by decide⟩ + 3 * v ⟨1, by decide⟩)
          omega
        · exact h6
        · exact h7
        · exact h2
        · exact h3
        · exact h4
        · exact h5
      · rintro ⟨u, rfl⟩ i
        fin_cases i
        · show u ⟨0, by decide⟩ + 2 * u ⟨1, by decide⟩ +
            -(u ⟨0, by decide⟩ + 2 * u ⟨1, by decide⟩) = 0
          omega
        · show 2 * u ⟨0, by decide⟩ + 3 * u ⟨1, by decide⟩ +
            -(2 * u ⟨0, by decide⟩ + 3 * u ⟨1, by decide⟩) = 0
          omega
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, hZ, ?_⟩
    · intro u₁ u₂ h
      funext i
      have h' := congrFun h ⟨i.val, by omega⟩
      fin_cases i <;> exact h'
    · intro v
      constructor
      · intro hv
        have h0 : v ⟨0, by decide⟩ + 2 * v ⟨1, by decide⟩ + v ⟨6, by decide⟩ = 0 :=
          hv ⟨0, by decide⟩
        have h1 : 2 * v ⟨0, by decide⟩ + 3 * v ⟨1, by decide⟩ + v ⟨7, by decide⟩ = 0 :=
          hv ⟨1, by decide⟩
        have h6 : v ⟨8, by decide⟩ = 0 := hv ⟨6, by decide⟩
        have h7 : v ⟨9, by decide⟩ = 0 := hv ⟨7, by decide⟩
        refine ⟨fun i => v ⟨i.val, by omega⟩, ?_⟩
        funext j
        fin_cases j
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · show v ⟨6, by decide⟩ = -(v ⟨0, by decide⟩ + 2 * v ⟨1, by decide⟩)
          omega
        · show v ⟨7, by decide⟩ = -(2 * v ⟨0, by decide⟩ + 3 * v ⟨1, by decide⟩)
          omega
        · exact h6
        · exact h7
      · rintro ⟨u, rfl⟩ i
        fin_cases i
        · show u ⟨0, by decide⟩ + 2 * u ⟨1, by decide⟩ +
            -(u ⟨0, by decide⟩ + 2 * u ⟨1, by decide⟩) = 0
          omega
        · show 2 * u ⟨0, by decide⟩ + 3 * u ⟨1, by decide⟩ +
            -(2 * u ⟨0, by decide⟩ + 3 * u ⟨1, by decide⟩) = 0
          omega
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
    · exact fun v hv => ⟨hv ⟨6, by decide⟩, hv ⟨7, by decide⟩⟩
    · intro w
      refine ⟨fun j => if j.val = 6 then w ⟨0, by decide⟩ else if j.val = 7 then w ⟨1, by decide⟩
        else if j.val = 10 then w ⟨2, by decide⟩ else if j.val = 11 then w ⟨3, by decide⟩
        else if j.val = 12 then w ⟨4, by decide⟩ else if j.val = 13 then w ⟨5, by decide⟩
        else if j.val = 8 then w ⟨6, by decide⟩ else if j.val = 9 then w ⟨7, by decide⟩
        else 0, ?_⟩
      funext i
      fin_cases i
      · show (0 : Int) + 2 * 0 + w ⟨0, by decide⟩ = w ⟨0, by decide⟩
        omega
      · show 2 * (0 : Int) + 3 * 0 + w ⟨1, by decide⟩ = w ⟨1, by decide⟩
        omega
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    · intro u₁ u₂ h
      funext i
      have h' := congrFun h ⟨i.val, by omega⟩
      fin_cases i <;> exact h'
    · refine ⟨kerZParam (fun _ => 1), (hZ _).mpr ⟨_, rfl⟩, ?_⟩
      intro h
      have h' : (1 : Int) = 0 := congrFun h ⟨2, by decide⟩
      omega
  · intro P₂ H₂ P₃ H₃ _ _ _ h₂ h₃ g_pi g_H h30 hinj hg0 hcm hpi α
    apply hinj
    rw [hcm, hpi, h30, hg0]
  · intro m n bd hlin r₀ a₀ w hr hw
    refine ⟨fun j => (if j = r₀ then 1 else 0) - 2 * w j, ?_, ?_⟩
    · intro i
      have e : bd (fun j => (if j = r₀ then (1 : Int) else 0) - 2 * w j) i =
          bd (fun j => if j = r₀ then 1 else 0) i - 2 * bd w i :=
        hlin (fun j => if j = r₀ then 1 else 0) w 2 i
      rw [e, hr, hw]
      by_cases h : i = a₀ <;> simp [h]
    · show (if r₀ = r₀ then (1 : Int) else 0) - 2 * w r₀ ≠ 0
      rw [if_pos rfl]
      omega
