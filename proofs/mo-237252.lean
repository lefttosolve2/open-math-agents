import OMAStatements.S_mo_237252

namespace OMA.X_mo_237252
open OMA.S_mo_237252

theorem sq_unique {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℤ) (hX : IsUpperUnitriangular X)
    (hY : IsUpperUnitriangular Y) (h : X * X = Y * Y) : X = Y := by
  have key : ∀ d : ℕ, ∀ i j : Fin m, j.val - i.val ≤ d → X i j = Y i j := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro i j hd
    by_cases hji : j ≤ i
    · rw [hX i j hji, hY i j hji]
    push_neg at hji
    have hij' : i.val < j.val := hji
    have hsum := congrFun (congrFun h i) j
    rw [Matrix.mul_apply, Matrix.mul_apply] at hsum
    have hdiff : ∑ k, (X i k * X k j - Y i k * Y k j) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    rw [Fintype.sum_eq_add i j (ne_of_lt hji) ?_] at hdiff
    · have h1 : X i i = 1 := by rw [hX i i le_rfl, if_pos rfl]
      have h2 : Y i i = 1 := by rw [hY i i le_rfl, if_pos rfl]
      have h3 : X j j = 1 := by rw [hX j j le_rfl, if_pos rfl]
      have h4 : Y j j = 1 := by rw [hY j j le_rfl, if_pos rfl]
      rw [h1, h2, h3, h4] at hdiff
      linarith
    · rintro k ⟨hki, hkj⟩
      by_cases h1 : k < i
      · rw [hX i k h1.le, hY i k h1.le, if_neg (ne_of_gt h1)]; ring
      by_cases h2 : j < k
      · rw [hX k j h2.le, hY k j h2.le, if_neg (ne_of_gt h2)]; ring
      push_neg at h1 h2
      have hk1 : i.val < k.val := lt_of_le_of_ne h1 (fun e => hki (Fin.ext e).symm)
      have hk2 : k.val < j.val := lt_of_le_of_ne h2 (fun e => hkj (Fin.ext e))
      rw [ih (k.val - i.val) (by omega) i k le_rfl, ih (j.val - k.val) (by omega) k j le_rfl]
      ring
  ext i j
  exact key _ i j le_rfl

def u2mat (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, k; 0, 1]

theorem u2mat_mul (a b : ℤ) : u2mat a * u2mat b = u2mat (a + b) := by
  ext x y; fin_cases x <;> fin_cases y <;> simp [u2mat, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem u2mat_zero : u2mat 0 = 1 := by
  ext x y; fin_cases x <;> fin_cases y <;> simp [u2mat]

def u2 : Multiplicative ℤ →* GL (Fin 2) ℤ where
  toFun k := ⟨u2mat k.toAdd, u2mat (-k.toAdd), by rw [u2mat_mul, add_neg_cancel, u2mat_zero],
    by rw [u2mat_mul, neg_add_cancel, u2mat_zero]⟩
  map_one' := by apply Units.ext; simp [u2mat_zero]
  map_mul' := by intro x y; apply Units.ext; simp [u2mat_mul]

theorem u2_inj : Function.Injective u2 := by
  intro x y h
  have := congrArg (fun g : GL (Fin 2) ℤ => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
  simpa [u2, u2mat] using this

theorem u2_unitri (k : Multiplicative ℤ) :
    IsUpperUnitriangular ((u2 k : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [u2, u2mat]

theorem unip_of {Γ : Type} [Group Γ] (φ : Γ →* Multiplicative ℤ) (hφ : Function.Injective φ) :
    IsUnip ℤ Γ :=
  ⟨2, u2.comp φ, u2_inj.comp hφ, fun γ => u2_unitri _⟩

def sg (j : ℤ) : ℤ := ((Int.negOnePow j : ℤˣ) : ℤ)

theorem sg_add (a b : ℤ) : sg (a + b) = sg a * sg b := by
  simp [sg, Int.negOnePow_add]

theorem sg_zero : sg 0 = 1 := by simp [sg]

theorem sg_neg (a : ℤ) : sg (-a) = sg a := by simp [sg, Int.negOnePow_neg]

theorem sg_sq (a : ℤ) : sg a * sg a = 1 := by
  unfold sg; rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

def M (i j : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![sg j, 0, i, 0; 0, 1, j, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem M_mul (i j i' j' : ℤ) : M i j * M i' j' = M (i + sg j * i') (j + j') := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, sg_add] <;> ring

theorem M_zero : M 0 0 = 1 := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [M, sg_zero, Matrix.one_apply]

theorem M_inv1 (i j : ℤ) : M i j * M (-(sg j * i)) (-j) = 1 := by
  rw [M_mul, add_neg_cancel, ← M_zero]
  congr 1
  have := sg_sq j
  linear_combination (-i) * this

theorem M_inv2 (i j : ℤ) : M (-(sg j * i)) (-j) * M i j = 1 := by
  rw [M_mul, neg_add_cancel, ← M_zero, sg_neg]
  congr 1
  ring

def mkGL (i j : ℤ) : GL (Fin 4) ℤ := ⟨M i j, M (-(sg j * i)) (-j), M_inv1 i j, M_inv2 i j⟩

def G : Subgroup (GL (Fin 4) ℤ) where
  carrier := {g | ∃ i j : ℤ, (g : Matrix (Fin 4) (Fin 4) ℤ) = M i j}
  mul_mem' := by
    rintro g h ⟨i, j, hg⟩ ⟨i', j', hh⟩
    exact ⟨i + sg j * i', j + j', by rw [Units.val_mul, hg, hh, M_mul]⟩
  one_mem' := ⟨0, 0, by rw [Units.val_one, M_zero]⟩
  inv_mem' := by
    rintro g ⟨i, j, hg⟩
    refine ⟨-(sg j * i), -j, ?_⟩
    have h1 : (g : Matrix (Fin 4) (Fin 4) ℤ) * g.inv = 1 := g.val_inv
    calc ((g⁻¹ : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) = g.inv := rfl
      _ = (M (-(sg j * i)) (-j) * (g : Matrix (Fin 4) (Fin 4) ℤ)) * g.inv := by
          rw [hg, M_inv2, one_mul]
      _ = M (-(sg j * i)) (-j) := by rw [mul_assoc, h1, mul_one]

theorem M_12 (i j : ℤ) : M i j 1 2 = j := by simp [M]
theorem M_02 (i j : ℤ) : M i j 0 2 = i := by simp [M]

def proj : G →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (((g : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) 1 2)
  map_one' := by simp
  map_mul' := by
    rintro ⟨g, i, j, hg⟩ ⟨h, i', j', hh⟩
    simp only [Subgroup.coe_mul, Units.val_mul, hg, hh, M_mul, M_12]
    rfl

def N : Subgroup G := proj.ker

instance : N.Normal := MonoidHom.normal_ker proj

theorem mem_N_iff (g : G) : g ∈ N ↔ ((g : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) 1 2 = 0 := by
  show proj g = 1 ↔ _
  simp [proj]

def projN : N →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd ((((g : G) : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) 0 2)
  map_one' := by simp
  map_mul' := by
    rintro ⟨⟨g, i, j, hg⟩, hgN⟩ ⟨⟨h, i', j', hh⟩, hhN⟩
    rw [mem_N_iff] at hgN hhN
    simp only [hg, M_12] at hgN
    simp only [hh, M_12] at hhN
    subst hgN hhN
    simp only [Subgroup.coe_mul, Units.val_mul, hg, hh, M_mul, M_02, sg_zero, one_mul]
    rfl

theorem projN_inj : Function.Injective projN := by
  rintro ⟨⟨g, i, j, hg⟩, hgN⟩ ⟨⟨h, i', j', hh⟩, hhN⟩ e
  rw [mem_N_iff] at hgN hhN
  simp only [hg, M_12] at hgN
  simp only [hh, M_12] at hhN
  subst hgN hhN
  have e2 : i = i' := by
    have := congrArg Multiplicative.toAdd e
    simpa [projN, hg, hh, M_02] using this
  subst e2
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  simp only [hg, hh]

theorem memG (i j : ℤ) : mkGL i j ∈ G := ⟨i, j, rfl⟩

end OMA.X_mo_237252

open OMA.X_mo_237252 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237252.main) := by
  intro h
  obtain ⟨m, f, hf, hU⟩ := h ℤ 4 le_rfl G N
    (unip_of projN projN_inj) (unip_of (QuotientGroup.kerLift proj) (QuotientGroup.kerLift_injective proj))
  let u : G := ⟨mkGL 1 1, memG 1 1⟩
  let w : G := ⟨mkGL 0 1, memG 0 1⟩
  have huw : u * u = w * w := by
    apply Subtype.ext; apply Units.ext
    simp only [u, w, Subgroup.coe_mul, Units.val_mul, mkGL, M_mul]
    congr 1
  have hne : u ≠ w := by
    intro e
    have := congrArg (fun g : G => ((g : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) 0 2) e
    simp [u, w, mkGL, M_02] at this
  apply hne
  apply hf
  apply Units.ext
  apply sq_unique _ _ (hU u) (hU w)
  have := congrArg (fun g : GL (Fin m) ℤ => (g : Matrix (Fin m) (Fin m) ℤ)) (congrArg f huw)
  simpa only [map_mul, Units.val_mul] using this
