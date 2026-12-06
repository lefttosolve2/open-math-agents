import OMAStatements.S_mo_237252
import Mathlib

namespace OMA.P_mo_237252

open OMA.S_mo_237252

/-! ## Unitriangular images satisfy an iterated commutator law -/

def Lev {R : Type} [CommRing R] {m : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin m) R) : Prop :=
  ∀ i j : Fin m, (j : ℕ) < (i : ℕ) + k → M i j = 0

theorem lev_mul {R : Type} [CommRing R] {m : ℕ} {a b : ℕ} {M N : Matrix (Fin m) (Fin m) R}
    (hM : Lev a M) (hN : Lev b N) : Lev (a + b) (M * N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h : (l : ℕ) < (i : ℕ) + a
  · rw [hM i l h, zero_mul]
  · rw [hN l j (by omega), mul_zero]

theorem lev_sub {R : Type} [CommRing R] {m : ℕ} {k : ℕ} {M N : Matrix (Fin m) (Fin m) R}
    (hM : Lev k M) (hN : Lev k N) : Lev k (M - N) := by
  intro i j h
  rw [Matrix.sub_apply, hM i j h, hN i j h, sub_zero]

theorem lev_mono {R : Type} [CommRing R] {m : ℕ} {a b : ℕ} {M : Matrix (Fin m) (Fin m) R}
    (hab : a ≤ b) (hM : Lev b M) : Lev a M :=
  fun i j h => hM i j (by omega)

theorem lev1_of_unitri {R : Type} [CommRing R] {m : ℕ} {A : Matrix (Fin m) (Fin m) R}
    (h : IsUpperUnitriangular A) : Lev 1 (A - 1) := by
  intro i j hij
  rw [Matrix.sub_apply, Matrix.one_apply, h i j (by rw [Fin.le_def]; omega), sub_self]

theorem lev0_of_unitri {R : Type} [CommRing R] {m : ℕ} {A : Matrix (Fin m) (Fin m) R}
    (h : IsUpperUnitriangular A) : Lev 0 A := by
  intro i j hij
  rw [h i j (by rw [Fin.le_def]; omega), if_neg]
  intro e
  rw [e] at hij
  omega

def it {Γ : Type} [Group Γ] (s t : Γ) : ℕ → Γ
  | 0 => t
  | k + 1 => s * it s t k * s⁻¹ * (it s t k)⁻¹

theorem lev_comm {R : Type} [CommRing R] {Γ : Type} [Group Γ] {m : ℕ}
    (f : Γ →* GL (Fin m) R)
    (hf : ∀ γ : Γ, IsUpperUnitriangular (f γ : Matrix (Fin m) (Fin m) R)) (γ δ : Γ) (k : ℕ)
    (hδ : Lev k ((f δ : Matrix (Fin m) (Fin m) R) - 1)) :
    Lev (k + 1) ((f (γ * δ * γ⁻¹ * δ⁻¹) : Matrix (Fin m) (Fin m) R) - 1) := by
  set A := (f γ : Matrix (Fin m) (Fin m) R)
  set B := (f δ : Matrix (Fin m) (Fin m) R)
  set Ai := (f γ⁻¹ : Matrix (Fin m) (Fin m) R)
  set Bi := (f δ⁻¹ : Matrix (Fin m) (Fin m) R)
  have hAAi : A * Ai = 1 := by
    simp only [A, Ai, map_inv]
    exact Units.mul_inv _
  have hBBi : B * Bi = 1 := by
    simp only [B, Bi, map_inv]
    exact Units.mul_inv _
  have hval : (f (γ * δ * γ⁻¹ * δ⁻¹) : Matrix (Fin m) (Fin m) R) = A * B * Ai * Bi := by
    simp only [map_mul, Units.val_mul, A, B, Ai, Bi]
  have key : A * B * Ai * Bi - 1 = ((A - 1) * (B - 1) - (B - 1) * (A - 1)) * Ai * Bi := by
    have h1 : (1 : Matrix (Fin m) (Fin m) R) = B * (A * Ai) * Bi := by
      rw [hAAi, mul_one, hBBi]
    conv_lhs => rw [h1]
    noncomm_ring
  rw [hval, key]
  have hA1 : Lev 1 (A - 1) := lev1_of_unitri (hf γ)
  have hAi : Lev 0 Ai := lev0_of_unitri (hf γ⁻¹)
  have hBi : Lev 0 Bi := lev0_of_unitri (hf δ⁻¹)
  have h1 : Lev (k + 1) ((A - 1) * (B - 1)) := by
    have := lev_mul hA1 hδ
    exact lev_mono (by omega) this
  have h2 : Lev (k + 1) ((B - 1) * (A - 1)) := lev_mul hδ hA1
  have h3 := lev_mul (lev_mul (lev_sub h1 h2) hAi) hBi
  exact lev_mono (by omega) h3

theorem lev_it {R : Type} [CommRing R] {Γ : Type} [Group Γ] {m : ℕ}
    (f : Γ →* GL (Fin m) R)
    (hf : ∀ γ : Γ, IsUpperUnitriangular (f γ : Matrix (Fin m) (Fin m) R)) (s t : Γ) :
    ∀ k : ℕ, Lev (k + 1) ((f (it s t k) : Matrix (Fin m) (Fin m) R) - 1)
  | 0 => lev1_of_unitri (hf t)
  | k + 1 => lev_comm f hf s (it s t k) (k + 1) (lev_it f hf s t k)

theorem not_unip_of {R : Type} [CommRing R] {Γ : Type} [Group Γ] (s t : Γ)
    (h : ∀ k, it s t k ≠ 1) : ¬ IsUnip R Γ := by
  rintro ⟨m, f, hinj, hf⟩
  have hl := lev_it f hf s t m
  have h0 : (f (it s t m) : Matrix (Fin m) (Fin m) R) - 1 = 0 := by
    ext i j
    exact hl i j (by omega)
  have h1 : f (it s t m) = f 1 := by
    rw [map_one]
    exact Units.ext (sub_eq_zero.1 h0)
  exact h m (hinj h1)

/-! ## The counterexample: a Klein-bottle group inside GL(4, ℤ) -/

def ε (b : ℤ) : ℤ := ((Int.negOnePow b : ℤˣ) : ℤ)

theorem ε_sq (b : ℤ) : ε b * ε b = 1 := by
  unfold ε
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

theorem ε_neg (b : ℤ) : ε (-b) = ε b := by
  unfold ε
  rw [Int.negOnePow_neg]

theorem ε_add (b c : ℤ) : ε (b + c) = ε b * ε c := by
  unfold ε
  rw [Int.negOnePow_add, Units.val_mul]

theorem ε_zero : ε 0 = 1 := by
  unfold ε
  rw [Int.negOnePow_zero, Units.val_one]

theorem ε_one : ε 1 = -1 := by
  unfold ε
  rw [Int.negOnePow_one, Units.val_neg, Units.val_one]

def mat (a b : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ε b, a, 0, 0; 0, 1, 0, 0; 0, 0, 1, b; 0, 0, 0, 1]

theorem mat_mul (a b a' b' : ℤ) : mat a b * mat a' b' = mat (a + ε b * a') (b + b') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_four, ε_add] <;> ring

theorem mat_zero : mat 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, ε_zero]

theorem mat_eq_one {a b : ℤ} (ha : a = 0) (hb : b = 0) : mat a b = 1 := by
  subst ha; subst hb; exact mat_zero

def mk (a b : ℤ) : GL (Fin 4) ℤ :=
  ⟨mat a b, mat (-(ε b * a)) (-b),
    by
      rw [mat_mul]
      apply mat_eq_one
      · linear_combination (-a) * ε_sq b
      · ring,
    by
      rw [mat_mul]
      apply mat_eq_one
      · rw [ε_neg]; ring
      · ring⟩

theorem mk_val (a b : ℤ) : (mk a b : Matrix (Fin 4) (Fin 4) ℤ) = mat a b := rfl

theorem mk_mul (a b a' b' : ℤ) : mk a b * mk a' b' = mk (a + ε b * a') (b + b') :=
  Units.ext (by rw [Units.val_mul, mk_val, mk_val, mk_val, mat_mul])

theorem mk_inv (a b : ℤ) : (mk a b)⁻¹ = mk (-(ε b * a)) (-b) := Units.ext rfl

theorem mk_one : (1 : GL (Fin 4) ℤ) = mk 0 0 :=
  Units.ext (by rw [mk_val, mat_zero, Units.val_one])

theorem mk_congr {a b a' b' : ℤ} (ha : a = a') (hb : b = b') : mk a b = mk a' b' := by
  subst ha; subst hb; rfl

theorem mk_01 (a b : ℤ) : (mk a b : Matrix (Fin 4) (Fin 4) ℤ) 0 1 = a := by
  simp [mk_val, mat]

theorem mk_23 (a b : ℤ) : (mk a b : Matrix (Fin 4) (Fin 4) ℤ) 2 3 = b := by
  simp [mk_val, mat]

def G : Subgroup (GL (Fin 4) ℤ) where
  carrier := {g | ∃ a b : ℤ, g = mk a b}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    exact ⟨_, _, mk_mul a b a' b'⟩
  one_mem' := ⟨0, 0, mk_one⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨_, _, mk_inv a b⟩

theorem b_mul (g h : G) :
    (((g * h : G) : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) 2 3 =
      ((g : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) 2 3 +
        ((h : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) 2 3 := by
  obtain ⟨a, b, hg⟩ := g.2
  obtain ⟨a', b', hh⟩ := h.2
  rw [Subgroup.coe_mul, hg, hh, mk_mul, mk_23, mk_23, mk_23]

def φ : G →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (((g : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) 2 3)
  map_one' := by
    simp
  map_mul' g h := by
    rw [b_mul, ofAdd_add]

theorem unitri_mat0 (a : ℤ) : IsUpperUnitriangular (mat a 0) := by
  intro i j hij
  revert hij
  fin_cases i <;> fin_cases j <;> simp [mat, ε_zero, Fin.le_def]

theorem unipN : IsUnip ℤ φ.ker := by
  refine ⟨4, G.subtype.comp φ.ker.subtype, ?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (Subtype.ext hxy)
  · intro γ
    obtain ⟨a, b, hg⟩ := γ.1.2
    have hb : b = 0 := by
      have h := γ.2
      rw [MonoidHom.mem_ker] at h
      have h' : (((γ.1 : G) : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) 2 3 = 0 := by
        have := congrArg Multiplicative.toAdd h
        simpa [φ] using this
      rw [hg, mk_23] at h'
      exact h'
    subst hb
    show IsUpperUnitriangular (((γ.1 : G) : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ)
    rw [hg, mk_val]
    exact unitri_mat0 a

def u : GL (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem upow (n : ℤ) : ((u ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, n; 0, 1] := by
  induction n using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [u, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    have hu : ((u⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 0, 1] := rfl
    rw [hu]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem unipQ : IsUnip ℤ (G ⧸ φ.ker) := by
  refine ⟨2, (zpowersHom (GL (Fin 2) ℤ) u).comp (QuotientGroup.kerLift φ), ?_, ?_⟩
  · intro x y hxy
    apply QuotientGroup.kerLift_injective φ
    simp only [MonoidHom.comp_apply, zpowersHom_apply] at hxy
    have h := congrArg (fun g : GL (Fin 2) ℤ => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hxy
    simp only [upow] at h
    exact Multiplicative.toAdd.injective (by simpa using h)
  · intro γ
    simp only [MonoidHom.comp_apply, zpowersHom_apply]
    rw [upow]
    intro i j hij
    revert hij
    fin_cases i <;> fin_cases j <;> simp

def sG : G := ⟨mk 0 1, 0, 1, rfl⟩
def tG : G := ⟨mk 1 0, 1, 0, rfl⟩

theorem it_val (k : ℕ) : ((it sG tG k : G) : GL (Fin 4) ℤ) = mk ((-2) ^ k) 0 := by
  induction k with
  | zero => simp [it, tG]
  | succ k ih =>
    simp only [it, Subgroup.coe_mul, Subgroup.coe_inv, ih]
    show mk 0 1 * mk ((-2) ^ k) 0 * (mk 0 1)⁻¹ * (mk ((-2) ^ k) 0)⁻¹ = _
    rw [mk_inv, mk_inv, mk_mul, mk_mul, mk_mul]
    apply mk_congr
    · simp only [ε_zero, ε_one, ε_neg, ε_add]
      ring
    · ring

theorem not_unipG : ¬ IsUnip ℤ G := by
  refine not_unip_of sG tG ?_
  intro k hk
  have h := congrArg (fun g : G => ((g : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) 0 1) hk
  simp only [it_val, mk_01, OneMemClass.coe_one, Units.val_one] at h
  have : ((-2 : ℤ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  apply this
  rw [h]
  simp

end OMA.P_mo_237252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237252.main) := by
  intro h
  exact OMA.P_mo_237252.not_unipG
    (h ℤ 4 (le_refl 4) OMA.P_mo_237252.G OMA.P_mo_237252.φ.ker
      OMA.P_mo_237252.unipN OMA.P_mo_237252.unipQ)
