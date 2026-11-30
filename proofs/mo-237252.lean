import OMAStatements.S_mo_237252
import Mathlib

/-!
Disproof of the claim of MathOverflow question 237252
(https://mathoverflow.net/questions/237252), as formalised in the statement: an extension of a
unipotent group by a unipotent group need not be unipotent.

Counterexample: `R = ℚ`, `n = 4`, and `G ≤ GL₄(ℚ)` the group of all matrices

  `F k x = [[(-1)^k, x, 0, 0], [0, 1, 0, 0], [0, 0, 1, k], [0, 0, 0, 1]]`,  `k : ℤ`, `x : ℚ`

(a rational form of the Klein-bottle group `⟨a, b | b a b⁻¹ = a⁻¹⟩`, with `a = F 0 1` and
`b = F 1 0`). The map `F k x ↦ k` is a homomorphism `G → ℚ`; let `N` be its kernel, i.e. the
matrices `F 0 x`. Then `N ≅ ℚ` (via `x`) and `G/N` embeds in `ℚ` (via `k`), and `ℚ` is unipotent
via `t ↦ [[1, t], [0, 1]]`. So `N` and `G/N` are unipotent.

`G` is not unipotent: if `f` is a faithful representation by upper unitriangular matrices, put
`A = f a`, `A' = f a⁻¹`, `B = f b`, so that `B A = A' B`. Writing `X = A - 1`, `Y = A' - 1`,
`Z = B - 1`, we get `X + Y + X Y = 0` and `X + Z X = Y + Y Z`. If `X` vanishes below the `k`-th
superdiagonal then so does `Y`, the products `X Y`, `Z X`, `Y Z` vanish on the `k`-th
superdiagonal, hence there `Y = -X` and `X = Y`, so `2 X = 0` and `X = 0` (characteristic zero).
By induction `A = 1`, contradicting faithfulness.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P237252

open OMA.S_mo_237252

/-- The matrices making up the counterexample group. -/
def F (k : ℤ) (x : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![(-1) ^ k, x, 0, 0; 0, 1, 0, 0; 0, 0, 1, (k : ℚ); 0, 0, 0, 1]

theorem negpow (k : ℤ) : (-1 : ℚ) ^ (-k) = (-1) ^ k := by
  rw [zpow_neg, ← inv_zpow]; norm_num

theorem sqpow (k : ℤ) : (-1 : ℚ) ^ k * (-1) ^ k = 1 := by
  rw [← mul_zpow]; norm_num

theorem F_mul (k k' : ℤ) (x x' : ℚ) :
    F k x * F k' x' = F (k + k') ((-1) ^ k * x' + x) := by
  have h : (-1 : ℚ) ^ (k + k') = (-1) ^ k * (-1) ^ k' := zpow_add₀ (by norm_num) k k'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [F, Matrix.mul_apply, Fin.sum_univ_four, h] <;> ring

theorem F_one {k : ℤ} {x : ℚ} (hk : k = 0) (hx : x = 0) : F k x = 1 := by
  subst hk; subst hx
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F]

/-- The same matrices as elements of `GL₄(ℚ)`. -/
def gl (k : ℤ) (x : ℚ) : GL (Fin 4) ℚ :=
  ⟨F k x, F (-k) (-x * (-1) ^ k),
    by
      rw [F_mul]
      exact F_one (by ring) (by linear_combination (-x) * sqpow k),
    by
      rw [F_mul, negpow]
      exact F_one (by ring) (by ring)⟩

theorem gl_val (k : ℤ) (x : ℚ) : (gl k x).1 = F k x := rfl

theorem gl_mul (k k' : ℤ) (x x' : ℚ) :
    gl k x * gl k' x' = gl (k + k') ((-1) ^ k * x' + x) :=
  Units.ext (F_mul k k' x x')

theorem gl_one {k : ℤ} {x : ℚ} (hk : k = 0) (hx : x = 0) : gl k x = 1 :=
  Units.ext (F_one hk hx)

theorem gl_inv (k : ℤ) (x : ℚ) : (gl k x)⁻¹ = gl (-k) (-x * (-1) ^ k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [gl_mul]
  exact gl_one (by ring) (by linear_combination (-x) * sqpow k)

theorem gl_23 (k : ℤ) (x : ℚ) : (gl k x).1 2 3 = (k : ℚ) := by
  simp [gl, F]

theorem gl_01 (k : ℤ) (x : ℚ) : (gl k x).1 0 1 = x := by
  simp [gl, F]

/-- The counterexample group. -/
def G : Subgroup (GL (Fin 4) ℚ) where
  carrier := {M | ∃ (k : ℤ) (x : ℚ), M = gl k x}
  mul_mem' := by
    rintro _ _ ⟨k, x, rfl⟩ ⟨k', x', rfl⟩
    exact ⟨_, _, gl_mul k k' x x'⟩
  one_mem' := ⟨0, 0, (gl_one rfl rfl).symm⟩
  inv_mem' := by
    rintro _ ⟨k, x, rfl⟩
    exact ⟨_, _, gl_inv k x⟩

theorem G_form (g : G) : ∃ (k : ℤ) (x : ℚ), g.1 = gl k x := g.2

/-- The homomorphism `F k x ↦ k`. -/
def phi : G →* Multiplicative ℚ where
  toFun g := Multiplicative.ofAdd (g.1.1 2 3)
  map_one' := by simp
  map_mul' := by
    intro g h
    obtain ⟨k, x, hg⟩ := G_form g
    obtain ⟨k', x', hh⟩ := G_form h
    rw [← ofAdd_add, Subgroup.coe_mul, hg, hh, gl_mul, gl_23, gl_23, gl_23]
    push_cast
    rfl

theorem ker_form (n : phi.ker) : ∃ x : ℚ, n.1.1 = gl 0 x := by
  obtain ⟨k, x, hg⟩ := G_form n.1
  have h : phi n.1 = 1 := n.2
  have h' : (n.1.1.1 2 3 : ℚ) = 0 := h
  rw [hg, gl_23] at h'
  have hk : k = 0 := by exact_mod_cast h'
  subst hk
  exact ⟨x, hg⟩

/-- The homomorphism `F 0 x ↦ x` on the kernel. -/
def psi : phi.ker →* Multiplicative ℚ where
  toFun n := Multiplicative.ofAdd (n.1.1.1 0 1)
  map_one' := by simp
  map_mul' := by
    intro g h
    obtain ⟨x, hg⟩ := ker_form g
    obtain ⟨x', hh⟩ := ker_form h
    rw [← ofAdd_add, Subgroup.coe_mul, Subgroup.coe_mul, hg, hh, gl_mul, gl_01, gl_01, gl_01]
    congr 1
    simp [add_comm]

theorem psi_injective : Function.Injective psi := by
  intro g h hgh
  obtain ⟨x, hg⟩ := ker_form g
  obtain ⟨x', hh⟩ := ker_form h
  have e : (g.1.1.1 0 1 : ℚ) = h.1.1.1 0 1 := hgh
  rw [hg, hh, gl_01, gl_01] at e
  subst e
  exact Subtype.ext (Subtype.ext (hg.trans hh.symm))

/-- `ℚ` as a group of upper unitriangular `2 × 2` matrices. -/
def u : Multiplicative ℚ →* GL (Fin 2) ℚ :=
  MonoidHom.toHomUnits
    { toFun := fun t => !![1, Multiplicative.toAdd t; 0, 1]
      map_one' := by simp [Matrix.one_fin_two]
      map_mul' := by
        intro s t
        simp [Matrix.mul_fin_two, add_comm] }

theorem u_val (t : Multiplicative ℚ) :
    ((u t : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, Multiplicative.toAdd t; 0, 1] :=
  rfl

theorem u_injective : Function.Injective u := by
  intro s t h
  have h' := congrArg (fun M : GL (Fin 2) ℚ => (M : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h
  simp only [u_val] at h'
  simpa using h'

theorem u_unitriangular (t : Multiplicative ℚ) :
    IsUpperUnitriangular ((u t : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
  intro i j hij
  rw [u_val]
  fin_cases i <;> fin_cases j <;> simp_all

theorem unip_of_injective {Γ : Type} [Group Γ] (g : Γ →* Multiplicative ℚ)
    (hg : Function.Injective g) : IsUnip ℚ Γ :=
  ⟨2, u.comp g, u_injective.comp hg, fun γ => u_unitriangular (g γ)⟩

/-- `P` vanishes strictly below the `p`-th superdiagonal. -/
def Lev {m : ℕ} (p : ℕ) (P : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  ∀ i j : Fin m, (j : ℕ) < i + p → P i j = 0

theorem lev_mul {m p q : ℕ} {P Q : Matrix (Fin m) (Fin m) ℚ} (hP : Lev p P) (hQ : Lev q Q)
    (i j : Fin m) (h : (j : ℕ) < i + p + q) : (P * Q) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : (l : ℕ) < i + p
  · rw [hP i l hl, zero_mul]
  · rw [hQ l j (by omega), mul_zero]

theorem lev_one {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (hM : IsUpperUnitriangular M) :
    Lev 1 (M - 1) := by
  intro i j hij
  rw [Matrix.sub_apply, hM i j (by rw [Fin.le_def]; omega), Matrix.one_apply, sub_self]

/-- An upper unitriangular rational matrix conjugate (by an upper unitriangular matrix) to its
inverse is the identity. -/
theorem eq_one_of_conj {m : ℕ} (A A' B : Matrix (Fin m) (Fin m) ℚ)
    (hA : IsUpperUnitriangular A) (hA' : IsUpperUnitriangular A')
    (hB : IsUpperUnitriangular B) (h1 : A * A' = 1) (h2 : B * A = A' * B) : A = 1 := by
  have e1 : (A - 1) + (A' - 1) + (A - 1) * (A' - 1) = 0 := by
    have : (A - 1) + (A' - 1) + (A - 1) * (A' - 1) = A * A' - 1 := by noncomm_ring
    rw [this, h1, sub_self]
  have e2 : (A - 1) + (B - 1) * (A - 1) = (A' - 1) + (A' - 1) * (B - 1) := by
    have : (A - 1) + (B - 1) * (A - 1) - ((A' - 1) + (A' - 1) * (B - 1)) = B * A - A' * B := by
      noncomm_ring
    exact sub_eq_zero.mp (by rw [this, h2, sub_self])
  have key : ∀ k : ℕ, Lev (k + 1) (A - 1) := by
    intro k
    induction k with
    | zero => exact lev_one A hA
    | succ k ih =>
      have hY : Lev (k + 1) (A' - 1) := by
        intro i j hij
        have a1 := congrFun (congrFun e1 i) j
        simp only [Matrix.add_apply, Matrix.zero_apply] at a1
        rw [ih i j hij, lev_mul ih (lev_one A' hA') i j (by omega)] at a1
        simpa using a1
      intro i j hij
      have a1 := congrFun (congrFun e1 i) j
      have a2 := congrFun (congrFun e2 i) j
      simp only [Matrix.add_apply, Matrix.zero_apply] at a1 a2
      rw [lev_mul ih (lev_one A' hA') i j (by omega)] at a1
      rw [lev_mul (lev_one B hB) ih i j (by omega),
        lev_mul hY (lev_one B hB) i j (by omega)] at a2
      linarith
  ext i j
  have h := key m i j (by omega)
  rw [Matrix.sub_apply] at h
  exact sub_eq_zero.mp h

theorem not_unip_G : ¬ IsUnip ℚ G := by
  rintro ⟨m, f, hinj, hut⟩
  let a : G := ⟨gl 0 1, 0, 1, rfl⟩
  let a' : G := ⟨gl 0 (-1), 0, -1, rfl⟩
  let b : G := ⟨gl 1 0, 1, 0, rfl⟩
  have haa' : a * a' = 1 := by
    apply Subtype.ext
    show gl 0 1 * gl 0 (-1) = 1
    rw [gl_mul]
    exact gl_one (by norm_num) (by norm_num)
  have hba : b * a = a' * b := by
    apply Subtype.ext
    show gl 1 0 * gl 0 1 = gl 0 (-1) * gl 1 0
    rw [gl_mul, gl_mul]
    congr 1 <;> norm_num
  have hA : ((f a : GL (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ) = 1 :=
    eq_one_of_conj _ (f a').1 (f b).1 (hut a) (hut a') (hut b)
      (by rw [← Units.val_mul, ← map_mul, haa', map_one, Units.val_one])
      (by rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, hba])
  have hfa : f a = 1 := Units.ext hA
  have ha : a = 1 := hinj (by rw [hfa, map_one])
  have h01 := congrArg (fun g : G => (g.1.1 0 1 : ℚ)) ha
  have h01' : (gl 0 1).1 0 1 = (1 : GL (Fin 4) ℚ).1 0 1 := h01
  rw [gl_01] at h01'
  simp at h01'

end OMA.P237252

theorem OMA.disproof : ¬(type_of% @OMA.S_mo_237252.main) := by
  intro h
  exact OMA.P237252.not_unip_G
    (h ℚ 4 le_rfl OMA.P237252.G OMA.P237252.phi.ker
      (OMA.P237252.unip_of_injective OMA.P237252.psi OMA.P237252.psi_injective)
      (OMA.P237252.unip_of_injective (QuotientGroup.kerLift OMA.P237252.phi)
        (QuotientGroup.kerLift_injective OMA.P237252.phi)))
