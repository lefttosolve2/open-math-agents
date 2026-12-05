import OMAStatements.S_mo_237252
open OMA.S_mo_237252
namespace OMAAux_S_mo_237252
def Mk (m k : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, m, 0, 0; 0, ((-1 : ℤˣ)^k : ℤˣ), 0, 0; 0, 0, 1, k; 0, 0, 0, 1]
theorem Mk_mul (m k m' k' : ℤ) :
    Mk m k * Mk m' k' = Mk (m' + m * ((-1 : ℤˣ)^k' : ℤˣ)) (k + k') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mk, Matrix.mul_apply, Fin.sum_univ_four, zpow_add, add_comm]
theorem Mk_one : Mk 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mk]
def Mi (m k : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := Mk (-(m * ((-1 : ℤˣ)^(-k) : ℤˣ))) (-k)
theorem Mk_Mi (m k : ℤ) : Mk m k * Mi m k = 1 := by
  unfold Mi
  rw [Mk_mul, add_neg_cancel, neg_add_cancel, Mk_one]
theorem Mi_Mk (m k : ℤ) : Mi m k * Mk m k = 1 := by
  unfold Mi
  rw [Mk_mul, neg_add_cancel]
  have : m + -(m * (((-1 : ℤˣ)^(-k) : ℤˣ) : ℤ)) * (((-1 : ℤˣ)^k : ℤˣ) : ℤ) = 0 := by
    rw [neg_mul, mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      mul_one, add_neg_cancel]
  rw [this, Mk_one]
def U (m k : ℤ) : GL (Fin 4) ℤ := ⟨Mk m k, Mi m k, Mk_Mi m k, Mi_Mk m k⟩
theorem U_mul (m k m' k' : ℤ) :
    U m k * U m' k' = U (m' + m * ((-1 : ℤˣ)^k' : ℤˣ)) (k + k') :=
  Units.ext (Mk_mul m k m' k')
theorem U_one : U 0 0 = 1 := Units.ext Mk_one
def GG : Subgroup (GL (Fin 4) ℤ) where
  carrier := {g | ∃ m k, g = U m k}
  one_mem' := ⟨0, 0, U_one.symm⟩
  mul_mem' := fun ha hb => by
    obtain ⟨m, k, rfl⟩ := ha
    obtain ⟨m', k', rfl⟩ := hb
    exact ⟨_, _, U_mul m k m' k'⟩
  inv_mem' := fun ha => by
    obtain ⟨m, k, rfl⟩ := ha
    exact ⟨-(m * ((-1 : ℤˣ)^(-k) : ℤˣ)), -k, Units.ext rfl⟩
theorem entry (m k : ℤ) : (U m k : Matrix (Fin 4) (Fin 4) ℤ) 2 3 = k := by
  simp [U, Mk]
def φ : GG →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd ((g.1 : Matrix (Fin 4) (Fin 4) ℤ) 2 3)
  map_one' := by
    show Multiplicative.ofAdd ((1 : Matrix (Fin 4) (Fin 4) ℤ) 2 3) = 1
    rw [Matrix.one_apply_ne (by decide), ofAdd_zero]
  map_mul' := by
    rintro ⟨a, m, k, rfl⟩ ⟨b, m', k', rfl⟩
    show Multiplicative.ofAdd ((↑(U m k * U m' k') : Matrix (Fin 4) (Fin 4) ℤ) 2 3)
      = Multiplicative.ofAdd ((↑(U m k) : Matrix (Fin 4) (Fin 4) ℤ) 2 3)
        * Multiplicative.ofAdd ((↑(U m' k') : Matrix (Fin 4) (Fin 4) ℤ) 2 3)
    rw [U_mul, entry, entry, entry, ofAdd_add]
def V (k : ℤ) : GL (Fin 2) ℤ :=
  ⟨!![1, k; 0, 1], !![1, -k; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
def ψ : Multiplicative ℤ →* GL (Fin 2) ℤ where
  toFun k := V k.toAdd
  map_one' := by
    refine Units.ext ?_
    show (!![1, (0:ℤ); 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    refine Units.ext ?_
    show (!![1, a.toAdd + b.toAdd; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)
      = !![1, a.toAdd; 0, 1] * !![1, b.toAdd; 0, 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
def Lv {m : ℕ} (j : ℕ) (M : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∀ i l : Fin m, (l:ℕ) < (i:ℕ) + j → M i l = 0
theorem Lv_mul {m p q : ℕ} {M N : Matrix (Fin m) (Fin m) ℤ} (hM : Lv p M) (hN : Lv q N) :
    Lv (p+q) (M * N) := by
  intro i l h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases hx : (x:ℕ) < (i:ℕ) + p
  · rw [hM i x hx, zero_mul]
  · rw [hN x l (by omega), mul_zero]
theorem Lv_sub {m p : ℕ} {M N : Matrix (Fin m) (Fin m) ℤ} (hM : Lv p M) (hN : Lv p N) :
    Lv p (M - N) := by
  intro i l h
  rw [Matrix.sub_apply, hM i l h, hN i l h, sub_zero]
theorem main_aux : ¬ (∀ (R : Type) [CommRing R] [CharZero R] (n : ℕ), 4 ≤ n →
    ∀ (G : Subgroup (GL (Fin n) R)) (N : Subgroup G) [N.Normal],
      IsUnip R N → IsUnip R (G ⧸ N) → IsUnip R G) := by
  intro h
  let N : Subgroup GG := φ.ker
  have hN : IsUnip ℤ N := by
    refine ⟨4, GG.subtype.comp N.subtype, ?_, ?_⟩
    · exact (Subtype.val_injective).comp Subtype.val_injective
    · rintro ⟨⟨g, m, k, rfl⟩, hg⟩ i j hij
      have hk : k = 0 := by
        have : Multiplicative.ofAdd ((U m k : Matrix (Fin 4) (Fin 4) ℤ) 2 3) = 1 := hg
        rw [entry, ofAdd_eq_one] at this
        exact this
      subst hk
      show Mk m 0 i j = if i = j then 1 else 0
      revert hij
      fin_cases i <;> fin_cases j <;> simp [Mk]
  have hsurj : Function.Surjective φ := by
    intro k
    refine ⟨⟨U 0 k.toAdd, 0, k.toAdd, rfl⟩, ?_⟩
    show Multiplicative.ofAdd ((U 0 k.toAdd : Matrix (Fin 4) (Fin 4) ℤ) 2 3) = k
    rw [entry]; rfl
  have hQ : IsUnip ℤ (GG ⧸ N) := by
    let e := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
    refine ⟨2, ψ.comp e.toMonoidHom, ?_, ?_⟩
    · have hψ : Function.Injective ψ := by
        intro a b hab
        have := congrArg (fun g : GL (Fin 2) ℤ => (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hab
        simp [ψ, V] at this
        exact this
      exact hψ.comp e.injective
    · intro γ i j hij
      show (!![1, (e γ).toAdd; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j = if i = j then 1 else 0
      revert hij
      fin_cases i <;> fin_cases j <;> simp
  obtain ⟨m, f, hf, huni⟩ := h ℤ 4 le_rfl GG N hN hQ
  let a : ℤ → GG := fun x => ⟨U x 0, x, 0, rfl⟩
  let b : GG := ⟨U 0 1, 0, 1, rfl⟩
  have hcomm : ∀ x : ℤ, b * a x = a (-2*x) * a x * b := by
    intro x
    apply Subtype.ext
    show U 0 1 * U x 0 = U (-2*x) 0 * U x 0 * U 0 1
    rw [U_mul, U_mul, U_mul]
    congr 1 <;> simp <;> ring
  have hlv : ∀ γ : GG, Lv 0 (f γ : Matrix (Fin m) (Fin m) ℤ) := by
    intro γ i l hil
    have h1 := huni γ i l (Fin.le_def.2 (by omega))
    rw [h1, if_neg]
    intro e
    subst e
    omega
  have hlv1 : ∀ γ : GG, Lv 1 ((f γ : Matrix (Fin m) (Fin m) ℤ) - 1) := by
    intro γ i l hil
    have h1 := huni γ i l (Fin.le_def.2 (by omega))
    rw [Matrix.sub_apply, h1, Matrix.one_apply, sub_self]
  have key : ∀ j : ℕ, 1 ≤ j → Lv j ((f (a ((-2)^(j-1))) : Matrix (Fin m) (Fin m) ℤ) - 1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hlv1 _
    | succ j hj ih =>
      set x : ℤ := (-2)^(j-1) with hx
      have hx' : (-2:ℤ)^(j+1-1) = -2 * x := by
        rw [hx, ← pow_succ']
        congr 1; omega
      rw [hx']
      set X : Matrix (Fin m) (Fin m) ℤ := (f (a x) : Matrix (Fin m) (Fin m) ℤ) with hX
      set Y : Matrix (Fin m) (Fin m) ℤ := (f b : Matrix (Fin m) (Fin m) ℤ) with hY
      set Z : Matrix (Fin m) (Fin m) ℤ := (f (a (-2*x)) : Matrix (Fin m) (Fin m) ℤ) with hZ
      set W : Matrix (Fin m) (Fin m) ℤ := (f (a x * b)⁻¹ : Matrix (Fin m) (Fin m) ℤ) with hW
      have h1 : Y * X = Z * (X * Y) := by
        have := congrArg (fun g => (f g : Matrix (Fin m) (Fin m) ℤ)) (hcomm x)
        simp only [map_mul, Units.val_mul] at this
        rw [Matrix.mul_assoc] at this
        exact this
      have h2 : (X * Y) * W = 1 := by
        have : (f (a x) : Matrix (Fin m) (Fin m) ℤ) * (f b : Matrix (Fin m) (Fin m) ℤ)
            = (f (a x * b) : Matrix (Fin m) (Fin m) ℤ) := by
          rw [map_mul, Units.val_mul]
        rw [hX, hY, this, hW, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      have h3 : Z - 1 = ((Y - 1) * (X - 1) - (X - 1) * (Y - 1)) * W := by
        have e : (Y - 1) * (X - 1) - (X - 1) * (Y - 1) = Y * X - X * Y := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul]
          abel
        rw [e, h1, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
      rw [h3]
      have hc : Lv (j+1) ((Y - 1) * (X - 1) - (X - 1) * (Y - 1)) := by
        refine Lv_sub ?_ (Lv_mul ih (hlv1 b))
        rw [add_comm]
        exact Lv_mul (hlv1 b) ih
      exact Lv_mul (p := j+1) (q := 0) hc (hlv _)
  have hfin := key (m+1) (by omega)
  have h1 : (f (a ((-2)^(m+1-1))) : Matrix (Fin m) (Fin m) ℤ) = 1 := by
    rw [← sub_eq_zero]
    ext i l
    exact hfin i l (by omega)
  have h2 : f (a ((-2)^(m+1-1))) = f 1 := by
    rw [map_one]
    exact Units.ext h1
  have h3 := congrArg (fun g : GG => (g.1 : Matrix (Fin 4) (Fin 4) ℤ) 0 1) (hf h2)
  have h4 : ((-2:ℤ))^(m+1-1) = 0 := by
    simpa [a, U, Mk] using h3
  exact pow_ne_zero _ (by norm_num) h4
end OMAAux_S_mo_237252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237252.main) := by exact @OMAAux_S_mo_237252.main_aux
