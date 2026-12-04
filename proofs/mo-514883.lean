import OMAStatements.S_mo_514883
import Mathlib

namespace OMA.MO514883

open FreeGroup

abbrev F3 := FreeGroup (Fin 3)
abbrev V := Fin 3 → ZMod 2

def e (i : Fin 3) : V := Pi.single i 1

lemma vadd_self (x : V) : x + x = 0 := by
  funext j
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x j = a
  revert a
  decide

lemma vadd_eq_zero_iff (a b : V) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· + b) h
    simpa [add_assoc, vadd_self] using this
  · rintro rfl; exact vadd_self a

def sF (i : Fin 3) (p : V × ℤ) : V × ℤ :=
  (p.1 + e i, p.2 + if i = 1 ∧ p.1 = e 1 then 1 else 0)

def sI (i : Fin 3) (p : V × ℤ) : V × ℤ :=
  (p.1 + e i, p.2 - if i = 1 ∧ p.1 = 0 then 1 else 0)

lemma e1_iff (a : V) : a + e 1 = e 1 ↔ a = 0 := by
  constructor
  · intro h
    have := congrArg (· + e 1) h
    simpa [add_assoc, vadd_self] using this
  · rintro rfl; simp

def step (i : Fin 3) : Equiv.Perm (V × ℤ) where
  toFun := sF i
  invFun := sI i
  left_inv := by
    rintro ⟨g, t⟩
    simp only [sF, sI, add_assoc, vadd_self, add_zero, Prod.mk.injEq, true_and]
    by_cases hi : i = 1
    · subst hi
      have := vadd_eq_zero_iff g (e 1)
      by_cases hg : g = e 1 <;> simp_all
    · simp [hi]
  right_inv := by
    rintro ⟨g, t⟩
    simp only [sF, sI, add_assoc, vadd_self, add_zero, Prod.mk.injEq, true_and]
    by_cases hi : i = 1
    · subst hi
      have := e1_iff g
      by_cases hg : g = 0 <;> simp_all
    · simp [hi]

def ρ : F3 →* Equiv.Perm (V × ℤ) := FreeGroup.lift step

def π : F3 →* Multiplicative V := FreeGroup.lift (fun i => Multiplicative.ofAdd (e i))

lemma ρ_of (i : Fin 3) (p : V × ℤ) : ρ (of i) p = sF i p := by
  simp [ρ, step]

lemma ρ_of_inv (i : Fin 3) (p : V × ℤ) : ρ (of i)⁻¹ p = sI i p := by
  rw [_root_.map_inv, Equiv.Perm.inv_def]
  simp [ρ, step]

lemma cocycle (w : F3) :
    ∃ c : V → ℤ, ∀ g t, ρ w (g, t) = (g + Multiplicative.toAdd (π w), t + c g) := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, fun g t => by simp⟩
  | of x =>
    refine ⟨fun g => if x = 1 ∧ g = e 1 then 1 else 0, fun g t => ?_⟩
    rw [ρ_of]
    simp [sF, π]
  | inv_of x ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun g => - c (g + - Multiplicative.toAdd (π (of x))), fun g t => ?_⟩
    rw [_root_.map_inv, Equiv.Perm.inv_eq_iff_eq, hc]
    simp only [_root_.map_inv, toAdd_inv, Prod.mk.injEq]
    constructor
    · abel
    · ring
  | mul x y ihx ihy =>
    obtain ⟨c1, h1⟩ := ihx
    obtain ⟨c2, h2⟩ := ihy
    refine ⟨fun g => c2 g + c1 (g + Multiplicative.toAdd (π y)), fun g t => ?_⟩
    rw [_root_.map_mul, Equiv.Perm.mul_apply, h2, h1, _root_.map_mul, toAdd_mul]
    simp only [Prod.mk.injEq]
    constructor
    · abel
    · ring

lemma ker_act (w : F3) (hw : π w = 1) (t : ℤ) : ρ w (0, t) = (0, t + (ρ w (0, 0)).2) := by
  obtain ⟨c, hc⟩ := cocycle w
  rw [hc, hc]
  simp [hw]

def N : Subgroup F3 := π.ker

def hN : N →* Multiplicative ℤ where
  toFun n := Multiplicative.ofAdd ((ρ (n : F3)) (0, 0)).2
  map_one' := by simp
  map_mul' := by
    intro a b
    have ha : π (a : F3) = 1 := a.2
    have hb : π (b : F3) = 1 := b.2
    simp only [Subgroup.coe_mul, _root_.map_mul, Equiv.Perm.mul_apply]
    have h1 : ρ (b : F3) (0, 0) = (0, (ρ (b : F3) (0, 0)).2) := by
      simpa using ker_act (b : F3) hb 0
    rw [h1, ker_act (a : F3) ha]
    rw [← ofAdd_add]
    congr 1
    ring

lemma pi_comp (θ : F3 →* F3) : ∃ L : Multiplicative V →* Multiplicative V, π.comp θ = L.comp π := by
  let Ladd : V →+ V :=
    { toFun := fun v => ∑ i, v i • Multiplicative.toAdd (π (θ (of i)))
      map_zero' := by simp
      map_add' := by
        intro u v
        simp [add_smul, Finset.sum_add_distrib] }
  refine ⟨AddMonoidHom.toMultiplicative Ladd, FreeGroup.ext_hom _ _ (fun a => ?_)⟩
  simp [π, Ladd, e, Pi.single_apply]

lemma pi_mem (θ : F3 →* F3) (w : F3) (hw : π w = 1) : π (θ w) = 1 := by
  obtain ⟨L, hL⟩ := pi_comp θ
  have := congrArg (fun f => f w) hL
  simp only [MonoidHom.comp_apply] at this
  rw [this, hw, _root_.map_one]

lemma N_char : N.Characteristic := by
  rw [Subgroup.characteristic_iff_comap_le]
  intro ϕ x hx
  have hx' : π (ϕ x) = 1 := hx
  have := pi_mem ϕ.symm.toMonoidHom (ϕ x) hx'
  show π x = 1
  simpa using this

instance N_fin : N.FiniteIndex := by
  unfold N
  infer_instance

def φf : F3 →* F3 := FreeGroup.lift (fun i => if i = 0 then of 1 * of 0 * (of 1)⁻¹ else of i)
def φg : F3 →* F3 := FreeGroup.lift (fun i => if i = 0 then (of 1)⁻¹ * of 0 * of 1 else of i)

def φ : F3 ≃* F3 := MonoidHom.toMulEquiv φf φg
  (FreeGroup.ext_hom _ _ (fun a => by fin_cases a <;> simp [φf, φg] <;> group))
  (FreeGroup.ext_hom _ _ (fun a => by fin_cases a <;> simp [φf, φg] <;> group))

lemma φ_of0 : φ (of 0) = of 1 * of 0 * (of 1)⁻¹ := by simp [φ, φf]
lemma φ_of1 : φ (of 1) = of 1 := by simp [φ, φf]
lemma φ_of2 : φ (of 2) = of 2 := by simp [φ, φf]

def y : F3 := of 0 * of 2 * (of 0)⁻¹ * (of 2)⁻¹

lemma y_mem : y ∈ N := by
  show π y = 1
  simp [y, π]

lemma φ_iter (m : ℕ) : (⇑φ)^[m] y =
    of 1 ^ m * of 0 * (of 1 ^ m)⁻¹ * of 2 * (of 1 ^ m * (of 0)⁻¹ * (of 1 ^ m)⁻¹) * (of 2)⁻¹ := by
  induction m with
  | zero => simp [y]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [_root_.map_mul, _root_.map_inv, _root_.map_pow, φ_of0, φ_of1, φ_of2]
    group

lemma powA (m : ℕ) (g : V) (t : ℤ) (hg : g 0 ≠ 0 ∨ g 2 ≠ 0) :
    ρ (of 1 ^ m) (g, t) = (g + m • e 1, t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', _root_.map_mul, Equiv.Perm.mul_apply, ih, ρ_of]
    have hne : g + m • e 1 ≠ e 1 := by
      intro h
      rcases hg with hg | hg
      · apply hg; have := congrFun h 0; simpa [e] using this
      · apply hg; have := congrFun h 2; simpa [e] using this
    simp only [sF]
    rw [if_neg (by rintro ⟨-, h⟩; exact hne h)]
    simp only [add_zero, Prod.mk.injEq, and_true]
    rw [succ_nsmul, add_assoc]

lemma powA_inv (m : ℕ) (g : V) (t : ℤ) (hg : g 0 ≠ 0 ∨ g 2 ≠ 0) :
    ρ (of 1 ^ m)⁻¹ (g, t) = (g + m • e 1, t) := by
  rw [_root_.map_inv, Equiv.Perm.inv_eq_iff_eq, powA m _ _ ?_]
  · simp [add_assoc, vadd_self]
  · rcases hg with hg | hg
    · left; simpa [e] using hg
    · right; simpa [e] using hg

lemma nsmul_e1_eq_iff (n : ℕ) : n • e 1 = e 1 ↔ n % 2 = 1 := by
  have key : ∀ k : ℕ, k • e 1 = ((k : ZMod 2)) • e 1 := by
    intro k; rw [Nat.cast_smul_eq_nsmul]
  rw [key, ← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h]
    simp only [Nat.cast_zero, zero_smul, zero_ne_one, iff_false]
    intro h0
    have := congrFun h0 1
    simp [e] at this
  · rw [h]; simp

lemma powB (m j : ℕ) (t : ℤ) : ρ (of 1 ^ m) (j • e 1, t) =
    ((j + m) • e 1, t + (((j + m) / 2 : ℕ) : ℤ) - ((j / 2 : ℕ) : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', _root_.map_mul, Equiv.Perm.mul_apply, ih, ρ_of]
    simp only [sF, true_and, nsmul_e1_eq_iff, Prod.mk.injEq]
    constructor
    · rw [← succ_nsmul]; rfl
    · split_ifs with h <;> omega

lemma red1 (a b c : V) : a + b + c + b + a = c := by
  have : a + b + c + b + a = c + (a + a) + (b + b) := by abel
  rw [this, vadd_self, vadd_self]; simp

lemma red2 (a b : V) : a + b + a = b := by
  have : a + b + a = b + (a + a) := by abel
  rw [this, vadd_self]; simp

lemma value (m : ℕ) : (ρ ((⇑φ)^[m] y) (0, 0)).2 =
    (((m + m) / 2 : ℕ) : ℤ) - ((m / 2 : ℕ) : ℤ) := by
  rw [φ_iter]
  simp only [_root_.map_mul, Equiv.Perm.mul_apply]
  have s1 : ρ (of 2)⁻¹ (0, 0) = (e 2, 0) := by rw [ρ_of_inv]; simp [sI]
  have s2 : ρ (of 1 ^ m)⁻¹ (e 2, 0) = (e 2 + m • e 1, 0) :=
    powA_inv m _ _ (by right; simp [e])
  have s3 : ρ (of 0)⁻¹ (e 2 + m • e 1, 0) = (e 2 + m • e 1 + e 0, 0) := by
    rw [ρ_of_inv]; simp [sI]
  have s4 : ρ (of 1 ^ m) (e 2 + m • e 1 + e 0, 0) = (e 2 + m • e 1 + e 0 + m • e 1, 0) :=
    powA m _ _ (by left; simp [e])
  have s5 : ρ (of 2) (e 2 + m • e 1 + e 0 + m • e 1, 0) = (e 0, 0) := by
    rw [ρ_of]; simp [sF, red1]
  have s6 : ρ (of 1 ^ m)⁻¹ (e 0, 0) = (e 0 + m • e 1, 0) :=
    powA_inv m _ _ (by left; simp [e])
  have s7 : ρ (of 0) (e 0 + m • e 1, 0) = (m • e 1, 0) := by
    rw [ρ_of]; simp [sF, red2]
  have s8 : ρ (of 1 ^ m) (m • e 1, 0) =
      ((m + m) • e 1, (((m + m) / 2 : ℕ) : ℤ) - ((m / 2 : ℕ) : ℤ)) := by
    simpa using powB m m 0
  rw [s1, s2, s3, s4, s5, s6, s7, s8]

end OMA.MO514883

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514883.main) := by
  open OMA.MO514883 in
  intro H
  have hmem : ∀ x : N, φ.toMonoidHom (x : F3) ∈ N := fun x => pi_mem φ.toMonoidHom x x.2
  let ψ : N →* N :=
    { toFun := fun x => ⟨φ x, hmem x⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp }
  have hψ : ∀ x : N, (ψ x : F3) = φ x := fun x => rfl
  have hab : (⇑(Abelianization.map φ.toMonoidHom))^[1] = id := by
    have : Abelianization.map φ.toMonoidHom = MonoidHom.id _ := by
      apply Abelianization.hom_ext
      apply FreeGroup.ext_hom
      intro a
      fin_cases a <;> simp [φ_of0, φ_of1, φ_of2]
    rw [this]; rfl
  obtain ⟨m, hm, hit⟩ := H 3 φ N N_char N_fin ψ hψ 1 one_pos hab
  have h1 : ∀ k (z : N), (⇑(Abelianization.map ψ))^[k] (Abelianization.of z) =
      Abelianization.of (ψ^[k] z) := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Abelianization.map_of]
  have h2 : ∀ k (z : N), ((ψ^[k] z : N) : F3) = (⇑φ)^[k] (z : F3) := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hψ, ih]
  have h3 := congrArg (Abelianization.lift hN) (congrFun hit (Abelianization.of ⟨y, y_mem⟩))
  rw [h1, id, Abelianization.lift_apply_of, Abelianization.lift_apply_of] at h3
  have h4 : (ρ ((⇑φ)^[m] y) (0, 0)).2 = (ρ y (0, 0)).2 := by
    have := congrArg Multiplicative.toAdd h3
    simp only [hN, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at this
    rw [h2] at this
    exact this
  have h6 := value 0
  simp only [Function.iterate_zero, id] at h6
  rw [value m, h6] at h4
  omega
