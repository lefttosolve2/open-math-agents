import OMAStatements.S_mo_356122
import Mathlib
namespace OMA.S_mo_356122

def UEquiv (p : ℕ) : U 2 p ≃* Multiplicative (ZMod p) where
  toFun M := Multiplicative.ofAdd (M.1 0 1)
  invFun a := ⟨!![1, Multiplicative.toAdd a; 0, 1], by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def]⟩
  left_inv M := by
    have h00 := M.2 0 0 le_rfl
    have h10 := M.2 1 0 (by decide)
    have h11 := M.2 1 1 le_rfl
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all
  right_inv a := by simp
  map_mul' M N := by
    have h00 := M.2 0 0 le_rfl
    have h10 := N.2 1 0 (by decide)
    have h11 := N.2 1 1 le_rfl
    have h00' := N.2 0 0 le_rfl
    show Multiplicative.ofAdd ((M.1 * N.1) 0 1) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp_all [add_comm]
    try rfl

abbrev G3 := Multiplicative (ZMod 3)
def aG : G3 := Multiplicative.ofAdd 1

theorem key3 : ∀ x : G3, x = 1 ∨ x = aG ∨ x = aG * aG := by decide
theorem hne : aG * aG ≠ aG := by decide
theorem hfour : aG * aG * (aG * aG) = aG := by decide
theorem hne' : aG⁻¹ ≠ aG := by decide
theorem hone : aG ≠ 1 := by decide
theorem hh : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
theorem hh2 : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by decide

theorem ext3 (f g : MulAut G3) (h : f aG = g aG) : f = g := by
  ext x
  rcases key3 x with rfl | rfl | rfl
  · rw [map_one f, map_one g]
  · exact h
  · rw [map_mul f, map_mul g, h]

theorem val3 (f : MulAut G3) : f aG = aG ∨ f aG = aG * aG := by
  rcases key3 (f aG) with h | h | h
  · exfalso
    have h2 : f aG = f 1 := by rw [h, map_one f]
    exact hone (f.injective h2)
  · exact Or.inl h
  · exact Or.inr h

def Phi : MulAut G3 →* Multiplicative (ZMod 2) where
  toFun f := if f aG = aG then 1 else Multiplicative.ofAdd 1
  map_one' := by
    show (if (1 : MulAut G3) aG = aG then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = 1
    exact if_pos rfl
  map_mul' f g := by
    show (if (f * g) aG = aG then 1 else Multiplicative.ofAdd (1 : ZMod 2)) =
      (if f aG = aG then 1 else Multiplicative.ofAdd (1 : ZMod 2)) *
      (if g aG = aG then 1 else Multiplicative.ofAdd (1 : ZMod 2))
    have e : (f * g) aG = f (g aG) := rfl
    rcases val3 f with h | h <;> rcases val3 g with h' | h'
    · have h3 : (f * g) aG = aG := by rw [e, h', h]
      rw [if_pos h3, if_pos h, if_pos h']; try simp
    · have h3 : (f * g) aG = aG * aG := by rw [e, h', map_mul f, h]
      rw [if_neg (by rw [h3]; exact hne), if_pos h, if_neg (by rw [h']; exact hne)]; try simp
    · have h3 : (f * g) aG = aG * aG := by rw [e, h', h]
      rw [if_neg (by rw [h3]; exact hne), if_neg (by rw [h]; exact hne), if_pos h']; try simp
    · have h3 : (f * g) aG = aG := by rw [e, h', map_mul f, h]; exact hfour
      rw [if_pos h3, if_neg (by rw [h]; exact hne), if_neg (by rw [h']; exact hne), hh]

theorem Phi_bij : Function.Bijective Phi := by
  constructor
  · intro f g hfg
    apply ext3
    have hf : Phi f = if f aG = aG then 1 else Multiplicative.ofAdd 1 := rfl
    have hg : Phi g = if g aG = aG then 1 else Multiplicative.ofAdd 1 := rfl
    rcases val3 f with h | h <;> rcases val3 g with h' | h'
    · rw [h, h']
    · exfalso
      rw [hf, hg, if_pos h, if_neg (by rw [h']; exact hne)] at hfg
      exact hh2 hfg
    · exfalso
      rw [hf, hg, if_neg (by rw [h]; exact hne), if_pos h'] at hfg
      exact hh2 hfg.symm
    · rw [h, h']
  · intro y
    have hy : y = 1 ∨ y = Multiplicative.ofAdd 1 := by revert y; decide
    rcases hy with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨MulEquiv.inv G3, ?_⟩
      show (if (MulEquiv.inv G3) aG = aG then 1 else Multiplicative.ofAdd (1 : ZMod 2)) = _
      exact if_neg (show (MulEquiv.inv G3) aG ≠ aG from hne')

theorem part1 : ∃ (G : Type) (_ : Group G), Nonempty (MulAut G ≃* U 2 2) :=
  ⟨G3, inferInstance, ⟨(MulEquiv.ofBijective Phi Phi_bij).trans (UEquiv 2).symm⟩⟩

theorem key (V : Type) [AddCommGroup V] [Module (ZMod 2) V] (x w : V) (hx : x ≠ 0)
    (hw : w ≠ 0) (hxw : x ≠ w) :
    ∃ τ : V ≃ₗ[ZMod 2] V, (∀ v, τ (τ v) = v) ∧ τ x ≠ x := by
  have h2 : ∀ v : V, v + v = 0 := by
    intro v
    rw [← two_smul (ZMod 2) v]
    have : (2 : ZMod 2) = 0 := by decide
    rw [this, zero_smul]
  have hz : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  have hss : ∀ s : ZMod 2, s + s = 0 := by decide
  have hker : LinearMap.ker (LinearMap.toSpanSingleton (ZMod 2) V x) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro s hs
    rcases hz s with h | h
    · exact h
    · exfalso
      apply hx
      have : s • x = 0 := hs
      rw [h, one_smul] at this
      exact this
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  have hφx : φ x = 1 := by
    have := LinearMap.congr_fun hφ 1
    simpa using this
  have hy : ∃ y : V, y ≠ 0 ∧ φ y = 0 := by
    by_cases hwφ : φ w = 0
    · exact ⟨w, hw, hwφ⟩
    · refine ⟨w + x, ?_, ?_⟩
      · intro h
        apply hxw
        have : w = x := by
          have h3 : w + x + x = 0 + x := by rw [h]
          rw [add_assoc, h2, add_zero, zero_add] at h3
          exact h3
        exact this.symm
      · rw [map_add, hφx]
        rcases hz (φ w) with h | h
        · exact absurd h hwφ
        · rw [h]; decide
  obtain ⟨y, hy0, hφy⟩ := hy
  let T : V →ₗ[ZMod 2] V := LinearMap.id + LinearMap.smulRight φ y
  have hT : Function.Involutive T := by
    intro v
    show (v + φ v • y) + φ (v + φ v • y) • y = v
    rw [map_add, map_smul, hφy, smul_zero, add_zero, add_assoc, ← add_smul, hss, zero_smul,
      add_zero]
  refine ⟨LinearEquiv.ofInvolutive T hT, fun v => hT v, ?_⟩
  show x + φ x • y ≠ x
  rw [hφx, one_smul]
  intro h
  apply hy0
  simpa using h

theorem part2 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (G : Type) [Group G]
    (e : MulAut G ≃* Multiplicative (ZMod p)) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod p) ≃ ZMod p)]
    exact Nat.card_zmod p
  haveI hcyc : IsCyclic (Multiplicative (ZMod p)) := isCyclic_of_prime_card hcard
  haveI hc : IsCyclic (MulAut G) := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  have comm : ∀ a b : G, a * b = b * a := by
    refine commutative_of_cyclic_center_quotient (MulAut.conj : G →* MulAut G) ?_
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro g
    have h := congrArg (fun φ : MulAut G => φ g) (MonoidHom.mem_ker.1 hx)
    have h2 : x * g * x⁻¹ = g := by simpa using h
    calc g * x = x * g * x⁻¹ * x := by rw [h2]
      _ = x * g := by group
  have hinv : ∀ τ : MulAut G, τ * τ = 1 → τ = 1 := by
    intro τ h
    have h1 : orderOf (e τ) ∣ 2 :=
      orderOf_dvd_of_pow_eq_one (by rw [pow_two, ← map_mul, h, map_one])
    have h2 : orderOf (e τ) ∣ p := by
      have := orderOf_dvd_natCard (e τ)
      rwa [hcard] at this
    have h3 : orderOf (e τ) = 1 := by
      have h4 := Nat.dvd_gcd h1 h2
      have hg : Nat.gcd 2 p = 1 :=
        Nat.Coprime.gcd_eq_one ((Nat.coprime_primes Nat.prime_two hp).2 (fun h => hp2 h.symm))
      rw [hg] at h4
      exact Nat.dvd_one.1 h4
    have h5 := orderOf_eq_one_iff.1 h3
    exact e.injective (by rw [h5, map_one])
  let σ : MulAut G :=
    { toFun := fun x => x⁻¹, invFun := fun x => x⁻¹, left_inv := inv_inv, right_inv := inv_inv,
      map_mul' := fun x y => by
        show (x * y)⁻¹ = x⁻¹ * y⁻¹
        rw [mul_inv_rev, comm] }
  have hσ : σ = 1 := hinv σ (by
    ext x
    show (x⁻¹)⁻¹ = x
    exact inv_inv x)
  have hx : ∀ x : G, x⁻¹ = x := fun x => congrArg (fun f : MulAut G => f x) hσ
  letI : CommGroup G := { ‹Group G› with mul_comm := comm }
  letI : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (n := 2) (by
    intro v
    rw [two_nsmul]
    have := mul_eq_one_iff_eq_inv.2 (hx (Additive.toMul v)).symm
    exact congrArg Additive.ofMul this)
  have hα : e.symm (Multiplicative.ofAdd 1) ≠ 1 := by
    intro h
    have := e.symm.injective (h.trans (map_one e.symm).symm)
    have h1 : (1 : ZMod p) = 0 := this
    exact one_ne_zero h1
  obtain ⟨x, hxα⟩ : ∃ x, e.symm (Multiplicative.ofAdd 1) x ≠ x := by
    by_contra hcon
    push_neg at hcon
    exact hα (MulEquiv.ext hcon)
  set α := e.symm (Multiplicative.ofAdd 1) with hαdef
  have hx1 : x ≠ 1 := by
    intro h
    apply hxα
    rw [h, map_one]
  have hαx1 : α x ≠ 1 := by
    intro h
    apply hx1
    apply α.injective
    rw [h, map_one]
  obtain ⟨τ, hτ, hτx⟩ := key (Additive G) (Additive.ofMul x) (Additive.ofMul (α x))
    (fun h => hx1 h) (fun h => hαx1 h) (fun h => hxα (h.symm))
  let σ' : MulAut G :=
    { toFun := fun g => Additive.toMul (τ (Additive.ofMul g))
      invFun := fun g => Additive.toMul (τ (Additive.ofMul g))
      left_inv := fun g => by
        show Additive.toMul (τ (τ (Additive.ofMul g))) = g
        rw [hτ]; try rfl
      right_inv := fun g => by
        show Additive.toMul (τ (τ (Additive.ofMul g))) = g
        rw [hτ]; try rfl
      map_mul' := fun a b => by
        show Additive.toMul (τ (Additive.ofMul (a * b))) =
          Additive.toMul (τ (Additive.ofMul a)) * Additive.toMul (τ (Additive.ofMul b))
        rw [show Additive.ofMul (a * b) = Additive.ofMul a + Additive.ofMul b from rfl, map_add]
        try rfl }
  have h1 : σ' = 1 := hinv σ' (by
    ext g
    exact hτ _)
  have h2 := congrArg (fun f : MulAut G => f x) h1
  exact hτx h2

end OMA.S_mo_356122

open OMA.S_mo_356122 in
theorem OMA.solution : type_of% @OMA.S_mo_356122.main := by
  refine ⟨part1, ?_⟩
  rintro p hp hp2 ⟨G, hG, ⟨e⟩⟩
  exact @part2 p hp hp2 G hG (e.trans (UEquiv p))

