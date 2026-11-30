import OMAStatements.S_mo_303066
import Mathlib

open scoped TensorProduct

namespace OMA.S_mo_303066

private structure F20 where
  a : ZMod 5
  b : (ZMod 5)ˣ
  deriving DecidableEq

private instance : Fintype F20 :=
  Fintype.ofEquiv (ZMod 5 × (ZMod 5)ˣ)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.a, g.b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private instance : Group F20 where
  mul g h := ⟨g.a + (g.b : ZMod 5) * h.a, g.b * h.b⟩
  one := ⟨0, 1⟩
  inv g := ⟨-((g.b⁻¹ : (ZMod 5)ˣ) : ZMod 5) * g.a, g.b⁻¹⟩
  mul_assoc g h k := by
    rcases g with ⟨a, b⟩
    rcases h with ⟨c, d⟩
    rcases k with ⟨e, f⟩
    change F20.mk (a + (b : ZMod 5) * c + ((b * d : (ZMod 5)ˣ) : ZMod 5) * e) (b * d * f) =
      F20.mk (a + (b : ZMod 5) * (c + (d : ZMod 5) * e)) (b * (d * f))
    simp only [F20.mk.injEq, Units.val_mul]
    exact ⟨by ring, mul_assoc b d f⟩
  one_mul g := by
    rcases g with ⟨a, b⟩
    change F20.mk (0 + ((1 : (ZMod 5)ˣ) : ZMod 5) * a) (1 * b) = F20.mk a b
    simp
  mul_one g := by
    rcases g with ⟨a, b⟩
    change F20.mk (a + (b : ZMod 5) * 0) (b * 1) = F20.mk a b
    simp
  inv_mul_cancel g := by
    rcases g with ⟨a, b⟩
    change F20.mk (-((b⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a + ((b⁻¹ : (ZMod 5)ˣ) : ZMod 5) * a) (b⁻¹ * b) =
      F20.mk 0 1
    simp

private def D10 : Subgroup F20 where
  carrier := {g | g.b = 1 ∨ g.b = -1}
  one_mem' := Or.inl rfl
  mul_mem' {x y} hx hy := by
    change x.b * y.b = 1 ∨ x.b * y.b = -1
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]
  inv_mem' {x} hx := by
    change x.b⁻¹ = 1 ∨ x.b⁻¹ = -1
    rcases hx with hx | hx <;> simp [hx]

private noncomputable def ζ5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma ζ5_pow5 : ζ5 ^ 5 = 1 := by
  rw [ζ5, ← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma ζ5_pow_mod (n : ℕ) : ζ5 ^ (n % 5) = ζ5 ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, ζ5_pow5, one_pow, one_mul]

private noncomputable def χ5 (a : ZMod 5) : ℂ := ζ5 ^ a.val

private lemma χ5_zero : χ5 0 = 1 := by simp [χ5]

private lemma χ5_add (a b : ZMod 5) : χ5 (a + b) = χ5 a * χ5 b := by
  unfold χ5
  rw [ZMod.val_add, ζ5_pow_mod, pow_add]

private lemma χ5_ne_one {a : ZMod 5} (ha : a ≠ 0) : χ5 a ≠ 1 := by
  intro h1
  unfold χ5 at h1
  have hexp : ζ5 ^ a.val = Complex.exp (((a.val : ℤ) : ℂ) / 5 * (2 * Real.pi * Complex.I)) := by
    rw [ζ5, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hexp, Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨m, hm⟩
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : ((a.val : ℤ) : ℂ) / 5 = (m : ℂ) := mul_right_cancel₀ h2pi hm
  have hmul : ((a.val : ℤ) : ℂ) = ((m * 5 : ℤ) : ℂ) := by
    have h' : ((a.val : ℤ) : ℂ) = (m : ℂ) * 5 := (div_eq_iff (by norm_num)).mp hdiv
    simpa [Int.cast_mul] using h'
  have hint : (a.val : ℤ) = m * 5 := Int.cast_inj.mp hmul
  have ha_lt : a.val < 5 := ZMod.val_lt a
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha (ZMod.val_injective 5 (by simpa using h0)))
  omega

private lemma sum_χ5_mul (c : ZMod 5) :
    (∑ a : ZMod 5, χ5 (a * c)) = if c = 0 then 5 else 0 := by
  split_ifs with hc
  · subst hc; simp [χ5_zero]
  · have hshift : ∑ a : ZMod 5, χ5 (a * c) = χ5 c * ∑ a : ZMod 5, χ5 (a * c) := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ fun a => ?_).symm
      change χ5 c * χ5 (a * c) = χ5 ((a + 1) * c)
      rw [add_mul, one_mul, χ5_add, mul_comm]
    have hne : χ5 c ≠ 1 := χ5_ne_one hc
    have h0 : (1 - χ5 c) * ∑ a : ZMod 5, χ5 (a * c) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

private def u2f : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
private def u2t : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩

private lemma units_zmod5_cases (u : (ZMod 5)ˣ) :
    u = 1 ∨ u = u2f ∨ u = -1 ∨ u = u2t := by
  fin_cases u <;> decide

private def χ4 : (ZMod 5)ˣ →* ℂ where
  toFun u :=
    if u = 1 then 1
    else if u = u2f then Complex.I
    else if u = -1 then -1
    else -Complex.I
  map_one' := by simp
  map_mul' x y := by
    have h12 : (1 : (ZMod 5)ˣ) ≠ u2f := by decide
    have h1m : (1 : (ZMod 5)ˣ) ≠ -1 := by decide
    have h13 : (1 : (ZMod 5)ˣ) ≠ u2t := by decide
    have h2m : u2f ≠ -1 := by decide
    have h23 : u2f ≠ u2t := by decide
    have hm3 : (-1 : (ZMod 5)ˣ) ≠ u2t := by decide
    have hm22 : u2f * u2f = -1 := by decide
    have hm23 : u2f * u2t = 1 := by decide
    have hm32 : u2t * u2f = 1 := by decide
    have hm33 : u2t * u2t = -1 := by decide
    have hm2m : u2f * (-1) = u2t := by decide
    have hmm2 : (-1) * u2f = u2t := by decide
    have hm3m : u2t * (-1) = u2f := by decide
    have hmm3 : (-1) * u2t = u2f := by decide
    rcases units_zmod5_cases x with rfl | rfl | rfl | rfl <;>
      rcases units_zmod5_cases y with rfl | rfl | rfl | rfl <;>
      simp [h12, h1m, h13, h2m, h23, hm3, h12.symm, h1m.symm, h13.symm, h2m.symm, h23.symm, hm3.symm,
        hm22, hm23, hm32, hm33, hm2m, hmm2, hm3m, hmm3, Complex.I_sq]

private noncomputable def repρ : Representation ℂ F20 ((ZMod 5)ˣ → ℂ) where
  toFun g :=
    { toFun := fun f u => χ5 (g.a * (u : ZMod 5)) * f (g.b * u)
      map_add' := fun f₁ f₂ => by ext u; simp [mul_add]
      map_smul' := fun c f => by ext u; simp; ring }
  map_one' := by
    apply LinearMap.ext; intro f; ext u
    change χ5 ((0 : ZMod 5) * (u : ZMod 5)) * f (1 * u) = f u
    simp [χ5_zero]
  map_mul' g h := by
    apply LinearMap.ext; intro f; ext u
    change χ5 ((g.a + (g.b : ZMod 5) * h.a) * (u : ZMod 5)) * f ((g.b * h.b) * u) =
      χ5 (g.a * (u : ZMod 5)) * (χ5 (h.a * ((g.b * u : (ZMod 5)ˣ) : ZMod 5)) * f (h.b * (g.b * u)))
    have h1 : (g.a + (g.b : ZMod 5) * h.a) * (u : ZMod 5) =
        g.a * (u : ZMod 5) + h.a * ((g.b * u : (ZMod 5)ˣ) : ZMod 5) := by
      simp only [Units.val_mul]; ring
    have h2 : (g.b * h.b) * u = h.b * (g.b * u) := by
      rw [mul_comm g.b h.b, mul_assoc]
    rw [h1, χ5_add, h2, mul_assoc]

private lemma repρ_single (g : F20) (u : (ZMod 5)ˣ) :
    repρ g (Pi.single u (1 : ℂ)) = χ5 (g.a * ((g.b⁻¹ * u : (ZMod 5)ˣ) : ZMod 5)) •
      Pi.single (g.b⁻¹ * u) (1 : ℂ) := by
  ext v
  change χ5 (g.a * (v : ZMod 5)) * (Pi.single u (1 : ℂ) : (ZMod 5)ˣ → ℂ) (g.b * v) =
    χ5 (g.a * ((g.b⁻¹ * u : (ZMod 5)ˣ) : ZMod 5)) * (Pi.single (g.b⁻¹ * u) (1 : ℂ) : (ZMod 5)ˣ → ℂ) v
  by_cases hv : v = g.b⁻¹ * u
  · subst hv
    have hgv : g.b * (g.b⁻¹ * u) = u := by simp
    rw [hgv, Pi.single_eq_same, Pi.single_eq_same]
  · have hgv : g.b * v ≠ u := by
      intro h; apply hv; rw [← h]; simp
    rw [Pi.single_eq_of_ne hgv, Pi.single_eq_of_ne hv, mul_zero, mul_zero]

private lemma irred_repρ : Representation.IsIrreducible repρ := by
  have : Nontrivial (Subrepresentation repρ) := ⟨⟨⊥, ⊤, by
    intro h
    have hmem : (Pi.single (1 : (ZMod 5)ˣ) (1 : ℂ) : (ZMod 5)ˣ → ℂ) ∈
        (⊥ : Subrepresentation repρ).toSubmodule := by
      rw [h]; trivial
    have h0 : (Pi.single (1 : (ZMod 5)ˣ) (1 : ℂ) : (ZMod 5)ˣ → ℂ) = 0 := hmem
    have := congr_fun h0 1
    simp at this⟩⟩
  refine ⟨fun W => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    have hne : ∃ f ∈ W.toSubmodule, f ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hW
      apply Subrepresentation.ext
      ext f
      exact ⟨fun hf => hall f hf, fun hf => by
        have hf0 : f = 0 := hf
        rw [hf0]; exact W.toSubmodule.zero_mem⟩
    rcases hne with ⟨f, hfW, hf0⟩
    have hex : ∃ u₀ : (ZMod 5)ˣ, f u₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hf0 (funext h)
    rcases hex with ⟨u₀, hfu₀⟩
    have hproj : (∑ a : ZMod 5, χ5 (-(a * (u₀ : ZMod 5))) • repρ ⟨a, 1⟩ f) ∈ W.toSubmodule :=
      W.toSubmodule.sum_mem fun a _ =>
        W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule ⟨a, 1⟩ hfW)
    have hproj_eq : (∑ a : ZMod 5, χ5 (-(a * (u₀ : ZMod 5))) • repρ ⟨a, 1⟩ f) =
        (5 * f u₀) • Pi.single u₀ (1 : ℂ) := by
      ext v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ a : ZMod 5,
          χ5 (-(a * (u₀ : ZMod 5))) * (repρ ⟨a, 1⟩ f v) =
          χ5 (a * ((v : ZMod 5) - (u₀ : ZMod 5))) * f v := by
        intro a
        change χ5 (-(a * (u₀ : ZMod 5))) * (χ5 (a * (v : ZMod 5)) * f (1 * v)) = _
        rw [one_mul, ← mul_assoc, ← χ5_add]
        congr 2; ring
      simp_rw [hterm, ← Finset.sum_mul, sum_χ5_mul]
      by_cases hv : v = u₀
      · subst hv; simp [mul_comm]
      · have hsub : (v : ZMod 5) - (u₀ : ZMod 5) ≠ 0 := by
          intro h
          apply hv
          exact Units.ext (sub_eq_zero.mp h)
        simp [hsub, Pi.single_eq_of_ne hv]
    rw [hproj_eq] at hproj
    have hsingle_u0 : Pi.single u₀ (1 : ℂ) ∈ W.toSubmodule := by
      have hnz : (5 * f u₀ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hfu₀
      have hsm := W.toSubmodule.smul_mem (5 * f u₀)⁻¹ hproj
      rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hsm
      exact hsm
    have hsingle_all : ∀ v : (ZMod 5)ˣ, Pi.single v (1 : ℂ) ∈ W.toSubmodule := by
      intro v
      have hmem := W.apply_mem_toSubmodule ⟨0, u₀ * v⁻¹⟩ hsingle_u0
      rw [repρ_single] at hmem
      simpa [χ5_zero] using hmem
    apply Subrepresentation.ext
    ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx : x = ∑ v : (ZMod 5)ˣ, x v • Pi.single v (1 : ℂ) := by
      ext u
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact W.toSubmodule.sum_mem fun v _ => W.toSubmodule.smul_mem _ (hsingle_all v)

private def u1 (t : Bool) : (ZMod 5)ˣ := if t then -1 else 1
private def u2 (t : Bool) : (ZMod 5)ˣ := if t then u2t else u2f

private lemma u1_mul (b : (ZMod 5)ˣ) (hb : b = 1 ∨ b = -1) (t : Bool) :
    b * u1 t = u1 (if b = 1 then t else !t) := by
  rcases hb with rfl | rfl <;> cases t <;> decide

private lemma u2_mul (b : (ZMod 5)ˣ) (hb : b = 1 ∨ b = -1) (t : Bool) :
    b * u2 t = u2 (if b = 1 then t else !t) := by
  rcases hb with rfl | rfl <;> cases t <;> decide

private noncomputable def repρ1' : Representation ℂ D10 (Bool → ℂ) where
  toFun g :=
    { toFun := fun f t => χ5 (g.1.a * (u1 t : ZMod 5)) * f (if g.1.b = 1 then t else !t)
      map_add' := fun f₁ f₂ => by ext t; simp [mul_add]
      map_smul' := fun c f => by ext t; simp; ring }
  map_one' := by
    apply LinearMap.ext; intro f; ext t
    change χ5 ((0 : ZMod 5) * (u1 t : ZMod 5)) * f (if (1 : (ZMod 5)ˣ) = 1 then t else !t) = f t
    simp [χ5_zero]
  map_mul' g h := by
    apply LinearMap.ext; intro f; ext t
    change χ5 ((g.1.a + (g.1.b : ZMod 5) * h.1.a) * (u1 t : ZMod 5)) *
        f (if g.1.b * h.1.b = 1 then t else !t) =
      χ5 (g.1.a * (u1 t : ZMod 5)) *
        (χ5 (h.1.a * (u1 (if g.1.b = 1 then t else !t) : ZMod 5)) *
          f (if h.1.b = 1 then (if g.1.b = 1 then t else !t) else !(if g.1.b = 1 then t else !t)))
    have h1 : (g.1.a + (g.1.b : ZMod 5) * h.1.a) * (u1 t : ZMod 5) =
        g.1.a * (u1 t : ZMod 5) + h.1.a * (u1 (if g.1.b = 1 then t else !t) : ZMod 5) := by
      rw [← u1_mul g.1.b g.2 t, Units.val_mul]; ring
    have h2 : (if g.1.b * h.1.b = 1 then t else !t) =
        (if h.1.b = 1 then (if g.1.b = 1 then t else !t) else !(if g.1.b = 1 then t else !t)) := by
      rcases g.2 with hg | hg <;> rcases h.2 with hh | hh <;>
        rw [hg, hh] <;> cases t <;> decide
    rw [h1, χ5_add, h2, mul_assoc]

private noncomputable def repρ2' : Representation ℂ D10 (Bool → ℂ) where
  toFun g :=
    { toFun := fun f t => χ5 (g.1.a * (u2 t : ZMod 5)) * f (if g.1.b = 1 then t else !t)
      map_add' := fun f₁ f₂ => by ext t; simp [mul_add]
      map_smul' := fun c f => by ext t; simp; ring }
  map_one' := by
    apply LinearMap.ext; intro f; ext t
    change χ5 ((0 : ZMod 5) * (u2 t : ZMod 5)) * f (if (1 : (ZMod 5)ˣ) = 1 then t else !t) = f t
    simp [χ5_zero]
  map_mul' g h := by
    apply LinearMap.ext; intro f; ext t
    change χ5 ((g.1.a + (g.1.b : ZMod 5) * h.1.a) * (u2 t : ZMod 5)) *
        f (if g.1.b * h.1.b = 1 then t else !t) =
      χ5 (g.1.a * (u2 t : ZMod 5)) *
        (χ5 (h.1.a * (u2 (if g.1.b = 1 then t else !t) : ZMod 5)) *
          f (if h.1.b = 1 then (if g.1.b = 1 then t else !t) else !(if g.1.b = 1 then t else !t)))
    have h1 : (g.1.a + (g.1.b : ZMod 5) * h.1.a) * (u2 t : ZMod 5) =
        g.1.a * (u2 t : ZMod 5) + h.1.a * (u2 (if g.1.b = 1 then t else !t) : ZMod 5) := by
      rw [← u2_mul g.1.b g.2 t, Units.val_mul]; ring
    have h2 : (if g.1.b * h.1.b = 1 then t else !t) =
        (if h.1.b = 1 then (if g.1.b = 1 then t else !t) else !(if g.1.b = 1 then t else !t)) := by
      rcases g.2 with hg | hg <;> rcases h.2 with hh | hh <;>
        rw [hg, hh] <;> cases t <;> decide
    rw [h1, χ5_add, h2, mul_assoc]

private lemma irred_repρ1' : Representation.IsIrreducible repρ1' := by
  have : Nontrivial (Subrepresentation repρ1') := ⟨⟨⊥, ⊤, by
    intro h
    have h0 : (Pi.single false (1 : ℂ) : Bool → ℂ) = 0 := by
      have : (Pi.single false (1 : ℂ) : Bool → ℂ) ∈ (⊥ : Subrepresentation repρ1').toSubmodule := by
        rw [h]; trivial
      exact this
    have := congr_fun h0 false; simp at this⟩⟩
  refine ⟨fun W => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    have hne : ∃ f ∈ W.toSubmodule, f ≠ 0 := by
      by_contra hall; push Not at hall
      apply hW; apply Subrepresentation.ext; ext f
      exact ⟨fun hf => hall f hf, fun hf => by
        have hf0 : f = 0 := hf
        rw [hf0]; exact W.toSubmodule.zero_mem⟩
    rcases hne with ⟨f, hfW, hf0⟩
    have hex : ∃ t₀ : Bool, f t₀ ≠ 0 := by
      by_contra h; push Not at h; exact hf0 (funext h)
    rcases hex with ⟨t₀, hft₀⟩
    have hproj : (∑ a : ZMod 5, χ5 (-(a * (u1 t₀ : ZMod 5))) • repρ1' ⟨⟨a, 1⟩, Or.inl rfl⟩ f) ∈
        W.toSubmodule :=
      W.toSubmodule.sum_mem fun a _ =>
        W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule ⟨⟨a, 1⟩, Or.inl rfl⟩ hfW)
    have hproj_eq : (∑ a : ZMod 5, χ5 (-(a * (u1 t₀ : ZMod 5))) • repρ1' ⟨⟨a, 1⟩, Or.inl rfl⟩ f) =
        (5 * f t₀) • Pi.single t₀ (1 : ℂ) := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ a : ZMod 5,
          χ5 (-(a * (u1 t₀ : ZMod 5))) * (repρ1' ⟨⟨a, 1⟩, Or.inl rfl⟩ f t) =
          χ5 (a * ((u1 t : ZMod 5) - (u1 t₀ : ZMod 5))) * f t := by
        intro a
        change χ5 (-(a * (u1 t₀ : ZMod 5))) * (χ5 (a * (u1 t : ZMod 5)) * f (if (1 : (ZMod 5)ˣ) = 1 then t else !t)) = _
        simp only [↓reduceIte, ← mul_assoc, ← χ5_add]
        congr 2; ring
      simp_rw [hterm, ← Finset.sum_mul, sum_χ5_mul]
      by_cases ht : t = t₀
      · subst ht; simp [mul_comm]
      · have hsub : (u1 t : ZMod 5) - (u1 t₀ : ZMod 5) ≠ 0 := by
          cases t <;> cases t₀ <;> simp_all [u1] <;> decide
        simp [hsub, Pi.single_eq_of_ne ht]
    rw [hproj_eq] at hproj
    have hs0 : Pi.single t₀ (1 : ℂ) ∈ W.toSubmodule := by
      have hnz : (5 * f t₀ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hft₀
      have hsm := W.toSubmodule.smul_mem (5 * f t₀)⁻¹ hproj
      rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hsm
      exact hsm
    have hs1 : Pi.single (!t₀) (1 : ℂ) ∈ W.toSubmodule := by
      have hmem := W.apply_mem_toSubmodule ⟨⟨0, -1⟩, Or.inr rfl⟩ hs0
      have heq : repρ1' ⟨⟨0, -1⟩, Or.inr rfl⟩ (Pi.single t₀ (1 : ℂ)) = Pi.single (!t₀) (1 : ℂ) := by
        ext t
        change χ5 (0 * (u1 t : ZMod 5)) * (Pi.single t₀ (1 : ℂ) : Bool → ℂ) (if (-1 : (ZMod 5)ˣ) = 1 then t else !t) = _
        have hne1 : (-1 : (ZMod 5)ˣ) ≠ 1 := by decide
        simp only [zero_mul, χ5_zero, one_mul, hne1, ↓reduceIte]
        cases t <;> cases t₀ <;> simp
      rwa [heq] at hmem
    have hsall : ∀ t : Bool, Pi.single t (1 : ℂ) ∈ W.toSubmodule := by
      intro t
      by_cases ht : t = t₀
      · rwa [ht]
      · have : t = !t₀ := by cases t <;> cases t₀ <;> simp_all
        rwa [this]
    apply Subrepresentation.ext; ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx : x = ∑ t : Bool, x t • Pi.single t (1 : ℂ) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact W.toSubmodule.sum_mem fun t _ => W.toSubmodule.smul_mem _ (hsall t)

private lemma irred_repρ2' : Representation.IsIrreducible repρ2' := by
  have : Nontrivial (Subrepresentation repρ2') := ⟨⟨⊥, ⊤, by
    intro h
    have h0 : (Pi.single false (1 : ℂ) : Bool → ℂ) = 0 := by
      have : (Pi.single false (1 : ℂ) : Bool → ℂ) ∈ (⊥ : Subrepresentation repρ2').toSubmodule := by
        rw [h]; trivial
      exact this
    have := congr_fun h0 false; simp at this⟩⟩
  refine ⟨fun W => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    have hne : ∃ f ∈ W.toSubmodule, f ≠ 0 := by
      by_contra hall; push Not at hall
      apply hW; apply Subrepresentation.ext; ext f
      exact ⟨fun hf => hall f hf, fun hf => by
        have hf0 : f = 0 := hf
        rw [hf0]; exact W.toSubmodule.zero_mem⟩
    rcases hne with ⟨f, hfW, hf0⟩
    have hex : ∃ t₀ : Bool, f t₀ ≠ 0 := by
      by_contra h; push Not at h; exact hf0 (funext h)
    rcases hex with ⟨t₀, hft₀⟩
    have hproj : (∑ a : ZMod 5, χ5 (-(a * (u2 t₀ : ZMod 5))) • repρ2' ⟨⟨a, 1⟩, Or.inl rfl⟩ f) ∈
        W.toSubmodule :=
      W.toSubmodule.sum_mem fun a _ =>
        W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule ⟨⟨a, 1⟩, Or.inl rfl⟩ hfW)
    have hproj_eq : (∑ a : ZMod 5, χ5 (-(a * (u2 t₀ : ZMod 5))) • repρ2' ⟨⟨a, 1⟩, Or.inl rfl⟩ f) =
        (5 * f t₀) • Pi.single t₀ (1 : ℂ) := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ a : ZMod 5,
          χ5 (-(a * (u2 t₀ : ZMod 5))) * (repρ2' ⟨⟨a, 1⟩, Or.inl rfl⟩ f t) =
          χ5 (a * ((u2 t : ZMod 5) - (u2 t₀ : ZMod 5))) * f t := by
        intro a
        change χ5 (-(a * (u2 t₀ : ZMod 5))) * (χ5 (a * (u2 t : ZMod 5)) * f (if (1 : (ZMod 5)ˣ) = 1 then t else !t)) = _
        simp only [↓reduceIte, ← mul_assoc, ← χ5_add]
        congr 2; ring
      simp_rw [hterm, ← Finset.sum_mul, sum_χ5_mul]
      by_cases ht : t = t₀
      · subst ht; simp [mul_comm]
      · have hsub : (u2 t : ZMod 5) - (u2 t₀ : ZMod 5) ≠ 0 := by
          cases t <;> cases t₀ <;> simp_all [u2] <;> decide
        simp [hsub, Pi.single_eq_of_ne ht]
    rw [hproj_eq] at hproj
    have hs0 : Pi.single t₀ (1 : ℂ) ∈ W.toSubmodule := by
      have hnz : (5 * f t₀ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hft₀
      have hsm := W.toSubmodule.smul_mem (5 * f t₀)⁻¹ hproj
      rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hsm
      exact hsm
    have hs1 : Pi.single (!t₀) (1 : ℂ) ∈ W.toSubmodule := by
      have hmem := W.apply_mem_toSubmodule ⟨⟨0, -1⟩, Or.inr rfl⟩ hs0
      have heq : repρ2' ⟨⟨0, -1⟩, Or.inr rfl⟩ (Pi.single t₀ (1 : ℂ)) = Pi.single (!t₀) (1 : ℂ) := by
        ext t
        change χ5 (0 * (u2 t : ZMod 5)) * (Pi.single t₀ (1 : ℂ) : Bool → ℂ) (if (-1 : (ZMod 5)ˣ) = 1 then t else !t) = _
        have hne1 : (-1 : (ZMod 5)ˣ) ≠ 1 := by decide
        simp only [zero_mul, χ5_zero, one_mul, hne1, ↓reduceIte]
        cases t <;> cases t₀ <;> simp
      rwa [heq] at hmem
    have hsall : ∀ t : Bool, Pi.single t (1 : ℂ) ∈ W.toSubmodule := by
      intro t
      by_cases ht : t = t₀
      · rwa [ht]
      · have : t = !t₀ := by cases t <;> cases t₀ <;> simp_all
        rwa [this]
    apply Subrepresentation.ext; ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx : x = ∑ t : Bool, x t • Pi.single t (1 : ℂ) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact W.toSubmodule.sum_mem fun t _ => W.toSubmodule.smul_mem _ (hsall t)

private noncomputable def repσ : Representation ℂ F20 ℂ where
  toFun g := χ4 g.b • LinearMap.id
  map_one' := by
    apply LinearMap.ext; intro x
    change χ4 (1 : (ZMod 5)ˣ) • x = x
    simp
  map_mul' g h := by
    apply LinearMap.ext; intro x
    change χ4 (g.b * h.b) • x = χ4 g.b • (χ4 h.b • x)
    rw [map_mul, smul_smul]

private noncomputable def repσ' : Representation ℂ D10 ℂ := repσ.comp D10.subtype

private lemma irred_dim1 {G : Type} [Group G] (ρ : Representation ℂ G ℂ) :
    Representation.IsIrreducible ρ := by
  have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, by
    intro h
    have h1 : (1 : ℂ) ∈ (⊥ : Subrepresentation ρ).toSubmodule := by rw [h]; trivial
    have h10 : (1 : ℂ) = 0 := h1
    exact one_ne_zero h10⟩⟩
  refine ⟨fun W => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    have hne : ∃ c ∈ W.toSubmodule, c ≠ 0 := by
      by_contra hall; push Not at hall
      apply hW; apply Subrepresentation.ext; ext c
      exact ⟨fun hc => hall c hc, fun hc => by
        have hc0 : c = 0 := hc
        rw [hc0]; exact W.toSubmodule.zero_mem⟩
    rcases hne with ⟨c, hcW, hc0⟩
    apply Subrepresentation.ext; ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have := W.toSubmodule.smul_mem (x * c⁻¹) hcW
    simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc0] using this

private noncomputable def equivResρ :
    Representation.Equiv (repρ.comp D10.subtype) (repρ1'.prod repρ2') where
  toFun f := (fun t => f (u1 t), fun t => f (u2 t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p u :=
    if u = 1 then p.1 false
    else if u = -1 then p.1 true
    else if u = u2f then p.2 false
    else p.2 true
  left_inv f := by
    ext u
    rcases units_zmod5_cases u with rfl | rfl | rfl | rfl <;>
      simp [u1, u2, show (1 : (ZMod 5)ˣ) ≠ u2f by decide, show (-1 : (ZMod 5)ˣ) ≠ 1 by decide,
        show u2f ≠ 1 by decide, show u2f ≠ -1 by decide, show u2t ≠ 1 by decide,
        show u2t ≠ -1 by decide, show u2t ≠ u2f by decide]
  right_inv p := by
    ext t <;> cases t <;>
      simp [u1, u2, show (-1 : (ZMod 5)ˣ) ≠ 1 by decide, show u2f ≠ 1 by decide,
        show u2f ≠ -1 by decide, show u2t ≠ 1 by decide, show u2t ≠ -1 by decide,
        show u2t ≠ u2f by decide]
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Prod.ext <;> ext t
    · change χ5 (g.1.a * (u1 t : ZMod 5)) * f (g.1.b * u1 t) =
        χ5 (g.1.a * (u1 t : ZMod 5)) * f (u1 (if g.1.b = 1 then t else !t))
      rw [u1_mul g.1.b g.2 t]
    · change χ5 (g.1.a * (u2 t : ZMod 5)) * f (g.1.b * u2 t) =
        χ5 (g.1.a * (u2 t : ZMod 5)) * f (u2 (if g.1.b = 1 then t else !t))
      rw [u2_mul g.1.b g.2 t]

private def eU (u : (ZMod 5)ˣ) : (ZMod 5)ˣ → ℂ := Pi.single u 1

private noncomputable def w1 : ((ZMod 5)ˣ → ℂ) ⊗[ℂ] ((ZMod 5)ˣ → ℂ) :=
  eU (u1 false) ⊗ₜ[ℂ] eU (u1 true) - eU (u1 true) ⊗ₜ[ℂ] eU (u1 false)

private noncomputable def w2 : ((ZMod 5)ˣ → ℂ) ⊗[ℂ] ((ZMod 5)ˣ → ℂ) :=
  eU (u2 false) ⊗ₜ[ℂ] eU (u2 true) - eU (u2 true) ⊗ₜ[ℂ] eU (u2 false)

private noncomputable def v0 : ((ZMod 5)ˣ → ℂ) ⊗[ℂ] ((ZMod 5)ˣ → ℂ) :=
  w1 + Complex.I • w2

private lemma v0_mem_antisymm : v0 ∈ (antisymmSubrep repρ).toSubmodule := by
  rw [antisymmSubrep, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe]
  simp only [v0, w1, w2, map_add, map_sub, map_smul, TensorProduct.comm_tmul, smul_sub]
  abel

private lemma repρ_tprod_eU_pair (g : F20) (u : (ZMod 5)ˣ) :
    (repρ.tprod repρ) g (eU u ⊗ₜ[ℂ] eU (-u)) =
      eU (g.b⁻¹ * u) ⊗ₜ[ℂ] eU (-(g.b⁻¹ * u)) := by
  change TensorProduct.map (repρ g) (repρ g) (eU u ⊗ₜ[ℂ] eU (-u)) = _
  rw [TensorProduct.map_tmul]
  dsimp [eU]
  rw [repρ_single, repρ_single, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul, smul_smul]
  have hneg : g.b⁻¹ * (-u) = -(g.b⁻¹ * u) := by rw [mul_neg]
  rw [hneg]
  have hχ : χ5 (g.a * ((g.b⁻¹ * u : (ZMod 5)ˣ) : ZMod 5)) *
      χ5 (g.a * ((-(g.b⁻¹ * u) : (ZMod 5)ˣ) : ZMod 5)) = 1 := by
    rw [← χ5_add]
    have h0 : g.a * ((g.b⁻¹ * u : (ZMod 5)ˣ) : ZMod 5) +
        g.a * ((-(g.b⁻¹ * u) : (ZMod 5)ˣ) : ZMod 5) = 0 := by
      simp only [Units.val_neg]; ring
    rw [h0, χ5_zero]
  rw [hχ, one_smul]

private lemma repρ_tprod_v0 (g : F20) :
    (repρ.tprod repρ) g v0 = χ4 g.b • v0 := by
  have hu1 : u1 true = -u1 false := by decide
  have hu2 : u2 true = -u2 false := by decide
  have hu1' : u1 false = -u1 true := by decide
  have hu2' : u2 false = -u2 true := by decide
  have hw1_rew : w1 = eU (u1 false) ⊗ₜ[ℂ] eU (-u1 false) - eU (u1 true) ⊗ₜ[ℂ] eU (-u1 true) := by
    dsimp [w1]
    exact congrArg₂ Sub.sub
      (congrArg (eU (u1 false) ⊗ₜ[ℂ] ·) (congrArg eU hu1))
      (congrArg (eU (u1 true) ⊗ₜ[ℂ] ·) (congrArg eU hu1'))
  have hw2_rew : w2 = eU (u2 false) ⊗ₜ[ℂ] eU (-u2 false) - eU (u2 true) ⊗ₜ[ℂ] eU (-u2 true) := by
    dsimp [w2]
    exact congrArg₂ Sub.sub
      (congrArg (eU (u2 false) ⊗ₜ[ℂ] ·) (congrArg eU hu2))
      (congrArg (eU (u2 true) ⊗ₜ[ℂ] ·) (congrArg eU hu2'))
  have hw1 : (repρ.tprod repρ) g w1 =
      eU (g.b⁻¹ * u1 false) ⊗ₜ[ℂ] eU (-(g.b⁻¹ * u1 false)) -
      eU (g.b⁻¹ * u1 true) ⊗ₜ[ℂ] eU (-(g.b⁻¹ * u1 true)) := by
    rw [hw1_rew, map_sub, repρ_tprod_eU_pair, repρ_tprod_eU_pair]
  have hw2 : (repρ.tprod repρ) g w2 =
      eU (g.b⁻¹ * u2 false) ⊗ₜ[ℂ] eU (-(g.b⁻¹ * u2 false)) -
      eU (g.b⁻¹ * u2 true) ⊗ₜ[ℂ] eU (-(g.b⁻¹ * u2 true)) := by
    rw [hw2_rew, map_sub, repρ_tprod_eU_pair, repρ_tprod_eU_pair]
  have hmw1 : eU (u1 true) ⊗ₜ[ℂ] eU (u1 false) - eU (u1 false) ⊗ₜ[ℂ] eU (u1 true) = -w1 := by
    dsimp [w1]; abel
  have hmw2 : eU (u2 true) ⊗ₜ[ℂ] eU (u2 false) - eU (u2 false) ⊗ₜ[ℂ] eU (u2 true) = -w2 := by
    dsimp [w2]; abel
  have h12 : (1 : (ZMod 5)ˣ) ≠ u2f := by decide
  have h1m : (1 : (ZMod 5)ˣ) ≠ -1 := by decide
  have h13 : (1 : (ZMod 5)ˣ) ≠ u2t := by decide
  have h2m : u2f ≠ -1 := by decide
  have h23 : u2f ≠ u2t := by decide
  have hm3 : (-1 : (ZMod 5)ˣ) ≠ u2t := by decide
  rw [v0, map_add, map_smul, hw1, hw2]
  rcases units_zmod5_cases g.b with h | h | h | h
  · rw [h]
    have hχ4 : χ4 1 = 1 := by simp
    have h1a : (1 : (ZMod 5)ˣ)⁻¹ * u1 false = u1 false := by decide
    have h1b : (1 : (ZMod 5)ˣ)⁻¹ * u1 true = u1 true := by decide
    have h2a : (1 : (ZMod 5)ˣ)⁻¹ * u2 false = u2 false := by decide
    have h2b : (1 : (ZMod 5)ˣ)⁻¹ * u2 true = u2 true := by decide
    rw [hχ4, h1a, h1b, h2a, h2b, ← hu1, ← hu1', ← hu2, ← hu2']
    simp [w1, w2]
  · rw [h]
    have hχ4 : χ4 u2f = Complex.I := by simp [χ4, h12.symm]
    have h1a : u2f⁻¹ * u1 false = u2 true := by decide
    have h1b : u2f⁻¹ * u1 true = u2 false := by decide
    have h2a : u2f⁻¹ * u2 false = u1 false := by decide
    have h2b : u2f⁻¹ * u2 true = u1 true := by decide
    rw [hχ4, h1a, h1b, h2a, h2b, ← hu2', ← hu2, ← hu1, ← hu1', hmw2]
    change -w2 + Complex.I • w1 = Complex.I • (w1 + Complex.I • w2)
    rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]
  · rw [h]
    have hχ4 : χ4 (-1 : (ZMod 5)ˣ) = -1 := by simp [χ4, h1m.symm, h2m.symm]
    have h1a : (-1 : (ZMod 5)ˣ)⁻¹ * u1 false = u1 true := by decide
    have h1b : (-1 : (ZMod 5)ˣ)⁻¹ * u1 true = u1 false := by decide
    have h2a : (-1 : (ZMod 5)ˣ)⁻¹ * u2 false = u2 true := by decide
    have h2b : (-1 : (ZMod 5)ˣ)⁻¹ * u2 true = u2 false := by decide
    rw [hχ4, h1a, h1b, h2a, h2b, ← hu1', ← hu1, ← hu2', ← hu2, hmw1, hmw2]
    rw [smul_neg, smul_add, neg_one_smul, neg_one_smul]
  · rw [h]
    have hχ4 : χ4 u2t = -Complex.I := by simp [χ4, h13.symm, h23.symm, hm3.symm]
    have h1a : u2t⁻¹ * u1 false = u2 false := by decide
    have h1b : u2t⁻¹ * u1 true = u2 true := by decide
    have h2a : u2t⁻¹ * u2 false = u1 true := by decide
    have h2b : u2t⁻¹ * u2 true = u1 false := by decide
    rw [hχ4, h1a, h1b, h2a, h2b, ← hu2, ← hu2', ← hu1', ← hu1, hmw1]
    change w2 + Complex.I • (-w1) = (-Complex.I) • (w1 + Complex.I • w2)
    have hnegI : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
    rw [smul_add, neg_smul, smul_smul, hnegI, one_smul, smul_neg, add_comm]

private lemma v0_ne_zero : v0 ≠ 0 := by
  intro hv0
  let L : (((ZMod 5)ˣ → ℂ) ⊗[ℂ] ((ZMod 5)ˣ → ℂ)) →ₗ[ℂ] ℂ :=
    TensorProduct.lift (LinearMap.mk₂ ℂ (fun f g => f (u1 false) * g (u1 true))
      (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp [mul_assoc])
      (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring))
  have h1 : L v0 = 1 := by
    have ha : (-1 : (ZMod 5)ˣ) ≠ 1 := by decide
    have hb : u2f ≠ 1 := by decide
    have hc : u2t ≠ 1 := by decide
    simp [L, v0, w1, w2, eU, u1, u2, Pi.single_apply, ha, ha.symm, hb.symm, hc.symm]
  rw [hv0, map_zero] at h1
  exact zero_ne_one h1

private noncomputable def embedσ :
    repσ.IntertwiningMap (antisymmSubrep repρ).toRepresentation where
  toFun c := ⟨c • v0, (antisymmSubrep repρ).toSubmodule.smul_mem c v0_mem_antisymm⟩
  map_add' c₁ c₂ := by ext; simp [add_smul]
  map_smul' c₁ c₂ := by ext; simp [smul_smul]
  isIntertwining' g := by
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change (χ4 g.b * c) • v0 = (repρ.tprod repρ) g (c • v0)
    rw [map_smul, repρ_tprod_v0, smul_smul, mul_comm]

private lemma embedσ_inj : Function.Injective embedσ := by
  intro c₁ c₂ h
  have h' : c₁ • v0 = c₂ • v0 := congrArg Subtype.val h
  have h0 : (c₁ - c₂) • v0 = 0 := by
    rw [sub_eq_add_neg, add_smul, neg_smul, h', add_neg_cancel]
  rcases smul_eq_zero.mp h0 with hc | hv
  · exact sub_eq_zero.mp hc
  · exact absurd hv v0_ne_zero

private noncomputable def evalTS (t s : Bool) :
    ((Bool → ℂ) ⊗[ℂ] (Bool → ℂ)) →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun f g => f t * g s)
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring))

private lemma tensor_eq_sum (w : (Bool → ℂ) ⊗[ℂ] (Bool → ℂ)) :
    w = ∑ t : Bool, ∑ s : Bool, evalTS t s w • (Pi.single t (1 : ℂ) ⊗ₜ[ℂ] Pi.single s (1 : ℂ)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    have hf : f = ∑ t : Bool, f t • Pi.single t (1 : ℂ) := by
      ext x; simp [Finset.sum_apply, Pi.single_apply]
    have hg : g = ∑ s : Bool, g s • Pi.single s (1 : ℂ) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hf, hg]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, evalTS, mul_comm]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, add_smul, Finset.sum_add_distrib]

private lemma no_embed_tprod :
    ¬ ∃ f : repσ'.IntertwiningMap (repρ1'.tprod repρ2'), Function.Injective f := by
  rintro ⟨f, hfinj⟩
  let r : D10 := ⟨⟨1, 1⟩, Or.inl rfl⟩
  have hfix : (repρ1'.tprod repρ2') r (f 1) = f 1 := by
    have hi := LinearMap.congr_fun (f.isIntertwining' r) 1
    simp only [LinearMap.comp_apply] at hi
    have hσr : repσ' r 1 = 1 := by
      change χ4 (1 : (ZMod 5)ˣ) • (1 : ℂ) = 1
      simp
    rw [hσr] at hi
    exact hi.symm
  have heval0 : ∀ t s : Bool, evalTS t s (f 1) = 0 := by
    intro t s
    have hcomp : evalTS t s ∘ₗ (repρ1'.tprod repρ2') r =
        χ5 ((u1 t : ZMod 5) + (u2 s : ZMod 5)) • evalTS t s := by
      apply TensorProduct.ext'
      intro a b
      change evalTS t s (repρ1' r a ⊗ₜ[ℂ] repρ2' r b) = _
      simp only [evalTS, LinearMap.smul_apply, smul_eq_mul, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply]
      change (χ5 (1 * (u1 t : ZMod 5)) * a t) * (χ5 (1 * (u2 s : ZMod 5)) * b s) =
        χ5 ((u1 t : ZMod 5) + (u2 s : ZMod 5)) * (a t * b s)
      rw [one_mul, one_mul, χ5_add]
      ring
    have hval := LinearMap.congr_fun hcomp (f 1)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, hfix] at hval
    have hsum_ne : (u1 t : ZMod 5) + (u2 s : ZMod 5) ≠ 0 := by
      cases t <;> cases s <;> decide
    have hχne : χ5 ((u1 t : ZMod 5) + (u2 s : ZMod 5)) ≠ 1 := χ5_ne_one hsum_ne
    have h0 : (1 - χ5 ((u1 t : ZMod 5) + (u2 s : ZMod 5))) * evalTS t s (f 1) = 0 := by
      linear_combination hval
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hχne))
  have hf1_zero : f 1 = 0 := by
    rw [tensor_eq_sum (f 1)]
    simp [heval0]
  have : (1 : ℂ) = 0 := hfinj (by rw [hf1_zero, map_zero])
  exact one_ne_zero this

end OMA.S_mo_303066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303066.main) := by
  intro hmain
  have h := hmain OMA.S_mo_303066.F20 OMA.S_mo_303066.D10
    ℂ ((ZMod 5)ˣ → ℂ) ℂ (Bool → ℂ) (Bool → ℂ)
    OMA.S_mo_303066.repσ OMA.S_mo_303066.repρ
    OMA.S_mo_303066.repσ' OMA.S_mo_303066.repρ1' OMA.S_mo_303066.repρ2'
    (OMA.S_mo_303066.irred_dim1 _)
    OMA.S_mo_303066.irred_repρ
    (OMA.S_mo_303066.irred_dim1 _)
    OMA.S_mo_303066.irred_repρ1'
    OMA.S_mo_303066.irred_repρ2'
    ⟨Representation.Equiv.refl _⟩
    ⟨OMA.S_mo_303066.equivResρ⟩
    ⟨OMA.S_mo_303066.embedσ, OMA.S_mo_303066.embedσ_inj⟩
  exact OMA.S_mo_303066.no_embed_tprod h
