import OMAStatements.S_mo_289052

open OMA.S_mo_289052

namespace OMA.P_mo_289052

private structure RAlg where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  c5 : ℚ
  c6 : ℚ
  c7 : ℚ

private lemma RAlg.ext {a b : RAlg}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3)
    (h4 : a.c4 = b.c4) (h5 : a.c5 = b.c5) (h6 : a.c6 = b.c6) (h7 : a.c7 = b.c7) :
    a = b := by
  cases a; cases b; congr

private def radd (a b : RAlg) : RAlg :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3,
   a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7⟩

private def rneg (a : RAlg) : RAlg :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩

private def rsub (a b : RAlg) : RAlg :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3,
   a.c4 - b.c4, a.c5 - b.c5, a.c6 - b.c6, a.c7 - b.c7⟩

private def rzero : RAlg := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
private def rone : RAlg := ⟨1, 1, 0, 0, 0, 0, 0, 0⟩

private def rsmul (q : ℚ) (a : RAlg) : RAlg :=
  ⟨q * a.c0, q * a.c1, q * a.c2, q * a.c3, q * a.c4, q * a.c5, q * a.c6, q * a.c7⟩

private def rmul (u v : RAlg) : RAlg :=
  ⟨u.c0 * v.c0,
   u.c1 * v.c1,
   u.c0 * v.c2 + u.c2 * v.c1,
   u.c0 * v.c3 + u.c3 * v.c1,
   u.c1 * v.c4 + u.c4 * v.c0,
   u.c0 * v.c5 + u.c5 * v.c0,
   u.c1 * v.c6 + u.c6 * v.c1 + u.c4 * v.c2,
   u.c0 * v.c7 + u.c7 * v.c1 + u.c5 * v.c3⟩

private instance : Add RAlg := ⟨radd⟩
private instance : Neg RAlg := ⟨rneg⟩
private instance : Sub RAlg := ⟨rsub⟩
private instance : Zero RAlg := ⟨rzero⟩
private instance : One RAlg := ⟨rone⟩
private instance : Mul RAlg := ⟨rmul⟩
private instance : SMul ℚ RAlg := ⟨rsmul⟩
private instance : SMul ℕ RAlg := ⟨fun n a => rsmul (n : ℚ) a⟩
private instance : SMul ℤ RAlg := ⟨fun z a => rsmul (z : ℚ) a⟩

private lemma add_def (a b : RAlg) :
    a + b = ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3,
      a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7⟩ := rfl
private lemma neg_def (a : RAlg) :
    -a = ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩ := rfl
private lemma sub_def (a b : RAlg) :
    a - b = ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3,
      a.c4 - b.c4, a.c5 - b.c5, a.c6 - b.c6, a.c7 - b.c7⟩ := rfl
private lemma zero_def : (0 : RAlg) = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
private lemma one_def : (1 : RAlg) = ⟨1, 1, 0, 0, 0, 0, 0, 0⟩ := rfl
private lemma smul_def (q : ℚ) (a : RAlg) :
    q • a = ⟨q * a.c0, q * a.c1, q * a.c2, q * a.c3, q * a.c4, q * a.c5, q * a.c6, q * a.c7⟩ := rfl
private lemma mul_def (u v : RAlg) :
    u * v = ⟨u.c0 * v.c0, u.c1 * v.c1, u.c0 * v.c2 + u.c2 * v.c1, u.c0 * v.c3 + u.c3 * v.c1,
      u.c1 * v.c4 + u.c4 * v.c0, u.c0 * v.c5 + u.c5 * v.c0,
      u.c1 * v.c6 + u.c6 * v.c1 + u.c4 * v.c2, u.c0 * v.c7 + u.c7 * v.c1 + u.c5 * v.c3⟩ := rfl

private instance : Ring RAlg where
  add := (· + ·)
  add_assoc a b c := by simp only [add_def]; congr 1 <;> ring
  zero := 0
  zero_add a := by cases a; simp only [zero_def, add_def]; congr 1 <;> ring
  add_zero a := by cases a; simp only [zero_def, add_def]; congr 1 <;> ring
  nsmul n a := rsmul (n : ℚ) a
  nsmul_zero a := by
    change rsmul (0 : ℚ) a = 0
    rw [zero_def]; dsimp only [rsmul]; congr 1 <;> ring
  nsmul_succ n a := by
    change rsmul ((n + 1 : ℕ) : ℚ) a = rsmul (n : ℚ) a + a
    rw [add_def]; dsimp only [rsmul]; push_cast; congr 1 <;> ring
  neg := (- ·)
  zsmul z a := rsmul (z : ℚ) a
  zsmul_zero' a := by
    change rsmul (0 : ℚ) a = 0
    rw [zero_def]; dsimp only [rsmul]; congr 1 <;> ring
  zsmul_succ' n a := by
    change rsmul ((n + 1 : ℕ) : ℚ) a = rsmul (n : ℚ) a + a
    rw [add_def]; dsimp only [rsmul]; push_cast; congr 1 <;> ring
  zsmul_neg' n a := by
    change rsmul (Int.negSucc n : ℚ) a = -rsmul ((n + 1 : ℕ) : ℚ) a
    rw [neg_def]; dsimp only [rsmul]; push_cast; congr 1 <;> ring
  neg_add_cancel a := by simp only [neg_def, add_def, zero_def]; congr 1 <;> ring
  add_comm a b := by simp only [add_def]; congr 1 <;> ring
  sub := (· - ·)
  sub_eq_add_neg a b := by simp only [sub_def, add_def, neg_def]; congr 1 <;> ring
  mul := (· * ·)
  mul_assoc a b c := by simp only [mul_def]; congr 1 <;> ring
  one := 1
  one_mul a := by cases a; simp only [one_def, mul_def]; congr 1 <;> ring
  mul_one a := by cases a; simp only [one_def, mul_def]; congr 1 <;> ring
  zero_mul a := by simp only [zero_def, mul_def]; congr 1 <;> ring
  mul_zero a := by simp only [zero_def, mul_def]; congr 1 <;> ring
  left_distrib a b c := by simp only [mul_def, add_def]; congr 1 <;> ring
  right_distrib a b c := by simp only [mul_def, add_def]; congr 1 <;> ring

private instance : Algebra ℚ RAlg where
  algebraMap :=
    { toFun := fun q => q • (1 : RAlg)
      map_one' := by simp only [smul_def, one_def]; congr 1 <;> ring
      map_mul' := fun q r => by simp only [smul_def, one_def, mul_def]; congr 1 <;> ring
      map_zero' := by simp only [smul_def, one_def, zero_def]; congr 1 <;> ring
      map_add' := fun q r => by simp only [smul_def, one_def, add_def]; congr 1 <;> ring }
  commutes' q a := by simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, smul_def, one_def, mul_def]; congr 1 <;> ring
  smul_def' q a := by simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, smul_def, one_def, mul_def]; congr 1 <;> ring

private def e1_elt : RAlg := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
private def e2_elt : RAlg := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
private def x_elt : RAlg := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
private def y_elt : RAlg := ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
private def b_elt : RAlg := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
private def c_elt : RAlg := ⟨0, 0, 0, 0, 0, 1, 0, 0⟩

private lemma rat_isArtinianRing : IsArtinianRing ℚ := by
  have hfin : Finite (Ideal ℚ) := by
    refine Finite.of_injective (fun I : Ideal ℚ => decide (I = ⊥)) ?_
    intro I J h
    rcases Ideal.eq_bot_or_top I with rfl | rfl <;> rcases Ideal.eq_bot_or_top J with rfl | rfl
    · rfl
    · simp at h
    · simp at h
    · rfl
  exact ⟨Finite.wellFounded_of_trans_of_irrefl _⟩

private lemma ralg_finite : Module.Finite ℚ RAlg := by
  let e : RAlg ≃ₗ[ℚ] (Fin 8 → ℚ) :=
    { toFun := fun a => ![a.c0, a.c1, a.c2, a.c3, a.c4, a.c5, a.c6, a.c7]
      invFun := fun v => ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun a b => by ext i; fin_cases i <;> rfl
      map_smul' := fun q a => by ext i; fin_cases i <;> rfl }
  exact Module.Finite.equiv e.symm

private lemma ralg_not_selfinjective : ¬ Module.Injective RAlg RAlg := by
  intro hinj
  let I : Submodule RAlg RAlg :=
    { carrier := { u | u.c0 = 0 ∧ u.c1 = 0 ∧ u.c2 = 0 ∧ u.c3 = 0 ∧ u.c6 = 0 ∧ u.c7 = 0 }
      zero_mem' := by simp [zero_def]
      add_mem' := fun {u v} hu hv => by
        rcases hu with ⟨h0, h1, h2, h3, h6, h7⟩
        rcases hv with ⟨k0, k1, k2, k3, k6, k7⟩
        simp [add_def, h0, h1, h2, h3, h6, h7, k0, k1, k2, k3, k6, k7]
      smul_mem' := fun a {u} hu => by
        rcases hu with ⟨h0, h1, h2, h3, h6, h7⟩
        change (a * u).c0 = 0 ∧ (a * u).c1 = 0 ∧ (a * u).c2 = 0 ∧
          (a * u).c3 = 0 ∧ (a * u).c6 = 0 ∧ (a * u).c7 = 0
        simp [mul_def, h0, h1, h2, h3, h6, h7] }
  let f : I →ₗ[RAlg] RAlg :=
    { toFun := fun u => u.1.c4 • b_elt
      map_add' := fun u v => by simp [add_def, smul_def, b_elt]
      map_smul' := fun a u => by
        rcases u.2 with ⟨h0, h1, h2, h3, h6, h7⟩
        change (a * u.1).c4 • b_elt = a * (u.1.c4 • b_elt)
        simp [mul_def, smul_def, b_elt, h0] }
  obtain ⟨g, hg⟩ := hinj.out I.subtype Subtype.coe_injective f
  have hb_mem : b_elt ∈ I := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hc_mem : c_elt ∈ I := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hgb : g b_elt = b_elt := by
    have h := hg ⟨b_elt, hb_mem⟩
    simpa [f, smul_def, b_elt] using h
  have hgc : g c_elt = 0 := by
    have h := hg ⟨c_elt, hc_mem⟩
    simpa [f, smul_def, b_elt, c_elt, zero_def] using h
  have hgb' : g b_elt = b_elt * g 1 := by
    simpa [smul_eq_mul, mul_one] using g.map_smul b_elt 1
  have hgc' : g c_elt = c_elt * g 1 := by
    simpa [smul_eq_mul, mul_one] using g.map_smul c_elt 1
  have h1 : (b_elt * g 1).c4 = 1 := by
    rw [← hgb', hgb]; rfl
  have h2 : (c_elt * g 1).c5 = 0 := by
    rw [← hgc', hgc]; rfl
  have h1' : (b_elt * g 1).c4 = (g 1).c0 := by
    simp [mul_def, b_elt]
  have h2' : (c_elt * g 1).c5 = (g 1).c0 := by
    simp [mul_def, c_elt]
  linarith

private lemma simple_reflexive_case0
    {M : Type} [AddCommGroup M] [Module RAlg M]
    (hM : IsSimpleModule RAlg M) (m₀ : M) (hm₀ : m₀ ≠ 0)
    (hJ_kill : ∀ u : RAlg, u.c0 = 0 → u.c1 = 0 → ∀ m : M, u • m = 0)
    (hk_act : ∀ a : RAlg, ∀ m : M, a • m = (a.c0 • (1 : RAlg)) • m) :
    IsReflexive RAlg M := by
  let qsmul (q : ℚ) (m : M) : M := (q • (1 : RAlg)) • m
  have hqsmul_add : ∀ q₁ q₂ : ℚ, ∀ m : M, qsmul (q₁ + q₂) m = qsmul q₁ m + qsmul q₂ m := by
    intro q₁ q₂ m
    dsimp [qsmul]
    have heq : (q₁ + q₂) • (1 : RAlg) = q₁ • (1 : RAlg) + q₂ • (1 : RAlg) := by
      simp only [smul_def, one_def, add_def]; congr 1 <;> ring
    rw [heq, add_smul]
  have hqsmul_mul : ∀ q₁ q₂ : ℚ, ∀ m : M, qsmul (q₁ * q₂) m = qsmul q₁ (qsmul q₂ m) := by
    intro q₁ q₂ m
    dsimp [qsmul]
    rw [← mul_smul]
    congr 1
    simp only [smul_def, one_def, mul_def]; congr 1 <;> ring
  have hqsmul_one : ∀ m : M, qsmul 1 m = m := by
    intro m
    dsimp [qsmul]
    have h1 : (1 : ℚ) • (1 : RAlg) = 1 := by simp only [smul_def, one_def]; congr 1 <;> ring
    rw [h1, one_smul]
  have hqsmul_inj : ∀ q₁ q₂ : ℚ, qsmul q₁ m₀ = qsmul q₂ m₀ → q₁ = q₂ := by
    intro q₁ q₂ h
    by_contra hne
    have hdiff : qsmul (q₁ - q₂) m₀ = 0 := by
      have : q₁ - q₂ = q₁ + (-q₂) := sub_eq_add_neg _ _
      rw [this, hqsmul_add, h]
      dsimp [qsmul]
      rw [← add_smul]
      have h0 : q₂ • (1 : RAlg) + (-q₂) • (1 : RAlg) = 0 := by
        simp only [smul_def, one_def, add_def, zero_def]; congr 1 <;> ring
      rw [h0, zero_smul]
    have hsub : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
    have hm : m₀ = 0 := by
      calc
        m₀ = qsmul 1 m₀ := (hqsmul_one m₀).symm
        _ = qsmul ((q₁ - q₂)⁻¹ * (q₁ - q₂)) m₀ := by rw [inv_mul_cancel₀ hsub]
        _ = qsmul (q₁ - q₂)⁻¹ (qsmul (q₁ - q₂) m₀) := hqsmul_mul _ _ _
        _ = qsmul (q₁ - q₂)⁻¹ 0 := by rw [hdiff]
        _ = 0 := by dsimp [qsmul]; exact smul_zero _
    exact hm₀ hm
  have hspan : Submodule.span RAlg {m₀} = ⊤ := by
    rcases hM.eq_bot_or_eq_top (Submodule.span RAlg {m₀}) with hbot | htop
    · exfalso
      have hm : m₀ ∈ (⊥ : Submodule RAlg M) := by rw [← hbot]; exact Submodule.subset_span rfl
      exact hm₀ hm
    · exact htop
  have hcoeff_ex : ∀ m : M, ∃ q : ℚ, qsmul q m₀ = m := by
    intro m
    have hm : m ∈ Submodule.span RAlg {m₀} := by rw [hspan]; trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨a.c0, by rw [← ha]; exact (hk_act a m₀).symm⟩
  let coeff (m : M) : ℚ := Classical.choose (hcoeff_ex m)
  have hcoeff_spec : ∀ m : M, qsmul (coeff m) m₀ = m := fun m => Classical.choose_spec (hcoeff_ex m)
  have hcoeff_add : ∀ m₁ m₂ : M, coeff (m₁ + m₂) = coeff m₁ + coeff m₂ := by
    intro m₁ m₂
    apply hqsmul_inj
    rw [hcoeff_spec, hqsmul_add, hcoeff_spec, hcoeff_spec]
  have hcoeff_smul : ∀ a : RAlg, ∀ m : M, coeff (a • m) = a.c0 * coeff m := by
    intro a m
    apply hqsmul_inj
    rw [hcoeff_spec, hqsmul_mul, hcoeff_spec]
    exact hk_act a m
  let f₀ : M →ₗ[RAlg] RAlg :=
    { toFun := fun m => (coeff m • (1 : RAlg)) * c_elt
      map_add' := fun m₁ m₂ => by
        rw [hcoeff_add]
        simp only [smul_def, one_def, mul_def, add_def, c_elt]; congr 1 <;> ring
      map_smul' := fun a m => by
        rw [hcoeff_smul]
        change ((a.c0 * coeff m) • (1 : RAlg)) * c_elt = a * ((coeff m • (1 : RAlg)) * c_elt)
        simp only [smul_def, one_def, mul_def, c_elt]; congr 1 <;> ring }
  intro Φ hΦ
  let w : RAlg := Φ f₀
  have hr0 : rightSmul f₀ e1_elt = f₀ := by
    ext m
    change ((coeff m • (1 : RAlg)) * c_elt) * e1_elt = (coeff m • (1 : RAlg)) * c_elt
    simp only [smul_def, one_def, mul_def, c_elt, e1_elt]; congr 1 <;> ring
  have hr5 : rightSmul f₀ c_elt = 0 := by
    ext m
    change ((coeff m • (1 : RAlg)) * c_elt) * c_elt = 0
    simp only [smul_def, one_def, mul_def, c_elt, zero_def]; congr 1 <;> ring
  have hr2 : rightSmul f₀ x_elt = 0 := by
    ext m
    change ((coeff m • (1 : RAlg)) * c_elt) * x_elt = 0
    simp only [smul_def, one_def, mul_def, c_elt, x_elt, zero_def]; congr 1 <;> ring
  have hw0 : w * e1_elt = w := by have := hΦ f₀ e1_elt; rw [hr0] at this; exact this.symm
  have hw5 : w * c_elt = 0 := by have := hΦ f₀ c_elt; rw [hr5, map_zero] at this; exact this.symm
  have hw2 : w * x_elt = 0 := by have := hΦ f₀ x_elt; rw [hr2, map_zero] at this; exact this.symm
  have hw_eq : w = (w.c5 • (1 : RAlg)) * c_elt := by
    have hv1 : w.c1 = 0 := by have h := congrArg RAlg.c1 hw0; simp [mul_def, e1_elt] at h; exact h.symm
    have hv2 : w.c2 = 0 := by have h := congrArg RAlg.c2 hw0; simp [mul_def, e1_elt] at h; exact h.symm
    have hv3 : w.c3 = 0 := by have h := congrArg RAlg.c3 hw0; simp [mul_def, e1_elt] at h; exact h.symm
    have hv6 : w.c6 = 0 := by have h := congrArg RAlg.c6 hw0; simp [mul_def, e1_elt] at h; exact h.symm
    have hv7 : w.c7 = 0 := by have h := congrArg RAlg.c7 hw0; simp [mul_def, e1_elt] at h; exact h.symm
    have hv0 : w.c0 = 0 := by have h := congrArg RAlg.c5 hw5; simp [mul_def, c_elt, zero_def] at h; exact h
    have hv4 : w.c4 = 0 := by have h := congrArg RAlg.c6 hw2; simp [mul_def, x_elt, zero_def] at h; exact h
    apply RAlg.ext <;> simp [smul_def, one_def, mul_def, c_elt, hv0, hv1, hv2, hv3, hv4, hv6, hv7]
  let m_wit : M := qsmul w.c5 m₀
  refine ⟨m_wit, ?_, ?_⟩
  · intro f
    let z : RAlg := f m₀
    let r_z : RAlg := z.c5 • (1 : RAlg) + z.c7 • y_elt
    have he1m : e1_elt • m₀ = m₀ := by
      rw [hk_act e1_elt m₀]; simp [e1_elt]
    have hc_m : c_elt • m₀ = 0 := hJ_kill c_elt rfl rfl m₀
    have hb_m : b_elt • m₀ = 0 := hJ_kill b_elt rfl rfl m₀
    have hz0 : e1_elt * z = z := by change e1_elt • f m₀ = f m₀; rw [← f.map_smul, he1m]
    have hz5 : c_elt * z = 0 := by change c_elt • f m₀ = 0; rw [← f.map_smul, hc_m, f.map_zero]
    have hz4 : b_elt * z = 0 := by change b_elt • f m₀ = 0; rw [← f.map_smul, hb_m, f.map_zero]
    have hz_factor : z = c_elt * r_z := by
      have h1 : z.c1 = 0 := by have h := congrArg RAlg.c1 hz0; simp [mul_def, e1_elt] at h; exact h.symm
      have h4 : z.c4 = 0 := by have h := congrArg RAlg.c4 hz0; simp [mul_def, e1_elt] at h; exact h.symm
      have h6 : z.c6 = 0 := by have h := congrArg RAlg.c6 hz0; simp [mul_def, e1_elt] at h; exact h.symm
      have h0 : z.c0 = 0 := by have h := congrArg RAlg.c5 hz5; simp [mul_def, c_elt, zero_def] at h; exact h
      have h3 : z.c3 = 0 := by have h := congrArg RAlg.c7 hz5; simp [mul_def, c_elt, zero_def] at h; exact h
      have h2 : z.c2 = 0 := by have h := congrArg RAlg.c6 hz4; simp [mul_def, b_elt, zero_def] at h; exact h
      apply RAlg.ext <;>
        simp [r_z, smul_def, one_def, add_def, mul_def, c_elt, y_elt, h0, h1, h2, h3, h4, h6]
    have hf_eq : f = rightSmul f₀ r_z := by
      ext m
      calc
        f m = f (qsmul (coeff m) m₀) := by rw [hcoeff_spec]
        _ = (coeff m • (1 : RAlg)) * z := f.map_smul _ _
        _ = (coeff m • (1 : RAlg)) * (c_elt * r_z) := by rw [hz_factor]
        _ = ((coeff m • (1 : RAlg)) * c_elt) * r_z := (mul_assoc _ _ _).symm
        _ = rightSmul f₀ r_z m := rfl
    calc
      Φ f = Φ (rightSmul f₀ r_z) := by rw [hf_eq]
      _ = w * r_z := hΦ f₀ r_z
      _ = ((w.c5 • (1 : RAlg)) * c_elt) * r_z := congrArg (· * r_z) hw_eq
      _ = (w.c5 • (1 : RAlg)) * (c_elt * r_z) := mul_assoc _ _ _
      _ = (w.c5 • (1 : RAlg)) * f m₀ := by rw [← hz_factor]
      _ = f m_wit := (f.map_smul (w.c5 • (1 : RAlg)) m₀).symm
  · intro m' hm'
    have hcm_wit : coeff m_wit = w.c5 := hqsmul_inj _ _ (hcoeff_spec m_wit)
    have hfw : f₀ m_wit = w := by
      change (coeff m_wit • (1 : RAlg)) * c_elt = w
      rw [hcm_wit, ← hw_eq]
    have hfm : f₀ m' = f₀ m_wit := by rw [← hm' f₀, hfw]
    have hval := congrArg RAlg.c5 hfm
    have hcm : coeff m' = coeff m_wit := by
      simpa [f₀, smul_def, one_def, mul_def, c_elt] using hval
    rw [← hcoeff_spec m', ← hcoeff_spec m_wit, hcm]

private lemma simple_reflexive_case1
    {M : Type} [AddCommGroup M] [Module RAlg M]
    (hM : IsSimpleModule RAlg M) (m₀ : M) (hm₀ : m₀ ≠ 0)
    (hJ_kill : ∀ u : RAlg, u.c0 = 0 → u.c1 = 0 → ∀ m : M, u • m = 0)
    (hk_act : ∀ a : RAlg, ∀ m : M, a • m = (a.c1 • (1 : RAlg)) • m) :
    IsReflexive RAlg M := by
  let qsmul (q : ℚ) (m : M) : M := (q • (1 : RAlg)) • m
  have hqsmul_add : ∀ q₁ q₂ : ℚ, ∀ m : M, qsmul (q₁ + q₂) m = qsmul q₁ m + qsmul q₂ m := by
    intro q₁ q₂ m
    dsimp [qsmul]
    have heq : (q₁ + q₂) • (1 : RAlg) = q₁ • (1 : RAlg) + q₂ • (1 : RAlg) := by
      simp only [smul_def, one_def, add_def]; congr 1 <;> ring
    rw [heq, add_smul]
  have hqsmul_mul : ∀ q₁ q₂ : ℚ, ∀ m : M, qsmul (q₁ * q₂) m = qsmul q₁ (qsmul q₂ m) := by
    intro q₁ q₂ m
    dsimp [qsmul]
    rw [← mul_smul]
    congr 1
    simp only [smul_def, one_def, mul_def]; congr 1 <;> ring
  have hqsmul_one : ∀ m : M, qsmul 1 m = m := by
    intro m
    dsimp [qsmul]
    have h1 : (1 : ℚ) • (1 : RAlg) = 1 := by simp only [smul_def, one_def]; congr 1 <;> ring
    rw [h1, one_smul]
  have hqsmul_inj : ∀ q₁ q₂ : ℚ, qsmul q₁ m₀ = qsmul q₂ m₀ → q₁ = q₂ := by
    intro q₁ q₂ h
    by_contra hne
    have hdiff : qsmul (q₁ - q₂) m₀ = 0 := by
      have : q₁ - q₂ = q₁ + (-q₂) := sub_eq_add_neg _ _
      rw [this, hqsmul_add, h]
      dsimp [qsmul]
      rw [← add_smul]
      have h0 : q₂ • (1 : RAlg) + (-q₂) • (1 : RAlg) = 0 := by
        simp only [smul_def, one_def, add_def, zero_def]; congr 1 <;> ring
      rw [h0, zero_smul]
    have hsub : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
    have hm : m₀ = 0 := by
      calc
        m₀ = qsmul 1 m₀ := (hqsmul_one m₀).symm
        _ = qsmul ((q₁ - q₂)⁻¹ * (q₁ - q₂)) m₀ := by rw [inv_mul_cancel₀ hsub]
        _ = qsmul (q₁ - q₂)⁻¹ (qsmul (q₁ - q₂) m₀) := hqsmul_mul _ _ _
        _ = qsmul (q₁ - q₂)⁻¹ 0 := by rw [hdiff]
        _ = 0 := by dsimp [qsmul]; exact smul_zero _
    exact hm₀ hm
  have hspan : Submodule.span RAlg {m₀} = ⊤ := by
    rcases hM.eq_bot_or_eq_top (Submodule.span RAlg {m₀}) with hbot | htop
    · exfalso
      have hm : m₀ ∈ (⊥ : Submodule RAlg M) := by rw [← hbot]; exact Submodule.subset_span rfl
      exact hm₀ hm
    · exact htop
  have hcoeff_ex : ∀ m : M, ∃ q : ℚ, qsmul q m₀ = m := by
    intro m
    have hm : m ∈ Submodule.span RAlg {m₀} := by rw [hspan]; trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨a.c1, by rw [← ha]; exact (hk_act a m₀).symm⟩
  let coeff (m : M) : ℚ := Classical.choose (hcoeff_ex m)
  have hcoeff_spec : ∀ m : M, qsmul (coeff m) m₀ = m := fun m => Classical.choose_spec (hcoeff_ex m)
  have hcoeff_add : ∀ m₁ m₂ : M, coeff (m₁ + m₂) = coeff m₁ + coeff m₂ := by
    intro m₁ m₂
    apply hqsmul_inj
    rw [hcoeff_spec, hqsmul_add, hcoeff_spec, hcoeff_spec]
  have hcoeff_smul : ∀ a : RAlg, ∀ m : M, coeff (a • m) = a.c1 * coeff m := by
    intro a m
    apply hqsmul_inj
    rw [hcoeff_spec, hqsmul_mul, hcoeff_spec]
    exact hk_act a m
  let g₀ : M →ₗ[RAlg] RAlg :=
    { toFun := fun m => (coeff m • (1 : RAlg)) * b_elt
      map_add' := fun m₁ m₂ => by
        rw [hcoeff_add]
        simp only [smul_def, one_def, mul_def, add_def, b_elt]; congr 1 <;> ring
      map_smul' := fun a m => by
        rw [hcoeff_smul]
        change ((a.c1 * coeff m) • (1 : RAlg)) * b_elt = a * ((coeff m • (1 : RAlg)) * b_elt)
        simp only [smul_def, one_def, mul_def, b_elt]; congr 1 <;> ring }
  intro Φ hΦ
  let w : RAlg := Φ g₀
  have hr0 : rightSmul g₀ e1_elt = g₀ := by
    ext m
    change ((coeff m • (1 : RAlg)) * b_elt) * e1_elt = (coeff m • (1 : RAlg)) * b_elt
    simp only [smul_def, one_def, mul_def, b_elt, e1_elt]; congr 1 <;> ring
  have hr5 : rightSmul g₀ c_elt = 0 := by
    ext m
    change ((coeff m • (1 : RAlg)) * b_elt) * c_elt = 0
    simp only [smul_def, one_def, mul_def, b_elt, c_elt, zero_def]; congr 1 <;> ring
  have hr3 : rightSmul g₀ y_elt = 0 := by
    ext m
    change ((coeff m • (1 : RAlg)) * b_elt) * y_elt = 0
    simp only [smul_def, one_def, mul_def, b_elt, y_elt, zero_def]; congr 1 <;> ring
  have hw0 : w * e1_elt = w := by have := hΦ g₀ e1_elt; rw [hr0] at this; exact this.symm
  have hw5 : w * c_elt = 0 := by have := hΦ g₀ c_elt; rw [hr5, map_zero] at this; exact this.symm
  have hw3 : w * y_elt = 0 := by have := hΦ g₀ y_elt; rw [hr3, map_zero] at this; exact this.symm
  have hw_eq : w = (w.c4 • (1 : RAlg)) * b_elt := by
    have hv1 : w.c1 = 0 := by have h := congrArg RAlg.c1 hw0; simp [mul_def, e1_elt] at h; exact h.symm
    have hv2 : w.c2 = 0 := by have h := congrArg RAlg.c2 hw0; simp [mul_def, e1_elt] at h; exact h.symm
    have hv3 : w.c3 = 0 := by have h := congrArg RAlg.c3 hw0; simp [mul_def, e1_elt] at h; exact h.symm
    have hv6 : w.c6 = 0 := by have h := congrArg RAlg.c6 hw0; simp [mul_def, e1_elt] at h; exact h.symm
    have hv7 : w.c7 = 0 := by have h := congrArg RAlg.c7 hw0; simp [mul_def, e1_elt] at h; exact h.symm
    have hv0 : w.c0 = 0 := by have h := congrArg RAlg.c5 hw5; simp [mul_def, c_elt, zero_def] at h; exact h
    have hv5 : w.c5 = 0 := by have h := congrArg RAlg.c7 hw3; simp [mul_def, y_elt, zero_def] at h; exact h
    apply RAlg.ext <;> simp [smul_def, one_def, mul_def, b_elt, hv0, hv1, hv2, hv3, hv5, hv6, hv7]
  let m_wit : M := qsmul w.c4 m₀
  refine ⟨m_wit, ?_, ?_⟩
  · intro f
    let z : RAlg := f m₀
    let r_z : RAlg := z.c4 • (1 : RAlg) + z.c6 • x_elt
    have he2m : e2_elt • m₀ = m₀ := by
      rw [hk_act e2_elt m₀]; simp [e2_elt]
    have hx_m : x_elt • m₀ = 0 := hJ_kill x_elt rfl rfl m₀
    have hz1 : e2_elt * z = z := by change e2_elt • f m₀ = f m₀; rw [← f.map_smul, he2m]
    have hz2 : x_elt * z = 0 := by change x_elt • f m₀ = 0; rw [← f.map_smul, hx_m, f.map_zero]
    have hz_factor : z = b_elt * r_z := by
      have h0 : z.c0 = 0 := by have h := congrArg RAlg.c0 hz1; simp [mul_def, e2_elt] at h; exact h.symm
      have h2 : z.c2 = 0 := by have h := congrArg RAlg.c2 hz1; simp [mul_def, e2_elt] at h; exact h.symm
      have h3 : z.c3 = 0 := by have h := congrArg RAlg.c3 hz1; simp [mul_def, e2_elt] at h; exact h.symm
      have h5 : z.c5 = 0 := by have h := congrArg RAlg.c5 hz1; simp [mul_def, e2_elt] at h; exact h.symm
      have h7 : z.c7 = 0 := by have h := congrArg RAlg.c7 hz1; simp [mul_def, e2_elt] at h; exact h.symm
      have h1 : z.c1 = 0 := by have h := congrArg RAlg.c2 hz2; simp [mul_def, x_elt, zero_def] at h; exact h
      apply RAlg.ext <;>
        simp [r_z, smul_def, one_def, add_def, mul_def, b_elt, x_elt, h0, h1, h2, h3, h5, h7]
    have hf_eq : f = rightSmul g₀ r_z := by
      ext m
      calc
        f m = f (qsmul (coeff m) m₀) := by rw [hcoeff_spec]
        _ = (coeff m • (1 : RAlg)) * z := f.map_smul _ _
        _ = (coeff m • (1 : RAlg)) * (b_elt * r_z) := by rw [hz_factor]
        _ = ((coeff m • (1 : RAlg)) * b_elt) * r_z := (mul_assoc _ _ _).symm
        _ = rightSmul g₀ r_z m := rfl
    calc
      Φ f = Φ (rightSmul g₀ r_z) := by rw [hf_eq]
      _ = w * r_z := hΦ g₀ r_z
      _ = ((w.c4 • (1 : RAlg)) * b_elt) * r_z := congrArg (· * r_z) hw_eq
      _ = (w.c4 • (1 : RAlg)) * (b_elt * r_z) := mul_assoc _ _ _
      _ = (w.c4 • (1 : RAlg)) * f m₀ := by rw [← hz_factor]
      _ = f m_wit := (f.map_smul (w.c4 • (1 : RAlg)) m₀).symm
  · intro m' hm'
    have hcm_wit : coeff m_wit = w.c4 := hqsmul_inj _ _ (hcoeff_spec m_wit)
    have hfw : g₀ m_wit = w := by
      change (coeff m_wit • (1 : RAlg)) * b_elt = w
      rw [hcm_wit, ← hw_eq]
    have hfm : g₀ m' = g₀ m_wit := by rw [← hm' g₀, hfw]
    have hval := congrArg RAlg.c4 hfm
    have hcm : coeff m' = coeff m_wit := by
      simpa [g₀, smul_def, one_def, mul_def, b_elt] using hval
    rw [← hcoeff_spec m', ← hcoeff_spec m_wit, hcm]

private lemma ralg_simples_reflexive :
    ∀ (M : Type) [AddCommGroup M] [Module RAlg M],
      IsSimpleModule RAlg M → IsReflexive RAlg M := by
  intro M _ _ hM
  have hne : ∃ m₀ : M, m₀ ≠ 0 := by
    by_contra h
    have h0 : ∀ m : M, m = 0 := fun m => Classical.not_not.mp fun hm => h ⟨m, hm⟩
    have hbot : (⊤ : Submodule RAlg M) = ⊥ := by ext m; simp [h0 m]
    exact bot_lt_top.ne hbot.symm
  obtain ⟨m₀, hm₀⟩ := hne
  let J : Set RAlg := { u | u.c0 = 0 ∧ u.c1 = 0 }
  have hJ_right : ∀ u a : RAlg, u ∈ J → u * a ∈ J := fun u a ⟨h0, h1⟩ =>
    ⟨by simp [mul_def, h0], by simp [mul_def, h1]⟩
  have hJ3 : ∀ u v w : RAlg, u ∈ J → v ∈ J → w ∈ J → u * v * w = 0 := by
    intro u v w ⟨u0, u1⟩ ⟨v0, v1⟩ ⟨w0, w1⟩
    simp only [mul_def, zero_def, u0, u1, v0, v1, w0, w1]; congr 1 <;> ring
  let N1 : Submodule RAlg M :=
    { carrier := { m | ∀ u ∈ J, u • m = 0 }
      zero_mem' := fun u _ => smul_zero u
      add_mem' := fun {x y} hx hy u hu => by rw [smul_add, hx u hu, hy u hu, add_zero]
      smul_mem' := fun a {m} hm u hu => by
        rw [← mul_smul]
        exact hm (u * a) (hJ_right u a hu) }
  have hJ_kill : ∀ u : RAlg, u.c0 = 0 → u.c1 = 0 → ∀ m : M, u • m = 0 := by
    rcases hM.eq_bot_or_eq_top N1 with hN1 | hN1
    · exfalso
      have hN1_mem : ∀ m : M, m ∈ N1 ↔ m = 0 := fun m => by rw [hN1]; rfl
      have hN2_all : ∀ m : M, ∀ u ∈ J, ∀ v ∈ J, (u * v) • m = 0 := by
        intro m u hu v hv
        rw [← hN1_mem]
        intro w hw
        rw [← mul_smul, ← mul_assoc, hJ3 w u v hw hu hv, zero_smul]
      have hJ_all : ∀ u ∈ J, ∀ m : M, u • m = 0 := by
        intro u hu m
        rw [← hN1_mem]
        intro v hv
        rw [← mul_smul]
        exact hN2_all m v hv u hu
      have hm₀_mem : m₀ ∈ N1 := fun u hu => hJ_all u hu m₀
      exact hm₀ ((hN1_mem m₀).mp hm₀_mem)
    · intro u h0 h1 m
      have hm : m ∈ N1 := by rw [hN1]; trivial
      exact hm u ⟨h0, h1⟩
  have he1_comm : ∀ (a : RAlg) (m : M), e1_elt • (a • m) = a • (e1_elt • m) := by
    intro a m
    rw [← mul_smul, ← mul_smul]
    have h0 := hJ_kill (e1_elt * a - a * e1_elt)
      (by simp [sub_def, mul_def, e1_elt]) (by simp [sub_def, mul_def, e1_elt]) m
    rw [sub_smul, sub_eq_zero] at h0
    exact h0
  have he2_comm : ∀ (a : RAlg) (m : M), e2_elt • (a • m) = a • (e2_elt • m) := by
    intro a m
    rw [← mul_smul, ← mul_smul]
    have h0 := hJ_kill (e2_elt * a - a * e2_elt)
      (by simp [sub_def, mul_def, e2_elt]) (by simp [sub_def, mul_def, e2_elt]) m
    rw [sub_smul, sub_eq_zero] at h0
    exact h0
  let M1 : Submodule RAlg M :=
    { carrier := { m | e1_elt • m = m }
      zero_mem' := smul_zero _
      add_mem' := fun {x y} hx hy => by change e1_elt • (x + y) = x + y; rw [smul_add, hx, hy]
      smul_mem' := fun a {m} hm => by change e1_elt • (a • m) = a • m; rw [he1_comm, hm] }
  let M2 : Submodule RAlg M :=
    { carrier := { m | e2_elt • m = m }
      zero_mem' := smul_zero _
      add_mem' := fun {x y} hx hy => by change e2_elt • (x + y) = x + y; rw [smul_add, hx, hy]
      smul_mem' := fun a {m} hm => by change e2_elt • (a • m) = a • m; rw [he2_comm, hm] }
  have h12 : e1_elt + e2_elt = 1 := by simp only [add_def, one_def, e1_elt, e2_elt]; congr 1 <;> ring
  have h10 : e1_elt * e2_elt = 0 := by simp only [mul_def, zero_def, e1_elt, e2_elt]; congr 1 <;> ring
  have h20 : e2_elt * e1_elt = 0 := by simp only [mul_def, zero_def, e1_elt, e2_elt]; congr 1 <;> ring
  have h11 : e1_elt * e1_elt = e1_elt := by simp only [mul_def, e1_elt]; congr 1 <;> ring
  have h22 : e2_elt * e2_elt = e2_elt := by simp only [mul_def, e2_elt]; congr 1 <;> ring
  rcases hM.eq_bot_or_eq_top M1 with hM1 | hM1 <;>
    rcases hM.eq_bot_or_eq_top M2 with hM2 | hM2
  · exfalso
    have he1m : e1_elt • m₀ ∈ M1 := by change e1_elt • (e1_elt • m₀) = e1_elt • m₀; rw [← mul_smul, h11]
    have he2m : e2_elt • m₀ ∈ M2 := by change e2_elt • (e2_elt • m₀) = e2_elt • m₀; rw [← mul_smul, h22]
    rw [hM1] at he1m
    rw [hM2] at he2m
    have hm_sum : m₀ = e1_elt • m₀ + e2_elt • m₀ := by rw [← add_smul, h12, one_smul]
    rw [he1m, he2m, add_zero] at hm_sum
    exact hm₀ hm_sum
  · have hm2 : ∀ m : M, e2_elt • m = m := fun m => by
      have hm : m ∈ M2 := by rw [hM2]; exact Submodule.mem_top
      exact hm
    have hm1 : ∀ m : M, e1_elt • m = 0 := fun m => by rw [← hm2 m, ← mul_smul, h10, zero_smul]
    refine simple_reflexive_case1 hM m₀ hm₀ hJ_kill fun a m => ?_
    let j : RAlg := a - (a.c0 • e1_elt + a.c1 • e2_elt)
    have hj0 := hJ_kill j (by simp [j, sub_def, add_def, smul_def, e1_elt, e2_elt])
      (by simp [j, sub_def, add_def, smul_def, e1_elt, e2_elt]) m
    rw [sub_smul, add_smul, sub_eq_zero] at hj0
    have ha0 : a.c0 • e1_elt = (a.c0 • (1 : RAlg)) * e1_elt := by
      simp only [smul_def, mul_def, one_def, e1_elt]; congr 1 <;> ring
    have ha1 : a.c1 • e2_elt = (a.c1 • (1 : RAlg)) * e2_elt := by
      simp only [smul_def, mul_def, one_def, e2_elt]; congr 1 <;> ring
    rw [hj0, ha0, ha1, mul_smul, mul_smul, hm1 m, smul_zero, zero_add, hm2 m]
  · have hm1 : ∀ m : M, e1_elt • m = m := fun m => by
      have hm : m ∈ M1 := by rw [hM1]; exact Submodule.mem_top
      exact hm
    have hm2 : ∀ m : M, e2_elt • m = 0 := fun m => by rw [← hm1 m, ← mul_smul, h20, zero_smul]
    refine simple_reflexive_case0 hM m₀ hm₀ hJ_kill fun a m => ?_
    let j : RAlg := a - (a.c0 • e1_elt + a.c1 • e2_elt)
    have hj0 := hJ_kill j (by simp [j, sub_def, add_def, smul_def, e1_elt, e2_elt])
      (by simp [j, sub_def, add_def, smul_def, e1_elt, e2_elt]) m
    rw [sub_smul, add_smul, sub_eq_zero] at hj0
    have ha0 : a.c0 • e1_elt = (a.c0 • (1 : RAlg)) * e1_elt := by
      simp only [smul_def, mul_def, one_def, e1_elt]; congr 1 <;> ring
    have ha1 : a.c1 • e2_elt = (a.c1 • (1 : RAlg)) * e2_elt := by
      simp only [smul_def, mul_def, one_def, e2_elt]; congr 1 <;> ring
    rw [hj0, ha0, ha1, mul_smul, mul_smul, hm2 m, smul_zero, add_zero, hm1 m]
  · exfalso
    have hm1 : e1_elt • m₀ = m₀ := by
      have hm : m₀ ∈ M1 := by rw [hM1]; exact Submodule.mem_top
      exact hm
    have hm2 : e2_elt • m₀ = m₀ := by
      have hm : m₀ ∈ M2 := by rw [hM2]; exact Submodule.mem_top
      exact hm
    have hm : m₀ = 0 := by
      calc
        m₀ = e1_elt • m₀ := hm1.symm
        _ = e1_elt • (e2_elt • m₀) := by rw [hm2]
        _ = (e1_elt * e2_elt) • m₀ := by rw [← mul_smul]
        _ = 0 := by rw [h10, zero_smul]
    exact hm₀ hm

end OMA.P_mo_289052

open OMA.P_mo_289052

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289052.main) := by
  intro h
  have : IsArtinianRing ℚ := rat_isArtinianRing
  have : Module.Finite ℚ RAlg := ralg_finite
  exact ralg_not_selfinjective (h ℚ RAlg ralg_simples_reflexive)
