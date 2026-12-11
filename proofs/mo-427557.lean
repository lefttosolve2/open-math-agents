import OMAStatements.S_mo_427557
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_427557
open scoped commutatorElement

namespace OMA.P_mo_427557

/-! ### 1. Regular representation and existence of `IsLeast` -/

private lemma regular_separates (G : Type) [Group G] [Fintype G] :
    SeparatesUpTo G (Fintype.card G) := by
  classical
  let n := Fintype.card G
  let e : G ≃ Fin n := Fintype.equivFin G
  let P : G → Matrix (Fin n) (Fin n) ℂ := fun g i j =>
    if e.symm i = g * e.symm j then 1 else 0
  have hP_one : P 1 = 1 := by
    ext i j
    simp only [P, one_mul, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have hne : e.symm i ≠ e.symm j := fun heq => h (e.symm.injective heq)
      simp [h, hne]
  have hP_mul : ∀ g h : G, P (g * h) = P g * P h := by
    intro g h
    ext i k
    rw [Matrix.mul_apply]
    simp only [P]
    rw [Finset.sum_eq_single (e (h * e.symm k))]
    · simp [mul_assoc]
    · intro j _ hj
      have hne : e.symm j ≠ h * e.symm k := fun heq =>
        hj (by rw [← heq, Equiv.apply_symm_apply])
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  let ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
    { toFun := fun g =>
        { val := P g
          inv := P g⁻¹
          val_inv := by rw [← hP_mul, mul_inv_cancel, hP_one]
          inv_val := by rw [← hP_mul, inv_mul_cancel, hP_one] }
      map_one' := Units.ext hP_one
      map_mul' := fun g h => Units.ext (hP_mul g h) }
  intro g hg
  refine ⟨n, le_rfl, ρ, ?_⟩
  intro h1
  have hmat : P g = (1 : Matrix (Fin n) (Fin n) ℂ) := congrArg Units.val h1
  have hent := congrFun (congrFun hmat (e g)) (e 1)
  have hne : e g ≠ e 1 := fun heq => hg (e.injective heq)
  simp only [P, Equiv.symm_apply_apply, mul_one, ↓reduceIte, Matrix.one_apply, hne] at hent
  exact one_ne_zero hent

private lemma exists_repDim (G : Type) [Group G] [Fintype G] :
    ∃ d : ℕ, d ≤ Fintype.card G ∧ IsLeast {n : ℕ | SeparatesUpTo G n} d := by
  classical
  have hex : ∃ n : ℕ, SeparatesUpTo G n := ⟨Fintype.card G, regular_separates G⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (regular_separates G), Nat.find_spec hex, ?_⟩
  intro n hn
  exact Nat.find_min' hex hn

/-! ### 2. Pontryagin duality characterization of `SeparatesUpTo G 1` -/

private lemma complex_units_divisible (u : ℂˣ) {m : ℕ} (hm : m ≠ 0) :
    ∃ w : ℂˣ, w ^ m = u := by
  let f : Polynomial ℂ := Polynomial.X ^ m - Polynomial.C (u : ℂ)
  have hdeg : f.degree ≠ 0 := by
    have hX : (Polynomial.X ^ m : Polynomial ℂ).degree = (m : WithBot ℕ) :=
      Polynomial.degree_X_pow m
    have hC : (Polynomial.C (u : ℂ)).degree ≤ 0 := Polynomial.degree_C_le
    have hlt : (Polynomial.C (u : ℂ)).degree < (Polynomial.X ^ m : Polynomial ℂ).degree := by
      rw [hX]
      exact lt_of_le_of_lt hC (by exact_mod_cast Nat.pos_of_ne_zero hm)
    rw [show f = Polynomial.X ^ m - Polynomial.C (u : ℂ) from rfl,
      Polynomial.degree_sub_eq_left_of_degree_lt hlt, hX]
    exact_mod_cast hm
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root f hdeg
  have hzm : z ^ m = (u : ℂ) := by
    simp only [f, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
    exact hz
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm] at hzm
    exact u.ne_zero hzm.symm
  refine ⟨Units.mk0 z hz0, Units.ext ?_⟩
  simpa using hzm

private lemma prim_root_unity {k : ℕ} (hk : 2 ≤ k) :
    ∃ ζ : ℂˣ, ζ ^ k = 1 ∧ ∀ m : ℕ, 0 < m → m < k → ζ ^ m ≠ 1 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  let ζ : ℂˣ := Units.mk0 z hz0
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ∀ m : ℕ, ((ζ ^ m : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) := by
    intro m
    simp only [ζ, Units.val_pow_eq_pow_val, Units.val_mk0, z, ← Complex.exp_nat_mul]
    congr 1
    ring
  refine ⟨ζ, Units.ext ?_, fun m hm0 hmk h1 => ?_⟩
  · rw [hpow k, Units.val_one]
    have : 2 * Real.pi * Complex.I * (k : ℂ) / (k : ℂ) = 2 * Real.pi * Complex.I := by
      field_simp [hk_ne]
    rw [this, Complex.exp_two_pi_mul_I]
  · have h1' : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) = 1 := by
      rw [← hpow m, h1, Units.val_one]
    rw [Complex.exp_eq_one_iff] at h1'
    rcases h1' with ⟨n, hn⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hratio : (m : ℂ) / (k : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc 2 * Real.pi * Complex.I * ((m : ℂ) / (k : ℂ))
          = 2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
    have hmul : (m : ℂ) = (n : ℂ) * (k : ℂ) := (div_eq_iff hk_ne).mp hratio
    have hmulZ : (m : ℤ) = n * (k : ℤ) := by
      exact_mod_cast hmul
    have hpos : 0 < n := by
      by_contra hle
      push Not at hle
      have : n * (k : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by omega)
      omega
    have hge : (k : ℤ) ≤ n * (k : ℤ) := le_mul_of_one_le_left (by omega) hpos
    omega

open Classical in
private lemma extend_char_abelian {G : Type} [Group G] [Fintype G]
    (hcomm : ∀ g h : G, g * h = h * g) :
    ∀ (d : ℕ) (H : Subgroup G),
      Fintype.card G - Fintype.card H ≤ d →
      ∀ (χ : H →* ℂˣ), ∃ ψ : G →* ℂˣ, ∀ x : H, ψ x.1 = χ x := by
  classical
  intro d
  induction d with
  | zero =>
    intro H hd χ
    have hle : Fintype.card H ≤ Fintype.card G := Fintype.card_le_of_injective _ Subtype.val_injective
    have heq : Fintype.card H = Fintype.card G := by omega
    have htop : H = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hsurj : Function.Surjective (Subtype.val : H → G) :=
        (Fintype.bijective_iff_injective_and_card (Subtype.val : H → G)).mpr
          ⟨Subtype.val_injective, heq⟩ |>.2
      obtain ⟨y, hy⟩ := hsurj x
      exact hy ▸ y.2
    refine ⟨{ toFun := fun x => χ ⟨x, by rw [htop]; trivial⟩
              map_one' := χ.map_one
              map_mul' := fun x y => χ.map_mul ⟨x, _⟩ ⟨y, _⟩ },
            fun x => by rfl⟩
  | succ d ih =>
    intro H hd χ
    by_cases htop : H = ⊤
    · refine ⟨{ toFun := fun x => χ ⟨x, by rw [htop]; trivial⟩
                map_one' := χ.map_one
                map_mul' := fun x y => χ.map_mul ⟨x, _⟩ ⟨y, _⟩ },
              fun x => by rfl⟩
    · have hex_a : ∃ a : G, a ∉ H := by
        by_contra hall
        push Not at hall
        exact htop (eq_top_iff.mpr fun x _ => hall x)
      obtain ⟨a, ha⟩ := hex_a
      have hex_m : ∃ m : ℕ, 0 < m ∧ a ^ m ∈ H := by
        refine ⟨orderOf a, orderOf_pos a, ?_⟩
        rw [pow_orderOf_eq_one]
        exact H.one_mem
      let m0 := Nat.find hex_m
      have hm0_spec : 0 < m0 ∧ a ^ m0 ∈ H := Nat.find_spec hex_m
      have hm0_pos : 0 < m0 := hm0_spec.1
      have hm0_mem : a ^ m0 ∈ H := hm0_spec.2
      have hm0_dvd : ∀ r : ℤ, a ^ r ∈ H → (m0 : ℤ) ∣ r := by
        intro r hr
        have hrem_mem : a ^ (r % (m0 : ℤ)) ∈ H := by
          have hdiv : a ^ (r % (m0 : ℤ)) = a ^ r * ((a ^ m0) ^ (r / (m0 : ℤ)))⁻¹ := by
            have h1 : (m0 : ℤ) * (r / (m0 : ℤ)) + r % (m0 : ℤ) = r := Int.mul_ediv_add_emod r m0
            rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add]
            congr 1
            omega
          rw [hdiv]
          exact H.mul_mem hr (H.inv_mem (H.zpow_mem hm0_mem _))
        have hnn : 0 ≤ r % (m0 : ℤ) := Int.emod_nonneg r (by omega)
        have hlt : r % (m0 : ℤ) < (m0 : ℤ) := Int.emod_lt_of_pos r (by omega)
        let remN : ℕ := (r % (m0 : ℤ)).toNat
        have hrem_eq : (remN : ℤ) = r % (m0 : ℤ) := Int.toNat_of_nonneg hnn
        have hrem_zero : remN = 0 := by
          by_contra hne
          have hltN : remN < m0 := by omega
          have hmemN : a ^ remN ∈ H := by
            rw [← zpow_natCast, hrem_eq]
            exact hrem_mem
          have hmin := Nat.find_min' hex_m ⟨Nat.pos_of_ne_zero hne, hmemN⟩
          omega
        exact Int.dvd_of_emod_eq_zero (by omega)
      obtain ⟨w, hw⟩ := complex_units_divisible (χ ⟨a ^ m0, hm0_mem⟩) hm0_pos.ne'
      let H' : Subgroup G :=
        { carrier := {x : G | ∃ (h : H) (r : ℤ), x = h.1 * a ^ r}
          one_mem' := ⟨1, 0, by simp⟩
          mul_mem' := by
            rintro _ _ ⟨h1, r1, rfl⟩ ⟨h2, r2, rfl⟩
            refine ⟨h1 * h2, r1 + r2, ?_⟩
            rw [zpow_add, Submonoid.coe_mul]
            calc h1.1 * a ^ r1 * (h2.1 * a ^ r2)
                = h1.1 * (a ^ r1 * h2.1) * a ^ r2 := by group
              _ = h1.1 * (h2.1 * a ^ r1) * a ^ r2 := by rw [hcomm (a ^ r1) h2.1]
              _ = h1.1 * h2.1 * (a ^ r1 * a ^ r2) := by group
          inv_mem' := by
            rintro _ ⟨h, r, rfl⟩
            refine ⟨h⁻¹, -r, ?_⟩
            rw [mul_inv_rev, zpow_neg, Subgroup.coe_inv, hcomm] }
      have hwd : ∀ {h1 h2 : H} {r1 r2 : ℤ},
          h1.1 * a ^ r1 = h2.1 * a ^ r2 → χ h1 * w ^ r1 = χ h2 * w ^ r2 := by
        intro h1 h2 r1 r2 heq
        have har : a ^ (r1 - r2) = h1.1⁻¹ * h2.1 := by
          rw [zpow_sub]
          have hmul : h1.1⁻¹ * (h1.1 * a ^ r1) * (a ^ r2)⁻¹ = h1.1⁻¹ * (h2.1 * a ^ r2) * (a ^ r2)⁻¹ := by
            rw [heq]
          simpa [mul_assoc] using hmul
        have har_mem : a ^ (r1 - r2) ∈ H := by
          rw [har]
          exact H.mul_mem (H.inv_mem h1.2) h2.2
        obtain ⟨q, hq⟩ := hm0_dvd (r1 - r2) har_mem
        have hw_eq : w ^ (r1 - r2) = (χ h1)⁻¹ * χ h2 := by
          rw [hq, zpow_mul, zpow_natCast, hw, ← map_zpow]
          have hsub : (⟨a ^ m0, hm0_mem⟩ : H) ^ q = h1⁻¹ * h2 := by
            apply Subtype.ext
            simp only [Subgroup.coe_zpow, Subgroup.coe_mul, Subgroup.coe_inv]
            rw [← zpow_natCast, ← zpow_mul, ← hq, har]
          rw [hsub, map_mul, map_inv]
        calc χ h1 * w ^ r1 = χ h1 * (w ^ (r1 - r2) * w ^ r2) := by
              rw [← zpow_add, sub_add_cancel]
          _ = χ h1 * ((χ h1)⁻¹ * χ h2 * w ^ r2) := by rw [hw_eq, mul_assoc]
          _ = χ h2 * w ^ r2 := by group
      have hex_rep : ∀ x : H', ∃ (h : H) (r : ℤ), x.1 = h.1 * a ^ r := fun x => x.2
      choose repH repR hrep using hex_rep
      let χ' : H' →* ℂˣ :=
        { toFun := fun x => χ (repH x) * w ^ repR x
          map_one' := by
            have h1 : (repH 1).1 * a ^ repR 1 = (1 : H).1 * a ^ (0 : ℤ) := by
              rw [← hrep 1]; simp
            rw [hwd h1, map_one, zpow_zero, mul_one]
          map_mul' := fun x y => by
            have hxy : (repH (x * y)).1 * a ^ repR (x * y) =
                (repH x * repH y).1 * a ^ (repR x + repR y) := by
              rw [← hrep (x * y), Subgroup.coe_mul, hrep x, hrep y, zpow_add, Subgroup.coe_mul]
              calc (repH x).1 * a ^ repR x * ((repH y).1 * a ^ repR y)
                  = (repH x).1 * (a ^ repR x * (repH y).1) * a ^ repR y := by group
                _ = (repH x).1 * ((repH y).1 * a ^ repR x) * a ^ repR y := by rw [hcomm (a ^ repR x) (repH y).1]
                _ = (repH x).1 * (repH y).1 * (a ^ repR x * a ^ repR y) := by group
            rw [hwd hxy, map_mul, zpow_add]
            exact mul_mul_mul_comm _ _ _ _ }
      have hH_le : H ≤ H' := fun x hx => ⟨⟨x, hx⟩, 0, by simp⟩
      have hcard_lt : Fintype.card H < Fintype.card H' := by
        refine Fintype.card_lt_of_injective_not_surjective
          (fun x : H => (⟨x.1, hH_le x.2⟩ : H'))
          (fun x y h => Subtype.ext (congrArg (Subtype.val : H' → G) h)) ?_
        intro hsurj
        have haH' : a ∈ H' := ⟨1, 1, by simp⟩
        obtain ⟨x, hx⟩ := hsurj ⟨a, haH'⟩
        have hxa : x.1 = a := congrArg Subtype.val hx
        exact ha (hxa ▸ x.2)
      have hle_G : Fintype.card H' ≤ Fintype.card G :=
        Fintype.card_le_of_injective _ Subtype.val_injective
      obtain ⟨ψ, hψ⟩ := ih H' (by omega) χ'
      refine ⟨ψ, fun x => ?_⟩
      have hxH' : x.1 ∈ H' := hH_le x.2
      rw [hψ ⟨x.1, hxH'⟩]
      have hrep_x : (repH ⟨x.1, hxH'⟩).1 * a ^ repR ⟨x.1, hxH'⟩ = x.1 * a ^ (0 : ℤ) := by
        rw [← hrep ⟨x.1, hxH'⟩]; simp
      have := hwd hrep_x
      simpa [χ'] using this

private lemma separatesUpTo_one_iff (G : Type) [Group G] [Fintype G] :
    SeparatesUpTo G 1 ↔ ∀ g h : G, g * h = h * g := by
  constructor
  · intro hsep g h
    by_contra hne
    have hc : g * h * g⁻¹ * h⁻¹ ≠ 1 := by
      intro h1
      apply hne
      calc g * h = g * h * g⁻¹ * h⁻¹ * (h * g) := by group
        _ = 1 * (h * g) := by rw [h1]
        _ = h * g := one_mul _
    obtain ⟨d, hd, ρ, hρ⟩ := hsep _ hc
    have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with rfl | rfl
    · exact hρ (Subsingleton.elim _ _)
    · apply hρ
      have hcommGL : ∀ A B : Matrix.GeneralLinearGroup (Fin 1) ℂ, A * B = B * A := by
        intro A B
        apply Units.ext
        ext i j
        fin_cases i; fin_cases j
        simp [Matrix.mul_apply, mul_comm]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcommGL (ρ g) (ρ h)]
      group
  · intro hcomm g hg
    let k := orderOf g
    have hk_pos : 0 < k := orderOf_pos g
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      exact hg (orderOf_eq_one_iff.mp hk1)
    obtain ⟨ζ, hζk, hζmin⟩ := prim_root_unity hk_ge2
    let H : Subgroup G := Subgroup.zpowers g
    have hwd : ∀ {r1 r2 : ℤ}, g ^ r1 = g ^ r2 → ζ ^ r1 = ζ ^ r2 := by
      intro r1 r2 heq
      have hdiff : g ^ (r1 - r2) = 1 := by
        rw [zpow_sub, heq, mul_inv_cancel]
      have hdvd : (k : ℤ) ∣ (r1 - r2) := orderOf_dvd_iff_zpow_eq_one.mpr hdiff
      obtain ⟨q, hq⟩ := hdvd
      have hζdiff : ζ ^ (r1 - r2) = 1 := by
        rw [hq, zpow_mul, zpow_natCast, hζk, one_zpow]
      calc ζ ^ r1 = ζ ^ (r1 - r2) * ζ ^ r2 := by rw [← zpow_add, sub_add_cancel]
        _ = 1 * ζ ^ r2 := by rw [hζdiff]
        _ = ζ ^ r2 := one_mul _
    have hex_r : ∀ x : H, ∃ r : ℤ, g ^ r = x.1 := fun x => x.2
    choose repR hrepR using hex_r
    let χ : H →* ℂˣ :=
      { toFun := fun x => ζ ^ repR x
        map_one' := by
          have h1 : g ^ repR 1 = g ^ (0 : ℤ) := by rw [hrepR 1]; simp
          rw [hwd h1, zpow_zero]
        map_mul' := fun x y => by
          have hxy : g ^ repR (x * y) = g ^ (repR x + repR y) := by
            rw [hrepR (x * y), zpow_add, hrepR x, hrepR y]; rfl
          rw [hwd hxy, zpow_add] }
    obtain ⟨ψ, hψ⟩ := extend_char_abelian hcomm (Fintype.card G) H (Nat.sub_le _ _) χ
    let ρ : G →* Matrix.GeneralLinearGroup (Fin 1) ℂ :=
      { toFun := fun x =>
          { val := Matrix.of fun _ _ => (ψ x : ℂ)
            inv := Matrix.of fun _ _ => ((ψ x)⁻¹ : ℂ)
            val_inv := by
              ext i j; fin_cases i; fin_cases j
              simp [Matrix.mul_apply]
            inv_val := by
              ext i j; fin_cases i; fin_cases j
              simp [Matrix.mul_apply] }
        map_one' := by
          apply Units.ext; ext i j; fin_cases i; fin_cases j; simp
        map_mul' := fun x y => by
          apply Units.ext; ext i j; fin_cases i; fin_cases j
          simp [Matrix.mul_apply] }
    refine ⟨1, le_rfl, ρ, ?_⟩
    intro h1
    have hmat := congrArg Units.val h1
    have hent := congrFun (congrFun hmat 0) 0
    have hψg1 : ψ g = 1 := Units.ext (by simpa [ρ] using hent)
    have hgH : g ∈ H := ⟨1, zpow_one g⟩
    have hχg : χ ⟨g, hgH⟩ = ζ := by
      have h1r : g ^ repR ⟨g, hgH⟩ = g ^ (1 : ℤ) := by rw [hrepR ⟨g, hgH⟩, zpow_one]
      have := hwd h1r
      simpa [χ] using this
    have hζ1 : ζ = 1 := by
      rw [← hχg, ← hψ ⟨g, hgH⟩, hψg1]
    exact hζmin 1 zero_lt_one (by omega) (by simpa using hζ1)

/-! ### 3. Direct product property -/

private lemma separatesUpTo_prod (G H : Type) [Group G] [Group H] (n : ℕ) :
    SeparatesUpTo (G × H) n ↔ SeparatesUpTo G n ∧ SeparatesUpTo H n := by
  constructor
  · intro hGH
    constructor
    · intro g hg
      have hne : (g, (1 : H)) ≠ 1 := fun h => hg (congrArg Prod.fst h)
      obtain ⟨d, hd, ρ, hρ⟩ := hGH (g, 1) hne
      exact ⟨d, hd, ρ.comp (MonoidHom.inl G H), hρ⟩
    · intro h hh
      have hne : ((1 : G), h) ≠ 1 := fun h0 => hh (congrArg Prod.snd h0)
      obtain ⟨d, hd, ρ, hρ⟩ := hGH (1, h) hne
      exact ⟨d, hd, ρ.comp (MonoidHom.inr G H), hρ⟩
  · rintro ⟨hG, hH⟩ ⟨g, h⟩ hgh
    by_cases hg : g ≠ 1
    · obtain ⟨d, hd, ρ, hρ⟩ := hG g hg
      exact ⟨d, hd, ρ.comp (MonoidHom.fst G H), hρ⟩
    · push Not at hg
      have hh : h ≠ 1 := fun hh1 => hgh (Prod.ext hg hh1)
      obtain ⟨d, hd, ρ, hρ⟩ := hH h hh
      exact ⟨d, hd, ρ.comp (MonoidHom.snd G H), hρ⟩

/-! ### 4. Finite Heisenberg group `H₃(𝔽_p)` and exact representation dimension `p` -/

private structure Heis (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p
  deriving DecidableEq

private lemma heis_ext {p : ℕ} {x y : Heis p} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) :
    x = y := by
  cases x; cases y; simp_all

private instance heisFintype (p : ℕ) [NeZero p] : Fintype (Heis p) :=
  Fintype.ofEquiv (ZMod p × ZMod p × ZMod p)
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      invFun := fun x => (x.a, x.b, x.c)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private instance heisGroup (p : ℕ) : Group (Heis p) where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc x y z := by
    apply heis_ext
    · change (x.a + y.a) + z.a = x.a + (y.a + z.a); ring
    · change (x.b + y.b) + z.b = x.b + (y.b + z.b); ring
    · change (x.c + y.c + x.a * y.b) + z.c + (x.a + y.a) * z.b =
        x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b); ring
  one_mul x := by
    apply heis_ext
    · change 0 + x.a = x.a; ring
    · change 0 + x.b = x.b; ring
    · change 0 + x.c + 0 * x.b = x.c; ring
  mul_one x := by
    apply heis_ext
    · change x.a + 0 = x.a; ring
    · change x.b + 0 = x.b; ring
    · change x.c + 0 + x.a * 0 = x.c; ring
  inv_mul_cancel x := by
    apply heis_ext
    · change -x.a + x.a = 0; ring
    · change -x.b + x.b = 0; ring
    · change (-x.c + x.a * x.b) + x.c + -x.a * x.b = 0; ring

@[simp] private lemma heis_mul_a (p : ℕ) (x y : Heis p) : (x * y).a = x.a + y.a := rfl
@[simp] private lemma heis_mul_b (p : ℕ) (x y : Heis p) : (x * y).b = x.b + y.b := rfl
@[simp] private lemma heis_mul_c (p : ℕ) (x y : Heis p) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] private lemma heis_one_a (p : ℕ) : (1 : Heis p).a = 0 := rfl
@[simp] private lemma heis_one_b (p : ℕ) : (1 : Heis p).b = 0 := rfl
@[simp] private lemma heis_one_c (p : ℕ) : (1 : Heis p).c = 0 := rfl
@[simp] private lemma heis_inv_a (p : ℕ) (x : Heis p) : x⁻¹.a = -x.a := rfl
@[simp] private lemma heis_inv_b (p : ℕ) (x : Heis p) : x⁻¹.b = -x.b := rfl
@[simp] private lemma heis_inv_c (p : ℕ) (x : Heis p) : x⁻¹.c = -x.c + x.a * x.b := rfl

private lemma heis_card (p : ℕ) [NeZero p] : Fintype.card (Heis p) = p ^ 3 := by
  have h1 : Fintype.card (Heis p) = Fintype.card (ZMod p × ZMod p × ZMod p) :=
    Fintype.card_congr
      { toFun := fun x => (x.a, x.b, x.c)
        invFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Fintype.card_prod, Fintype.card_prod, ZMod.card]
  ring

private lemma heis_commutator_eq (p : ℕ) (x y : Heis p) :
    ⁅x, y⁆ = ⟨0, 0, x.a * y.b - y.a * x.b⟩ := by
  change x * y * x⁻¹ * y⁻¹ = _
  apply heis_ext <;> simp
  ring

private lemma heis_central_mem (p : ℕ) (c : ZMod p) :
    (⟨0, 0, c⟩ : Heis p) ∈ Subgroup.center (Heis p) := by
  rw [Subgroup.mem_center_iff]
  intro y
  apply heis_ext <;> simp
  ring

private lemma heis_commutator_le_center (p : ℕ) :
    commutator (Heis p) ≤ Subgroup.center (Heis p) := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  rw [heis_commutator_eq]
  exact heis_central_mem p _

private lemma heis_commutator_ne_bot {p : ℕ} (hp : Nat.Prime p) :
    commutator (Heis p) ≠ ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  intro hbot
  let x : Heis p := ⟨1, 0, 0⟩
  let y : Heis p := ⟨0, 1, 0⟩
  have hmem : ⁅x, y⁆ ∈ commutator (Heis p) := Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  rw [hbot, Subgroup.mem_bot, heis_commutator_eq] at hmem
  have h10 : (1 : ZMod p) = 0 := by
    have := congrArg Heis.c hmem
    simp [x, y] at this
  exact one_ne_zero h10

private lemma heis_schrodinger_faithful {p : ℕ} (hp : Nat.Prime p) :
    SeparatesUpTo (Heis p) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ge2 : 2 ≤ p := hp.two_le
  obtain ⟨ζ, hζp, hζmin⟩ := prim_root_unity hp_ge2
  have hζ_zmod : ∀ u v : ZMod p, ζ ^ (u + v).val = ζ ^ u.val * ζ ^ v.val := by
    intro u v
    have hval : (u + v).val = (u.val + v.val) % p := ZMod.val_add u v
    rw [hval, ← pow_add]
    have hdiv := Nat.div_add_mod (u.val + v.val) p
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hζp, one_pow, one_mul]
  let M : Heis p → Matrix (Fin p) (Fin p) ℂ := fun x i j =>
    if (i : ZMod p) = (j : ZMod p) + x.b then
      ((ζ ^ (x.c + x.a * (j : ZMod p)).val : ℂˣ) : ℂ)
    else 0
  have hM_one : M 1 = 1 := by
    ext i j
    simp only [M, Matrix.one_apply]
    change (if (i : ZMod p) = (j : ZMod p) + 0 then ((ζ ^ ((0 : ZMod p) + 0 * (j : ZMod p)).val : ℂˣ) : ℂ) else 0) =
      if i = j then 1 else 0
    have hcast : ((i : ZMod p) = (j : ZMod p)) ↔ i = j := by
      constructor
      · intro h
        apply Fin.ext
        have hi : (i : ZMod p).val = i.val := ZMod.val_natCast_of_lt i.isLt
        have hj : (j : ZMod p).val = j.val := ZMod.val_natCast_of_lt j.isLt
        rw [← hi, ← hj, h]
      · intro h; rw [h]
    simp [hcast]
  have hM_mul : ∀ x y : Heis p, M (x * y) = M x * M y := by
    intro x y
    ext i j
    rw [Matrix.mul_apply]
    simp only [M]
    let k0 : Fin p := ⟨((j : ZMod p) + y.b).val, ZMod.val_lt _⟩
    have hk0 : (k0 : ZMod p) = (j : ZMod p) + y.b := by
      simp [k0]
    rw [Finset.sum_eq_single k0]
    · rw [hk0, if_pos rfl]
      change (if (i : ZMod p) = (j : ZMod p) + (x.b + y.b) then
          ((ζ ^ ((x.c + y.c + x.a * y.b) + (x.a + y.a) * (j : ZMod p)).val : ℂˣ) : ℂ) else 0) =
        (if (i : ZMod p) = (j : ZMod p) + y.b + x.b then
          ((ζ ^ (x.c + x.a * ((j : ZMod p) + y.b)).val : ℂˣ) : ℂ) else 0) *
        ((ζ ^ (y.c + y.a * (j : ZMod p)).val : ℂˣ) : ℂ)
      have hcond : ((j : ZMod p) + (x.b + y.b)) = ((j : ZMod p) + y.b + x.b) := by ring
      rw [hcond]
      split_ifs with h
      · have hexp : (x.c + y.c + x.a * y.b) + (x.a + y.a) * (j : ZMod p) =
            (x.c + x.a * ((j : ZMod p) + y.b)) + (y.c + y.a * (j : ZMod p)) := by ring
        rw [hexp, hζ_zmod, Units.val_mul]
      · rw [zero_mul]
    · intro k _ hk
      have hne : (k : ZMod p) ≠ (j : ZMod p) + y.b := by
        intro heq
        apply hk
        apply Fin.ext
        have hkval : (k : ZMod p).val = k.val := ZMod.val_natCast_of_lt k.isLt
        rw [← hkval, heq]
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  let ρ : Heis p →* Matrix.GeneralLinearGroup (Fin p) ℂ :=
    { toFun := fun x =>
        { val := M x
          inv := M x⁻¹
          val_inv := by rw [← hM_mul, mul_inv_cancel, hM_one]
          inv_val := by rw [← hM_mul, inv_mul_cancel, hM_one] }
      map_one' := Units.ext hM_one
      map_mul' := fun x y => Units.ext (hM_mul x y) }
  intro x hx
  refine ⟨p, le_rfl, ρ, ?_⟩
  intro h1
  have hmat : M x = (1 : Matrix (Fin p) (Fin p) ℂ) := congrArg Units.val h1
  let j0 : Fin p := ⟨0, hp.pos⟩
  let iB : Fin p := ⟨x.b.val, ZMod.val_lt _⟩
  have hb0 : x.b = 0 := by
    have hent := congrFun (congrFun hmat iB) j0
    have hiB : (iB : ZMod p) = (j0 : ZMod p) + x.b := by simp [iB, j0]
    simp only [M, hiB, ↓reduceIte, Matrix.one_apply] at hent
    have hne0 : ((ζ ^ (x.c + x.a * (j0 : ZMod p)).val : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have hiBj0 : iB = j0 := by
      by_contra hne
      rw [if_neg hne] at hent
      exact hne0 hent
    have hval0 : x.b.val = 0 := congrArg Fin.val hiBj0
    exact (ZMod.val_eq_zero x.b).mp hval0
  have hc0 : x.c = 0 := by
    have hent := congrFun (congrFun hmat j0) j0
    simp only [M, hb0, add_zero, ↓reduceIte, Matrix.one_apply] at hent
    have hj0z : (j0 : ZMod p) = 0 := by change ((0 : ℕ) : ZMod p) = 0; simp
    rw [hj0z, mul_zero, add_zero] at hent
    have hζc : ζ ^ x.c.val = 1 := Units.ext hent
    by_contra hne
    have hpos : 0 < x.c.val := Nat.pos_of_ne_zero fun h0 => hne ((ZMod.val_eq_zero x.c).mp h0)
    exact hζmin x.c.val hpos (ZMod.val_lt x.c) hζc
  have ha0 : x.a = 0 := by
    let j1 : Fin p := ⟨1, hp.one_lt⟩
    have hent := congrFun (congrFun hmat j1) j1
    simp only [M, hb0, add_zero, ↓reduceIte, Matrix.one_apply] at hent
    have hj1z : (j1 : ZMod p) = 1 := by change ((1 : ℕ) : ZMod p) = 1; simp
    rw [hj1z, hc0, mul_one, zero_add] at hent
    have hζa : ζ ^ x.a.val = 1 := Units.ext hent
    by_contra hne
    have hpos : 0 < x.a.val := Nat.pos_of_ne_zero fun h0 => hne ((ZMod.val_eq_zero x.a).mp h0)
    exact hζmin x.a.val hpos (ZMod.val_lt x.a) hζa
  exact hx (heis_ext ha0 hb0 hc0)

private lemma heis_lower_bound {p : ℕ} (hp : Nat.Prime p) {n : ℕ}
    (hsep : SeparatesUpTo (Heis p) n) : p ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  let z : Heis p := ⟨0, 0, 1⟩
  let x : Heis p := ⟨1, 0, 0⟩
  let y : Heis p := ⟨0, 1, 0⟩
  have hz_ne1 : z ≠ 1 := by
    intro h
    have h10 : (1 : ZMod p) = 0 := congrArg Heis.c h
    exact one_ne_zero h10
  obtain ⟨d, hd, ρ, hρz⟩ := hsep z hz_ne1
  -- Show `p ≤ d` via eigenspace determinant of the commutator relation `x * y = z * y * x`
  have hz_pow : z ^ p = 1 := by
    have hpow : ∀ k : ℕ, z ^ k = ⟨0, 0, (k : ZMod p)⟩ := by
      intro k
      induction k with
      | zero =>
        apply heis_ext <;> simp
      | succ k ih =>
        rw [pow_succ, ih]
        apply heis_ext <;> simp [z]
    rw [hpow p, ZMod.natCast_self]
    rfl
  have hxy_rel : x * y = z * y * x := by
    apply heis_ext <;> simp [x, y, z]
  have hzx : z * x = x * z := (Subgroup.mem_center_iff.mp (heis_central_mem p 1) x).symm
  have hzy : z * y = y * z := (Subgroup.mem_center_iff.mp (heis_central_mem p 1) y).symm
  let Φ := Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin d)
  let TZ : Module.End ℂ (Fin d → ℂ) := Φ (ρ z).val
  let TX : Module.End ℂ (Fin d → ℂ) := Φ (ρ x).val
  let TY : Module.End ℂ (Fin d → ℂ) := Φ (ρ y).val
  let TXi : Module.End ℂ (Fin d → ℂ) := Φ (ρ x).inv
  let TYi : Module.End ℂ (Fin d → ℂ) := Φ (ρ y).inv
  have hTZ_pow : TZ ^ p = 1 := by
    have hmat : (ρ z).val ^ p = (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h1 : (ρ z) ^ p = 1 := by rw [← map_pow, hz_pow, map_one]
      simpa using congrArg Units.val h1
    rw [show TZ ^ p = Φ ((ρ z).val ^ p) from (map_pow Φ _ p).symm, hmat, map_one]
  have hTZ_ne1 : TZ ≠ 1 := by
    intro h1
    apply hρz
    apply Units.ext
    exact Φ.injective (by rw [Units.val_one, map_one]; exact h1)
  -- `W := range (TZ - 1)` is a nontrivial `TZ`-invariant subspace
  let W : Submodule ℂ (Fin d → ℂ) := LinearMap.range (TZ - 1)
  have hW_nt : Nontrivial W := by
    have hex : ∃ v : Fin d → ℂ, (TZ - 1) v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hTZ_ne1
      refine LinearMap.ext fun v => ?_
      have := hall v
      simp only [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at this
      exact this
    obtain ⟨v, hv⟩ := hex
    exact ⟨⟨⟨(TZ - 1) v, ⟨v, rfl⟩⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  have hW_inv : ∀ w ∈ W, TZ w ∈ W := by
    rintro _ ⟨u, rfl⟩
    refine ⟨TZ u, ?_⟩
    simp [LinearMap.sub_apply]
  let TW : Module.End ℂ W := LinearMap.restrict TZ hW_inv
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue TW
  obtain ⟨w, hw_mem, hw_ne⟩ := hlam.exists_hasEigenvector
  have hTZw : TZ w.1 = lam • w.1 := by
    have h1 : TW w = lam • w := Module.End.mem_eigenspace_iff.mp hw_mem
    exact congrArg Subtype.val h1
  have hw1_ne : w.1 ≠ 0 := fun h => hw_ne (Subtype.ext h)
  -- `lam ≠ 1`: if `lam = 1`, then `w = (TZ - 1) u` gives `TZ^k u = u + k • w`, contradicting `TZ^p = 1`
  have hlam_ne1 : lam ≠ 1 := by
    intro h1
    rw [h1, one_smul] at hTZw
    rcases w.2 with ⟨u, hu⟩
    have hpow_u : ∀ k : ℕ, (TZ ^ k) u = u + (k : ℂ) • w.1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, hTZw]
        have hTu : TZ u = u + w.1 := by
          have : TZ u - u = w.1 := hu
          rw [← this]; abel
        rw [hTu, Nat.cast_succ, add_smul, one_smul]
        abel
    have hup := hpow_u p
    rw [hTZ_pow, Module.End.one_apply] at hup
    have hpw : (p : ℂ) • w.1 = 0 := by
      have : u + (p : ℂ) • w.1 = u + 0 := by rw [add_zero]; exact hup.symm
      exact add_left_cancel this
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rcases smul_eq_zero.mp hpw with h | h
    · exact hpC h
    · exact hw1_ne h
  -- `lam ^ p = 1`
  have hlam_pow : lam ^ p = 1 := by
    have hpow_w : ∀ k : ℕ, (TZ ^ k) w.1 = lam ^ k • w.1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hTZw, smul_smul, ← pow_succ]
    have hwp := hpow_w p
    rw [hTZ_pow, Module.End.one_apply] at hwp
    have hsub : (lam ^ p - 1) • w.1 = 0 := by
      rw [sub_smul, one_smul, ← hwp, sub_self]
    rcases smul_eq_zero.mp hsub with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hw1_ne
  -- Let `E := eigenspace TZ lam`; it is nontrivial and preserved by `TX, TY, TXi, TYi`
  let E : Submodule ℂ (Fin d → ℂ) := Module.End.eigenspace TZ lam
  have hE_nt : Nontrivial E := ⟨⟨⟨w.1, Module.End.mem_eigenspace_iff.mpr hTZw⟩, 0,
    fun h => hw1_ne (congrArg Subtype.val h)⟩⟩
  have hTZ_comm_TX : TZ * TX = TX * TZ := by
    have hm : (ρ z).val * (ρ x).val = (ρ x).val * (ρ z).val := by
      have h1 : ρ z * ρ x = ρ x * ρ z := by rw [← map_mul, ← map_mul, hzx]
      simpa using congrArg Units.val h1
    rw [show TZ * TX = Φ ((ρ z).val * (ρ x).val) from (map_mul Φ _ _).symm, hm, map_mul]
  have hTZ_comm_TY : TZ * TY = TY * TZ := by
    have hm : (ρ z).val * (ρ y).val = (ρ y).val * (ρ z).val := by
      have h1 : ρ z * ρ y = ρ y * ρ z := by rw [← map_mul, ← map_mul, hzy]
      simpa using congrArg Units.val h1
    rw [show TZ * TY = Φ ((ρ z).val * (ρ y).val) from (map_mul Φ _ _).symm, hm, map_mul]
  have hTZ_comm_TXi : TZ * TXi = TXi * TZ := by
    have hm : (ρ z).val * (ρ x).inv = (ρ x).inv * (ρ z).val := by
      have h1 : ρ z * (ρ x)⁻¹ = (ρ x)⁻¹ * ρ z := by
        have hzx' : ρ z * ρ x = ρ x * ρ z := by rw [← map_mul, ← map_mul, hzx]
        calc ρ z * (ρ x)⁻¹ = (ρ x)⁻¹ * (ρ x * ρ z) * (ρ x)⁻¹ := by group
          _ = (ρ x)⁻¹ * (ρ z * ρ x) * (ρ x)⁻¹ := by rw [← hzx']
          _ = (ρ x)⁻¹ * ρ z := by group
      simpa using congrArg Units.val h1
    rw [show TZ * TXi = Φ ((ρ z).val * (ρ x).inv) from (map_mul Φ _ _).symm, hm, map_mul]
  have hTZ_comm_TYi : TZ * TYi = TYi * TZ := by
    have hm : (ρ z).val * (ρ y).inv = (ρ y).inv * (ρ z).val := by
      have h1 : ρ z * (ρ y)⁻¹ = (ρ y)⁻¹ * ρ z := by
        have hzy' : ρ z * ρ y = ρ y * ρ z := by rw [← map_mul, ← map_mul, hzy]
        calc ρ z * (ρ y)⁻¹ = (ρ y)⁻¹ * (ρ y * ρ z) * (ρ y)⁻¹ := by group
          _ = (ρ y)⁻¹ * (ρ z * ρ y) * (ρ y)⁻¹ := by rw [← hzy']
          _ = (ρ y)⁻¹ * ρ z := by group
      simpa using congrArg Units.val h1
    rw [show TZ * TYi = Φ ((ρ z).val * (ρ y).inv) from (map_mul Φ _ _).symm, hm, map_mul]
  have hE_inv : ∀ (T : Module.End ℂ (Fin d → ℂ)), TZ * T = T * TZ → ∀ v ∈ E, T v ∈ E := by
    intro T hcomm v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    calc TZ (T v) = (TZ * T) v := rfl
      _ = (T * TZ) v := by rw [hcomm]
      _ = T (TZ v) := rfl
      _ = T (lam • v) := by rw [hv]
      _ = lam • T v := map_smul T lam v
  let fX : Module.End ℂ E := LinearMap.restrict TX (hE_inv TX hTZ_comm_TX)
  let fY : Module.End ℂ E := LinearMap.restrict TY (hE_inv TY hTZ_comm_TY)
  let fXi : Module.End ℂ E := LinearMap.restrict TXi (hE_inv TXi hTZ_comm_TXi)
  let fYi : Module.End ℂ E := LinearMap.restrict TYi (hE_inv TYi hTZ_comm_TYi)
  let fZ : Module.End ℂ E := LinearMap.restrict TZ (hE_inv TZ rfl)
  have hfX_inv : fX * fXi = 1 := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have hmul : TX * TXi = 1 := by
      rw [show TX * TXi = Φ ((ρ x).val * (ρ x).inv) from (map_mul Φ _ _).symm, Units.val_inv, map_one]
    exact congrFun (congrArg DFunLike.coe hmul) v.1
  have hfY_inv : fY * fYi = 1 := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have hmul : TY * TYi = 1 := by
      rw [show TY * TYi = Φ ((ρ y).val * (ρ y).inv) from (map_mul Φ _ _).symm, Units.val_inv, map_one]
    exact congrFun (congrArg DFunLike.coe hmul) v.1
  have hf_rel : fX * fY = fZ * fY * fX := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have hmul : TX * TY = TZ * TY * TX := by
      have h1 : ρ x * ρ y = ρ z * ρ y * ρ x := by
        rw [← map_mul, ← map_mul, ← map_mul, hxy_rel]
      have hm : (ρ x).val * (ρ y).val = (ρ z).val * (ρ y).val * (ρ x).val := by
        simpa using congrArg Units.val h1
      rw [show TX * TY = Φ ((ρ x).val * (ρ y).val) from (map_mul Φ _ _).symm, hm, map_mul, map_mul]
    exact congrFun (congrArg DFunLike.coe hmul) v.1
  have hdetX_ne : LinearMap.det fX ≠ 0 := by
    intro h0
    have h1 := congrArg LinearMap.det hfX_inv
    rw [map_mul, map_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hdetY_ne : LinearMap.det fY ≠ 0 := by
    intro h0
    have h1 := congrArg LinearMap.det hfY_inv
    rw [map_mul, map_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hdetZ : LinearMap.det fZ = 1 := by
    have h1 := congrArg LinearMap.det hf_rel
    rw [map_mul, map_mul, map_mul] at h1
    have h2 : LinearMap.det fZ * (LinearMap.det fY * LinearMap.det fX) =
        1 * (LinearMap.det fY * LinearMap.det fX) := by
      rw [one_mul]
      calc LinearMap.det fZ * (LinearMap.det fY * LinearMap.det fX)
          = LinearMap.det fZ * LinearMap.det fY * LinearMap.det fX := (mul_assoc _ _ _).symm
        _ = LinearMap.det fX * LinearMap.det fY := h1.symm
        _ = LinearMap.det fY * LinearMap.det fX := mul_comm _ _
    exact mul_right_cancel₀ (mul_ne_zero hdetY_ne hdetX_ne) h2
  have hfZ_smul : fZ = lam • LinearMap.id := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    exact Module.End.mem_eigenspace_iff.mp v.2
  let m := Module.finrank ℂ E
  have hlam_pow_m : lam ^ m = 1 := by
    rw [hfZ_smul, LinearMap.det_smul, LinearMap.det_id, mul_one] at hdetZ
    exact hdetZ
  have hm_pos : 0 < m := Module.finrank_pos
  have hm_le_d : m ≤ d := by
    have := Submodule.finrank_le E
    simpa [Module.finrank_fin_fun] using this
  have hp_le_m : p ≤ m := by
    by_contra hlt
    push Not at hlt
    have hcop : Nat.Coprime m p := ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hm_pos hlt)).symm
    have hord_m : orderOf lam ∣ m := orderOf_dvd_of_pow_eq_one hlam_pow_m
    have hord_p : orderOf lam ∣ p := orderOf_dvd_of_pow_eq_one hlam_pow
    have hord_1 : orderOf lam ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_m hord_p
    have hord_eq1 : orderOf lam = 1 := Nat.dvd_one.mp hord_1
    exact hlam_ne1 (orderOf_eq_one_iff.mp hord_eq1)
  omega

end OMA.P_mo_427557

theorem OMA.solution : type_of% @OMA.S_mo_427557.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_427557.exists_repDim
  · exact OMA.P_mo_427557.separatesUpTo_one_iff
  · exact OMA.P_mo_427557.separatesUpTo_prod
  · intro p hp
    have : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨OMA.P_mo_427557.Heis p, inferInstance, inferInstance,
      OMA.P_mo_427557.heis_card p,
      OMA.P_mo_427557.heis_commutator_le_center p,
      OMA.P_mo_427557.heis_commutator_ne_bot hp,
      OMA.P_mo_427557.heis_schrodinger_faithful hp,
      fun _ hn => OMA.P_mo_427557.heis_lower_bound hp hn⟩
