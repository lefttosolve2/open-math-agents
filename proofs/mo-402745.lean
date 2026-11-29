import OMAStatements.S_mo_402745

namespace OMA.S_mo_402745_proof

open scoped BigOperators

section Helpers

variable {p : ℕ} [Fact p.Prime]

private def sgn (u v : ZMod p) : ZMod p :=
  if v.val ≤ u.val then 1 else -1

private lemma abs_val_sub_cast_zmod (u v : ZMod p) :
    ((|(u.val : ℤ) - (v.val : ℤ)| : ℤ) : ZMod p) = sgn u v * (u - v) := by
  unfold sgn
  split_ifs with h
  · have h0 : (0 : ℤ) ≤ (u.val : ℤ) - (v.val : ℤ) := by omega
    rw [abs_of_nonneg h0, one_mul]
    push_cast
    simp
  · have h0 : (u.val : ℤ) - (v.val : ℤ) < 0 := by omega
    rw [abs_of_neg h0]
    push_cast
    simp

private lemma val_add_one_of_ne_neg_one (x : ZMod p) (hx : x ≠ -1) :
    (x + 1).val = x.val + 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hlt : x.val + 1 < p := by
    have hxlt : x.val < p := x.val_lt
    by_contra hge
    have hval : x.val = p - 1 := by omega
    apply hx
    have h1 : (x.val : ZMod p) + 1 = 0 := by
      rw [hval]
      have : ((p - 1 : ℕ) : ZMod p) + 1 = (p : ZMod p) := by
        rw [Nat.cast_sub hp, Nat.cast_one]
        ring
      rw [this, ZMod.natCast_self]
    rw [ZMod.natCast_zmod_val] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hcast : ((x.val + 1 : ℕ) : ZMod p) = x + 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

private lemma val_neg_one_eq : (-1 : ZMod p).val = p - 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma sgn_add_one (u v : ZMod p) (huv : u ≠ v) :
    sgn (u + 1) (v + 1) =
      (if v = -1 then (-1 : ZMod p) else 1) *
      (if u = -1 then (-1 : ZMod p) else 1) * sgn u v := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  by_cases hu : u = -1
  · have hv : v ≠ -1 := fun h => huv (hu.trans h.symm)
    rw [if_neg hv, if_pos hu, one_mul]
    have hu1 : u + 1 = 0 := by rw [hu, neg_add_cancel]
    have hv1 : (v + 1).val = v.val + 1 := val_add_one_of_ne_neg_one v hv
    have huv_le : v.val ≤ u.val := by
      rw [hu, val_neg_one_eq]
      have := v.val_lt
      omega
    have hnot : ¬ (v + 1).val ≤ (u + 1).val := by
      rw [hu1, ZMod.val_zero, hv1]
      omega
    simp [sgn, huv_le, hnot]
  · by_cases hv : v = -1
    · rw [if_pos hv, if_neg hu, mul_one]
      have hv1 : v + 1 = 0 := by rw [hv, neg_add_cancel]
      have hnot : ¬ v.val ≤ u.val := by
        rw [hv, val_neg_one_eq]
        have hne : u.val ≠ p - 1 := by
          intro heq
          apply hu
          have h1 : (u.val : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by rw [heq]
          rw [ZMod.natCast_zmod_val, Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub] at h1
          exact h1
        have := u.val_lt
        omega
      have hle : (v + 1).val ≤ (u + 1).val := by
        rw [hv1, ZMod.val_zero]
        exact Nat.zero_le _
      simp [sgn, hnot, hle]
    · rw [if_neg hv, if_neg hu, one_mul, one_mul]
      have hu1 : (u + 1).val = u.val + 1 := val_add_one_of_ne_neg_one u hu
      have hv1 : (v + 1).val = v.val + 1 := val_add_one_of_ne_neg_one v hv
      simp [sgn, hu1, hv1]

private def weight (τ : Equiv.Perm (ZMod p)) : ZMod p :=
  ∏ x : ZMod p, ((|((τ x).val : ℤ) - (x.val : ℤ)| : ℤ) : ZMod p)

private def shift (k : ZMod p) : Equiv.Perm (ZMod p) :=
  Equiv.addRight k

private lemma shift_apply (k x : ZMod p) : shift k x = x + k := rfl

private lemma shift_zero : shift (0 : ZMod p) = 1 := by
  ext x
  simp [shift]

private lemma shift_add (a b : ZMod p) : shift (a + b) = shift a * shift b := by
  ext x
  simp only [shift_apply, Equiv.Perm.mul_apply]
  ring

private lemma weight_conj_shift_one (τ : Equiv.Perm (ZMod p)) :
    weight (shift 1 * τ * (shift 1)⁻¹) = weight τ := by
  let τ' : Equiv.Perm (ZMod p) := shift 1 * τ * (shift 1)⁻¹
  change weight τ' = weight τ
  by_cases hfix : ∃ x : ZMod p, τ x = x
  · obtain ⟨x, hx⟩ := hfix
    have h1 : weight τ = 0 := by
      unfold weight
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      simp [hx]
    have h2 : weight τ' = 0 := by
      unfold weight
      refine Finset.prod_eq_zero (Finset.mem_univ (shift 1 x)) ?_
      have hfx : τ' (shift 1 x) = shift 1 x := by
        simp [τ', Equiv.Perm.mul_apply, hx]
      simp [hfx]
    rw [h1, h2]
  · push Not at hfix
    unfold weight
    rw [← Equiv.prod_comp (shift 1)]
    have hstep : ∀ x : ZMod p,
        ((|((τ' (shift 1 x)).val : ℤ) - ((shift 1 x).val : ℤ)| : ℤ) : ZMod p) =
        (if x = -1 then (-1 : ZMod p) else 1) *
        (if τ x = -1 then (-1 : ZMod p) else 1) *
        ((|((τ x).val : ℤ) - (x.val : ℤ)| : ℤ) : ZMod p) := by
      intro x
      have harg : τ' (shift 1 x) = τ x + 1 := by
        simp only [τ', Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        rfl
      rw [harg, shift_apply, abs_val_sub_cast_zmod, abs_val_sub_cast_zmod,
          sgn_add_one (τ x) x (hfix x)]
      ring
    simp_rw [hstep, Finset.prod_mul_distrib]
    have hp1 : (∏ x : ZMod p, (if x = -1 then (-1 : ZMod p) else 1)) = -1 := by
      rw [Finset.prod_ite_eq']
      simp
    have hp2 : (∏ x : ZMod p, (if τ x = -1 then (-1 : ZMod p) else 1)) = -1 := by
      rw [Equiv.prod_comp τ (fun y => if y = -1 then (-1 : ZMod p) else 1)]
      rw [Finset.prod_ite_eq']
      simp
    rw [hp1, hp2]
    ring

private lemma weight_conj_shift (k : ZMod p) (τ : Equiv.Perm (ZMod p)) :
    weight (shift k * τ * (shift k)⁻¹) = weight τ := by
  have hnat : ∀ n : ℕ, ∀ σ : Equiv.Perm (ZMod p),
      weight (shift (n : ZMod p) * σ * (shift (n : ZMod p))⁻¹) = weight σ := by
    intro n
    induction n with
    | zero =>
      intro σ
      simp [shift_zero]
    | succ n ih =>
      intro σ
      have hmul : shift ((n + 1 : ℕ) : ZMod p) = shift 1 * shift (n : ZMod p) := by
        rw [Nat.cast_succ, add_comm, shift_add]
      rw [hmul, mul_inv_rev]
      have hassoc :
          shift 1 * shift (n : ZMod p) * σ * ((shift (n : ZMod p))⁻¹ * (shift 1)⁻¹) =
          shift 1 * (shift (n : ZMod p) * σ * (shift (n : ZMod p))⁻¹) * (shift 1)⁻¹ := by
        group
      rw [hassoc, weight_conj_shift_one, ih]
  rw [← ZMod.natCast_zmod_val k]
  exact hnat k.val τ

private instance conjMulAction : MulAction (Multiplicative (ZMod p)) (Equiv.Perm (ZMod p)) where
  smul g τ := shift (Multiplicative.toAdd g) * τ * (shift (Multiplicative.toAdd g))⁻¹
  one_smul τ := by
    change shift 0 * τ * (shift 0)⁻¹ = τ
    simp [shift_zero]
  mul_smul g₁ g₂ τ := by
    change shift (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) * τ *
        (shift (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂))⁻¹ =
      shift (Multiplicative.toAdd g₁) *
        (shift (Multiplicative.toAdd g₂) * τ * (shift (Multiplicative.toAdd g₂))⁻¹) *
        (shift (Multiplicative.toAdd g₁))⁻¹
    rw [shift_add, mul_inv_rev]
    group

private lemma weight_smul (g : Multiplicative (ZMod p)) (τ : Equiv.Perm (ZMod p)) :
    weight (g • τ) = weight τ :=
  weight_conj_shift (Multiplicative.toAdd g) τ

private lemma sum_weight_eq_sum_fixed :
    ∑ τ : Equiv.Perm (ZMod p), weight τ =
    ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (ZMod p) => shift 1 * τ * (shift 1)⁻¹ = τ),
      weight τ := by
  classical
  let G := Multiplicative (ZMod p)
  let r := MulAction.orbitRel G (Equiv.Perm (ZMod p))
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := Quotient.mk r) (f := weight)]
  have hfib : ∀ q : Quotient r,
      ∑ τ ∈ Finset.univ.filter (fun τ => Quotient.mk r τ = q), weight τ =
      ∑ τ ∈ (Finset.univ.filter (fun τ => Quotient.mk r τ = q)).filter
        (fun τ : Equiv.Perm (ZMod p) => shift 1 * τ * (shift 1)⁻¹ = τ), weight τ := by
    intro q
    induction q using Quotient.inductionOn with
    | h τ₀ =>
      have hconst : ∀ τ ∈ Finset.univ.filter (fun τ => Quotient.mk r τ = ⟦τ₀⟧),
          weight τ = weight τ₀ := by
        intro τ hτ
        rw [Finset.mem_filter] at hτ
        have hrel : r.r τ τ₀ := Quotient.exact hτ.2
        obtain ⟨g, hg⟩ := hrel
        rw [← hg, weight_smul]
      have hcard_eq : (Finset.univ.filter (fun τ => Quotient.mk r τ = ⟦τ₀⟧)).card =
          Fintype.card (MulAction.orbit G τ₀) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun ⟨τ, hτ⟩ =>
              ⟨τ, by
                rw [Finset.mem_filter] at hτ
                have hrel : r.r τ τ₀ := Quotient.exact hτ.2
                obtain ⟨g, hg⟩ := hrel
                exact ⟨g, hg⟩⟩
            invFun := fun ⟨τ, hτ⟩ =>
              ⟨τ, by
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, Quotient.sound ?_⟩
                obtain ⟨g, hg⟩ := hτ
                exact ⟨g, hg⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      have hdvd : Fintype.card (MulAction.orbit G τ₀) ∣ p := by
        have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G τ₀
        have hG : Fintype.card G = p := (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card p)
        rw [hG] at hmul
        exact ⟨Fintype.card (MulAction.stabilizer G τ₀), hmul.symm⟩
      rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp
      · have hfix_all : ∀ τ ∈ Finset.univ.filter (fun τ => Quotient.mk r τ = ⟦τ₀⟧),
            shift 1 * τ * (shift 1)⁻¹ = τ := by
          intro τ hτ
          have hmem1 : τ ∈ Finset.univ.filter (fun σ => Quotient.mk r σ = ⟦τ₀⟧) := hτ
          have hmem2 : (Multiplicative.ofAdd (1 : ZMod p) • τ) ∈
              Finset.univ.filter (fun σ => Quotient.mk r σ = ⟦τ₀⟧) := by
            rw [Finset.mem_filter] at hτ ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [← hτ.2]
            exact Quotient.sound ⟨Multiplicative.ofAdd (1 : ZMod p), rfl⟩
          have hsc : (Finset.univ.filter (fun σ => Quotient.mk r σ = ⟦τ₀⟧)).card = 1 :=
            hcard_eq.trans h1
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsc
          rw [ha, Finset.mem_singleton] at hmem1 hmem2
          exact hmem2.trans hmem1.symm
        rw [Finset.filter_true_of_mem hfix_all]
      · have hzero_lhs : ∑ τ ∈ Finset.univ.filter (fun τ => Quotient.mk r τ = ⟦τ₀⟧), weight τ = 0 := by
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_eq, hp, nsmul_eq_mul,
              ZMod.natCast_self, zero_mul]
        have hnotfix : ∀ τ ∈ Finset.univ.filter (fun τ => Quotient.mk r τ = ⟦τ₀⟧),
            ¬ (shift 1 * τ * (shift 1)⁻¹ = τ) := by
          intro τ hτ hfix
          have hall_g : ∀ g : G, g • τ = τ := by
            intro g
            have hnat : ∀ n : ℕ, shift (n : ZMod p) * τ * (shift (n : ZMod p))⁻¹ = τ := by
              intro n
              induction n with
              | zero => simp [shift_zero]
              | succ n ih =>
                have hmul : shift ((n + 1 : ℕ) : ZMod p) = shift 1 * shift (n : ZMod p) := by
                  rw [Nat.cast_succ, add_comm, shift_add]
                rw [hmul, mul_inv_rev]
                have hassoc :
                    shift 1 * shift (n : ZMod p) * τ * ((shift (n : ZMod p))⁻¹ * (shift 1)⁻¹) =
                    shift 1 * (shift (n : ZMod p) * τ * (shift (n : ZMod p))⁻¹) * (shift 1)⁻¹ := by
                  group
                rw [hassoc, ih, hfix]
            change shift (Multiplicative.toAdd g) * τ * (shift (Multiplicative.toAdd g))⁻¹ = τ
            rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd g)]
            exact hnat (Multiplicative.toAdd g).val
          have hsub : ∀ σ ∈ Finset.univ.filter (fun σ => Quotient.mk r σ = ⟦τ₀⟧), σ = τ := by
            intro σ hσ
            rw [Finset.mem_filter] at hσ hτ
            have hrel : r.r σ τ := Quotient.exact (hσ.2.trans hτ.2.symm)
            obtain ⟨g, hg⟩ := hrel
            exact hg.symm.trans (hall_g g)
          have hle1 : (Finset.univ.filter (fun σ => Quotient.mk r σ = ⟦τ₀⟧)).card ≤ 1 := by
            calc (Finset.univ.filter (fun σ => Quotient.mk r σ = ⟦τ₀⟧)).card
                ≤ ({τ} : Finset _).card := by
                  apply Finset.card_le_card
                  intro σ hσ
                  rw [Finset.mem_singleton]
                  exact hsub σ hσ
              _ = 1 := Finset.card_singleton τ
          have hgt1 : 1 < p := (Fact.out : p.Prime).one_lt
          omega
        have hempty : (Finset.univ.filter (fun τ => Quotient.mk r τ = ⟦τ₀⟧)).filter
            (fun τ : Equiv.Perm (ZMod p) => shift 1 * τ * (shift 1)⁻¹ = τ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          exact hnotfix
        rw [hzero_lhs, hempty, Finset.sum_empty]
  simp_rw [hfib]
  have hre : ∑ q : Quotient r,
      ∑ τ ∈ (Finset.univ.filter (fun τ => Quotient.mk r τ = q)).filter
        (fun τ : Equiv.Perm (ZMod p) => shift 1 * τ * (shift 1)⁻¹ = τ), weight τ =
      ∑ q : Quotient r,
      ∑ τ ∈ (Finset.univ.filter (fun τ : Equiv.Perm (ZMod p) => shift 1 * τ * (shift 1)⁻¹ = τ)).filter
        (fun τ => Quotient.mk r τ = q), weight τ := by
    refine Finset.sum_congr rfl ?_
    intro q _
    congr 1
    ext τ
    simp [and_comm]
  rw [hre, Finset.sum_fiberwise]

private lemma fixed_iff_eq_shift (τ : Equiv.Perm (ZMod p)) :
    shift 1 * τ * (shift 1)⁻¹ = τ ↔ ∃ c : ZMod p, τ = shift c := by
  constructor
  · intro hfix
    refine ⟨τ 0, ?_⟩
    have hstep : ∀ x : ZMod p, τ (x + 1) = τ x + 1 := by
      intro x
      have h := congr_arg (fun σ : Equiv.Perm (ZMod p) => σ (x + 1)) hfix
      simp only [Equiv.Perm.mul_apply, shift_apply] at h
      have hinv : (shift 1)⁻¹ (x + 1) = x := by
        change (Equiv.addRight (1 : ZMod p)).symm (x + 1) = x
        simp
      rw [hinv] at h
      exact h.symm
    have hnat : ∀ n : ℕ, τ (n : ZMod p) = (n : ZMod p) + τ 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, hstep, ih]
        ring
    ext x
    rw [← ZMod.natCast_zmod_val x, hnat, shift_apply]
  · rintro ⟨c, rfl⟩
    ext x
    have hinv : (shift 1)⁻¹ x = x - 1 := by
      change (Equiv.addRight (1 : ZMod p)).symm x = x - 1
      simp [Equiv.addRight_symm, sub_eq_add_neg]
    simp only [Equiv.Perm.mul_apply, shift_apply, hinv]
    ring

private lemma weight_shift (c : ZMod p) :
    weight (shift c) = (-1 : ZMod p) ^ c.val * c := by
  unfold weight
  have h1 : ∀ x : ZMod p,
      ((|((shift c x).val : ℤ) - (x.val : ℤ)| : ℤ) : ZMod p) = sgn (x + c) x * c := by
    intro x
    rw [shift_apply, abs_val_sub_cast_zmod, add_sub_cancel_left]
  simp_rw [h1, Finset.prod_mul_distrib]
  have hpow : (∏ _x : ZMod p, c) = c := by
    rw [Finset.prod_const, Finset.card_univ, ZMod.card p, ZMod.pow_card]
  rw [hpow]
  congr 1
  have hsgn : ∀ x : ZMod p, sgn (x + c) x = if p ≤ x.val + c.val then -1 else 1 := by
    intro x
    unfold sgn
    have hxlt : x.val < p := x.val_lt
    have hclt : c.val < p := c.val_lt
    have hval : (x + c).val = (x.val + c.val) % p := ZMod.val_add x c
    by_cases hge : p ≤ x.val + c.val
    · have hmod : (x.val + c.val) % p = x.val + c.val - p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      have hnot : ¬ x.val ≤ (x + c).val := by omega
      simp [hge, hnot]
    · have hmod : (x.val + c.val) % p = x.val + c.val := Nat.mod_eq_of_lt (by omega)
      have hle : x.val ≤ (x + c).val := by omega
      simp [hge, hle]
  simp_rw [hsgn]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  have hcard : (Finset.univ.filter (fun x : ZMod p => p ≤ x.val + c.val)).card = c.val := by
    have hclt : c.val < p := c.val_lt
    have hbij : (Finset.univ.filter (fun x : ZMod p => p ≤ x.val + c.val)).card =
        (Finset.Ico (p - c.val) p).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_Ico]
        exact ⟨by omega, x.val_lt⟩
      · intro x₁ _ x₂ _ h
        exact ZMod.val_injective p h
      · intro b hb
        rw [Finset.mem_Ico] at hb
        refine ⟨(b : ZMod p), ?_, ZMod.val_natCast_of_lt hb.2⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt hb.2]
        omega
    rw [hbij, Nat.card_Ico]
    omega
  exact hcard

private lemma sum_alt_range {R : Type*} [CommRing R] (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), (-1 : R) ^ k * (k : R) = (m : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (-1 : R) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    have h2 : (-1 : R) ^ (2 * m + 1 + 1) = 1 := by
      have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [this, pow_mul]
      norm_num
    rw [h1, h2]
    push_cast
    ring

end Helpers

end OMA.S_mo_402745_proof

theorem OMA.solution : type_of% @OMA.S_mo_402745.main := by
  intro p hp hodd
  have : Fact p.Prime := ⟨hp⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  have hperm :
      ((Matrix.permanent (Matrix.of fun j k : Fin p => |((j : ℕ) : ℤ) - ((k : ℕ) : ℤ)|) : ℤ) : ZMod p) =
      ∑ τ : Equiv.Perm (ZMod p), OMA.S_mo_402745_proof.weight τ := by
    unfold Matrix.permanent OMA.S_mo_402745_proof.weight
    push_cast
    let e : Fin p ≃ ZMod p :=
      { toFun := fun i => (i : ZMod p)
        invFun := fun x => ⟨x.val, x.val_lt⟩
        left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
        right_inv := fun x => ZMod.natCast_zmod_val x }
    rw [← Equiv.sum_comp (Equiv.permCongr e)]
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl ?_
    intro i _
    have h1 : (Equiv.permCongr e σ (e i)).val = (σ i : ℕ) := by
      rw [Equiv.permCongr_apply, e.symm_apply_apply]
      exact ZMod.val_natCast_of_lt (σ i).isLt
    have h2 : (e i).val = (i : ℕ) := ZMod.val_natCast_of_lt i.isLt
    simp only [Matrix.of_apply, h1, h2]
  rw [hperm, OMA.S_mo_402745_proof.sum_weight_eq_sum_fixed]
  have hfixed_sum :
      ∑ τ ∈ Finset.univ.filter
        (fun τ : Equiv.Perm (ZMod p) =>
          OMA.S_mo_402745_proof.shift 1 * τ * (OMA.S_mo_402745_proof.shift 1)⁻¹ = τ),
        OMA.S_mo_402745_proof.weight τ =
      ∑ c : ZMod p, OMA.S_mo_402745_proof.weight (OMA.S_mo_402745_proof.shift c) := by
    refine (Finset.sum_bij (fun c _ => OMA.S_mo_402745_proof.shift c) ?_ ?_ ?_ ?_).symm
    · intro c _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (OMA.S_mo_402745_proof.fixed_iff_eq_shift _).mpr ⟨c, rfl⟩⟩
    · intro c₁ _ c₂ _ h
      have h0 := congr_arg (fun σ : Equiv.Perm (ZMod p) => σ 0) h
      simpa [OMA.S_mo_402745_proof.shift_apply] using h0
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      obtain ⟨c, hc⟩ := (OMA.S_mo_402745_proof.fixed_iff_eq_shift τ).mp hτ.2
      exact ⟨c, Finset.mem_univ _, hc.symm⟩
    · intro c _
      rfl
  rw [hfixed_sum]
  simp_rw [OMA.S_mo_402745_proof.weight_shift]
  have hrange :
      ∑ c : ZMod p, (-1 : ZMod p) ^ c.val * c =
      ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * (k : ZMod p) := by
    refine Finset.sum_bij (fun c _ => c.val) ?_ ?_ ?_ ?_
    · intro c _
      exact Finset.mem_range.mpr c.val_lt
    · intro c₁ _ c₂ _ h
      exact ZMod.val_injective p h
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt hk⟩
    · intro c _
      rw [ZMod.natCast_zmod_val]
  rw [hrange]
  obtain ⟨m, hm⟩ := hodd
  have hsum : ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * (k : ZMod p) = (m : ZMod p) := by
    have h0 := OMA.S_mo_402745_proof.sum_alt_range (R := ZMod p) m
    rwa [← hm] at h0
  rw [hsum]
  have hcast : (2 : ZMod p) * (m : ZMod p) + 1 = ((2 * m + 1 : ℕ) : ZMod p) := by
    push_cast
    ring
  rw [hcast, ← hm, ZMod.natCast_self]
