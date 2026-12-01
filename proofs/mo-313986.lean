import OMAStatements.S_mo_313986
import Mathlib

namespace W96
open scoped commutatorElement
abbrev G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
def q0 : G := ⟨!![0,2;1,0], by decide⟩
def q1 : G := ⟨!![1,1;1,2], by decide⟩
def q2 : G := ⟨!![2,1;1,1], by decide⟩
def z : G := ⟨!![2,0;0,2], by decide⟩
def qq : Fin 3 → G := ![q0, q1, q2]
def Mi (g : G) (r s : Fin 3) : ℤ :=
  if g * qq s * g⁻¹ = qq r then 1 else if g * qq s * g⁻¹ = qq r * z then -1 else 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Mi_mul : ∀ g h : G, ∀ r s : Fin 3,
    Mi (g * h) r s = Mi g r 0 * Mi h 0 s + Mi g r 1 * Mi h 1 s + Mi g r 2 * Mi h 2 s := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem Mi_one : ∀ r s : Fin 3, Mi 1 r s = if r = s then 1 else 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem Mi_q : ∀ i r s : Fin 3, Mi (qq i) r s = if r = s then (if r = i then 1 else -1) else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem Mi_trans : ∀ i j : Fin 3, ∃ g : G, ∀ r, Mi g r i = if r = j then 1 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem z_central : ∀ x : G, x⁻¹ * z * x = z := by decide +kernel

set_option maxRecDepth 100000 in
theorem invol : ∀ g : G, g * g = 1 → g = 1 ∨ g = z := by decide +kernel

set_option maxRecDepth 100000 in
theorem sq_cover : ∀ g : G, ∃ a b : G, g = a ^ 2 * b ^ 2 := by decide +kernel

theorem z_ne_one : z ≠ 1 := by decide

def c1 : G := ⟨!![0,1;2,0], by decide⟩
def c2 : G := ⟨!![0,1;2,1], by decide⟩
def c4 : G := ⟨!![0,1;2,2], by decide⟩
theorem cc : ⁅⁅c1, c2⁆, ⁅c1, c4⁆⁆ = z := by decide


theorem card_G : Nat.card G = 24 := by rw [Nat.card_eq_fintype_card]; rfl

-- group theory
def Q8 : Subgroup G where
  carrier := {g | g ^ 4 = 1}
  mul_mem' := by
    intro a b ha hb
    have key : ∀ a b : G, a ^ 4 = 1 → b ^ 4 = 1 → (a * b) ^ 4 = 1 := by decide +kernel
    exact key a b ha hb
  one_mem' := by decide
  inv_mem' := by
    intro a ha
    have key : ∀ a : G, a ^ 4 = 1 → a⁻¹ ^ 4 = 1 := by decide +kernel
    exact key a ha

def Zs : Subgroup G where
  carrier := {g | g = 1 ∨ g = z}
  mul_mem' := by
    intro a b ha hb
    have key : ∀ a b : G, (a = 1 ∨ a = z) → (b = 1 ∨ b = z) → (a * b = 1 ∨ a * b = z) := by
      decide +kernel
    exact key a b ha hb
  one_mem' := Or.inl rfl
  inv_mem' := by
    intro a ha
    have key : ∀ a : G, (a = 1 ∨ a = z) → (a⁻¹ = 1 ∨ a⁻¹ = z) := by decide +kernel
    exact key a ha

set_option maxRecDepth 100000 in
theorem solv : Group.IsSolvable G := by
  have h1 : derivedSeries G 1 ≤ Q8 := by
    rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
    intro a _ b _
    have key : ∀ a b : G, (a * b * a⁻¹ * b⁻¹) ^ 4 = 1 := by decide +kernel
    exact key a b
  have h2 : derivedSeries G 2 ≤ Zs := by
    rw [derivedSeries_succ]
    refine le_trans (Subgroup.commutator_mono h1 h1) ?_
    rw [Subgroup.commutator_le]
    intro a ha b hb
    have key : ∀ a b : G, a ^ 4 = 1 → b ^ 4 = 1 →
        (a * b * a⁻¹ * b⁻¹ = 1 ∨ a * b * a⁻¹ * b⁻¹ = z) := by decide +kernel
    exact key a b ha hb
  have h3 : derivedSeries G 3 ≤ ⊥ := by
    rw [derivedSeries_succ]
    refine le_trans (Subgroup.commutator_mono h2 h2) ?_
    rw [Subgroup.commutator_le]
    intro a ha b hb
    have key : ∀ a b : G, (a = 1 ∨ a = z) → (b = 1 ∨ b = z) →
        a * b * a⁻¹ * b⁻¹ = 1 := by decide +kernel
    exact (Subgroup.mem_bot).2 (key a b ha hb)
  exact ⟨⟨3, le_bot_iff.mp h3⟩⟩

theorem not_metab : derivedSeries G 2 ≠ ⊥ := by
  intro h
  have hz : z ∈ derivedSeries G 2 := by
    rw [← cc, derivedSeries_succ]
    apply Subgroup.commutator_mem_commutator <;>
    · rw [derivedSeries_succ, derivedSeries_zero]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [h, Subgroup.mem_bot] at hz
  exact z_ne_one hz



def Mc (g : G) : Matrix (Fin 3) (Fin 3) ℂ := fun r s => (Mi g r s : ℂ)

theorem Mc_mul (g h : G) : Mc (g * h) = Mc g * Mc h := by
  ext r s
  simp only [Mc, Matrix.mul_apply, Fin.sum_univ_three, Mi_mul]
  push_cast; ring

theorem Mc_one : Mc 1 = 1 := by
  ext r s
  simp only [Mc, Mi_one, Matrix.one_apply]
  split_ifs <;> simp

noncomputable def rho : Representation ℂ G (Fin 3 → ℂ) where
  toFun g := Matrix.toLin' (Mc g)
  map_one' := by rw [Mc_one, Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [Mc_mul, Matrix.toLin'_mul]; rfl

theorem rho_apply (g : G) (v : Fin 3 → ℂ) : rho g v = Matrix.mulVec (Mc g) v := rfl

theorem rho_char (g : G) : rho.character g = ∑ r, (Mi g r r : ℂ) := by
  show LinearMap.trace ℂ _ (Matrix.toLin' (Mc g)) = _
  rw [Matrix.trace_toLin'_eq]
  rfl

theorem rho_q (i : Fin 3) (v : Fin 3 → ℂ) : v + rho (qq i) v = Pi.single i (2 * v i) := by
  funext r
  simp only [rho_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Mc, Mi_q, Pi.add_apply]
  fin_cases i <;> fin_cases r <;> simp <;> ring

theorem rho_trans (i j : Fin 3) : ∃ g : G, rho g (Pi.single i 1) = Pi.single j 1 := by
  obtain ⟨g, hg⟩ := Mi_trans i j
  refine ⟨g, ?_⟩
  funext r
  have := hg r
  simp only [rho_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Mc, this]
  by_cases h : r = j
  · subst h; simp
  · simp [h]

instance rho_nt : Nontrivial (Subrepresentation rho) := by
  refine ⟨⊥, ⊤, fun h => ?_⟩
  have h1 : (Pi.single 0 1 : Fin 3 → ℂ) ∈ (⊤ : Subrepresentation rho).toSubmodule :=
    Submodule.mem_top
  rw [← h] at h1
  have h2 := (Submodule.mem_bot ℂ).1 h1
  have h3 := congrFun h2 0
  simp at h3

instance rho_irr : rho.IsIrreducible := by
  refine ⟨fun W => ?_⟩
  by_cases h : ∀ v ∈ W, v = 0
  · left
    apply Subrepresentation.toSubmodule_injective
    show W.toSubmodule = ⊥
    rw [eq_bot_iff]
    intro v hv
    exact (Submodule.mem_bot ℂ).2 (h v hv)
  · right
    push Not at h
    obtain ⟨v, hv, hv0⟩ := h
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv0 (funext hc)
    have hW : ∀ g (u : Fin 3 → ℂ), u ∈ W → rho g u ∈ W :=
      fun g u hu => W.apply_mem_toSubmodule g hu
    have h1 : Pi.single i (2 * v i) ∈ W := by
      rw [← rho_q]
      exact W.toSubmodule.add_mem hv (hW _ _ hv)
    have h2 : (Pi.single i 1 : Fin 3 → ℂ) ∈ W := by
      have := W.toSubmodule.smul_mem (2 * v i)⁻¹ h1
      have e : (Pi.single i 1 : Fin 3 → ℂ) = (2 * v i)⁻¹ • Pi.single i (2 * v i) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp; field_simp
        · simp [hk]
      rw [e]; exact this
    have h3 : ∀ j, (Pi.single j 1 : Fin 3 → ℂ) ∈ W := by
      intro j
      obtain ⟨g, hg⟩ := rho_trans i j
      rw [← hg]
      exact hW _ _ h2
    apply Subrepresentation.toSubmodule_injective
    show W.toSubmodule = ⊤
    rw [eq_top_iff]
    intro u _
    rw [pi_eq_sum_univ u]
    refine W.toSubmodule.sum_mem fun j _ => ?_
    have : (fun k : Fin 3 => if j = k then (1 : ℂ) else 0) = Pi.single j 1 := by
      funext k; simp [Pi.single_apply, eq_comm]
    rw [this]
    exact W.toSubmodule.smul_mem _ (h3 j)


open ComplexConjugate

def sgn (g : G) : ℂˣ := if Mi g 0 0 = 1 then 1 else -1

set_option maxRecDepth 100000 in
theorem sgn_key : ∀ a b : G, a ^ 4 = 1 → b ^ 4 = 1 →
    (Mi (a * b) 0 0 = 1 ↔ (Mi a 0 0 = 1 ↔ Mi b 0 0 = 1)) := by decide +kernel

def psi : Q8 →* ℂˣ where
  toFun p := sgn p
  map_one' := by simp [sgn, Mi_one]
  map_mul' p q := by
    have k := sgn_key p q p.2 q.2
    simp only [Subgroup.coe_mul, sgn]
    by_cases ha : Mi (p : G) 0 0 = 1 <;> by_cases hb : Mi (q : G) 0 0 = 1 <;> simp_all

def fz (y : G) : ℤ := if y ^ 4 = 1 then (if Mi y 0 0 = 1 then 1 else -1) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fz_sum : ∀ g : G, ∑ x : G, fz (x⁻¹ * g * x) = 8 * ∑ r, Mi g r r := by decide +kernel

theorem card_Q8 : Nat.card Q8 = 8 := by
  show Nat.card {g : G // g ^ 4 = 1} = 8
  rw [Nat.card_eq_fintype_card]; rfl

open scoped Classical in
theorem ind_Q8 (g : G) : OMA.S_mo_313986.indChar Q8 psi g = ∑ r, (Mi g r r : ℂ) := by
  unfold OMA.S_mo_313986.indChar
  rw [finsum_eq_sum_of_fintype, card_Q8]
  have e : ∀ x : G, (if h : x⁻¹ * g * x ∈ Q8 then ((psi ⟨x⁻¹ * g * x, h⟩ : ℂˣ) : ℂ) else 0)
      = (fz (x⁻¹ * g * x) : ℂ) := by
    intro x
    by_cases h : x⁻¹ * g * x ∈ Q8
    · rw [dif_pos h]
      have h4 : (x⁻¹ * g * x) ^ 4 = 1 := h
      simp only [psi, MonoidHom.coe_mk, OneHom.coe_mk, sgn, fz, h4, if_true]
      split_ifs <;> simp
    · rw [dif_neg h]
      have h4 : ¬ (x⁻¹ * g * x) ^ 4 = 1 := h
      simp [fz, h4]
  simp only [e]
  have := fz_sum g
  have h2 : (∑ x : G, (fz (x⁻¹ * g * x) : ℂ)) = 8 * ∑ r, (Mi g r r : ℂ) := by
    exact_mod_cast this
  rw [h2]; ring

-- generic facts on indChar
theorem psi_norm (H : Subgroup G) (ψ : H →* ℂˣ) (p : H) : ‖((ψ p : ℂˣ) : ℂ)‖ = 1 := by
  have hp : ((ψ p : ℂˣ) : ℂ) ^ (Nat.card H) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one hp Nat.card_pos.ne'

theorem psi_inv (H : Subgroup G) (ψ : H →* ℂˣ) (p : H) :
    ((ψ p : ℂˣ) : ℂ)⁻¹ = conj ((ψ p : ℂˣ) : ℂ) := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, psi_norm]
  simp

open scoped Classical in
theorem ind_one (H : Subgroup G) (ψ : H →* ℂˣ) :
    OMA.S_mo_313986.indChar H ψ 1 = (Nat.card H : ℂ)⁻¹ * 24 := by
  unfold OMA.S_mo_313986.indChar
  rw [finsum_eq_sum_of_fintype]
  have e : ∀ x : G, (if h : x⁻¹ * 1 * x ∈ H then ((ψ ⟨x⁻¹ * 1 * x, h⟩ : ℂˣ) : ℂ) else 0)
      = 1 := by
    intro x
    have hx : x⁻¹ * 1 * x = 1 := by group
    have h : x⁻¹ * 1 * x ∈ H := by rw [hx]; exact H.one_mem
    rw [dif_pos h]
    have : (⟨x⁻¹ * 1 * x, h⟩ : H) = 1 := Subtype.ext hx
    rw [this, map_one, Units.val_one]
  simp only [e, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_G]
  simp

open scoped Classical in
theorem ind_z (H : Subgroup G) (ψ : H →* ℂˣ) (hz : z ∈ H) :
    OMA.S_mo_313986.indChar H ψ z = (Nat.card H : ℂ)⁻¹ * 24 * ((ψ ⟨z, hz⟩ : ℂˣ) : ℂ) := by
  unfold OMA.S_mo_313986.indChar
  rw [finsum_eq_sum_of_fintype]
  have e : ∀ x : G, (if h : x⁻¹ * z * x ∈ H then ((ψ ⟨x⁻¹ * z * x, h⟩ : ℂˣ) : ℂ) else 0)
      = ((ψ ⟨z, hz⟩ : ℂˣ) : ℂ) := by
    intro x
    have hx : x⁻¹ * z * x = z := z_central x
    have h : x⁻¹ * z * x ∈ H := by rw [hx]; exact hz
    rw [dif_pos h]
    have : (⟨x⁻¹ * z * x, h⟩ : H) = ⟨z, hz⟩ := Subtype.ext hx
    rw [this]
  simp only [e, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_G]
  simp; ring

open scoped Classical in
theorem ind_inv (H : Subgroup G) (ψ : H →* ℂˣ) (g : G) :
    OMA.S_mo_313986.indChar H ψ g⁻¹ = conj (OMA.S_mo_313986.indChar H ψ g) := by
  unfold OMA.S_mo_313986.indChar
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_mul, map_sum, map_inv₀,
    Complex.conj_natCast]
  refine congrArg (fun t : ℂ => (Nat.card H : ℂ)⁻¹ * t) ?_
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have e : x⁻¹ * g⁻¹ * x = (x⁻¹ * g * x)⁻¹ := by group
  by_cases h : x⁻¹ * g * x ∈ H
  · have h' : x⁻¹ * g⁻¹ * x ∈ H := e ▸ H.inv_mem h
    rw [dif_pos h, dif_pos h']
    have : (⟨x⁻¹ * g⁻¹ * x, h'⟩ : H) = (⟨x⁻¹ * g * x, h⟩ : H)⁻¹ := Subtype.ext e
    rw [this, map_inv, Units.val_inv_eq_inv_val, psi_inv]
  · have h' : x⁻¹ * g⁻¹ * x ∉ H := fun hh => h (by
      have := H.inv_mem hh
      rw [e, inv_inv] at this
      exact this)
    rw [dif_neg h, dif_neg h', map_zero]

theorem z_mem_of_even (H : Subgroup G) (h2 : 2 ∣ Nat.card H) : z ∈ H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 h2
  have hx2 := pow_orderOf_eq_one x
  rw [hx] at hx2
  have hx1 : x ≠ 1 := by
    intro h; rw [h, orderOf_one] at hx; norm_num at hx
  have hxx : (x : G) * (x : G) = 1 := by
    rw [← Subgroup.coe_mul, ← pow_two, hx2]; rfl
  rcases invol _ hxx with h | h
  · exact absurd (Subtype.ext h) hx1
  · rw [← h]; exact x.2

theorem no_index_two (H : Subgroup G) (h : Nat.card H = 12) : False := by
  have hi := H.index_mul_card
  rw [h, card_G] at hi
  have h2 : H.index = 2 := by omega
  have htop : H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨a, b, rfl⟩ := sq_cover g
    exact H.mul_mem (Subgroup.sq_mem_of_index_two h2 a) (Subgroup.sq_mem_of_index_two h2 b)
  rw [Subgroup.index_eq_one.mpr htop] at h2
  norm_num at h2

theorem deg_bound (H : Subgroup G) (ψ : H →* ℂˣ) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hχ : ρ.character = OMA.S_mo_313986.indChar H ψ) :
    OMA.S_mo_313986.indChar H ψ 1 = 1 ∨ OMA.S_mo_313986.indChar H ψ 1 = 3 := by
  classical
  set χ := OMA.S_mo_313986.indChar H ψ with hχdef
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by rw [card_G]; norm_num)
  have orth := Representation.char_orthonormal ρ ρ
  rw [if_pos ⟨Representation.Equiv.refl ρ⟩, hχ, card_G] at orth
  have hS : ∑ g : G, χ g * χ g⁻¹ = 24 := by
    have h24 : (24 : ℂ) ≠ 0 := by norm_num
    field_simp at orth
    simpa using orth
  have hS' : ∑ g : G, Complex.normSq (χ g) = 24 := by
    have : ∑ g : G, χ g * χ g⁻¹ = ((∑ g : G, Complex.normSq (χ g) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [hχdef, ind_inv, Complex.mul_conj]
    rw [this] at hS
    exact_mod_cast hS
  have hnn : ∀ g ∈ (Finset.univ : Finset G), 0 ≤ Complex.normSq (χ g) :=
    fun g _ => Complex.normSq_nonneg _
  have hle1 : Complex.normSq (χ 1) ≤ 24 := by
    rw [← hS']; exact Finset.single_le_sum hnn (Finset.mem_univ _)
  set n := Nat.card H with hn
  have h1 : χ 1 = (((24 : ℝ) / n : ℝ) : ℂ) := by
    rw [hχdef, ind_one]; push_cast; ring
  have hdvd : n ∣ 24 := by rw [hn, ← card_G]; exact Subgroup.card_subgroup_dvd_card H
  have hmem : n ∈ Nat.divisors 24 := Nat.mem_divisors.2 ⟨hdvd, by norm_num⟩
  have hdiv : Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} := by decide
  rw [hdiv] at hmem
  rw [h1, Complex.normSq_ofReal] at hle1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h <;> rw [h] at hle1 h1
  · norm_num at hle1
  · norm_num at hle1
  · norm_num at hle1
  · norm_num at hle1
  · exfalso
    have hz : z ∈ H := z_mem_of_even H (by rw [← hn, h]; norm_num)
    have hle2 : Complex.normSq (χ 1) + Complex.normSq (χ z) ≤ 24 := by
      rw [← hS', ← Finset.sum_pair (f := fun g => Complex.normSq (χ g)) z_ne_one.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun g _ _ => Complex.normSq_nonneg _)
    rw [h1, Complex.normSq_ofReal, hχdef, ind_z H ψ hz, Complex.normSq_mul,
      Complex.normSq_eq_norm_sq ((ψ ⟨z, hz⟩ : ℂˣ) : ℂ), psi_norm, ← hn, h] at hle2
    norm_num at hle2
  · right; rw [h1]; norm_num
  · exact (no_index_two H (by rw [← hn, h])).elim
  · left; rw [h1]; norm_num

theorem triv_irr : (Representation.trivial ℂ G ℂ).IsIrreducible := by
  have : Nontrivial (Subrepresentation (Representation.trivial ℂ G ℂ)) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation (Representation.trivial ℂ G ℂ)).toSubmodule :=
      Submodule.mem_top
    rw [← h] at h1
    have h2 := (Submodule.mem_bot ℂ).1 h1
    simp at h2
  refine ⟨fun W => ?_⟩
  rcases eq_bot_or_eq_top W.toSubmodule with h | h
  · left; exact Subrepresentation.toSubmodule_injective h
  · right; exact Subrepresentation.toSubmodule_injective h

open scoped Classical in
theorem triv_ind (g : G) : OMA.S_mo_313986.indChar ⊤ (1 : (⊤ : Subgroup G) →* ℂˣ) g = 1 := by
  unfold OMA.S_mo_313986.indChar
  rw [finsum_eq_sum_of_fintype]
  have e : ∀ x : G, (if h : x⁻¹ * g * x ∈ (⊤ : Subgroup G) then
      (((1 : (⊤ : Subgroup G) →* ℂˣ) ⟨x⁻¹ * g * x, h⟩ : ℂˣ) : ℂ) else 0) = 1 := by
    intro x
    rw [dif_pos (Subgroup.mem_top _)]
    simp
  simp only [e, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Subgroup.card_top, card_G]
  norm_num

theorem mcd_eq : OMA.S_mo_313986.mcd G = {1, 3} := by
  ext w
  constructor
  · rintro ⟨χ, ⟨V, i1, i2, i3, ρ, hirr, hρ⟩, ⟨H, ψ, hHψ⟩, rfl⟩
    have := deg_bound H ψ ρ (hρ.trans hHψ)
    rw [hHψ]
    rcases this with h | h
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨(Representation.trivial ℂ G ℂ).character, ⟨ℂ, inferInstance, inferInstance,
        inferInstance, Representation.trivial ℂ G ℂ, triv_irr, rfl⟩, ⟨⊤, 1, ?_⟩, ?_⟩
      · funext g
        rw [triv_ind]
        simp [Representation.character]
      · simp [Representation.character]
    · refine ⟨rho.character, ⟨Fin 3 → ℂ, inferInstance, inferInstance,
        inferInstance, rho, rho_irr, rfl⟩, ⟨Q8, psi, ?_⟩, ?_⟩
      · funext g
        rw [rho_char, ind_Q8]
      · rw [rho_char]
        simp [Mi_one]

end W96

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313986.main) := by
  intro h
  have := h W96.G W96.solv (by rw [W96.mcd_eq]; exact Set.ncard_pair (by norm_num))
  exact W96.not_metab this
