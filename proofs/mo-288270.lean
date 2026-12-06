import OMAStatements.S_mo_288270

open Polynomial

namespace OMAX

theorem algSet_countable (p : ℕ) [Fact p.Prime] :
    (⋃ G : {G : ℤ[X] // G ≠ 0}, {x : ℚ_[p] | aeval x G.1 = 0}).Countable := by
  classical
  have : Countable ℤ[X] := Function.Injective.countable
    (f := fun G : ℤ[X] => AddMonoidAlgebra.coeffAddEquiv G.toFinsupp)
    ((AddMonoidAlgebra.coeffAddEquiv).injective.comp Polynomial.toFinsupp_injective)
  apply Set.countable_iUnion
  intro G
  apply Set.Finite.countable
  have hne : G.1.map (algebraMap ℤ ℚ_[p]) ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero_iff (RingHom.injective_int _)]
    exact G.2
  apply ((G.1.map (algebraMap ℤ ℚ_[p])).roots.toFinset.finite_toSet).subset
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hne, IsRoot, Polynomial.eval_map_algebraMap]
  exact hx

theorem exists_tau (p : ℕ) [Fact p.Prime] (a : ℤ) :
    ∃ τ : ℚ_[p], ‖τ - a‖ < 1 ∧ ∀ G : ℤ[X], G ≠ 0 → aeval τ G ≠ 0 := by
  have hd := (algSet_countable p).dense_compl ℚ_[p]
  obtain ⟨τ, hτ1, hτ2⟩ := hd.exists_mem_open (Metric.isOpen_ball (x := (a : ℚ_[p])) (ε := 1))
    ⟨a, Metric.mem_ball_self one_pos⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa [dist_eq_norm] using hτ2
  · intro G hG h
    exact hτ1 (Set.mem_iUnion.2 ⟨⟨G, hG⟩, h⟩)

theorem rat_int_of_norm (q : ℚ) (h : ∀ (p : ℕ) [Fact p.Prime], ‖(q : ℚ_[p])‖ ≤ 1) :
    q = (q.num : ℚ) := by
  by_contra hne
  have hden : q.den ≠ 1 := by
    intro h1; exact hne (by rw [Rat.den_eq_one_iff] at h1; exact h1.symm)
  set p := q.den.minFac
  have hp : p.Prime := Nat.minFac_prime hden
  have := Fact.mk hp
  have hpd : p ∣ q.den := Nat.minFac_dvd _
  have h1 := h p
  have hq : (q : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
    rw [← Rat.num_div_den q]; push_cast; rw [Rat.num_div_den]
  rw [hq, norm_div] at h1
  have hnum : ‖(q.num : ℚ_[p])‖ = 1 := by
    by_contra hn
    have : ‖(q.num : ℚ_[p])‖ < 1 := lt_of_le_of_ne (Padic.norm_int_le_one _) hn
    rw [Padic.norm_intCast_lt_one_iff] at this
    have hc := q.reduced
    have : (p : ℤ) ∣ (q.den : ℤ) := by exact_mod_cast hpd
    have := Nat.Coprime.coprime_dvd_left (Int.natAbs_dvd_natAbs.mpr ‹(p:ℤ) ∣ q.num›) hc
    simp at this
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hpd)
  have hden' : ‖((q.den : ℤ) : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_intCast_lt_one_iff]; exact_mod_cast hpd
  push_cast at hden'
  rw [hnum] at h1
  have hpos : 0 < ‖(q.den : ℚ_[p])‖ := by
    rw [norm_pos_iff]; exact_mod_cast q.den_nz
  rw [one_div_le hpos one_pos] at h1
  simp at h1
  linarith

noncomputable def aa (p : ℕ) : ℕ := Nat.findGreatest (fun a => (a+1)^a ≤ p) p

noncomputable def tau (p : ℕ) [Fact p.Prime] : ℚ_[p] :=
  Classical.choose (exists_tau p (aa p))

theorem tau_spec1 (p : ℕ) [Fact p.Prime] : ‖tau p - (aa p : ℤ)‖ < 1 :=
  (Classical.choose_spec (exists_tau p (aa p))).1

theorem tau_spec2 (p : ℕ) [Fact p.Prime] (G : ℤ[X]) (hG : G ≠ 0) : aeval (tau p) G ≠ 0 :=
  (Classical.choose_spec (exists_tau p (aa p))).2 G hG

theorem tau_norm (p : ℕ) [Fact p.Prime] : ‖tau p‖ ≤ 1 := by
  have h1 := tau_spec1 p
  have h2 := Padic.norm_int_le_one (p := p) (aa p : ℤ)
  have := Padic.nonarchimedean (tau p - ((aa p : ℤ) : ℚ_[p])) ((aa p : ℤ) : ℚ_[p])
  rw [sub_add_cancel] at this
  exact this.trans (max_le h1.le h2)

def Rr : Subring ℚ[X] where
  carrier := {f | ∀ (p : ℕ) [Fact p.Prime], ‖aeval (tau p) f‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb p _
    simp only [map_mul, norm_mul]
    exact mul_le_one₀ (ha p) (norm_nonneg _) (hb p)
  one_mem' := by intro p _; simp
  add_mem' := by
    intro a b ha hb p _
    simp only [map_add]
    exact (Padic.nonarchimedean _ _).trans (max_le (ha p) (hb p))
  zero_mem' := by intro p _; simp
  neg_mem' := by
    intro a ha p _
    simpa using ha p

theorem mem_Rr {f : ℚ[X]} : f ∈ Rr ↔ ∀ (p : ℕ) [Fact p.Prime], ‖aeval (tau p) f‖ ≤ 1 := Iff.rfl

theorem X_mem : (X : ℚ[X]) ∈ Rr := by
  intro p _; simpa using tau_norm p

theorem lc_add_nonneg (f g : ℚ[X]) (hf : 0 ≤ f.leadingCoeff) (hg : 0 ≤ g.leadingCoeff) :
    0 ≤ (f + g).leadingCoeff := by
  rcases lt_trichotomy f.degree g.degree with h | h | h
  · rw [leadingCoeff_add_of_degree_lt h]; exact hg
  · by_cases hs : f.leadingCoeff + g.leadingCoeff = 0
    · by_cases hf0 : f = 0
      · simp [hf0, hg]
      · by_cases hg0 : g = 0
        · simp [hg0, hf]
        · have : 0 < f.leadingCoeff := lt_of_le_of_ne hf (Ne.symm (leadingCoeff_ne_zero.2 hf0))
          linarith
    · rw [leadingCoeff_add_of_degree_eq h hs]; linarith
  · rw [leadingCoeff_add_of_degree_lt' h]; exact hf

theorem lc_sub_comm (f g : ℚ[X]) : (f - g).leadingCoeff = - (g - f).leadingCoeff := by
  rw [← leadingCoeff_neg, neg_sub]

noncomputable instance : LinearOrder Rr where
  le a b := 0 ≤ (b.1 - a.1).leadingCoeff
  lt a b := 0 < (b.1 - a.1).leadingCoeff
  le_refl a := by simp
  le_trans a b c hab hbc := by
    have := lc_add_nonneg _ _ hbc hab
    simpa using this
  lt_iff_le_not_ge a b := by
    show _ ↔ _ ∧ ¬ (0 ≤ (a.1 - b.1).leadingCoeff)
    rw [lc_sub_comm a.1 b.1]
    constructor
    · intro h; exact ⟨h.le, by linarith⟩
    · intro h; push Not at h; linarith
  le_antisymm a b hab hba := by
    change 0 ≤ (a.1 - b.1).leadingCoeff at hba
    rw [lc_sub_comm] at hba
    have h0 : (b.1 - a.1).leadingCoeff = 0 := le_antisymm (by linarith) hab
    rw [leadingCoeff_eq_zero, sub_eq_zero] at h0
    exact Subtype.ext h0.symm
  le_total a b := by
    show 0 ≤ (b.1 - a.1).leadingCoeff ∨ 0 ≤ (a.1 - b.1).leadingCoeff
    rw [lc_sub_comm a.1 b.1]
    by_cases h : 0 ≤ (b.1 - a.1).leadingCoeff
    · exact Or.inl h
    · right; linarith
  toDecidableLE := Classical.decRel _

theorem le_def (a b : Rr) : a ≤ b ↔ 0 ≤ (b.1 - a.1).leadingCoeff := Iff.rfl
theorem lt_def (a b : Rr) : a < b ↔ 0 < (b.1 - a.1).leadingCoeff := Iff.rfl

instance : IsOrderedAddMonoid Rr where
  add_le_add_left a b h c := by
    rw [le_def] at *
    simpa using h

instance : ZeroLEOneClass Rr where
  zero_le_one := by rw [le_def]; simp

instance : IsStrictOrderedRing Rr := IsStrictOrderedRing.of_mul_pos (fun a b ha hb => by
  rw [lt_def] at *
  simp only [ZeroMemClass.coe_zero, sub_zero, Subring.coe_mul] at *
  rw [leadingCoeff_mul]; exact mul_pos ha hb)

theorem const_int {c : ℚ} (h : C c ∈ Rr) : c = (c.num : ℚ) :=
  rat_int_of_norm c (fun p _ => by simpa using h p)

theorem discrete : OMA.S_mo_288270.IsDiscreteOrdered Rr := by
  intro x hx
  rw [lt_def] at hx; rw [le_def]
  simp only [ZeroMemClass.coe_zero, sub_zero, OneMemClass.coe_one] at hx ⊢
  by_cases hd : x.1.natDegree = 0
  · have eq : x.1 = C (x.1.coeff 0) := eq_C_of_natDegree_eq_zero hd
    have hc : x.1.coeff 0 = ((x.1.coeff 0).num : ℚ) := const_int (eq ▸ x.2)
    rw [eq, leadingCoeff_C] at hx
    rw [eq, ← C_1, ← C_sub, leadingCoeff_C]
    rw [hc] at hx ⊢
    have : (0:ℤ) < (x.1.coeff 0).num := by exact_mod_cast hx
    have : (1:ℚ) ≤ ((x.1.coeff 0).num : ℚ) := by exact_mod_cast this
    linarith
  · rw [leadingCoeff_sub_of_degree_lt]
    · exact hx.le
    · rw [degree_one]; exact degree_pos_of_ne_zero_of_nonunit (by rintro h; simp [h] at hd) (by
        intro hu; exact hd (natDegree_eq_zero_of_isUnit hu))

theorem L1p (f : ℚ[X]) (hf : f ∈ Rr) (p : ℕ) (hp : p.Prime) :
    ∃ j : ℕ, j < p ∧ C (1/(p:ℚ)) * (f - C (j:ℚ)) ∈ Rr := by
  have := Fact.mk hp
  obtain ⟨j, hj, hmem⟩ := PadicInt.exists_mem_range (p := p) (x := ⟨aeval (tau p) f, hf p⟩)
  refine ⟨j, hj, ?_⟩
  intro q _
  simp only [map_mul, map_sub, aeval_C, norm_mul]
  by_cases hqp : q = p
  · subst hqp
    have h1 : ‖(⟨aeval (tau q) f, hf q⟩ - j : ℤ_[q])‖ < 1 :=
      PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 hmem)
    rw [PadicInt.norm_lt_one_iff_dvd] at h1
    obtain ⟨y, hy⟩ := h1
    have h2 : aeval (tau q) f - (j:ℚ_[q]) = (q:ℚ_[q]) * (y:ℚ_[q]) := by
      have := congrArg (fun z : ℤ_[q] => (z : ℚ_[q])) hy
      simp only [PadicInt.coe_mul, PadicInt.coe_natCast] at this
      rw [← this]; rfl
    have h3 : (algebraMap ℚ ℚ_[q]) (j:ℚ) = (j : ℚ_[q]) := by simp
    rw [h3, h2, norm_mul]
    have hq0 : ‖(q:ℚ_[q])‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; exact_mod_cast (Fact.out : q.Prime).ne_zero
    have : ‖(algebraMap ℚ ℚ_[q]) (1 / (q:ℚ))‖ = ‖(q:ℚ_[q])‖⁻¹ := by simp
    rw [this, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
    exact PadicInt.norm_le_one y
  · have : ‖(algebraMap ℚ ℚ_[q]) (1 / (p:ℚ))‖ = 1 := by
      simp only [one_div, map_inv₀, map_natCast, norm_inv]
      rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes (Fact.out) hp).2 hqp), inv_one]
    rw [this, one_mul]
    have h3 : (algebraMap ℚ ℚ_[q]) (j:ℚ) = ((j:ℤ) : ℚ_[q]) := by simp
    rw [sub_eq_add_neg, h3]
    refine (Padic.nonarchimedean _ _).trans (max_le (hf q) ?_)
    rw [norm_neg]; exact Padic.norm_int_le_one _

theorem L1 (n : ℕ) (hn : 0 < n) :
    ∀ f ∈ Rr, ∃ j : ℕ, j < n ∧ C (1/(n:ℚ)) * (f - C (j:ℚ)) ∈ Rr := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf
  by_cases h1 : n = 1
  · subst h1; exact ⟨0, one_pos, by simpa using hf⟩
  · obtain ⟨p, hp, m, hm⟩ : ∃ p, p.Prime ∧ ∃ m, n = p * m :=
      ⟨_, Nat.minFac_prime h1, Nat.minFac_dvd n⟩
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hm; omega
      · exact h
    have hmn : m < n := by
      rw [hm]; have := hp.one_lt; nlinarith
    obtain ⟨j1, hj1, hg⟩ := ih m hmn hm0 f hf
    obtain ⟨j2, hj2, hh⟩ := L1p _ hg _ hp
    refine ⟨j1 + m * j2, ?_, ?_⟩
    · rw [hm]; nlinarith
    · convert hh using 1
      have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
      have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      ext i
      rw [hm]
      simp only [coeff_C_mul, coeff_sub, coeff_C]
      split_ifs <;> push_cast <;> field_simp <;> ring

theorem den_exists (f : ℚ[X]) :
    ∃ d : ℕ, 0 < d ∧ ∃ G : ℤ[X], G.map (Int.castRingHom ℚ) = C (d:ℚ) * f := by
  induction f using Polynomial.induction_on with
  | C c =>
    refine ⟨c.den, c.pos, C c.num, ?_⟩
    rw [map_C, ← C_mul]; congr 1
    simp [Rat.den_mul_eq_num]
  | add f g hf hg =>
    obtain ⟨d1, h1, G1, e1⟩ := hf
    obtain ⟨d2, h2, G2, e2⟩ := hg
    refine ⟨d1 * d2, by positivity, C (d2:ℤ) * G1 + C (d1:ℤ) * G2, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, e1, e2]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring
  | monomial n c h =>
    obtain ⟨d, hd, G, e⟩ := h
    exact ⟨d, hd, G * X, by rw [Polynomial.map_mul, e, Polynomial.map_X]; ring⟩

theorem intpoly_mem (G : ℤ[X]) : G.map (Int.castRingHom ℚ) ∈ Rr := by
  induction G using Polynomial.induction_on with
  | C c =>
    rw [map_C]
    have : C ((Int.castRingHom ℚ) c) = ((c : ℤ) : ℚ[X]) := by simp
    rw [this]; exact intCast_mem _ _
  | add f g hf hg => rw [Polynomial.map_add]; exact add_mem hf hg
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X]
    exact mul_mem h X_mem

theorem lc_key (b r : ℚ[X]) (hdeg : r.degree < b.degree) (c : ℚ) (hc : c ≠ 0) :
    (C c * b + r).leadingCoeff = c * b.leadingCoeff := by
  have hb : b ≠ 0 := by rintro rfl; simp at hdeg
  rw [leadingCoeff_add_of_degree_lt', leadingCoeff_mul, leadingCoeff_C]
  rw [degree_C_mul hc]; exact hdeg

theorem euclid_pos (a b : Rr) (hb : 0 < b) : ∃ q r : Rr, a = b * q + r ∧ 0 ≤ r ∧ r < b := by
  have hlcb : 0 < b.1.leadingCoeff := by rw [lt_def] at hb; simpa using hb
  have hb0 : b.1 ≠ 0 := by intro h; rw [h] at hlcb; simp at hlcb
  obtain ⟨d, hd, G, hG⟩ := den_exists (a.1 / b.1)
  have hF : C (d:ℚ) * (a.1 / b.1) ∈ Rr := hG ▸ intpoly_mem G
  obtain ⟨j, hj, hQ⟩ := L1 d hd _ hF
  have hdiv : a.1 = b.1 * (a.1 / b.1) + a.1 % b.1 := (EuclideanDomain.div_add_mod a.1 b.1).symm
  have hdeg : (a.1 % b.1).degree < b.1.degree := degree_mod_lt _ hb0
  set q0 := a.1 / b.1
  set r0 := a.1 % b.1
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hQe : C (1/(d:ℚ)) * (C (d:ℚ) * q0 - C (j:ℚ)) = q0 - C ((j:ℚ)/d) := by
    ext i; simp only [coeff_C_mul, coeff_sub, coeff_C]
    split_ifs
    · field_simp
    · simp [hd']
  rw [hQe] at hQ
  have hrmem : ∀ q ∈ Rr, a.1 - b.1 * q ∈ Rr := fun q hq => sub_mem a.2 (mul_mem b.2 hq)
  by_cases hj0 : j = 0
  · have hq0 : q0 ∈ Rr := by simpa [hj0] using hQ
    by_cases hr : 0 ≤ r0.leadingCoeff
    · refine ⟨⟨q0, hq0⟩, ⟨a.1 - b.1 * q0, hrmem _ hq0⟩, Subtype.ext (by simp), ?_, ?_⟩
      · rw [le_def]; simp only [ZeroMemClass.coe_zero, sub_zero]
        rw [show a.1 - b.1 * q0 = r0 by rw [hdiv]; ring]; exact hr
      · rw [lt_def]; show 0 < (b.1 - (a.1 - b.1 * q0)).leadingCoeff
        rw [show a.1 - b.1 * q0 = r0 by rw [hdiv]; ring]
        rw [leadingCoeff_sub_of_degree_lt hdeg]; exact hlcb
    · push Not at hr
      have hq1 : q0 - 1 ∈ Rr := sub_mem hq0 (one_mem _)
      refine ⟨⟨q0 - 1, hq1⟩, ⟨a.1 - b.1 * (q0 - 1), hrmem _ hq1⟩, Subtype.ext (by simp), ?_, ?_⟩
      · rw [le_def]; simp only [ZeroMemClass.coe_zero, sub_zero]
        rw [show a.1 - b.1 * (q0 - 1) = r0 + b.1 by rw [hdiv]; ring]
        rw [leadingCoeff_add_of_degree_lt hdeg]; exact hlcb.le
      · rw [lt_def]; show 0 < (b.1 - (a.1 - b.1 * (q0 - 1))).leadingCoeff
        rw [show b.1 - (a.1 - b.1 * (q0 - 1)) = -r0 by rw [hdiv]; ring]
        rw [leadingCoeff_neg]; linarith
  · have hc0 : (0:ℚ) < (j:ℚ)/d := by
      apply div_pos; exact_mod_cast Nat.pos_of_ne_zero hj0; exact_mod_cast hd
    have hc1 : (j:ℚ)/d < 1 := by
      rw [div_lt_one (by exact_mod_cast hd)]; exact_mod_cast hj
    refine ⟨⟨_, hQ⟩, ⟨a.1 - b.1 * (q0 - C ((j:ℚ)/d)), hrmem _ hQ⟩, Subtype.ext (by simp), ?_, ?_⟩
    · rw [le_def]; simp only [ZeroMemClass.coe_zero, sub_zero]
      rw [show a.1 - b.1 * (q0 - C ((j:ℚ)/d)) = C ((j:ℚ)/d) * b.1 + r0 by rw [hdiv]; ring]
      rw [lc_key _ _ hdeg _ hc0.ne']; positivity
    · rw [lt_def]; show 0 < (b.1 - (a.1 - b.1 * (q0 - C ((j:ℚ)/d)))).leadingCoeff
      rw [show b.1 - (a.1 - b.1 * (q0 - C ((j:ℚ)/d))) = C (1 - (j:ℚ)/d) * b.1 + (-r0) by
        rw [hdiv, C_sub, C_1]; ring]
      rw [lc_key _ _ (by rwa [degree_neg]) _ (by linarith)]
      apply mul_pos (by linarith) hlcb

theorem euclid : OMA.S_mo_288270.HasEuclideanDivisions Rr := by
  intro a b hb
  rcases lt_or_gt_of_ne hb with h | h
  · obtain ⟨q, r, e, h1, h2⟩ := euclid_pos a (-b) (neg_pos.2 h)
    exact ⟨-q, r, by rw [e]; ring, h1, by rwa [abs_of_neg h]⟩
  · obtain ⟨q, r, e, h1, h2⟩ := euclid_pos a b h
    exact ⟨q, r, e, h1, by rwa [abs_of_pos h]⟩

theorem natnorm_le (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := p) (n : ℤ)
  simpa using this

theorem aa_spec (p : ℕ) (hp : 1 ≤ p) : (aa p + 1) ^ (aa p) ≤ p :=
  Nat.findGreatest_spec (P := fun a => (a+1)^a ≤ p) (m := 0) (Nat.zero_le _) (by simpa using hp)

theorem aa_ge (p A : ℕ) (h : (A + 1) ^ A ≤ p) : A ≤ aa p := by
  apply Nat.le_findGreatest (P := fun a => (a+1)^a ≤ p) _ h
  rcases Nat.eq_zero_or_pos A with hA | hA
  · omega
  · exact le_trans (Nat.le_succ A) ((Nat.le_self_pow hA.ne' (A+1)).trans h)

theorem eval_bound (G : ℤ[X]) (a : ℕ) :
    |G.eval (a:ℤ)| ≤ (∑ i ∈ Finset.range (G.natDegree + 1), |G.coeff i|) * ((a:ℤ)+1) ^ G.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hi' : i ≤ G.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  calc |(a:ℤ)| ^ i ≤ ((a:ℤ)+1) ^ i := by
        apply pow_le_pow_left₀ (abs_nonneg _); rw [abs_of_nonneg (by positivity)]; linarith
    _ ≤ ((a:ℤ)+1) ^ G.natDegree := pow_le_pow_right₀ (by linarith [show (0:ℤ) ≤ a by positivity]) hi'

theorem eventually_nonroot (G : ℤ[X]) (hG : G ≠ 0) : ∃ A : ℕ, ∀ a : ℕ, A ≤ a → G.eval (a:ℤ) ≠ 0 := by
  have hfin : {a : ℕ | G.eval (a:ℤ) = 0}.Finite := by
    apply (G.roots.toFinset.image Int.toNat).finite_toSet.subset
    intro a ha
    simp only [Set.mem_setOf_eq] at ha
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset]
    exact ⟨a, (mem_roots hG).2 ha, by simp⟩
  obtain ⟨A, hA⟩ := hfin.bddAbove
  refine ⟨A + 1, fun a ha h => ?_⟩
  have := hA h
  omega

theorem int_small (G : ℤ[X]) (hG : G ≠ 0) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → G.eval ((aa p : ℕ) : ℤ) ≠ 0 ∧ |G.eval ((aa p : ℕ) : ℤ)| < p := by
  obtain ⟨A, hA⟩ := eventually_nonroot G hG
  set H := ∑ i ∈ Finset.range (G.natDegree + 1), |G.coeff i|
  set A0 := A + G.natDegree + 1 + H.toNat
  refine ⟨(A0+1)^A0, fun p hp => ?_⟩
  have h1 : A0 ≤ aa p := aa_ge p A0 hp.le
  have h2 := aa_spec p (by have := Nat.one_le_pow A0 (A0+1) (by omega); omega)
  refine ⟨hA _ (by omega), ?_⟩
  set a := aa p
  have hb := eval_bound G a
  have hH : H < (a:ℤ) + 1 := by
    have := Int.self_le_toNat H; push_cast; omega
  have hH0 : 0 ≤ H := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have h3 : H * ((a:ℤ)+1) ^ G.natDegree < ((a:ℤ)+1) ^ (G.natDegree + 1) := by
    rw [pow_succ, mul_comm]
    exact mul_lt_mul_of_pos_left hH (by positivity)
  have h4 : ((a:ℤ)+1) ^ (G.natDegree + 1) ≤ ((a:ℤ)+1) ^ a :=
    pow_le_pow_right₀ (by omega) (by omega)
  have h5 : ((a:ℤ)+1) ^ a ≤ p := by exact_mod_cast h2
  linarith

theorem aeval_coe (p : ℕ) [Fact p.Prime] (y : ℤ_[p]) (G : ℤ[X]) :
    ((aeval y G : ℤ_[p]) : ℚ_[p]) = aeval (y : ℚ_[p]) G := by
  induction G using Polynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | monomial n c h => simp

theorem aeval_tau_le (p : ℕ) [Fact p.Prime] (G : ℤ[X]) : ‖aeval (tau p) G‖ ≤ 1 := by
  have h := aeval_coe p ⟨tau p, tau_norm p⟩ G
  have h' : ((⟨tau p, tau_norm p⟩ : ℤ_[p]) : ℚ_[p]) = tau p := rfl
  rw [h'] at h
  rw [← h, ← PadicInt.norm_def]
  exact PadicInt.norm_le_one _

theorem norm_one_large (G : ℤ[X]) (hG : G ≠ 0) :
    ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p → ‖aeval (tau p) G‖ = 1 := by
  obtain ⟨B, hB⟩ := int_small G hG
  refine ⟨B, fun p _ hp => ?_⟩
  obtain ⟨hne, hlt⟩ := hB p hp
  set e := G.eval ((aa p : ℕ) : ℤ)
  have hnd : ¬ (p:ℤ) ∣ e := by
    intro hd
    have := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hd)
    linarith
  have he1 : ‖(e : ℚ_[p])‖ = 1 := by
    refine le_antisymm (Padic.norm_int_le_one _) ?_
    by_contra h; push Not at h
    exact hnd (Padic.norm_intCast_lt_one_iff.1 h)
  rw [← he1]
  apply Padic.norm_eq_of_norm_sub_lt_right
  rw [he1]
  set y : ℤ_[p] := ⟨tau p, tau_norm p⟩
  have hy : ‖y - ((aa p : ℕ) : ℤ)‖ < 1 := by
    rw [PadicInt.norm_def]; simpa using tau_spec1 p
  rw [PadicInt.norm_lt_one_iff_dvd] at hy
  have hd := dvd_trans hy (sub_dvd_eval_sub y (((aa p : ℕ) : ℤ) : ℤ_[p]) (G.map (Int.castRingHom ℤ_[p])))
  rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def] at hd
  have k1 : eval y (G.map (Int.castRingHom ℤ_[p])) = aeval y G := by
    rw [eval_map, aeval_def, algebraMap_int_eq]
  have k2 : eval (((aa p : ℕ) : ℤ) : ℤ_[p]) (G.map (Int.castRingHom ℤ_[p])) = (e : ℤ_[p]) := by
    rw [eval_intCast_map]; simp [e]
  rw [k1, k2, PadicInt.coe_sub, aeval_coe, PadicInt.coe_intCast] at hd
  exact hd

theorem local_nat (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (hx : x ≠ 0) (h1 : ‖x‖ ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ ‖(n : ℚ_[p])‖ ≤ ‖x‖ := by
  have hv := Padic.norm_eq_zpow_neg_valuation hx
  have hp1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hv0 : 0 ≤ x.valuation := by
    by_contra hc; push Not at hc
    have : (1:ℝ) < (p:ℝ) ^ (-x.valuation) := one_lt_zpow₀ hp1 (by omega)
    linarith
  refine ⟨p ^ x.valuation.toNat, pow_pos (Fact.out : p.Prime).pos _, ?_⟩
  rw [hv, Nat.cast_pow, Padic.norm_p_pow]
  have : ((x.valuation.toNat : ℕ) : ℤ) = x.valuation := Int.toNat_of_nonneg hv0
  rw [this]

theorem exists_N (G : ℤ[X]) (hG : G ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ (p : ℕ) [Fact p.Prime], ‖(N : ℚ_[p])‖ ≤ ‖aeval (tau p) G‖ := by
  obtain ⟨B, hB⟩ := norm_one_large G hG
  have bl : ∀ p : ℕ, ∃ n : ℕ, 0 < n ∧ ∀ (hp : p.Prime),
      (letI := Fact.mk hp; ‖(n : ℚ_[p])‖ ≤ ‖aeval (tau p) G‖) := by
    intro p
    by_cases hp : p.Prime
    · have := Fact.mk hp
      obtain ⟨n, hn, h⟩ := local_nat p (aeval (tau p) G) (tau_spec2 p G hG) (aeval_tau_le p G)
      exact ⟨n, hn, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hp⟩
  choose n hn0 hn using bl
  refine ⟨∏ p ∈ Finset.range (B+1), n p, Finset.prod_pos (fun p _ => hn0 p), ?_⟩
  intro q _
  by_cases hq : q ∈ Finset.range (B+1)
  · rw [← Finset.mul_prod_erase _ _ hq, Nat.cast_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (natnorm_le q _)).trans ?_
    exact hn q (Fact.out)
  · rw [hB q (by simp at hq; omega)]
    exact natnorm_le q _

theorem bnd (f : ℚ[X]) (hf0 : f ≠ 0) :
    ∃ k : ℕ, ∀ m : ℕ, 0 < m → C (1/(m:ℚ)) * f ∈ Rr → m ≤ k := by
  obtain ⟨d, hd, G, hG⟩ := den_exists f
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hG0 : G ≠ 0 := by
    rintro rfl
    simp only [Polynomial.map_zero] at hG
    exact (mul_ne_zero (by simpa using hd') hf0) hG.symm
  obtain ⟨N, hN0, hN⟩ := exists_N G hG0
  refine ⟨N, fun m hm hmem => ?_⟩
  have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ∀ (p : ℕ) [Fact p.Prime], ‖(((N:ℚ) / m : ℚ) : ℚ_[p])‖ ≤ 1 := by
    intro p _
    have h1 := hmem p
    have h2 := hN p
    have h3 : aeval (tau p) G = (d : ℚ_[p]) * aeval (tau p) f := by
      have := congrArg (aeval (tau p)) hG
      rw [← algebraMap_int_eq, aeval_map_algebraMap] at this
      rw [this]; simp
    have hmp : (m : ℚ_[p]) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [map_mul, aeval_C, norm_mul] at h1
    have h4 : ‖(algebraMap ℚ ℚ_[p]) (1 / (m:ℚ))‖ = ‖(m:ℚ_[p])‖⁻¹ := by simp
    rw [h4] at h1
    rw [h3, norm_mul] at h2
    have h5 : ‖aeval (tau p) f‖ ≤ ‖(m:ℚ_[p])‖ := by
      have hpos : 0 < ‖(m:ℚ_[p])‖ := norm_pos_iff.2 hmp
      rw [inv_mul_le_iff₀ hpos, mul_one] at h1; exact h1
    have h6 : ‖(N:ℚ_[p])‖ ≤ ‖(m:ℚ_[p])‖ := by
      refine h2.trans ((mul_le_of_le_one_left (norm_nonneg _) (natnorm_le p d)).trans h5)
    push_cast
    rw [norm_div, div_le_one (norm_pos_iff.2 hmp)]
    exact h6
  have hz := rat_int_of_norm _ key
  set z := ((N:ℚ) / m).num
  have hNz : (N:ℤ) = m * z := by
    have : (N:ℚ) = m * z := by rw [← hz]; field_simp
    exact_mod_cast this
  have hdvd : (m:ℤ) ∣ (N:ℤ) := ⟨z, hNz⟩
  exact Nat.le_of_dvd hN0 (Int.natCast_dvd_natCast.1 hdvd)

theorem atomic_aux : ∀ D k : ℕ, ∀ g : Rr, g ≠ 0 → ¬IsUnit g → g.1.natDegree = D →
    (∀ m : ℕ, 0 < m → C (1/(m:ℚ)) * g.1 ∈ Rr → m ≤ k) →
    ∃ l : List Rr, (∀ y ∈ l, Irreducible y) ∧ l.prod = g := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ihD =>
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro g hg0 hgu hdeg hbnd
  by_cases hirr : Irreducible g
  · exact ⟨[g], by simp [hirr], by simp⟩
  have hk1 : 1 ≤ k := hbnd 1 one_pos (by simpa using g.2)
  have H : ∀ z w : Rr, g = z * w → ¬IsUnit z → ¬IsUnit w →
      ∃ l : List Rr, (∀ y ∈ l, Irreducible y) ∧ l.prod = z := by
    intro z w hzw hz hw
    have hz0 : z ≠ 0 := by rintro rfl; exact hg0 (by rw [hzw, zero_mul])
    have hw0 : w ≠ 0 := by rintro rfl; exact hg0 (by rw [hzw, mul_zero])
    have hz0' : z.1 ≠ 0 := fun h => hz0 (Subtype.ext h)
    have hw0' : w.1 ≠ 0 := fun h => hw0 (Subtype.ext h)
    have hdeg' : z.1.natDegree + w.1.natDegree = D := by
      rw [← hdeg, hzw, Subring.coe_mul, natDegree_mul hz0' hw0']
    by_cases hwd : w.1.natDegree = 0
    · have eq : w.1 = C (w.1.coeff 0) := eq_C_of_natDegree_eq_zero hwd
      have hc : w.1.coeff 0 = ((w.1.coeff 0).num : ℚ) := const_int (eq ▸ w.2)
      set e := (w.1.coeff 0).num
      have hwe : w.1 = C (e:ℚ) := by rw [eq, ← hc]
      set t := e.natAbs
      have ht2 : 2 ≤ t := by
        by_contra hlt
        have : t = 0 ∨ t = 1 := by omega
        rcases this with h | h
        · apply hw0'; rw [hwe, Int.natAbs_eq_zero.1 h]; simp
        · apply hw
          rcases Int.natAbs_eq_iff.1 h with h' | h'
          · have : w = 1 := Subtype.ext (by rw [hwe, h']; simp)
            rw [this]; exact isUnit_one
          · have : w = -1 := Subtype.ext (by rw [hwe, h']; simp)
            rw [this]; exact isUnit_one.neg
      have ht0 : (t:ℚ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      apply ihk (k / 2) (Nat.div_lt_self (by omega) (by norm_num)) z hz0 hz (by omega)
      intro m hm hmem
      have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      have hmem2 : C (1/((m * t : ℕ):ℚ)) * g.1 ∈ Rr := by
        rw [hzw, Subring.coe_mul, hwe]
        rcases Int.natAbs_eq e with h | h
        · have he' : (e:ℚ) = (t:ℚ) := by rw [← Int.cast_natCast]; exact congrArg _ h
          convert hmem using 1
          rw [he']; ext i
          simp only [coeff_C_mul, coeff_mul_C, Nat.cast_mul]
          field_simp
        · have := neg_mem hmem
          have he' : (e:ℚ) = -(t:ℚ) := by rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg _ h
          convert this using 1
          rw [he']; ext i
          simp only [coeff_C_mul, coeff_mul_C, coeff_neg, Nat.cast_mul]
          field_simp
      have := hbnd (m * t) (by positivity) hmem2
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
    · have hlt : z.1.natDegree < D := by omega
      obtain ⟨k', hk'⟩ := bnd z.1 hz0'
      exact ihD _ hlt k' z hz0 hz rfl hk'
  obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y : Rr, g = x * y ∧ ¬IsUnit x ∧ ¬IsUnit y := by
    rw [irreducible_iff] at hirr
    push Not at hirr
    obtain ⟨a, b, h1, h2, h3⟩ := hirr hgu
    exact ⟨a, b, h1, h2, h3⟩
  obtain ⟨lx, hlx, hpx⟩ := H x y hxy hx hy
  obtain ⟨ly, hly, hpy⟩ := H y x (by rw [hxy, mul_comm]) hy hx
  refine ⟨lx ++ ly, ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.1 hz with h | h
    · exact hlx z h
    · exact hly z h
  · rw [List.prod_append, hpx, hpy, hxy]

theorem atomic : OMA.S_mo_288270.IsAtomicRing Rr := by
  intro x hx hxu
  have hx' : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨k, hk⟩ := bnd x.1 hx'
  exact atomic_aux _ k x hx hxu rfl hk

theorem not_int : ¬ Nonempty (Rr ≃+* ℤ) := by
  rintro ⟨e⟩
  have h := e.symm_apply_apply ⟨X, X_mem⟩
  have h2 : e.symm (e ⟨X, X_mem⟩) = ((e ⟨X, X_mem⟩ : ℤ) : Rr) :=
    eq_intCast e.symm.toRingHom _
  rw [h2] at h
  have h3 := congrArg Subtype.val h
  simp only [SubringClass.coe_intCast] at h3
  have := congrArg natDegree h3
  simp at this

end OMAX

theorem OMA.solution : type_of% @OMA.S_mo_288270.main :=
  ⟨OMAX.Rr, inferInstance, inferInstance, inferInstance, OMAX.discrete, OMAX.euclid,
    OMAX.atomic, OMAX.not_int⟩
