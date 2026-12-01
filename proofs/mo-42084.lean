import OMAStatements.S_mo_42084

-- Problem: Counting and understanging commuting functions.
-- Upstream: formal-conjectures statements/mo-42084.lean:0 (declaration OMA.S_mo_42084.main)
-- Credit: @tanaeem-moosa (with proof ideas and lemmas from @thomasharvey94, @petejkim, @ksokolovskiy)
-- Statement credit: @lightsmite; Source: Jeff Norden, MathOverflow 42084.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Cp15

open MulAction
open scoped BigOperators
noncomputable section

private theorem weightedDvd {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (w : X → ℕ) (hw : ∀ g : G, ∀ x, w (g • x) = w x)
    (hd : ∀ x, Nat.card (stabilizer G x) ∣ w x) :
    Fintype.card G ∣ ∑ x, w x := by
  classical
  let Ω := orbitRel.Quotient G X
  let : Fintype Ω := Fintype.ofFinite _
  let e := selfEquivSigmaOrbits' G X
  rw [← e.symm.sum_comp w, Fintype.sum_sigma]
  apply Finset.dvd_sum
  intro q _
  let : Fintype (stabilizer G q.out) := Fintype.ofFinite _
  have hconst (a : q.orbit) : w (e.symm ⟨q, a⟩) = w q.out := by
    change w a.val = w q.out
    obtain ⟨a, ha⟩ := a
    rw [orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq'] at ha
    obtain ⟨g, hg⟩ := ha
    change w a = w q.out
    rw [← hg, hw]
  simp_rw [hconst]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have horbit : Fintype.card q.orbit = Fintype.card (orbit G q.out) :=
    Fintype.card_congr (Equiv.setCongr (orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq'))
  rw [horbit, ← card_orbit_mul_card_stabilizer_eq_card_group G q.out]
  apply Nat.mul_dvd_mul_left
  simpa only [Nat.card_eq_fintype_card] using hd q.out

private theorem free_dvd {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (h : ∀ x : X, Function.Injective (fun g : G => g • x)) :
    Fintype.card G ∣ Fintype.card X := by
  classical
  let Ω := orbitRel.Quotient G X
  let : Fintype Ω := Fintype.ofFinite _
  rw [Fintype.card_congr (selfEquivSigmaOrbits' G X), Fintype.card_sigma]
  apply Finset.dvd_sum
  intro q _
  let e : G ≃ orbit G q.out := Equiv.ofBijective
    (fun g => ⟨g • q.out, ⟨g, rfl⟩⟩) ⟨fun _ _ he => h _ (congrArg Subtype.val he),
      fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩
  exact dvd_of_eq (Fintype.card_congr (e.trans (Equiv.setCongr
    (orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq').symm)))

variable {G : Type*} [Group G]

private def conj (a : G) (f : G → G) (x : G) : G := a * f (a⁻¹ * x)

private theorem conj_mul (a b : G) (f : G → G) :
    conj (a * b) f = conj a (conj b f) := by
  funext x
  simp [conj, mul_assoc]

private theorem conj_one (f : G → G) : conj 1 f = f := by
  funext x
  simp [conj]

private def conjAction (G : Type*) [Group G] : MulAction G (G → G) where
  smul := conj
  one_smul := conj_one
  mul_smul := conj_mul

private abbrev C (f : G → G) := {g : G → G // f ∘ g = g ∘ f}

private theorem conj_comp (a : G) (f g : G → G) :
    conj a (f ∘ g) = conj a f ∘ conj a g := by
  funext x
  simp [conj]

private def conjMap (a : G) {f : G → G} (g : C f) : C (conj a f) :=
  ⟨conj a g.val, by rw [← conj_comp, ← conj_comp, g.property]⟩

private def conjEquiv (a : G) (f : G → G) : C f ≃ C (conj a f) where
  toFun := conjMap a
  invFun g := ⟨conj a⁻¹ g.val, by
    have h := (conjMap a⁻¹ g).property
    change conj a⁻¹ (conj a f) ∘ conj a⁻¹ g.val = conj a⁻¹ g.val ∘ conj a⁻¹ (conj a f) at h
    simpa only [← conj_mul, inv_mul_cancel, conj_one] using h⟩
  left_inv g := Subtype.ext (by
    change conj a⁻¹ (conj a g.val) = _
    rw [← conj_mul, inv_mul_cancel, conj_one])
  right_inv g := Subtype.ext (by
    change conj a (conj a⁻¹ g.val) = _
    rw [← conj_mul, mul_inv_cancel, conj_one])

private theorem group_dvd [Fintype G] :
    Fintype.card G ∣ Nat.card {fg : (G → G) × (G → G) // fg.1 ∘ fg.2 = fg.2 ∘ fg.1} := by
  classical
  let : MulAction G (G → G) := conjAction G
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun f g : G → G => f ∘ g = g ∘ f)), Fintype.card_sigma]
  apply weightedDvd (fun f : G → G => Fintype.card (C f))
  · intro a f
    exact (Fintype.card_congr (conjEquiv a f)).symm
  intro f
  let H := stabilizer G f
  let : Fintype H := Fintype.ofFinite _
  have comm (h : H) (x : G) : f (h.val * x) = h.val * f x := by
    have he : conj h.val f = f := h.property
    have he' := congrFun he (h.val * x)
    simpa [conj] using he'.symm
  let act (h : H) (g : C f) : C f := ⟨fun x => h.val * g.val x, by
    funext x
    change f (h.val * g.val x) = h.val * g.val (f x)
    rw [comm, show f (g.val x) = g.val (f x) from congrFun g.property x]⟩
  let : MulAction H (C f) := {
    smul := act
    one_smul := fun g => Subtype.ext (funext fun x => one_mul (g.val x))
    mul_smul := fun h k g => Subtype.ext (funext fun x => mul_assoc h.val k.val (g.val x)) }
  change Nat.card H ∣ _
  rw [Nat.card_eq_fintype_card]
  apply free_dvd (G := H)
  intro g h k he
  have hk : h.val * g.val 1 = k.val * g.val 1 := congrArg (fun (x : C f) => x.val 1) he
  exact Subtype.ext (mul_right_cancel hk)

theorem cp_dvd (n : ℕ) (hn : 0 < n) : n ∣
    Fintype.card {fg : (Fin n → Fin n) × (Fin n → Fin n) // fg.1 ∘ fg.2 = fg.2 ∘ fg.1} := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [← Nat.card_eq_fintype_card]
  have h := group_dvd (G := Multiplicative (Fin n))
  rw [Fintype.card_multiplicative, Fintype.card_fin] at h
  unfold Multiplicative at h
  exact h

end
end Cp15

namespace CycleLengthArithmetic

/-- A product of two distinct listed indices divides the factorial. -/
theorem two_factors {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ n) :
    a * b ∣ n.factorial := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  apply dvd_trans _ (Nat.factorial_dvd_factorial hb)
  rw [Nat.factorial_succ, Nat.mul_comm (c + 1)]
  exact Nat.mul_dvd_mul (Nat.dvd_factorial ha (by omega)) (dvd_refl _)

/-- All composite cycle lengths except four divide the factorial of their predecessor. -/
theorem composite_dvd_pred_factorial {k : ℕ} (hk : 2 ≤ k) (hc : ¬ k.Prime)
    (hfour : k ≠ 4) : k ∣ (k - 1).factorial := by
  obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.not_prime_iff_exists_mul_eq hk).mp hc
  have ha' : 0 < a := by by_contra! h; simp_all
  have hb' : 0 < b := by by_contra! h; simp_all
  rcases lt_trichotomy a b with h | rfl | h
  · exact two_factors ha' h (by omega)
  · have ha3 : 3 ≤ a := by
      by_contra! ha3
      interval_cases a <;> simp_all
    have h2a : 2 * a < a * a := by nlinarith [Nat.mul_le_mul_right a ha3]
    exact dvd_trans (Nat.mul_dvd_mul_left a (dvd_mul_left a 2))
      (two_factors ha' (show a < 2 * a by omega) (by omega))
  · rw [Nat.mul_comm a b] at *
    exact two_factors hb' h (by omega)

theorem four_exception : ¬ 4 ∣ (4 - 1).factorial ∧ 2 ∣ (4 - 1).factorial := by decide

/-- If the predecessor factorial is deficient at `p`, but `p * C` still divides `n!`,
then `p^2` divides `n`. -/
theorem square_dvd_of_deficit {p n C : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hdiv : p * C ∣ n.factorial) (hdef : (n - 1).factorial.factorization p < C.factorization p) :
    p ^ 2 ∣ n := by
  have hC : C ≠ 0 := by rintro rfl; simp at hdef
  have h := (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero hC)
    (Nat.factorial_ne_zero n)).mpr hdiv p
  rw [← Nat.mul_factorial_pred hn, Nat.factorization_mul hp.ne_zero hC,
    Nat.factorization_mul hn (Nat.factorial_ne_zero _), Finsupp.add_apply,
    Finsupp.add_apply, hp.factorization_self] at h
  exact (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)

theorem prime_deficit {n C : ℕ} (hn : n ≠ 0) (hdiv : C ∣ n.factorial)
    (hbad : ¬ C ∣ (n - 1).factorial) :
    ∃ p, p.Prime ∧ p ∣ n ∧ (n - 1).factorial.factorization p < C.factorization p := by
  have hC : C ≠ 0 := by rintro rfl; exact Nat.factorial_ne_zero _ (zero_dvd_iff.mp hdiv)
  rw [← Nat.factorization_le_iff_dvd hC (Nat.factorial_ne_zero _), Finsupp.le_def] at hbad
  push Not at hbad
  obtain ⟨p, h⟩ := hbad
  have hp : p.Prime := by
    by_contra hnp
    simp [Nat.factorization_eq_zero_of_not_prime C hnp] at h
  have hc := (Nat.factorization_le_iff_dvd hC (Nat.factorial_ne_zero n)).mpr hdiv p
  rw [← Nat.mul_factorial_pred hn, Nat.factorization_mul hn (Nat.factorial_ne_zero _),
    Finsupp.add_apply] at hc
  exact ⟨p, hp, (hp.dvd_iff_one_le_factorization hn).mpr (by omega), h⟩

end CycleLengthArithmetic

namespace Block15

theorem factorial_pow_dvd (s r : ℕ) : (s.factorial) ^ r ∣ (s * r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem block_dvd (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hd : k ∣ (k - 1).factorial) : k ^ r * r.factorial ∣ (k * r - 1).factorial := by
  have eq : k - 1 = (k - 2) + 1 := by omega
  rw [eq, Nat.factorial_succ] at hd
  have hc : Nat.Coprime k ((k - 2) + 1) := by
    rw [← eq, Nat.coprime_self_sub_right (by omega)]
    simp
  have h : k ∣ (k - 2).factorial := hc.dvd_of_dvd_mul_left hd
  apply Dvd.dvd.trans (mul_dvd_mul_right ((pow_dvd_pow_of_dvd h r).trans (factorial_pow_dvd _ _)) r.factorial)
  apply (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
  apply Nat.factorial_dvd_factorial
  have hkr : ((k - 2) + 2) * r = k * r := by rw [Nat.sub_add_cancel hk]
  rw [Nat.add_mul] at hkr
  omega

/-- The unrestricted bound, used for the other cycle lengths. -/
theorem block_dvd_factorial (k r : ℕ) (hk : 1 ≤ k) :
    k ^ r * r.factorial ∣ (k * r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hle : k * r ≤ k * (r + 1) - 1 := by rw [Nat.mul_succ]; omega
    have hpos : 1 ≤ k * (r + 1) := Nat.mul_pos (by omega) (by omega)
    have hd := ih.trans (Nat.factorial_dvd_factorial hle)
    have hf : (k * (r + 1)).factorial = k * (r + 1) * (k * (r + 1) - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hpos]
    rw [hf, pow_succ, Nat.factorial_succ]
    simpa only [Nat.succ_eq_add_one, mul_assoc, mul_comm, mul_left_comm] using mul_dvd_mul_left (k * (r + 1)) hd

/-- One can retain every internal ordering of a distinguished cycle. -/
theorem block_dvd_factorial_extra (k r c : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hc : c * k ∣ k.factorial) : c * (k ^ r * r.factorial) ∣ (k * r).factorial := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hz : r = 0
    · subst r
      simpa using hc
    have hle : k * r ≤ k * (r + 1) - 1 := by rw [Nat.mul_succ]; omega
    have hpos : 1 ≤ k * (r + 1) := Nat.mul_pos (by omega) (by omega)
    have hd := (ih (by omega)).trans (Nat.factorial_dvd_factorial hle)
    have hf : (k * (r + 1)).factorial = k * (r + 1) * (k * (r + 1) - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hpos]
    rw [hf, pow_succ, Nat.factorial_succ]
    simpa only [Nat.succ_eq_add_one, mul_assoc, mul_comm, mul_left_comm] using
      mul_dvd_mul_left (k * (r + 1)) hd

end Block15

namespace PrimeBlock15

theorem primeAway {p k a : ℕ} (hk : 2 ≤ k) (ha : 0 < a) (hn : ¬ p ∣ k) :
    (k ^ a * a.factorial).factorization p ≤ ((k * a - 1).factorial).factorization p := by
  have ha' : a ≤ k * a - 1 := by
    have h := Nat.mul_le_mul_right a hk
    omega
  have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero a)
    (Nat.factorial_ne_zero (k * a - 1))).mpr (Nat.factorial_dvd_factorial ha')
  simpa [Nat.factorization_mul (pow_ne_zero a (by omega : k ≠ 0)) a.factorial_ne_zero,
    Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hn] using h p

theorem fourExtra (a : ℕ) (ha : 0 < a) : 2 * (4 ^ a * a.factorial) ∣ (4 * a).factorial := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  induction b with
  | zero => decide
  | succ b ih =>
    obtain ⟨d, hd⟩ := ih (by omega)
    change 2 * (4 ^ (b + 1 + 1) * (b + 1 + 1).factorial) ∣ (4 * (b + 1 + 1)).factorial
    rw [show 4 * (b + 1 + 1) = 4 * (b + 1) + 3 + 1 by omega, Nat.factorial_succ (4 * (b + 1) + 3),
      Nat.factorial_succ (4 * (b + 1) + 2), Nat.factorial_succ (4 * (b + 1) + 1), Nat.factorial_succ (4 * (b + 1)), hd]
    refine ⟨(4 * (b + 1) + 3) * (4 * (b + 1) + 2) * (4 * (b + 1) + 1) * d, ?_⟩
    rw [pow_succ 4 (b + 1), Nat.factorial_succ (b + 1)]
    change _ = 2 * (4 ^ (b + 1) * 4 * ((b + 1 + 1) * (b + 1).factorial)) * _
    generalize (b + 1).factorial = A
    generalize (4 : ℕ) ^ (b + 1) = B
    ring

end PrimeBlock15

namespace MoGlobal
open Finset

theorem block_factorial {k : ℕ} (hk : 0 < k) (a : ℕ) :
    k ^ a * a.factorial ∣ (k * a).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    have he : k * (a + 1) = (k * a + (k - 1)) + 1 := by rw [Nat.mul_add, Nat.mul_one]; omega
    have h := ih.trans (Nat.factorial_dvd_factorial (Nat.le_add_right (k * a) (k - 1)))
    convert Nat.mul_dvd_mul_left (k * (a + 1)) h using 1
    · rw [pow_succ, Nat.factorial_succ]; ring
    · conv_lhs => rw [he, Nat.factorial_succ]
      rw [← he]

theorem central_factorial {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Nat.card (Subgroup.centralizer {σ}) ∣ n.factorial := by
  rw [σ.nat_card_centralizer]
  refine ⟨Nat.card {τ : Equiv.Perm (Fin n) | IsConj σ τ}, ?_⟩
  rw [mul_comm]
  simpa only [Fintype.card_fin] using σ.card_isConj_mul_eq.symm

theorem ka_le_n {n k : ℕ} (σ : Equiv.Perm (Fin n)) (hk : k ∈ σ.cycleType) :
    k * σ.cycleType.count k ≤ n := by
  have h := Finset.single_le_sum (fun (i : ℕ) (_ : i ∈ σ.cycleType.toFinset) =>
    Nat.zero_le (i * σ.cycleType.count i)) (Multiset.mem_toFinset.mpr hk)
  have hs : σ.cycleType.sum = ∑ i ∈ σ.cycleType.toFinset, i * σ.cycleType.count i := by
    simpa [nsmul_eq_mul, mul_comm] using Finset.sum_multiset_count σ.cycleType
  rw [← hs] at h
  exact h.trans (by simpa using σ.sum_cycleType_le)

theorem central_block {n k : ℕ} (σ : Equiv.Perm (Fin n)) (hk : k ∈ σ.cycleType) :
    Nat.card (Subgroup.centralizer {σ}) ∣ (k ^ σ.cycleType.count k * (σ.cycleType.count k).factorial) *
      (n - k * σ.cycleType.count k).factorial := by
  classical
  let m := σ.cycleType
  let t := m.toFinset
  let u := t.erase k
  let w := fun i : ℕ => i ^ m.count i * (m.count i).factorial
  let s := fun i : ℕ => i * m.count i
  have hkt : k ∈ t := by simpa [t, m] using hk
  have hsum : m.sum = ∑ i ∈ t, s i := by
    simpa [s, t, nsmul_eq_mul, mul_comm] using (Finset.sum_multiset_count m)
  have hs : m.sum = s k + ∑ i ∈ u, s i :=
    hsum.trans (t.add_sum_erase s hkt).symm
  have hle : m.sum ≤ n := by simpa [m] using σ.sum_cycleType_le
  have hrem : (n - m.sum) + ∑ i ∈ u, s i = n - s k := by omega
  have hprod : (∏ i ∈ u, w i) ∣ (∑ i ∈ u, s i).factorial := by
    refine (Finset.prod_dvd_prod_of_dvd w (fun i => (s i).factorial) ?_).trans
      (Nat.prod_factorial_dvd_factorial_sum u s)
    intro i hi
    have hmem : i ∈ σ.cycleType := Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hi)
    exact block_factorial (by have := Equiv.Perm.two_le_of_mem_cycleType hmem; omega) _
  have h := ((Nat.mul_dvd_mul_left ((n - m.sum).factorial) hprod).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add _ _))
  rw [hrem] at h
  have hn : Nat.card (Subgroup.centralizer {σ}) =
      w k * ((n - m.sum).factorial * ∏ i ∈ u, w i) := by
    rw [σ.nat_card_centralizer, Fintype.card_fin]
    change (n - m.sum).factorial * m.prod * _ = _
    rw [Finset.prod_multiset_count m, mul_assoc, ← Finset.prod_mul_distrib]
    change (n - m.sum).factorial * (∏ i ∈ t, w i) = _
    rw [← t.mul_prod_erase w hkt]
    ac_rfl
  rw [hn]
  exact Nat.mul_dvd_mul_left (w k) h

end MoGlobal

namespace MoGlue

theorem classify {n C : ℕ} (hn : 0 < n) (hCf : C ∣ n.factorial)
    (hbad : ¬ C ∣ (n - 1).factorial) (s : Multiset ℕ)
    (hmin : ∀ k ∈ s, 2 ≤ k) (hlen : ∀ k ∈ s, k * s.count k ≤ n)
    (hsplit : ∀ k ∈ s, C ∣ (k ^ (s.count k) * (s.count k).factorial) * (n - k * s.count k).factorial) :
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ s, k = p) ∨
    (4 ∣ n ∧ ∀ k ∈ s, k = 2 ∨ k = 4) := by
  have hC := Nat.pos_of_dvd_of_pos hCf n.factorial_pos
  rw [← Nat.factorization_le_iff_dvd hC.ne' (Nat.factorial_ne_zero _), Finsupp.le_def] at hbad
  push Not at hbad
  obtain ⟨p, hp⟩ := hbad
  have hprime : p.Prime := by
    by_contra h
    simp [Nat.factorization_eq_zero_of_not_prime _ h] at hp
  have hdvd : p ∣ n := by
    by_contra hd
    have bound := (Nat.factorization_le_iff_dvd hC.ne' n.factorial_ne_zero).mpr hCf p
    rw [← Nat.mul_factorial_pred hn.ne', Nat.factorization_mul hn.ne' (Nat.factorial_ne_zero _),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hd, zero_add] at bound
    omega
  have localDef (k : ℕ) (hk : k ∈ s) :
      ((k * s.count k - 1).factorial).factorization p < (k ^ (s.count k) * (s.count k).factorial).factorization p := by
    have hkpos : 0 < k := by have := hmin k hk; omega
    have hapos : 0 < s.count k := Multiset.count_pos.mpr hk
    have hw : k ^ (s.count k) * (s.count k).factorial ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hkpos.ne') (Nat.factorial_ne_zero _)
    have lower := (Nat.factorization_le_iff_dvd hC.ne' (mul_ne_zero hw (Nat.factorial_ne_zero _))).mpr (hsplit k hk) p
    have hsize : k * s.count k - 1 + (n - k * s.count k) = n - 1 := by
      have := hlen k hk
      have := Nat.mul_pos hkpos hapos
      omega
    have hm := Nat.factorial_mul_factorial_dvd_factorial_add (k * s.count k - 1) (n - k * s.count k)
    rw [hsize] at hm
    have upper := (Nat.factorization_le_iff_dvd
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)).mpr hm p
    rw [Nat.factorization_mul hw (Nat.factorial_ne_zero _), Finsupp.add_apply] at lower
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply] at upper
    omega
  have pdiv (k : ℕ) (hk : k ∈ s) : p ∣ k := by
    by_contra h
    exact (not_lt_of_ge (PrimeBlock15.primeAway (hmin k hk) (Multiset.count_pos.mpr hk) h)) (localDef k hk)
  have shapes (k : ℕ) (hk : k ∈ s) : k = p ∨ k = 4 := by
    by_cases h : k = 4
    · exact Or.inr h
    left
    by_cases hprimek : k.Prime
    · exact ((Nat.dvd_prime hprimek).mp (pdiv k hk)).resolve_left hprime.ne_one |>.symm
    have h := Block15.block_dvd k (s.count k) (hmin k hk) (Multiset.count_pos.mpr hk)
      (CycleLengthArithmetic.composite_dvd_pred_factorial (hmin k hk) hprimek h)
    have hw : k ^ (s.count k) * (s.count k).factorial ≠ 0 := by
      have := hmin k hk
      exact mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero _)
    exact ((not_lt_of_ge ((Nat.factorization_le_iff_dvd hw (Nat.factorial_ne_zero _)).mpr h p)) (localDef k hk)).elim
  by_cases hf : 4 ∈ s
  · right
    have h2 : p = 2 := by
      have hh : p ∣ 2 * 2 := pdiv 4 hf
      rcases hprime.dvd_mul.mp hh with h | h <;>
        exact ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hprime.ne_one
    subst p
    refine ⟨?_, shapes⟩
    have hcf : 2 * C ∣ n.factorial := by
      have h₁ := Nat.mul_dvd_mul_left 2 (hsplit 4 hf)
      rw [← mul_assoc] at h₁
      have h₂ := mul_dvd_mul_right (PrimeBlock15.fourExtra (s.count 4) (Multiset.count_pos.mpr hf)) (n - 4 * s.count 4).factorial
      exact h₁.trans (h₂.trans (Nat.factorial_mul_factorial_dvd_factorial (hlen 4 hf)))
    exact CycleLengthArithmetic.square_dvd_of_deficit Nat.prime_two hn.ne' hcf hp
  · exact Or.inl ⟨p, hprime, hdvd, fun k hk => (shapes k hk).resolve_right (fun h => hf (h ▸ hk))⟩

theorem central_classification {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (hbad : ¬ Nat.card (Subgroup.centralizer {σ}) ∣ (n - 1).factorial) :
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
    (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4) :=
  classify hn (MoGlobal.central_factorial σ) hbad σ.cycleType
    (fun _ h => Equiv.Perm.one_lt_of_mem_cycleType h)
    (fun _ h => MoGlobal.ka_le_n σ h) (fun _ h => MoGlobal.central_block σ h)

end MoGlue

open OMA.S_mo_42084 in
theorem OMA.solution : type_of% @OMA.S_mo_42084.main := by
  refine ⟨Cp15.cp_dvd, ?_⟩
  intro n hn σ h
  apply MoGlue.central_classification hn σ
  have he : centralizerCard σ = Nat.card (Subgroup.centralizer {σ}) := by
    unfold centralizerCard
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun τ => Subgroup.mem_centralizer_singleton_iff.symm)
  rwa [← he]
