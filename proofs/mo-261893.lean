import OMAStatements.S_mo_261893
import Mathlib

/-!
# Proof of closedness of coadjoint orbits and smoothness of stabilizers

Proves both parts of MathOverflow 261893 for any finite-dimensional nilpotent Lie algebra `L`
of nilpotence class `l < p` over a Hausdorff topological field `k` of characteristic `p > 0`:
1. (Q2) `StabCoordRing l b f` is smooth over `k` by showing `stabIdeal l b f` equals the
   linear ideal via the nilpotent invertible factorization `univExpAdNeg l b - 1 = D * U`,
   then exhibiting a `k`-algebra isomorphism to a polynomial ring `MvPolynomial (Fin r) k`.
2. (Q1) Every coadjoint orbit is Zariski-closed (hence closed in any Hausdorff vector-space
   topology) via the truncated Dynkin-Specht-Wever BCH formula in characteristic `p > l` and
   Kirillov's dimension induction.
-/

namespace OMA.P_mo_261893

open OMA.S_mo_261893

/-! ### Section 1: Characteristic `p` invertibility and lower central series basics -/

private lemma nat_cast_ne_zero_of_lt {k : Type} [Field k] {p : ℕ} [CharP k p]
    {m : ℕ} (hm0 : 0 < m) (hmp : m < p) : (m : k) ≠ 0 := by
  rw [ne_eq, CharP.cast_eq_zero_iff k p m]
  exact Nat.not_dvd_of_pos_of_lt hm0 hmp

private lemma factorial_cast_ne_zero_of_lt {k : Type} [Field k] {p : ℕ} [CharP k p]
    {m : ℕ} (hmp : m < p) : (m.factorial : k) ≠ 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (nat_cast_ne_zero_of_lt (Nat.succ_pos n) hmp)
      (ih (Nat.lt_of_succ_lt hmp))

private lemma neg_pow_eq_zero_of_pow_eq_zero {R : Type} [Ring R] {a : R} {n : ℕ}
    (h : a ^ n = 0) : (-a) ^ n = 0 := by
  rw [show -a = (-1 : R) * a by simp, (Commute.neg_one_left a).mul_pow, h, mul_zero]

private lemma ad_bracket_eq_commutator {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (x y : L) :
    LieAlgebra.ad k L ⁅x, y⁆ =
      LieAlgebra.ad k L x * LieAlgebra.ad k L y - LieAlgebra.ad k L y * LieAlgebra.ad k L x := by
  ext z
  simp [LieAlgebra.ad_apply, Module.End.mul_apply]

private lemma ad_mem_lcs {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (m : ℕ) (x : L) {y : L} (hy : y ∈ LieModule.lowerCentralSeries k L L m) :
    ⁅x, y⁆ ∈ LieModule.lowerCentralSeries k L L (m + 1) := by
  rw [LieModule.lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hy

private lemma ad_list_prod_mem_lcs {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (xs : List L) (y : L) :
    (xs.map (LieAlgebra.ad k L)).prod y ∈ LieModule.lowerCentralSeries k L L xs.length := by
  induction xs with
  | nil =>
    simp [LieModule.lowerCentralSeries_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, LieAlgebra.ad_apply,
      List.length_cons]
    exact ad_mem_lcs xs.length x ih

private lemma lcs_antitone {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {m n : ℕ} (hmn : m ≤ n) :
    LieModule.lowerCentralSeries k L L n ≤ LieModule.lowerCentralSeries k L L m := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih =>
    intro x hx
    rw [LieModule.lowerCentralSeries_succ] at hx
    exact ih (LieSubmodule.lie_le_right _ _ hx)

private lemma ad_list_prod_eq_zero {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {l : ℕ} (hl : LieModule.lowerCentralSeries k L L l = ⊥)
    {xs : List L} (hxs : l ≤ xs.length) :
    (xs.map (LieAlgebra.ad k L)).prod = 0 := by
  ext y
  have hmem : (xs.map (LieAlgebra.ad k L)).prod y ∈ LieModule.lowerCentralSeries k L L l :=
    lcs_antitone hxs (ad_list_prod_mem_lcs xs y)
  rw [hl, LieSubmodule.mem_bot] at hmem
  exact hmem

private lemma ad_pow_eq_zero {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {l : ℕ} (hl : LieModule.lowerCentralSeries k L L l = ⊥) (Y : L) :
    (LieAlgebra.ad k L Y) ^ l = 0 := by
  have h := ad_list_prod_eq_zero hl (xs := List.replicate l Y) (by simp)
  simpa [List.map_replicate, List.prod_replicate] using h

private lemma lcs_subalgebra_le {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (M : LieSubalgebra k L) (m : ℕ) (x : M)
    (hx : x ∈ LieModule.lowerCentralSeries k M M m) :
    (x : L) ∈ LieModule.lowerCentralSeries k L L m := by
  induction m generalizing x with
  | zero =>
    simp [LieModule.lowerCentralSeries_zero]
  | succ m ih =>
    rw [LieModule.lowerCentralSeries_succ] at hx
    let N' : LieSubmodule k M M :=
      { toSubmodule :=
          (LieModule.lowerCentralSeries k L L (m + 1)).toSubmodule.comap M.incl.toLinearMap
        lie_mem := fun {a b} hb => by
          change (⁅a, b⁆ : L) ∈ LieModule.lowerCentralSeries k L L (m + 1)
          exact LieSubmodule.lie_mem _ hb }
    have hle :
        ⁅(⊤ : LieIdeal k M), LieModule.lowerCentralSeries k M M m⁆ ≤ N' := by
      rw [LieSubmodule.lie_le_iff]
      intro a _ b hb
      exact ad_mem_lcs m (a : L) (ih b hb)
    exact hle hx

private lemma lcs_subalgebra_eq_bot {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (M : LieSubalgebra k L) {l : ℕ} (hl : LieModule.lowerCentralSeries k L L l = ⊥) :
    LieModule.lowerCentralSeries k M M l = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h := lcs_subalgebra_le M l x hx
  rw [hl, LieSubmodule.mem_bot] at h
  rw [LieSubmodule.mem_bot]
  exact Subtype.ext h

private lemma lcs_quotient_le {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (I : LieIdeal k L) (m : ℕ) (q : L ⧸ I)
    (hq : q ∈ LieModule.lowerCentralSeries k (L ⧸ I) (L ⧸ I) m) :
    ∃ x ∈ LieModule.lowerCentralSeries k L L m, LieSubmodule.Quotient.mk' I x = q := by
  induction m generalizing q with
  | zero =>
    obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' I q
    exact ⟨x, LieSubmodule.mem_top x, rfl⟩
  | succ m ih =>
    rw [LieModule.lowerCentralSeries_succ] at hq
    let N' : LieSubmodule k (L ⧸ I) (L ⧸ I) :=
      { toSubmodule :=
          Submodule.map (LieSubmodule.Quotient.mk' I).toLinearMap
            (LieModule.lowerCentralSeries k L L (m + 1)).toSubmodule
        lie_mem := fun {a b} hb => by
          rcases hb with ⟨xb, hxb, rfl⟩
          obtain ⟨xa, rfl⟩ := LieSubmodule.Quotient.surjective_mk' I a
          refine ⟨⁅xa, xb⁆, LieSubmodule.lie_mem _ hxb, rfl⟩ }
    have hle :
        ⁅(⊤ : LieIdeal k (L ⧸ I)),
          LieModule.lowerCentralSeries k (L ⧸ I) (L ⧸ I) m⁆ ≤ N' := by
      rw [LieSubmodule.lie_le_iff]
      intro a _ b hb
      obtain ⟨xa, rfl⟩ := LieSubmodule.Quotient.surjective_mk' I a
      obtain ⟨xb, hxb, rfl⟩ := ih b hb
      exact ⟨⁅xa, xb⁆, ad_mem_lcs m xa hxb, rfl⟩
    rcases hle hq with ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

private lemma lcs_quotient_eq_bot {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (I : LieIdeal k L) {l : ℕ} (hl : LieModule.lowerCentralSeries k L L l = ⊥) :
    LieModule.lowerCentralSeries k (L ⧸ I) (L ⧸ I) l = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨x, hx, rfl⟩ := lcs_quotient_le I l q hq
  rw [hl, LieSubmodule.mem_bot] at hx
  subst hx
  rw [map_zero, LieSubmodule.mem_bot]

private lemma exists_nonzero_central {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {l : ℕ} (hl : LieModule.lowerCentralSeries k L L l = ⊥) (hne : ∃ x : L, x ≠ 0) :
    ∃ Z : L, Z ≠ 0 ∧ ∀ W : L, ⁅W, Z⁆ = 0 := by
  classical
  have hex : ∃ n : ℕ, LieModule.lowerCentralSeries k L L n = ⊥ := ⟨l, hl⟩
  let m := Nat.find hex
  have hm_eq : LieModule.lowerCentralSeries k L L m = ⊥ := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, LieModule.lowerCentralSeries_zero] at hm_eq
    rcases hne with ⟨x, hx⟩
    have hxbot : x ∈ (⊥ : LieSubmodule k L L) := hm_eq ▸ LieSubmodule.mem_top x
    exact hx ((LieSubmodule.mem_bot x).mp hxbot)
  have hprev : LieModule.lowerCentralSeries k L L (m - 1) ≠ ⊥ :=
    Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
  have hZ : ∃ Z : L, Z ∈ LieModule.lowerCentralSeries k L L (m - 1) ∧ Z ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hprev
    rw [eq_bot_iff]
    intro z hz
    rw [LieSubmodule.mem_bot]
    exact hall z hz
  rcases hZ with ⟨Z, hZmem, hZne⟩
  refine ⟨Z, hZne, fun W => ?_⟩
  have hWZ : ⁅W, Z⁆ ∈ LieModule.lowerCentralSeries k L L ((m - 1) + 1) :=
    ad_mem_lcs (m - 1) W hZmem
  rw [Nat.sub_add_cancel hm_pos, hm_eq, LieSubmodule.mem_bot] at hWZ
  exact hWZ

/-! ### Section 2: Part A — Q2 Smoothness of the scheme-theoretic stabilizer -/

private lemma univAd_pow_eq_zero {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {d l : ℕ} (b : Module.Basis (Fin d) k L)
    (hl : LieModule.lowerCentralSeries k L L l = ⊥) :
    (univAd b) ^ l = 0 := by
  let A := MvPolynomial (Fin d) k
  let S : ℕ → Submodule A (Fin d → A) := fun m =>
    Submodule.span A {v : Fin d → A |
      ∃ z ∈ LieModule.lowerCentralSeries k L L m, v = fun t => MvPolynomial.C (b.repr z t)}
  have hstep : ∀ m (v : Fin d → A), v ∈ S m → univAd b v ∈ S (m + 1) := by
    intro m v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨z, hz, rfl⟩
      have hvec :
          univAd b (fun t => MvPolynomial.C (b.repr z t)) =
            ∑ i : Fin d, (MvPolynomial.X i : A) •
              (fun t => MvPolynomial.C (b.repr ⁅b i, z⁆ t)) := by
        funext t
        simp only [univAd, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hlin :
            ∑ j : Fin d, MvPolynomial.X i * MvPolynomial.C (b.repr z j) *
                MvPolynomial.C (b.repr ⁅b i, b j⁆ t) =
              MvPolynomial.X i * MvPolynomial.C
                (∑ j : Fin d, b.repr z j * b.repr ⁅b i, b j⁆ t) := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, mul_assoc]
        rw [hlin]
        congr 2
        have hzsum : ∑ j : Fin d, b.repr z j • b j = z := b.sum_repr z
        have hbr :
            ⁅b i, z⁆ = ∑ j : Fin d, b.repr z j • ⁅b i, b j⁆ := by
          conv_lhs => rw [← hzsum]
          rw [lie_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lie_smul]
        rw [hbr, map_sum]
        simp [Finset.sum_apply, smul_eq_mul]
      rw [hvec]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⁅b i, z⁆, ad_mem_lcs m (b i) hz, rfl⟩)
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ r hx
  have hmem0 : ∀ v : Fin d → A, v ∈ S 0 := by
    intro v
    have hvec :
        v = ∑ j : Fin d, v j • (fun t => MvPolynomial.C (b.repr (b j) t)) := by
      funext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
        Finsupp.single_apply]
      rw [Finset.sum_eq_single t]
      · simp
      · intro j _ hjt
        simp [hjt]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    rw [hvec]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _
        (Submodule.subset_span ⟨b j, by simp [LieModule.lowerCentralSeries_zero], rfl⟩)
  have hpow : ∀ m (v : Fin d → A), ((univAd b) ^ m) v ∈ S m := by
    intro m
    induction m with
    | zero =>
      intro v
      simpa using hmem0 v
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply]
      exact hstep m _ (ih v)
  have hbot : S l = ⊥ := by
    rw [eq_bot_iff, Submodule.span_le]
    rintro v ⟨z, hz, rfl⟩
    rw [hl, LieSubmodule.mem_bot] at hz
    subst hz
    funext t
    simp
  apply LinearMap.ext
  intro v
  have hv : ((univAd b) ^ l) v ∈ S l := hpow l v
  rw [hbot, Submodule.mem_bot] at hv
  exact hv

private lemma evalDual_add {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] {d : ℕ}
    (b : Module.Basis (Fin d) k L) (f : Module.Dual k L)
    (v w : Fin d → MvPolynomial (Fin d) k) :
    evalDual b f (v + w) = evalDual b f v + evalDual b f w := by
  simp only [evalDual, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma evalDual_sub {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] {d : ℕ}
    (b : Module.Basis (Fin d) k L) (f : Module.Dual k L)
    (v w : Fin d → MvPolynomial (Fin d) k) :
    evalDual b f (v - w) = evalDual b f v - evalDual b f w := by
  simp only [evalDual, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma evalDual_smul {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] {d : ℕ}
    (b : Module.Basis (Fin d) k L) (f : Module.Dual k L)
    (r : MvPolynomial (Fin d) k) (v : Fin d → MvPolynomial (Fin d) k) :
    evalDual b f (r • v) = r * evalDual b f v := by
  simp only [evalDual, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma evalDual_sum {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] {d : ℕ}
    (b : Module.Basis (Fin d) k L) (f : Module.Dual k L) {ι : Type} (s : Finset ι)
    (g : ι → Fin d → MvPolynomial (Fin d) k) :
    evalDual b f (∑ i ∈ s, g i) = ∑ i ∈ s, evalDual b f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalDual]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, evalDual_add, ih, Finset.sum_insert ha]

private lemma evalDual_single {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] {d : ℕ}
    (b : Module.Basis (Fin d) k L) (f : Module.Dual k L) (j : Fin d) :
    evalDual b f (Pi.single j 1) = MvPolynomial.C (f (b j)) := by
  simp only [evalDual]
  rw [Finset.sum_eq_single j]
  · simp
  · intro t _ htj
    simp [Pi.single_eq_of_ne htj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma vec_eq_sum_single {R : Type} [Semiring R] {d : ℕ} (v : Fin d → R) :
    v = ∑ t : Fin d, v t • Pi.single t (1 : R) := by
  funext s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    simp [Pi.single_eq_of_ne (Ne.symm hts)]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

private lemma stabIdeal_eq_linIdeal {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {d l : ℕ} (hl1 : 1 ≤ l) (b : Module.Basis (Fin d) k L) (f : Module.Dual k L)
    (hnil : LieModule.lowerCentralSeries k L L l = ⊥) :
    stabIdeal l b f =
      Ideal.span (Set.range (fun j : Fin d =>
        evalDual b f ((-univAd b) (Pi.single j 1)))) := by
  let A := MvPolynomial (Fin d) k
  let D : Module.End A (Fin d → A) := -univAd b
  have hDpow : D ^ l = 0 := neg_pow_eq_zero_of_pow_eq_zero (univAd_pow_eq_zero b hnil)
  let linPoly : Fin d → A := fun j => evalDual b f (D (Pi.single j 1))
  have hstab_eq : ∀ j : Fin d,
      stabPoly l b f j = evalDual b f ((univExpAdNeg l b - 1) (Pi.single j 1)) := by
    intro j
    simp only [stabPoly, LinearMap.sub_apply, Module.End.one_apply, evalDual_sub,
      evalDual_single]
  by_cases hl2 : l = 1
  · subst hl2
    have hD0 : D = 0 := by simpa using hDpow
    have hE1 : univExpAdNeg 1 b = 1 := by simp [univExpAdNeg]
    have h1 : stabPoly 1 b f = 0 := by
      funext j
      simp [hstab_eq j, hE1, evalDual]
    have h2 : linPoly = 0 := by
      funext j
      simp [linPoly, hD0, evalDual]
    change Ideal.span (Set.range (stabPoly 1 b f)) = Ideal.span (Set.range linPoly)
    rw [h1, h2]
  · have hl_ge2 : 2 ≤ l := by omega
    let U : Module.End A (Fin d → A) :=
      ∑ m ∈ Finset.range (l - 1),
        (MvPolynomial.C (((m + 1).factorial : k)⁻¹) : A) • D ^ m
    have hfac : univExpAdNeg l b - 1 = D * U := by
      have hsplit : univExpAdNeg l b = 1 + D * U := by
        have hlen : l = (l - 1) + 1 := by omega
        change ∑ m ∈ Finset.range l,
            (MvPolynomial.C ((m.factorial : k)⁻¹) : A) • D ^ m = 1 + D * U
        conv_lhs => rw [hlen, Finset.sum_range_succ']
        rw [add_comm]
        congr 1
        · simp
        · simp only [U, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_smul_comm, pow_succ']
      rw [hsplit, add_sub_cancel_left]
    let Q' : Module.End A (Fin d → A) :=
      ∑ m ∈ Finset.range (l - 2),
        (MvPolynomial.C (((m + 2).factorial : k)⁻¹) : A) • D ^ m
    let Q : Module.End A (Fin d → A) := D * Q'
    have hU : U = 1 + Q := by
      have hlen : l - 1 = (l - 2) + 1 := by omega
      simp only [U]
      conv_lhs => rw [hlen, Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · simp
      · simp only [Q, Q', Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_smul_comm, pow_succ']
    have hDQ' : Commute D Q' := by
      simp only [Commute, SemiconjBy, Q', Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]
    have hQpow : Q ^ l = 0 := by
      change (D * Q') ^ l = 0
      rw [hDQ'.mul_pow, hDpow, zero_mul]
    let Uinv : Module.End A (Fin d → A) := ∑ r ∈ Finset.range l, (-Q) ^ r
    have hU_mul_Uinv : U * Uinv = 1 := by
      have hnegQ : (-Q) ^ l = 0 := neg_pow_eq_zero_of_pow_eq_zero hQpow
      have htel : (1 - (-Q)) * Uinv = 1 - (-Q) ^ l := by
        simp only [Uinv, sub_mul, one_mul, Finset.mul_sum, Finset.sum_sub_distrib]
        have hstep : ∑ r ∈ Finset.range l, (-Q) * (-Q) ^ r =
            ∑ r ∈ Finset.range l, (-Q) ^ (r + 1) :=
          Finset.sum_congr rfl fun r _ => (pow_succ' _ r).symm
        rw [hstep]
        have h1 :
            ∑ r ∈ Finset.range (l + 1), (-Q) ^ r =
              (∑ r ∈ Finset.range l, (-Q) ^ r) + (-Q) ^ l := Finset.sum_range_succ _ l
        have h2 :
            ∑ r ∈ Finset.range (l + 1), (-Q) ^ r =
              1 + ∑ r ∈ Finset.range l, (-Q) ^ (r + 1) := by
          rw [Finset.sum_range_succ', pow_zero, add_comm]
        have h3 := h1.symm.trans h2
        exact sub_eq_of_eq_add (by rw [sub_add_eq_add_sub]; exact eq_sub_of_add_eq h3)
      rw [hU, show (1 : Module.End A (Fin d → A)) + Q = 1 - (-Q) by rw [sub_neg_eq_add],
        htel, hnegQ, sub_zero]
    have heval_lin : ∀ v : Fin d → A, evalDual b f (D v) = ∑ t : Fin d, v t * linPoly t := by
      intro v
      conv_lhs => rw [vec_eq_sum_single v]
      rw [map_sum, evalDual_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, evalDual_smul]
    have heval_stab : ∀ v : Fin d → A,
        evalDual b f ((univExpAdNeg l b - 1) v) = ∑ t : Fin d, v t * stabPoly l b f t := by
      intro v
      conv_lhs => rw [vec_eq_sum_single v]
      rw [map_sum, evalDual_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, evalDual_smul, hstab_eq t]
    apply le_antisymm
    · rw [stabIdeal, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [hstab_eq j, hfac, Module.End.mul_apply, heval_lin]
      exact Ideal.sum_mem _ fun t _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      change evalDual b f (D (Pi.single j 1)) ∈ stabIdeal l b f
      have hlin_eq :
          evalDual b f (D (Pi.single j 1)) =
            evalDual b f ((univExpAdNeg l b - 1) (Uinv (Pi.single j 1))) := by
        rw [hfac, ← Module.End.mul_apply, mul_assoc, hU_mul_Uinv, mul_one]
      rw [hlin_eq, heval_stab]
      exact Ideal.sum_mem _ fun t _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)

private lemma smooth_mvPolynomial_quotient_inr {k : Type} [Field k] (r s : ℕ) :
    Algebra.Smooth k
      (MvPolynomial (Fin r ⊕ Fin s) k ⧸
        Ideal.span (Set.range (fun v : Fin s =>
          (MvPolynomial.X (Sum.inr v) : MvPolynomial (Fin r ⊕ Fin s) k)))) := by
  let I : Ideal (MvPolynomial (Fin r ⊕ Fin s) k) :=
    Ideal.span (Set.range (fun v : Fin s =>
      (MvPolynomial.X (Sum.inr v) : MvPolynomial (Fin r ⊕ Fin s) k)))
  let π : MvPolynomial (Fin r ⊕ Fin s) k →ₐ[k] MvPolynomial (Fin r) k :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X 0)
  let ι : MvPolynomial (Fin r) k →ₐ[k] MvPolynomial (Fin r ⊕ Fin s) k :=
    MvPolynomial.rename Sum.inl
  have hcomp : π.comp ι = AlgHom.id k (MvPolynomial (Fin r) k) := by
    apply MvPolynomial.algHom_ext
    intro u
    simp [π, ι]
  have hsec : ∀ p : MvPolynomial (Fin r) k, π (ι p) = p := fun p =>
    AlgHom.congr_fun hcomp p
  have hsurj : Function.Surjective π := fun p => ⟨ι p, hsec p⟩
  have hdiff : ∀ p : MvPolynomial (Fin r ⊕ Fin s) k, p - ι (π p) ∈ I := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [π, ι]
    | add p q hp' hq' =>
      have h : p + q - ι (π (p + q)) = (p - ι (π p)) + (q - ι (π q)) := by
        simp [map_add]; ring
      rw [h]
      exact Ideal.add_mem I hp' hq'
    | mul_X p a hp' =>
      cases a with
      | inl u =>
        have h : p * MvPolynomial.X (Sum.inl u) - ι (π (p * MvPolynomial.X (Sum.inl u))) =
            (p - ι (π p)) * MvPolynomial.X (Sum.inl u) := by
          simp [π, ι, map_mul]; ring
        rw [h]
        exact Ideal.mul_mem_right _ I hp'
      | inr v =>
        have h : π (p * MvPolynomial.X (Sum.inr v)) = 0 := by
          simp [π, map_mul]
        rw [h, map_zero, sub_zero]
        exact Ideal.mul_mem_left I p (Ideal.subset_span ⟨v, rfl⟩)
  have hker : RingHom.ker π.toRingHom = I := by
    apply le_antisymm
    · intro p hp
      have hd := hdiff p
      have hp0 : π p = 0 := hp
      rw [hp0, map_zero, sub_zero] at hd
      exact hd
    · rw [Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      change π (MvPolynomial.X (Sum.inr v)) = 0
      simp [π]
  let e1 : (MvPolynomial (Fin r ⊕ Fin s) k ⧸ I) ≃ₐ[k]
      (MvPolynomial (Fin r ⊕ Fin s) k ⧸ RingHom.ker π.toRingHom) :=
    Ideal.quotientEquivAlgOfEq k hker.symm
  let e2 : (MvPolynomial (Fin r ⊕ Fin s) k ⧸ RingHom.ker π.toRingHom) ≃ₐ[k]
      MvPolynomial (Fin r) k :=
    Ideal.quotientKerAlgEquivOfSurjective hsurj
  have hsmooth : Algebra.Smooth k (MvPolynomial (Fin r) k) :=
    Algebra.Smooth.mk inferInstance inferInstance
  exact Algebra.Smooth.of_equiv (e1.trans e2).symm

private lemma linPoly_eq_sum_bracket {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {d : ℕ} (b : Module.Basis (Fin d) k L) (f : Module.Dual k L) (j : Fin d) :
    evalDual b f ((-univAd b) (Pi.single j 1)) =
      ∑ i : Fin d, MvPolynomial.X i * MvPolynomial.C (-f ⁅b i, b j⁆) := by
  have huniv : ∀ t : Fin d,
      ((-univAd b) (Pi.single j 1)) t =
        -(∑ i : Fin d, MvPolynomial.X i * MvPolynomial.C (b.repr ⁅b i, b j⁆ t)) := by
    intro t
    rw [LinearMap.neg_apply, Pi.neg_apply]
    congr 1
    simp only [univAd, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [Pi.single_eq_of_ne hj']
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [evalDual]
  have h1 :
      ∑ t : Fin d, ((-univAd b) (Pi.single j 1)) t * MvPolynomial.C (f (b t)) =
        ∑ t : Fin d, ∑ i : Fin d,
          -(MvPolynomial.X i * MvPolynomial.C (b.repr ⁅b i, b j⁆ t) *
            MvPolynomial.C (f (b t))) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [huniv t, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 :
      ∑ t : Fin d,
          -(MvPolynomial.X i * MvPolynomial.C (b.repr ⁅b i, b j⁆ t) *
            MvPolynomial.C (f (b t))) =
        MvPolynomial.X i *
          -(∑ t : Fin d, MvPolynomial.C (b.repr ⁅b i, b j⁆ t * f (b t))) := by
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, mul_assoc]
  rw [h2, ← map_sum, ← map_neg]
  congr 2
  congr 1
  have hrepr : ∑ t : Fin d, b.repr ⁅b i, b j⁆ t • b t = ⁅b i, b j⁆ := b.sum_repr ⁅b i, b j⁆
  conv_rhs => rw [← hrepr, map_sum]
  refine Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]

private theorem stabCoordRing_smooth {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] {d l : ℕ} (b : Module.Basis (Fin d) k L) (f : Module.Dual k L)
    (hnil : LieModule.lowerCentralSeries k L L l = ⊥) :
    Algebra.Smooth k (StabCoordRing l b f) := by
  by_cases hl0 : l = 0
  · subst hl0
    rw [LieModule.lowerCentralSeries_zero] at hnil
    have hsub : Subsingleton L := by
      refine ⟨fun x y => ?_⟩
      have hx : x = 0 := (LieSubmodule.mem_bot x).mp (hnil ▸ LieSubmodule.mem_top x)
      have hy : y = 0 := (LieSubmodule.mem_bot y).mp (hnil ▸ LieSubmodule.mem_top y)
      rw [hx, hy]
    have hd0 : d = 0 := by
      by_contra h
      have hpos : 0 < d := Nat.pos_of_ne_zero h
      exact b.ne_zero ⟨0, hpos⟩ (Subsingleton.elim _ _)
    subst hd0
    have hker_id : RingHom.ker (AlgHom.id k (MvPolynomial (Fin 0) k)).toRingHom = ⊥ := by
      ext x
      simp
    have hI : stabIdeal 0 b f = RingHom.ker (AlgHom.id k (MvPolynomial (Fin 0) k)).toRingHom := by
      rw [hker_id, stabIdeal, eq_bot_iff, Ideal.span_le]
      rintro _ ⟨j, _⟩
      exact Fin.elim0 j
    let K0 := RingHom.ker (AlgHom.id k (MvPolynomial (Fin 0) k)).toRingHom
    let e1 : StabCoordRing 0 b f ≃ₐ[k] (MvPolynomial (Fin 0) k ⧸ K0) :=
      Ideal.quotientEquivAlgOfEq k hI
    let e2 : (MvPolynomial (Fin 0) k ⧸ K0) ≃ₐ[k] MvPolynomial (Fin 0) k :=
      Ideal.quotientKerAlgEquivOfSurjective (f := AlgHom.id k (MvPolynomial (Fin 0) k))
        Function.surjective_id
    have hsmooth : Algebra.Smooth k (MvPolynomial (Fin 0) k) :=
      Algebra.Smooth.mk inferInstance inferInstance
    exact Algebra.Smooth.of_equiv (e1.trans e2).symm
  · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
    have hIeq := stabIdeal_eq_linIdeal hl1 b f hnil
    let F : L →ₗ[k] (Fin d → k) :=
      { toFun := fun z j => -f ⁅z, b j⁆
        map_add' := fun x y => by funext j; simp [add_lie, map_add]; ring
        map_smul' := fun r x => by funext j; simp [smul_lie, map_smul] }
    have hlin_eq : ∀ j : Fin d,
        evalDual b f ((-univAd b) (Pi.single j 1)) =
          ∑ i : Fin d, MvPolynomial.X i * MvPolynomial.C (F (b i) j) :=
      fun j => linPoly_eq_sum_bracket b f j
    let K : Submodule k L := LinearMap.ker F
    obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
    let r := Module.finrank k K
    let s := Module.finrank k C
    let bK : Module.Basis (Fin r) k K := Module.finBasis k K
    let bC : Module.Basis (Fin s) k C := Module.finBasis k C
    let eKC := Submodule.prodEquivOfIsCompl K C hKC
    let c : Module.Basis (Fin r ⊕ Fin s) k L := (bK.prod bC).map eKC
    have hc_inl : ∀ u : Fin r, c (Sum.inl u) = (bK u : L) := fun u => by simp [c, eKC]
    have hc_inr : ∀ v : Fin s, c (Sum.inr v) = (bC v : L) := fun v => by simp [c, eKC]
    let Φ_to : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin r ⊕ Fin s) k :=
      MvPolynomial.aeval (fun i =>
        ∑ a : Fin r ⊕ Fin s, MvPolynomial.C (b.repr (c a) i) * MvPolynomial.X a)
    let Φ_inv : MvPolynomial (Fin r ⊕ Fin s) k →ₐ[k] MvPolynomial (Fin d) k :=
      MvPolynomial.aeval (fun a =>
        ∑ i : Fin d, MvPolynomial.C (c.repr (b i) a) * MvPolynomial.X i)
    have hΦ_left : Φ_inv.comp Φ_to = AlgHom.id k (MvPolynomial (Fin d) k) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Φ_to, Φ_inv, MvPolynomial.aeval_X,
        map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      calc
        ∑ a : Fin r ⊕ Fin s, MvPolynomial.C (b.repr (c a) i) *
            (∑ j : Fin d, MvPolynomial.C (c.repr (b j) a) * MvPolynomial.X j)
            = ∑ j : Fin d,
                MvPolynomial.C (∑ a : Fin r ⊕ Fin s, c.repr (b j) a * b.repr (c a) i) *
                  MvPolynomial.X j := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [map_mul]; ring
        _ = ∑ j : Fin d, MvPolynomial.C (b.repr (b j) i) * MvPolynomial.X j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 2
              have hbj : ∑ a : Fin r ⊕ Fin s, c.repr (b j) a • c a = b j := c.sum_repr (b j)
              conv_rhs => rw [← hbj]
              rw [map_sum]
              simp [Finset.sum_apply, smul_eq_mul]
        _ = MvPolynomial.X i := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji
                simp [Module.Basis.repr_self, hji]
              · intro hi
                exact absurd (Finset.mem_univ i) hi
    have hΦ_right : Φ_to.comp Φ_inv = AlgHom.id k (MvPolynomial (Fin r ⊕ Fin s) k) := by
      apply MvPolynomial.algHom_ext
      intro a
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Φ_to, Φ_inv, MvPolynomial.aeval_X,
        map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      calc
        ∑ i : Fin d, MvPolynomial.C (c.repr (b i) a) *
            (∑ a' : Fin r ⊕ Fin s, MvPolynomial.C (b.repr (c a') i) * MvPolynomial.X a')
            = ∑ a' : Fin r ⊕ Fin s,
                MvPolynomial.C (∑ i : Fin d, b.repr (c a') i * c.repr (b i) a) *
                  MvPolynomial.X a' := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a' _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_mul]; ring
        _ = ∑ a' : Fin r ⊕ Fin s, MvPolynomial.C (c.repr (c a') a) * MvPolynomial.X a' := by
              refine Finset.sum_congr rfl fun a' _ => ?_
              congr 2
              have hca : ∑ i : Fin d, b.repr (c a') i • b i = c a' := b.sum_repr (c a')
              conv_rhs => rw [← hca]
              rw [map_sum]
              simp [Finset.sum_apply, smul_eq_mul]
        _ = MvPolynomial.X a := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro a' _ ha'
                simp [Module.Basis.repr_self, ha']
              · intro ha
                exact absurd (Finset.mem_univ a) ha
    let Φ : MvPolynomial (Fin d) k ≃ₐ[k] MvPolynomial (Fin r ⊕ Fin s) k :=
      AlgEquiv.ofAlgHom Φ_to Φ_inv hΦ_right hΦ_left
    have hΦ_lin : ∀ j : Fin d,
        Φ (evalDual b f ((-univAd b) (Pi.single j 1))) =
          ∑ v : Fin s, MvPolynomial.C (F (bC v : L) j) * MvPolynomial.X (Sum.inr v) := by
      intro j
      rw [hlin_eq j]
      change Φ_to (∑ i : Fin d, MvPolynomial.X i * MvPolynomial.C (F (b i) j)) = _
      simp only [Φ_to, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      calc
        ∑ i : Fin d,
            (∑ a : Fin r ⊕ Fin s, MvPolynomial.C (b.repr (c a) i) * MvPolynomial.X a) *
              MvPolynomial.C (F (b i) j)
            = ∑ a : Fin r ⊕ Fin s,
                MvPolynomial.C (∑ i : Fin d, b.repr (c a) i * F (b i) j) * MvPolynomial.X a := by
              simp only [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_mul]; ring
        _ = ∑ a : Fin r ⊕ Fin s, MvPolynomial.C (F (c a) j) * MvPolynomial.X a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              congr 2
              have hca : ∑ i : Fin d, b.repr (c a) i • b i = c a := b.sum_repr (c a)
              conv_rhs => rw [← hca]
              rw [map_sum]
              simp [Finset.sum_apply, smul_eq_mul]
        _ = ∑ v : Fin s, MvPolynomial.C (F (bC v : L) j) * MvPolynomial.X (Sum.inr v) := by
              rw [Fintype.sum_sum_type]
              have hzero :
                  ∑ u : Fin r,
                    MvPolynomial.C (F (c (Sum.inl u)) j) *
                      (MvPolynomial.X (Sum.inl u) : MvPolynomial (Fin r ⊕ Fin s) k) = 0 := by
                refine Finset.sum_eq_zero fun u _ => ?_
                rw [hc_inl u]
                have hu : F (bK u : L) = 0 := (bK u).property
                simp [hu]
              rw [hzero, zero_add]
              refine Finset.sum_congr rfl fun v _ => by rw [hc_inr v]
    let linIdeal : Ideal (MvPolynomial (Fin d) k) :=
      Ideal.span (Set.range (fun j : Fin d => evalDual b f ((-univAd b) (Pi.single j 1))))
    let J : Ideal (MvPolynomial (Fin r ⊕ Fin s) k) :=
      Ideal.span (Set.range (fun v : Fin s =>
        (MvPolynomial.X (Sum.inr v) : MvPolynomial (Fin r ⊕ Fin s) k)))
    have hmap : J = Ideal.map (Φ : MvPolynomial (Fin d) k →+* MvPolynomial (Fin r ⊕ Fin s) k)
        linIdeal := by
      apply le_antisymm
      · have hFC_inj : Function.Injective (F.domRestrict C) := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro x hx
          have hxbot : (x : L) ∈ K ⊓ C := ⟨hx, x.property⟩
          rw [hKC.inf_eq_bot, Submodule.mem_bot] at hxbot
          exact Subtype.ext hxbot
        obtain ⟨Λ, hΛ⟩ := LinearMap.exists_leftInverse_of_injective (F.domRestrict C)
          (LinearMap.ker_eq_bot.mpr hFC_inj)
        rw [Ideal.span_le]
        rintro _ ⟨v, rfl⟩
        have hX :
            (MvPolynomial.X (Sum.inr v) : MvPolynomial (Fin r ⊕ Fin s) k) =
              ∑ j : Fin d, MvPolynomial.C (bC.repr (Λ (Pi.single j 1)) v) *
                Φ (evalDual b f ((-univAd b) (Pi.single j 1))) := by
          simp only [hΦ_lin, Finset.mul_sum]
          rw [Finset.sum_comm]
          calc
            (MvPolynomial.X (Sum.inr v) : MvPolynomial (Fin r ⊕ Fin s) k)
                = ∑ w : Fin s, MvPolynomial.C (bC.repr (bC w) v) *
                    MvPolynomial.X (Sum.inr w) := by
                  rw [Finset.sum_eq_single v]
                  · simp
                  · intro w _ hwv
                    simp [Module.Basis.repr_self, hwv]
                  · intro hv
                    exact absurd (Finset.mem_univ v) hv
            _ = ∑ w : Fin s,
                  MvPolynomial.C (bC.repr (Λ (F (bC w : L))) v) *
                    MvPolynomial.X (Sum.inr w) := by
                  refine Finset.sum_congr rfl fun w _ => ?_
                  have hw : Λ (F (bC w : L)) = bC w := LinearMap.congr_fun hΛ (bC w)
                  rw [hw]
            _ = ∑ w : Fin s, ∑ j : Fin d,
                  MvPolynomial.C (bC.repr (Λ (Pi.single j 1)) v) *
                    (MvPolynomial.C (F (bC w : L) j) * MvPolynomial.X (Sum.inr w)) := by
                  refine Finset.sum_congr rfl fun w _ => ?_
                  have hFw : F (bC w : L) = ∑ j : Fin d, F (bC w : L) j • Pi.single j (1 : k) :=
                    vec_eq_sum_single (F (bC w : L))
                  conv_lhs => rw [hFw, map_sum, map_sum]
                  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
                    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [map_mul]; ring
        change MvPolynomial.X (Sum.inr v) ∈ _
        rw [hX]
        exact Ideal.sum_mem _ fun j _ =>
          Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩))
      · rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        change Φ (evalDual b f ((-univAd b) (Pi.single j 1))) ∈ J
        rw [hΦ_lin j]
        exact Ideal.sum_mem _ fun v _ =>
          Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
    let e1 : StabCoordRing l b f ≃ₐ[k] (MvPolynomial (Fin d) k ⧸ linIdeal) :=
      Ideal.quotientEquivAlgOfEq k hIeq
    let e2 : (MvPolynomial (Fin d) k ⧸ linIdeal) ≃ₐ[k]
        (MvPolynomial (Fin r ⊕ Fin s) k ⧸ J) :=
      Ideal.quotientEquivAlg linIdeal J Φ hmap
    have hsmoothJ : Algebra.Smooth k (MvPolynomial (Fin r ⊕ Fin s) k ⧸ J) :=
      smooth_mvPolynomial_quotient_inr r s
    exact Algebra.Smooth.of_equiv (e1.trans e2).symm

/-! ### Section 3: Formal polynomial `exp`/`log` identities in characteristic `p > l` -/

private noncomputable def expPoly (k : Type) [Field k] (l : ℕ) : Polynomial k :=
  ∑ m ∈ Finset.range l, Polynomial.C ((m.factorial : k)⁻¹) * Polynomial.X ^ m

private noncomputable def logPoly (k : Type) [Field k] (l : ℕ) : Polynomial k :=
  ∑ m ∈ Finset.range (l - 1),
    Polynomial.C ((-1 : k) ^ m * ((m + 1 : ℕ) : k)⁻¹) * Polynomial.X ^ (m + 1)

private noncomputable def expAlg (k : Type) {S : Type} [Field k] [Ring S] [Algebra k S]
    (l : ℕ) (x : S) : S :=
  Polynomial.aeval x (expPoly k l)

private noncomputable def logAlg (k : Type) {S : Type} [Field k] [Ring S] [Algebra k S]
    (l : ℕ) (x : S) : S :=
  Polynomial.aeval x (logPoly k l)

private lemma expAlg_eq_sum (k : Type) {S : Type} [Field k] [Ring S] [Algebra k S]
    (l : ℕ) (x : S) :
    expAlg k l x = ∑ m ∈ Finset.range l, ((m.factorial : k)⁻¹) • x ^ m := by
  simp only [expAlg, expPoly, map_sum, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X, Algebra.smul_def]

private lemma logAlg_eq_sum (k : Type) {S : Type} [Field k] [Ring S] [Algebra k S]
    (l : ℕ) (x : S) :
    logAlg k l x =
      ∑ m ∈ Finset.range (l - 1), ((-1 : k) ^ m * ((m + 1 : ℕ) : k)⁻¹) • x ^ (m + 1) := by
  simp only [logAlg, logPoly, map_sum, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X, Algebra.smul_def]

private lemma expPoly_coeff {k : Type} [Field k] (l n : ℕ) :
    (expPoly k l).coeff n = if n < l then ((n.factorial : k)⁻¹) else 0 := by
  simp only [expPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  by_cases h : n < l
  · rw [if_pos h, Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      simp [Ne.symm hmn]
    · intro hn
      exact absurd (Finset.mem_range.mpr h) hn
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmn : n ≠ m := fun heq => h (heq.symm ▸ Finset.mem_range.mp hm)
    simp [hmn]

private lemma logPoly_coeff_zero {k : Type} [Field k] (l : ℕ) :
    (logPoly k l).coeff 0 = 0 := by
  simp [logPoly, Polynomial.coeff_X_pow]

private lemma coeff_pow_eq_zero_of_coeff_zero {k : Type} [Field k] {q : Polynomial k}
    (hq : q.coeff 0 = 0) :
    ∀ m n : ℕ, n < m → (q ^ m).coeff n = 0 := by
  intro m
  induction m with
  | zero =>
    intro n hn; omega
  | succ m ih =>
    intro n hn
    rw [pow_succ', Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx0 : x.1 = 0
    · rw [hx0, hq, zero_mul]
    · rw [ih x.2 (by omega), mul_zero]

private lemma coeff_mul_congr_of_le {k : Type} [Field k] {A₁ A₂ B₁ B₂ : Polynomial k} {n : ℕ}
    (hA : ∀ j ≤ n, A₁.coeff j = A₂.coeff j) (hB : ∀ j ≤ n, B₁.coeff j = B₂.coeff j) :
    (A₁ * B₁).coeff n = (A₂ * B₂).coeff n := by
  simp only [Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [hA x.1 (by omega), hB x.2 (by omega)]

private lemma derivative_expPoly {k : Type} [Field k] {p l : ℕ} [CharP k p]
    (hlp : l < p) :
    Polynomial.derivative (expPoly k l) = expPoly k (l - 1) := by
  ext n
  rw [Polynomial.coeff_derivative, expPoly_coeff, expPoly_coeff]
  by_cases h : n < l - 1
  · have hn1 : n + 1 < l := by omega
    rw [if_pos hn1, if_pos h]
    have hfac : ((n + 1).factorial : k) = ((n + 1 : ℕ) : k) * (n.factorial : k) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hn1_ne : ((n + 1 : ℕ) : k) ≠ 0 :=
      nat_cast_ne_zero_of_lt (Nat.succ_pos n) (lt_trans hn1 hlp)
    rw [hfac, mul_inv, mul_comm (((n + 1 : ℕ) : k)⁻¹), mul_assoc, ← Nat.cast_add_one,
      inv_mul_cancel₀ hn1_ne, mul_one]
  · have hn1 : ¬(n + 1 < l) := by omega
    rw [if_neg hn1, if_neg h, zero_mul]

private lemma mul_derivative_logPoly {k : Type} [Field k] {p l : ℕ} [CharP k p]
    (hlp : l < p) :
    (1 + Polynomial.X) * Polynomial.derivative (logPoly k l) =
      1 - (-Polynomial.X) ^ (l - 1) := by
  have hd :
      Polynomial.derivative (logPoly k l) =
        ∑ m ∈ Finset.range (l - 1), (-Polynomial.X) ^ m := by
    simp only [logPoly, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m + 1 < p := lt_of_le_of_lt (by have := Finset.mem_range.mp hm; omega) hlp
    have hne : ((m + 1 : ℕ) : k) ≠ 0 := nat_cast_ne_zero_of_lt (Nat.succ_pos m) hm_lt
    rw [← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [neg_pow (Polynomial.X : Polynomial k) m,
      show (-1 : Polynomial k) ^ m = Polynomial.C ((-1 : k) ^ m) by
        rw [Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]]
  rw [hd, show (1 : Polynomial k) + Polynomial.X = 1 - (-Polynomial.X) by ring,
    sub_mul, one_mul, Finset.mul_sum]
  have h1 :
      ∑ m ∈ Finset.range (l - 1), (-Polynomial.X : Polynomial k) * (-Polynomial.X) ^ m =
        ∑ m ∈ Finset.range (l - 1), (-Polynomial.X : Polynomial k) ^ (m + 1) :=
    Finset.sum_congr rfl fun m _ => (pow_succ' _ m).symm
  rw [h1]
  have ha :
      ∑ m ∈ Finset.range ((l - 1) + 1), (-Polynomial.X : Polynomial k) ^ m =
        (∑ m ∈ Finset.range (l - 1), (-Polynomial.X : Polynomial k) ^ m) +
          (-Polynomial.X : Polynomial k) ^ (l - 1) :=
    Finset.sum_range_succ _ _
  have hb :
      ∑ m ∈ Finset.range ((l - 1) + 1), (-Polynomial.X : Polynomial k) ^ m =
        1 + ∑ m ∈ Finset.range (l - 1), (-Polynomial.X : Polynomial k) ^ (m + 1) := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
  have hc := ha.symm.trans hb
  exact sub_eq_of_eq_add (by rw [sub_add_eq_add_sub]; exact eq_sub_of_add_eq hc)

private lemma expPoly_comp_logPoly_coeff {k : Type} [Field k] {p l : ℕ} [CharP k p]
    (hl1 : 1 ≤ l) (hlp : l < p) :
    ∀ n < l, ((expPoly k l).comp (logPoly k l)).coeff n =
      (1 + Polynomial.X : Polynomial k).coeff n := by
  let q := logPoly k l
  let P := (expPoly k l).comp q
  have hl0 : 0 < l := by omega
  have hq0 : q.coeff 0 = 0 := logPoly_coeff_zero l
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero, hq0, ← Polynomial.coeff_zero_eq_eval_zero,
      expPoly_coeff, if_pos hl0]
    simp
  have hdiff_exp :
      expPoly k l - Polynomial.derivative (expPoly k l) =
        Polynomial.C (((l - 1).factorial : k)⁻¹) * Polynomial.X ^ (l - 1) := by
    rw [derivative_expPoly hlp]
    simp only [expPoly]
    have hlen : l = (l - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hlen, Finset.sum_range_succ]
    ring
  have hcomp_deriv : ∀ m < l - 1,
      ((Polynomial.derivative (expPoly k l)).comp q).coeff m = P.coeff m := by
    intro m hm
    have hsub :
        P - (Polynomial.derivative (expPoly k l)).comp q =
          Polynomial.C (((l - 1).factorial : k)⁻¹) * q ^ (l - 1) := by
      rw [← Polynomial.sub_comp, hdiff_exp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
    have h0 : (P - (Polynomial.derivative (expPoly k l)).comp q).coeff m = 0 := by
      rw [hsub, Polynomial.coeff_C_mul, coeff_pow_eq_zero_of_coeff_zero hq0 (l - 1) m hm, mul_zero]
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    exact h0.symm
  have h1X_dq : ∀ m < l - 1,
      ((1 + Polynomial.X) * Polynomial.derivative q).coeff m = (1 : Polynomial k).coeff m := by
    intro m hm
    rw [mul_derivative_logPoly hlp, Polynomial.coeff_sub, neg_pow,
      Polynomial.coeff_mul, Finset.sum_eq_zero]
    · simp
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp [Polynomial.coeff_X_pow, show x.2 ≠ l - 1 by omega]
  have hode : ∀ n < l - 1, ((1 + Polynomial.X) * Polynomial.derivative P).coeff n = P.coeff n := by
    intro n hn
    have hder :
        (1 + Polynomial.X) * Polynomial.derivative P =
          ((Polynomial.derivative (expPoly k l)).comp q) *
            ((1 + Polynomial.X) * Polynomial.derivative q) := by
      rw [Polynomial.derivative_comp]
      ring
    rw [hder]
    have h := coeff_mul_congr_of_le (n := n)
      (A₁ := (Polynomial.derivative (expPoly k l)).comp q) (A₂ := P)
      (B₁ := (1 + Polynomial.X) * Polynomial.derivative q) (B₂ := 1)
      (fun j hj => hcomp_deriv j (lt_of_le_of_lt hj hn))
      (fun j hj => h1X_dq j (lt_of_le_of_lt hj hn))
    simpa using h
  have hode_coeff : ∀ n < l - 1,
      P.coeff (n + 1) * ((n + 1 : ℕ) : k) + P.coeff n * (n : k) = P.coeff n := by
    intro n hn
    have h := hode n hn
    rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative] at h
    cases n with
    | zero =>
      simpa using h
    | succ m =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at h
      simpa [Nat.cast_add_one] using h
  intro n hn
  induction n with
  | zero =>
    change P.coeff 0 = _
    rw [hP0]
    simp
  | succ m ih =>
    have hm_lt : m < l - 1 := by omega
    have hrec := hode_coeff m hm_lt
    have hm1_ne : ((m + 1 : ℕ) : k) ≠ 0 :=
      nat_cast_ne_zero_of_lt (Nat.succ_pos m) (lt_trans hn hlp)
    cases m with
    | zero =>
      change P.coeff 1 = (1 + Polynomial.X : Polynomial k).coeff 1
      have hP1 : P.coeff 1 = 1 := by
        simpa [hP0] using hrec
      rw [hP1]
      simp [Polynomial.coeff_one]
    | succ r =>
      have ihr := ih (Nat.lt_of_succ_lt hn)
      cases r with
      | zero =>
        have hP1 : P.coeff 1 = 1 := by
          simpa [Polynomial.coeff_one] using ihr
        rw [hP1] at hrec
        have h0 : P.coeff 2 * ((2 : ℕ) : k) = 0 := by
          have h1 : P.coeff 2 * ((2 : ℕ) : k) + 1 = 1 := by simpa using hrec
          exact add_right_cancel (b := (1 : k)) (by simpa using h1)
        have hP2 : P.coeff 2 = 0 := (mul_eq_zero.mp h0).resolve_right hm1_ne
        change P.coeff 2 = (1 + Polynomial.X : Polynomial k).coeff 2
        rw [hP2]
        simp [Polynomial.coeff_one, Polynomial.coeff_X]
      | succ s =>
        have ihr0 : P.coeff (s + 2) = 0 := by
          change ((expPoly k l).comp (logPoly k l)).coeff (s + 2) = 0
          rw [ihr]
          simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
        rw [ihr0, zero_mul, add_zero] at hrec
        have hP : P.coeff (s + 3) = 0 := (mul_eq_zero.mp hrec).resolve_right hm1_ne
        change P.coeff (s + 3) = (1 + Polynomial.X : Polynomial k).coeff (s + 3)
        rw [hP]
        simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]

private lemma logPoly_comp_expPoly_sub_one_coeff {k : Type} [Field k] {p l : ℕ} [CharP k p]
    (hl1 : 1 ≤ l) (hlp : l < p) :
    ∀ n < l, ((logPoly k l).comp (expPoly k l - 1)).coeff n =
      (Polynomial.X : Polynomial k).coeff n := by
  let u := expPoly k l - 1
  let R := (logPoly k l).comp u
  have hl0 : 0 < l := by omega
  have hu0 : u.coeff 0 = 0 := by
    simp [u, expPoly_coeff, hl0]
  have hR0 : R.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero, hu0, ← Polynomial.coeff_zero_eq_eval_zero,
      logPoly_coeff_zero]
  have h1u : 1 + u = expPoly k l := by simp [u]
  have hcomp_1X_dq : ∀ m < l - 1,
      (((1 + Polynomial.X) * Polynomial.derivative (logPoly k l)).comp u).coeff m =
        (1 : Polynomial k).coeff m := by
    intro m hm
    rw [mul_derivative_logPoly hlp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.pow_comp, Polynomial.neg_comp, Polynomial.X_comp, Polynomial.coeff_sub,
      neg_pow, Polynomial.coeff_mul, Finset.sum_eq_zero]
    · simp
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeff_pow_eq_zero_of_coeff_zero hu0 (l - 1) x.2 (by omega), mul_zero]
  have hode : ∀ n < l - 1,
      (expPoly k l * (Polynomial.derivative R - 1)).coeff n = 0 := by
    intro n hn
    have hmul :
        expPoly k l * Polynomial.derivative R =
          (((1 + Polynomial.X) * Polynomial.derivative (logPoly k l)).comp u) *
            Polynomial.derivative (expPoly k l) := by
      rw [Polynomial.derivative_comp, show Polynomial.derivative u =
          Polynomial.derivative (expPoly k l) by simp [u],
        Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp, h1u]
      ring
    rw [mul_sub, mul_one, Polynomial.coeff_sub, hmul]
    have h := coeff_mul_congr_of_le (n := n)
      (A₁ := ((1 + Polynomial.X) * Polynomial.derivative (logPoly k l)).comp u) (A₂ := 1)
      (B₁ := Polynomial.derivative (expPoly k l)) (B₂ := expPoly k l)
      (fun j hj => hcomp_1X_dq j (lt_of_le_of_lt hj hn))
      (fun j hj => by
        rw [derivative_expPoly hlp, expPoly_coeff, expPoly_coeff,
          if_pos (lt_of_le_of_lt hj hn), if_pos (by omega)])
    rw [h, one_mul, sub_self]
  have hdR : ∀ n < l - 1, (Polynomial.derivative R - 1).coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have h0 := hode n hn
      rw [Polynomial.coeff_mul] at h0
      have hsplit :
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
              (expPoly k l).coeff x.1 * (Polynomial.derivative R - 1).coeff x.2 =
            (expPoly k l).coeff 0 * (Polynomial.derivative R - 1).coeff n := by
        rw [Finset.sum_eq_single (0, n)]
        · intro x hx hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          have hx2 : x.2 < n := by
            by_contra hge
            have hx2eq : x.2 = n := by omega
            have hx1eq : x.1 = 0 := by omega
            exact hne (Prod.ext hx1eq hx2eq)
          rw [ih x.2 hx2 (lt_trans hx2 hn), mul_zero]
        · intro hmem
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)) hmem
      rw [hsplit, expPoly_coeff, if_pos hl0, Nat.factorial_zero, Nat.cast_one, inv_one,
        one_mul] at h0
      exact h0
  intro n hn
  cases n with
  | zero =>
    change R.coeff 0 = _
    rw [hR0]
    simp
  | succ m =>
    have hm_lt : m < l - 1 := by omega
    have h0 := hdR m hm_lt
    rw [Polynomial.coeff_sub, sub_eq_zero, Polynomial.coeff_derivative] at h0
    have hm1_ne : ((m + 1 : ℕ) : k) ≠ 0 :=
      nat_cast_ne_zero_of_lt (Nat.succ_pos m) (lt_trans hn hlp)
    cases m with
    | zero =>
      change R.coeff 1 = (Polynomial.X : Polynomial k).coeff 1
      have hR1 : R.coeff 1 = 1 := by simpa using h0
      rw [hR1]
      simp
    | succ r =>
      simp only [Polynomial.coeff_one, show r + 1 ≠ 0 by omega, ↓reduceIte,
        ← Nat.cast_add_one] at h0
      have hR : R.coeff (r + 2) = 0 := (mul_eq_zero.mp h0).resolve_right hm1_ne
      change R.coeff (r + 2) = (Polynomial.X : Polynomial k).coeff (r + 2)
      rw [hR]
      simp [Polynomial.coeff_X]

private lemma aeval_eq_of_coeff_eq_lt {k S : Type} [Field k] [Ring S] [Algebra k S]
    {l : ℕ} {z : S} (hz : z ^ l = 0) {f g : Polynomial k}
    (h : ∀ n < l, f.coeff n = g.coeff n) :
    Polynomial.aeval z f = Polynomial.aeval z g := by
  have hpow : ∀ n, l ≤ n → z ^ n = 0 := by
    intro n hn
    rw [← Nat.add_sub_of_le hn, pow_add, hz, zero_mul]
  have hsum : ∀ p : Polynomial k,
      Polynomial.aeval z p = ∑ n ∈ Finset.range l, p.coeff n • z ^ n := by
    intro p
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    let N := max (p.natDegree + 1) l
    have h1 :
        ∑ n ∈ Finset.range (p.natDegree + 1), (algebraMap k S) (p.coeff n) * z ^ n =
          ∑ n ∈ Finset.range N, (algebraMap k S) (p.coeff n) * z ^ n := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun n _ hn => ?_
      have hgt : p.natDegree < n := by rw [Finset.mem_range] at hn; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
    have h2 :
        ∑ n ∈ Finset.range l, p.coeff n • z ^ n =
          ∑ n ∈ Finset.range N, (algebraMap k S) (p.coeff n) * z ^ n := by
      simp only [Algebra.smul_def]
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun n _ hn => ?_
      have hge : l ≤ n := by rw [Finset.mem_range] at hn; omega
      rw [hpow n hge, mul_zero]
    exact h1.trans h2.symm
  rw [hsum f, hsum g]
  refine Finset.sum_congr rfl fun n hn => by rw [h n (Finset.mem_range.mp hn)]

private lemma expAlg_logAlg (k : Type) {S : Type} [Field k] [Ring S] [Algebra k S]
    {p l : ℕ} [CharP k p] (hl1 : 1 ≤ l) (hlp : l < p)
    {z : S} (hz : z ^ l = 0) :
    expAlg k l (logAlg k l z) = 1 + z := by
  have hcomp :
      expAlg k l (logAlg k l z) = Polynomial.aeval z ((expPoly k l).comp (logPoly k l)) := by
    simp only [expAlg, logAlg, Polynomial.aeval_comp]
  rw [hcomp, aeval_eq_of_coeff_eq_lt hz (expPoly_comp_logPoly_coeff hl1 hlp)]
  simp

private lemma logAlg_expAlg_sub_one (k : Type) {S : Type} [Field k] [Ring S] [Algebra k S]
    {p l : ℕ} [CharP k p] (hl1 : 1 ≤ l) (hlp : l < p)
    {z : S} (hz : z ^ l = 0) :
    logAlg k l (expAlg k l z - 1) = z := by
  have hcomp :
      logAlg k l (expAlg k l z - 1) =
        Polynomial.aeval z ((logPoly k l).comp (expPoly k l - 1)) := by
    simp only [expAlg, logAlg, Polynomial.aeval_comp, map_sub, map_one]
  rw [hcomp, aeval_eq_of_coeff_eq_lt hz (logPoly_comp_expPoly_sub_one_coeff hl1 hlp)]
  simp

private lemma expAlg_add_of_commute (k : Type) {S : Type} [Field k] [Ring S] [Algebra k S]
    {p l : ℕ} [CharP k p] (hlp : l < p)
    {a b : S} (hcomm : Commute a b) (hvan : ∀ i j, l ≤ i + j → a ^ i * b ^ j = 0) :
    expAlg k l (a + b) = expAlg k l a * expAlg k l b := by
  simp only [expAlg_eq_sum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  have hterm : ∀ m ∈ Finset.range l,
      ((m.factorial : k)⁻¹) • (a + b) ^ m =
        ∑ i ∈ Finset.range (m + 1),
          (((i.factorial : k)⁻¹) * (((m - i).factorial : k)⁻¹)) • (a ^ i * b ^ (m - i)) := by
    intro m hm
    rw [hcomm.add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmp : m < p := lt_trans (Finset.mem_range.mp hm) hlp
    have hm_ne : (m.factorial : k) ≠ 0 := factorial_cast_ne_zero_of_lt hmp
    have hi_ne : (i.factorial : k) ≠ 0 := factorial_cast_ne_zero_of_lt (lt_of_le_of_lt him hmp)
    have hmi_ne : ((m - i).factorial : k) ≠ 0 :=
      factorial_cast_ne_zero_of_lt (lt_of_le_of_lt (Nat.sub_le m i) hmp)
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul k, smul_smul]
    congr 1
    have hch : (m.choose i : k) * (i.factorial : k) * ((m - i).factorial : k) =
        (m.factorial : k) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial him]
    field_simp [hm_ne, hi_ne, hmi_ne]
    rw [← hch]
  rw [Finset.sum_congr rfl hterm]
  have hlhs :
      ∑ m ∈ Finset.range l, ∑ i ∈ Finset.range (m + 1),
          (((i.factorial : k)⁻¹) * (((m - i).factorial : k)⁻¹)) • (a ^ i * b ^ (m - i)) =
        ∑ x ∈ (Finset.range l ×ˢ Finset.range l).filter (fun x => x.1 + x.2 < l),
          (((x.1.factorial : k)⁻¹) * ((x.2.factorial : k)⁻¹)) • (a ^ x.1 * b ^ x.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun s => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
    · rintro ⟨m, i⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨m₁, i₁⟩ hs₁ ⟨m₂, i₂⟩ hs₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hs₁ hs₂
      have hi : i₁ = i₂ := congrArg Prod.fst heq
      have hsub : m₁ - i₁ = m₂ - i₂ := congrArg Prod.snd heq
      have hm : m₁ = m₂ := by omega
      subst hm
      exact Sigma.ext rfl (heq_of_eq hi)
    · rintro ⟨i, j⟩ hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      refine ⟨⟨i + j, i⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        omega
      · exact Prod.ext rfl (Nat.add_sub_cancel_left i j)
    · rintro ⟨m, i⟩ _
      rfl
  rw [hlhs]
  have hrhs :
      ∑ x ∈ Finset.range l, ((x.factorial : k)⁻¹) •
          ∑ y ∈ Finset.range l, ((y.factorial : k)⁻¹) • (a ^ y * b ^ x) =
        ∑ x ∈ Finset.range l ×ˢ Finset.range l,
          (((x.1.factorial : k)⁻¹) * ((x.2.factorial : k)⁻¹)) • (a ^ x.1 * b ^ x.2) := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
  rw [hrhs]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
  simp only [Finset.mem_filter, hx, true_and, not_lt] at hnot
  rw [hvan x.1 x.2 hnot, smul_zero]

private lemma expAd_eq_expAlg {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (l : ℕ) (Y : L) :
    expAd (k := k) l Y = expAlg k l (LieAlgebra.ad k L Y) := by
  rw [expAlg_eq_sum]
  rfl

private lemma expAd_mul_expAd_neg {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {p l : ℕ} [CharP k p] (hl1 : 1 ≤ l) (hlp : l < p)
    (hl : LieModule.lowerCentralSeries k L L l = ⊥) (Y : L) :
    expAd (k := k) l Y * expAd (k := k) l (-Y) = 1 := by
  rw [expAd_eq_expAlg (k := k), expAd_eq_expAlg (k := k), map_neg,
    ← expAlg_add_of_commute k hlp]
  · rw [add_neg_cancel, expAlg_eq_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0
      rw [zero_pow hm0, smul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr hl1) h0
  · exact Commute.neg_right (Commute.refl _)
  · intro i j hij
    have hneg :
        (-LieAlgebra.ad k L Y) ^ j =
          (-1 : Module.End k L) ^ j * (LieAlgebra.ad k L Y) ^ j := by
      rw [show -LieAlgebra.ad k L Y = (-1 : Module.End k L) * LieAlgebra.ad k L Y by simp,
        (Commute.neg_one_left _).mul_pow]
    rw [hneg, ← mul_assoc, (Commute.neg_one_right _).pow_right j, mul_assoc, ← pow_add]
    have h0 : (LieAlgebra.ad k L Y) ^ (i + j) = 0 := by
      rw [← Nat.add_sub_of_le hij, pow_add, ad_pow_eq_zero hl, zero_mul]
    rw [h0, mul_zero]

private lemma coadjointAction_neg_cancel {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {p l : ℕ} [CharP k p] (hl1 : 1 ≤ l) (hlp : l < p)
    (hl : LieModule.lowerCentralSeries k L L l = ⊥) (Y : L) (f : Module.Dual k L) :
    coadjointAction l (-Y) (coadjointAction l Y f) = f := by
  ext W
  simp only [coadjointAction, LinearMap.comp_apply, neg_neg]
  change f ((expAd (k := k) l (-Y) * expAd (k := k) l Y) W) = f W
  have h := expAd_mul_expAd_neg hl1 hlp hl (-Y)
  rw [neg_neg] at h
  rw [h, Module.End.one_apply]

/-! ### Section 4: Truncated 2-generator free algebra & Dynkin-Specht-Wever BCH -/

private abbrev TruncWord (l : ℕ) : Type := {w : List Bool // w.length < l}

private noncomputable local instance instFintypeTruncWord (l : ℕ) : Fintype (TruncWord l) :=
  @Fintype.ofFinite _ (Finite.of_injective
    (fun w : TruncWord l => (⟨⟨w.1.length, w.2⟩, w.1.get⟩ : Σ m : Fin l, Fin m.1 → Bool))
    fun w₁ w₂ h => by
      apply Subtype.ext
      rw [← List.ofFn_get w₁.1, ← List.ofFn_get w₂.1]
      cases w₁ with | mk l₁ hl₁ =>
      cases w₂ with | mk l₂ hl₂ =>
      have h1 : l₁.length = l₂.length := congrArg (fun x => x.1.1) h
      dsimp at h
      have h2 : HEq l₁.get l₂.get := (Sigma.mk.inj_iff.mp h).2
      congr 1)

private lemma length_take_le_self (i : ℕ) (w : List Bool) : (w.take i).length ≤ w.length := by
  rw [List.length_take]
  exact Nat.min_le_right i w.length

private lemma length_drop_le_self (i : ℕ) (w : List Bool) : (w.drop i).length ≤ w.length := by
  rw [List.length_drop]
  exact Nat.sub_le w.length i

private structure TruncAlg (k : Type) (l : ℕ) where
  coeff : TruncWord l → k

private lemma TruncAlg.ext {k : Type} {l : ℕ} {a b : TruncAlg k l}
    (h : ∀ w, a.coeff w = b.coeff w) : a = b := by
  cases a; cases b; congr; funext w; exact h w

private def TruncAlg.word {k : Type} [Field k] {l : ℕ} (w : List Bool) : TruncAlg k l :=
  ⟨fun u => if u.1 = w then 1 else 0⟩

private def TruncAlg.mulFun {k : Type} [Field k] {l : ℕ}
    (a b : TruncAlg k l) : TruncAlg k l :=
  ⟨fun w =>
    ∑ i ∈ Finset.range (w.1.length + 1),
      a.coeff ⟨w.1.take i, lt_of_le_of_lt (length_take_le_self i w.1) w.2⟩ *
      b.coeff ⟨w.1.drop i, lt_of_le_of_lt (length_drop_le_self i w.1) w.2⟩⟩

private lemma TruncAlg.word_mulFun_word {k : Type} [Field k] {l : ℕ} (u v : List Bool) :
    TruncAlg.mulFun (TruncAlg.word (k := k) (l := l) u) (TruncAlg.word v) =
      TruncAlg.word (u ++ v) := by
  apply TruncAlg.ext
  intro w
  simp only [TruncAlg.mulFun, TruncAlg.word]
  by_cases hw : w.1 = u ++ v
  · rw [if_pos hw]
    rw [Finset.sum_eq_single u.length]
    · simp [hw]
    · intro i hi hiu
      have hile : i ≤ w.1.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases htake : w.1.take i = u
      · exfalso
        have hlen := congrArg List.length htake
        rw [List.length_take, hw, List.length_append] at hlen
        rw [hw, List.length_append] at hile
        exact hiu (by omega)
      · simp [htake]
    · intro hmem
      exfalso; apply hmem
      rw [Finset.mem_range, hw, List.length_append]; omega
  · rw [if_neg hw]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases htake : w.1.take i = u
    · have hdrop : w.1.drop i ≠ v := fun hd =>
        hw (by rw [← List.take_append_drop i w.1, htake, hd])
      simp [hdrop]
    · simp [htake]

private local instance instAddCommGroupTruncAlg {k : Type} [Field k] {l : ℕ} :
    AddCommGroup (TruncAlg k l) where
  add a b := ⟨fun w => a.coeff w + b.coeff w⟩
  zero := ⟨fun _ => 0⟩
  neg a := ⟨fun w => -a.coeff w⟩
  sub a b := ⟨fun w => a.coeff w - b.coeff w⟩
  nsmul n a := ⟨fun w => n • a.coeff w⟩
  zsmul n a := ⟨fun w => n • a.coeff w⟩
  add_assoc a b c := TruncAlg.ext fun w => add_assoc (a.coeff w) (b.coeff w) (c.coeff w)
  zero_add a := TruncAlg.ext fun w => zero_add (a.coeff w)
  add_zero a := TruncAlg.ext fun w => add_zero (a.coeff w)
  neg_add_cancel a := TruncAlg.ext fun w => neg_add_cancel (a.coeff w)
  add_comm a b := TruncAlg.ext fun w => add_comm (a.coeff w) (b.coeff w)
  sub_eq_add_neg a b := TruncAlg.ext fun w => sub_eq_add_neg (a.coeff w) (b.coeff w)
  nsmul_zero a := TruncAlg.ext fun w => zero_nsmul (a.coeff w)
  nsmul_succ n a := TruncAlg.ext fun w => succ_nsmul (a.coeff w) n
  zsmul_zero' a := TruncAlg.ext fun w => zero_zsmul (a.coeff w)
  zsmul_succ' n a := TruncAlg.ext fun w => by
    change ((n + 1 : ℕ) : ℤ) • a.coeff w = (n : ℤ) • a.coeff w + a.coeff w
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n a := TruncAlg.ext fun w => by
    change (Int.negSucc n) • a.coeff w = -(((n + 1 : ℕ) : ℤ) • a.coeff w)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add_one]

private local instance instModuleTruncAlg {k : Type} [Field k] {l : ℕ} :
    Module k (TruncAlg k l) where
  smul c a := ⟨fun w => c * a.coeff w⟩
  one_smul a := TruncAlg.ext fun w => one_mul (a.coeff w)
  mul_smul r s a := TruncAlg.ext fun w => mul_assoc r s (a.coeff w)
  smul_zero r := TruncAlg.ext fun _ => mul_zero r
  smul_add r a b := TruncAlg.ext fun w => mul_add r (a.coeff w) (b.coeff w)
  add_smul r s a := TruncAlg.ext fun w => add_mul r s (a.coeff w)
  zero_smul a := TruncAlg.ext fun w => zero_mul (a.coeff w)

private lemma TruncAlg.coeff_sum {k : Type} [Field k] {l : ℕ} {ι : Type} (s : Finset ι)
    (g : ι → TruncAlg k l) (w : TruncWord l) :
    (∑ i ∈ s, g i).coeff w = ∑ i ∈ s, (g i).coeff w := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a).coeff w + (∑ i ∈ s, g i).coeff w = _
    rw [ih]

private lemma TruncAlg.eq_sum_word {k : Type} [Field k] {l : ℕ} (a : TruncAlg k l) :
    a = ∑ w : TruncWord l, a.coeff w • TruncAlg.word w.1 := by
  apply TruncAlg.ext
  intro u
  rw [TruncAlg.coeff_sum, Finset.sum_eq_single u]
  · change a.coeff u = a.coeff u * (if u.1 = u.1 then 1 else 0)
    simp
  · intro w _ hwu
    change a.coeff w * (if u.1 = w.1 then 1 else 0) = 0
    have hne : u.1 ≠ w.1 := fun h => hwu (Subtype.ext h.symm)
    simp [hne]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

private lemma TruncAlg.mulFun_add_left {k : Type} [Field k] {l : ℕ}
    (a b c : TruncAlg k l) :
    TruncAlg.mulFun (a + b) c = TruncAlg.mulFun a c + TruncAlg.mulFun b c := by
  apply TruncAlg.ext; intro w
  change ∑ i ∈ Finset.range (w.1.length + 1), (a.coeff _ + b.coeff _) * c.coeff _ =
    (∑ i ∈ Finset.range (w.1.length + 1), a.coeff _ * c.coeff _) +
    (∑ i ∈ Finset.range (w.1.length + 1), b.coeff _ * c.coeff _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => add_mul _ _ _

private lemma TruncAlg.mulFun_add_right {k : Type} [Field k] {l : ℕ}
    (a b c : TruncAlg k l) :
    TruncAlg.mulFun a (b + c) = TruncAlg.mulFun a b + TruncAlg.mulFun a c := by
  apply TruncAlg.ext; intro w
  change ∑ i ∈ Finset.range (w.1.length + 1), a.coeff _ * (b.coeff _ + c.coeff _) =
    (∑ i ∈ Finset.range (w.1.length + 1), a.coeff _ * b.coeff _) +
    (∑ i ∈ Finset.range (w.1.length + 1), a.coeff _ * c.coeff _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => mul_add _ _ _

private lemma TruncAlg.mulFun_smul_left {k : Type} [Field k] {l : ℕ}
    (r : k) (a b : TruncAlg k l) :
    TruncAlg.mulFun (r • a) b = r • TruncAlg.mulFun a b := by
  apply TruncAlg.ext; intro w
  change ∑ i ∈ Finset.range (w.1.length + 1), (r * a.coeff _) * b.coeff _ =
    r * ∑ i ∈ Finset.range (w.1.length + 1), a.coeff _ * b.coeff _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

private lemma TruncAlg.mulFun_smul_right {k : Type} [Field k] {l : ℕ}
    (r : k) (a b : TruncAlg k l) :
    TruncAlg.mulFun a (r • b) = r • TruncAlg.mulFun a b := by
  apply TruncAlg.ext; intro w
  change ∑ i ∈ Finset.range (w.1.length + 1), a.coeff _ * (r * b.coeff _) =
    r * ∑ i ∈ Finset.range (w.1.length + 1), a.coeff _ * b.coeff _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => (mul_left_comm _ _ _).symm

private lemma TruncAlg.mulFun_sum_left {k : Type} [Field k] {l : ℕ} {ι : Type} (s : Finset ι)
    (g : ι → TruncAlg k l) (b : TruncAlg k l) :
    TruncAlg.mulFun (∑ i ∈ s, g i) b = ∑ i ∈ s, TruncAlg.mulFun (g i) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply TruncAlg.ext; intro w
    change ∑ i ∈ Finset.range (w.1.length + 1), (0 : k) * b.coeff _ = 0
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, TruncAlg.mulFun_add_left, ih, Finset.sum_insert ha]

private lemma TruncAlg.mulFun_sum_right {k : Type} [Field k] {l : ℕ} {ι : Type} (s : Finset ι)
    (a : TruncAlg k l) (g : ι → TruncAlg k l) :
    TruncAlg.mulFun a (∑ i ∈ s, g i) = ∑ i ∈ s, TruncAlg.mulFun a (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply TruncAlg.ext; intro w
    change ∑ i ∈ Finset.range (w.1.length + 1), a.coeff _ * (0 : k) = 0
    simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, TruncAlg.mulFun_add_right, ih, Finset.sum_insert hx]

private local instance instRingTruncAlg {k : Type} [Field k] {l : ℕ} : Ring (TruncAlg k l) where
  mul := TruncAlg.mulFun
  one := TruncAlg.word []
  natCast n := (n : k) • TruncAlg.word []
  intCast n := (n : k) • TruncAlg.word []
  left_distrib := TruncAlg.mulFun_add_right
  right_distrib := TruncAlg.mulFun_add_left
  zero_mul a := by
    apply TruncAlg.ext; intro w
    change ∑ i ∈ Finset.range (w.1.length + 1), (0 : k) * a.coeff _ = 0
    simp
  mul_zero a := by
    apply TruncAlg.ext; intro w
    change ∑ i ∈ Finset.range (w.1.length + 1), a.coeff _ * (0 : k) = 0
    simp
  one_mul a := by
    change TruncAlg.mulFun (TruncAlg.word []) a = a
    conv_lhs => rw [TruncAlg.eq_sum_word a]
    rw [TruncAlg.mulFun_sum_right]
    conv_rhs => rw [TruncAlg.eq_sum_word a]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [TruncAlg.mulFun_smul_right, TruncAlg.word_mulFun_word, List.nil_append]
  mul_one a := by
    change TruncAlg.mulFun a (TruncAlg.word []) = a
    conv_lhs => rw [TruncAlg.eq_sum_word a]
    rw [TruncAlg.mulFun_sum_left]
    conv_rhs => rw [TruncAlg.eq_sum_word a]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [TruncAlg.mulFun_smul_left, TruncAlg.word_mulFun_word, List.append_nil]
  mul_assoc a b c := by
    change TruncAlg.mulFun (TruncAlg.mulFun a b) c = TruncAlg.mulFun a (TruncAlg.mulFun b c)
    conv_lhs => rw [TruncAlg.eq_sum_word a, TruncAlg.eq_sum_word b, TruncAlg.eq_sum_word c]
    conv_rhs => rw [TruncAlg.eq_sum_word a, TruncAlg.eq_sum_word b, TruncAlg.eq_sum_word c]
    simp only [TruncAlg.mulFun_sum_left, TruncAlg.mulFun_sum_right,
      TruncAlg.mulFun_smul_left, TruncAlg.mulFun_smul_right, TruncAlg.word_mulFun_word,
      List.append_assoc]
  natCast_zero := by
    change ((0 : ℕ) : k) • (TruncAlg.word [] : TruncAlg k l) = 0
    simp
  natCast_succ n := by
    change ((n + 1 : ℕ) : k) • (TruncAlg.word [] : TruncAlg k l) =
      (n : k) • TruncAlg.word [] + TruncAlg.word []
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  intCast_ofNat n := by
    change ((n : ℤ) : k) • (TruncAlg.word [] : TruncAlg k l) = (n : k) • TruncAlg.word []
    simp
  intCast_negSucc n := by
    change ((Int.negSucc n : ℤ) : k) • (TruncAlg.word [] : TruncAlg k l) =
      -(((n + 1 : ℕ) : k) • TruncAlg.word [])
    rw [Int.cast_negSucc, neg_smul]

private local instance instAlgebraTruncAlg {k : Type} [Field k] {l : ℕ} :
    Algebra k (TruncAlg k l) where
  algebraMap :=
    { toFun := fun c => c • (TruncAlg.word [] : TruncAlg k l)
      map_one' := one_smul k (TruncAlg.word [] : TruncAlg k l)
      map_mul' := fun x y => by
        change (x * y) • (TruncAlg.word [] : TruncAlg k l) =
          TruncAlg.mulFun (x • TruncAlg.word []) (y • TruncAlg.word [])
        rw [TruncAlg.mulFun_smul_left, TruncAlg.mulFun_smul_right, TruncAlg.word_mulFun_word,
          List.nil_append, smul_smul]
      map_zero' := zero_smul k (TruncAlg.word [] : TruncAlg k l)
      map_add' := fun x y => add_smul x y (TruncAlg.word [] : TruncAlg k l) }
  commutes' r a := by
    change TruncAlg.mulFun (r • (1 : TruncAlg k l)) a =
      TruncAlg.mulFun a (r • (1 : TruncAlg k l))
    rw [TruncAlg.mulFun_smul_left, TruncAlg.mulFun_smul_right]
    change r • ((1 : TruncAlg k l) * a) = r • (a * 1)
    rw [one_mul, mul_one]
  smul_def' r a := by
    change r • a = TruncAlg.mulFun (r • (1 : TruncAlg k l)) a
    rw [TruncAlg.mulFun_smul_left]
    change r • a = r • ((1 : TruncAlg k l) * a)
    rw [one_mul]

private lemma TruncAlg.coeff_one {k : Type} [Field k] {l : ℕ} (w : TruncWord l) :
    (1 : TruncAlg k l).coeff w = if w.1 = [] then 1 else 0 := rfl

private lemma TruncAlg.coeff_zero {k : Type} [Field k] {l : ℕ} (w : TruncWord l) :
    (0 : TruncAlg k l).coeff w = 0 := rfl

private lemma TruncAlg.coeff_sub {k : Type} [Field k] {l : ℕ}
    (a b : TruncAlg k l) (w : TruncWord l) :
    (a - b).coeff w = a.coeff w - b.coeff w := rfl

private lemma TruncAlg.coeff_smul {k : Type} [Field k] {l : ℕ} (c : k) (a : TruncAlg k l)
    (w : TruncWord l) :
    (c • a).coeff w = c * a.coeff w := rfl

private lemma TruncAlg.coeff_algebraMap {k : Type} [Field k] {l : ℕ} (c : k) (w : TruncWord l) :
    (algebraMap k (TruncAlg k l) c).coeff w = c * (if w.1 = [] then 1 else 0) := rfl

private lemma TruncAlg.coeff_mul {k : Type} [Field k] {l : ℕ} (a b : TruncAlg k l)
    (w : TruncWord l) :
    (a * b).coeff w =
      ∑ i ∈ Finset.range (w.1.length + 1),
        a.coeff ⟨w.1.take i, lt_of_le_of_lt (length_take_le_self i w.1) w.2⟩ *
        b.coeff ⟨w.1.drop i, lt_of_le_of_lt (length_drop_le_self i w.1) w.2⟩ := rfl

private lemma TruncAlg.coeff_mul_nil {k : Type} [Field k] {l : ℕ} (hl : 0 < l)
    (a b : TruncAlg k l) :
    (a * b).coeff ⟨[], hl⟩ = a.coeff ⟨[], hl⟩ * b.coeff ⟨[], hl⟩ := by
  change ∑ i ∈ Finset.range 1,
    a.coeff ⟨List.take i [], lt_of_le_of_lt (length_take_le_self i []) hl⟩ *
    b.coeff ⟨List.drop i [], lt_of_le_of_lt (length_drop_le_self i []) hl⟩ = _
  rw [Finset.sum_range_one]
  rfl

private lemma TruncAlg.word_mul_word {k : Type} [Field k] {l : ℕ} (u v : List Bool) :
    TruncAlg.word (k := k) (l := l) u * TruncAlg.word v = TruncAlg.word (u ++ v) :=
  TruncAlg.word_mulFun_word u v

private lemma TruncAlg.word_eq_zero_of_ge {k : Type} [Field k] {l : ℕ}
    {w : List Bool} (hw : l ≤ w.length) :
    TruncAlg.word (k := k) (l := l) w = 0 := by
  apply TruncAlg.ext; intro u
  have hne : u.1 ≠ w := fun h => by have hu := u.2; rw [h] at hu; omega
  change (if u.1 = w then (1 : k) else 0) = 0
  simp [hne]

private lemma TruncAlg.pow_coeff_eq_zero_of_lt {k : Type} [Field k] {l : ℕ} (hl : 0 < l)
    {a : TruncAlg k l} (ha : a.coeff ⟨[], hl⟩ = 0) :
    ∀ m (w : TruncWord l), w.1.length < m → (a ^ m).coeff w = 0 := by
  intro m
  induction m with
  | zero =>
    intro w hw; omega
  | succ m ih =>
    intro w hw
    rw [pow_succ']
    change ∑ i ∈ Finset.range (w.1.length + 1), a.coeff _ * (a ^ m).coeff _ = 0
    refine Finset.sum_eq_zero fun i hi => ?_
    have hile : i ≤ w.1.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi0 : i = 0
    · subst hi0
      have heq : (⟨w.1.take 0, lt_of_le_of_lt (length_take_le_self 0 w.1) w.2⟩ : TruncWord l) =
          ⟨[], hl⟩ := Subtype.ext (List.take_zero (l := w.1))
      rw [heq, ha, zero_mul]
    · have hdrop : (w.1.drop i).length < m := by
        rw [List.length_drop]; omega
      rw [ih ⟨w.1.drop i, lt_of_le_of_lt (length_drop_le_self i w.1) w.2⟩ hdrop, mul_zero]

private lemma TruncAlg.pow_eq_zero_of_coeff_nil {k : Type} [Field k] {l : ℕ} (hl : 0 < l)
    {a : TruncAlg k l} (ha : a.coeff ⟨[], hl⟩ = 0) :
    a ^ l = 0 := by
  apply TruncAlg.ext; intro w
  exact TruncAlg.pow_coeff_eq_zero_of_lt hl ha l w w.2

/-! #### Total-degree truncated tensor square `TruncAlg2` -/

private abbrev TruncWord2 (l : ℕ) : Type :=
  {uv : List Bool × List Bool // uv.1.length + uv.2.length < l}

private noncomputable local instance instFintypeTruncWord2 (l : ℕ) : Fintype (TruncWord2 l) :=
  @Fintype.ofFinite _ (Finite.of_injective
    (fun uv : TruncWord2 l =>
      ((⟨uv.1.1, lt_of_le_of_lt (Nat.le_add_right _ _) uv.2⟩,
        ⟨uv.1.2, lt_of_le_of_lt (Nat.le_add_left _ _) uv.2⟩) : TruncWord l × TruncWord l))
    fun a b h => by
      apply Subtype.ext
      exact Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2.1) h))

private structure TruncAlg2 (k : Type) (l : ℕ) where
  coeff : TruncWord2 l → k

private lemma TruncAlg2.ext {k : Type} {l : ℕ} {a b : TruncAlg2 k l}
    (h : ∀ uv, a.coeff uv = b.coeff uv) : a = b := by
  cases a; cases b; congr; funext uv; exact h uv

private def TruncAlg2.word2 {k : Type} [Field k] {l : ℕ} (u v : List Bool) : TruncAlg2 k l :=
  ⟨fun xy => if xy.1 = (u, v) then 1 else 0⟩

private def TruncAlg2.mulFun {k : Type} [Field k] {l : ℕ}
    (a b : TruncAlg2 k l) : TruncAlg2 k l :=
  ⟨fun uv =>
    ∑ i ∈ Finset.range (uv.1.1.length + 1),
      ∑ j ∈ Finset.range (uv.1.2.length + 1),
        a.coeff ⟨(uv.1.1.take i, uv.1.2.take j),
          lt_of_le_of_lt (add_le_add (length_take_le_self i _) (length_take_le_self j _)) uv.2⟩ *
        b.coeff ⟨(uv.1.1.drop i, uv.1.2.drop j),
          lt_of_le_of_lt (add_le_add (length_drop_le_self i _) (length_drop_le_self j _)) uv.2⟩⟩

private lemma TruncAlg2.word2_mulFun_word2 {k : Type} [Field k] {l : ℕ}
    (u₁ v₁ u₂ v₂ : List Bool) :
    TruncAlg2.mulFun (TruncAlg2.word2 (k := k) (l := l) u₁ v₁) (TruncAlg2.word2 u₂ v₂) =
      TruncAlg2.word2 (u₁ ++ u₂) (v₁ ++ v₂) := by
  apply TruncAlg2.ext
  intro xy
  simp only [TruncAlg2.mulFun, TruncAlg2.word2]
  by_cases hxy : xy.1 = (u₁ ++ u₂, v₁ ++ v₂)
  · have hxy1 : xy.1.1 = u₁ ++ u₂ := congrArg Prod.fst hxy
    have hxy2 : xy.1.2 = v₁ ++ v₂ := congrArg Prod.snd hxy
    rw [if_pos hxy]
    rw [Finset.sum_eq_single u₁.length]
    · rw [Finset.sum_eq_single v₁.length]
      · simp [hxy1, hxy2]
      · intro j hj hne
        have hjle : j ≤ xy.1.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases ht : xy.1.2.take j = v₁
        · exfalso
          have hlen := congrArg List.length ht
          rw [List.length_take, hxy2, List.length_append] at hlen
          rw [hxy2, List.length_append] at hjle
          exact hne (by omega)
        · simp [ht]
      · intro hmem
        exfalso; apply hmem
        rw [Finset.mem_range, hxy2, List.length_append]; omega
    · intro i hi hne
      have hile : i ≤ xy.1.1.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases ht : xy.1.1.take i = u₁
      · exfalso
        have hlen := congrArg List.length ht
        rw [List.length_take, hxy1, List.length_append] at hlen
        rw [hxy1, List.length_append] at hile
        exact hne (by omega)
      · simp [ht]
    · intro hmem
      exfalso; apply hmem
      rw [Finset.mem_range, hxy1, List.length_append]; omega
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : (xy.1.1.take i, xy.1.2.take j) = (u₁, v₁)
    · have h2 : (xy.1.1.drop i, xy.1.2.drop j) ≠ (u₂, v₂) := fun h2' => by
        have h1a : xy.1.1.take i = u₁ := congrArg Prod.fst h1
        have h1b : xy.1.2.take j = v₁ := congrArg Prod.snd h1
        have h2a : xy.1.1.drop i = u₂ := congrArg Prod.fst h2'
        have h2b : xy.1.2.drop j = v₂ := congrArg Prod.snd h2'
        exact hxy (Prod.ext
          (by rw [← List.take_append_drop i xy.1.1, h1a, h2a])
          (by rw [← List.take_append_drop j xy.1.2, h1b, h2b]))
      simp [h2]
    · simp [h1]

private local instance instAddCommGroupTruncAlg2 {k : Type} [Field k] {l : ℕ} :
    AddCommGroup (TruncAlg2 k l) where
  add a b := ⟨fun uv => a.coeff uv + b.coeff uv⟩
  zero := ⟨fun _ => 0⟩
  neg a := ⟨fun uv => -a.coeff uv⟩
  sub a b := ⟨fun uv => a.coeff uv - b.coeff uv⟩
  nsmul n a := ⟨fun uv => n • a.coeff uv⟩
  zsmul n a := ⟨fun uv => n • a.coeff uv⟩
  add_assoc a b c := TruncAlg2.ext fun uv => add_assoc (a.coeff uv) (b.coeff uv) (c.coeff uv)
  zero_add a := TruncAlg2.ext fun uv => zero_add (a.coeff uv)
  add_zero a := TruncAlg2.ext fun uv => add_zero (a.coeff uv)
  neg_add_cancel a := TruncAlg2.ext fun uv => neg_add_cancel (a.coeff uv)
  add_comm a b := TruncAlg2.ext fun uv => add_comm (a.coeff uv) (b.coeff uv)
  sub_eq_add_neg a b := TruncAlg2.ext fun uv => sub_eq_add_neg (a.coeff uv) (b.coeff uv)
  nsmul_zero a := TruncAlg2.ext fun uv => zero_nsmul (a.coeff uv)
  nsmul_succ n a := TruncAlg2.ext fun uv => succ_nsmul (a.coeff uv) n
  zsmul_zero' a := TruncAlg2.ext fun uv => zero_zsmul (a.coeff uv)
  zsmul_succ' n a := TruncAlg2.ext fun uv => by
    change ((n + 1 : ℕ) : ℤ) • a.coeff uv = (n : ℤ) • a.coeff uv + a.coeff uv
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n a := TruncAlg2.ext fun uv => by
    change (Int.negSucc n) • a.coeff uv = -(((n + 1 : ℕ) : ℤ) • a.coeff uv)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add_one]

private local instance instModuleTruncAlg2 {k : Type} [Field k] {l : ℕ} :
    Module k (TruncAlg2 k l) where
  smul c a := ⟨fun uv => c * a.coeff uv⟩
  one_smul a := TruncAlg2.ext fun uv => one_mul (a.coeff uv)
  mul_smul r s a := TruncAlg2.ext fun uv => mul_assoc r s (a.coeff uv)
  smul_zero r := TruncAlg2.ext fun _ => mul_zero r
  smul_add r a b := TruncAlg2.ext fun uv => mul_add r (a.coeff uv) (b.coeff uv)
  add_smul r s a := TruncAlg2.ext fun uv => add_mul r s (a.coeff uv)
  zero_smul a := TruncAlg2.ext fun uv => zero_mul (a.coeff uv)

private lemma TruncAlg2.coeff_sum {k : Type} [Field k] {l : ℕ} {ι : Type} (s : Finset ι)
    (g : ι → TruncAlg2 k l) (uv : TruncWord2 l) :
    (∑ i ∈ s, g i).coeff uv = ∑ i ∈ s, (g i).coeff uv := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a).coeff uv + (∑ i ∈ s, g i).coeff uv = _
    rw [ih]

private lemma TruncAlg2.eq_sum_word2 {k : Type} [Field k] {l : ℕ} (a : TruncAlg2 k l) :
    a = ∑ uv : TruncWord2 l, a.coeff uv • TruncAlg2.word2 uv.1.1 uv.1.2 := by
  apply TruncAlg2.ext
  intro xy
  rw [TruncAlg2.coeff_sum, Finset.sum_eq_single xy]
  · change a.coeff xy = a.coeff xy * (if xy.1 = (xy.1.1, xy.1.2) then 1 else 0)
    simp
  · intro uv _ huv
    change a.coeff uv * (if xy.1 = (uv.1.1, uv.1.2) then 1 else 0) = 0
    have hne : xy.1 ≠ (uv.1.1, uv.1.2) := fun h => huv (Subtype.ext h.symm)
    simp [hne]
  · intro hxy
    exact absurd (Finset.mem_univ xy) hxy

private lemma TruncAlg2.mulFun_add_left {k : Type} [Field k] {l : ℕ}
    (a b c : TruncAlg2 k l) :
    TruncAlg2.mulFun (a + b) c = TruncAlg2.mulFun a c + TruncAlg2.mulFun b c := by
  apply TruncAlg2.ext; intro uv
  change ∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, (a.coeff _ + b.coeff _) * c.coeff _ =
    (∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, a.coeff _ * c.coeff _) +
    (∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, b.coeff _ * c.coeff _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => add_mul _ _ _

private lemma TruncAlg2.mulFun_add_right {k : Type} [Field k] {l : ℕ}
    (a b c : TruncAlg2 k l) :
    TruncAlg2.mulFun a (b + c) = TruncAlg2.mulFun a b + TruncAlg2.mulFun a c := by
  apply TruncAlg2.ext; intro uv
  change ∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, a.coeff _ * (b.coeff _ + c.coeff _) =
    (∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, a.coeff _ * b.coeff _) +
    (∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, a.coeff _ * c.coeff _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => mul_add _ _ _

private lemma TruncAlg2.mulFun_smul_left {k : Type} [Field k] {l : ℕ}
    (r : k) (a b : TruncAlg2 k l) :
    TruncAlg2.mulFun (r • a) b = r • TruncAlg2.mulFun a b := by
  apply TruncAlg2.ext; intro uv
  change ∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, (r * a.coeff _) * b.coeff _ =
    r * ∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, a.coeff _ * b.coeff _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

private lemma TruncAlg2.mulFun_smul_right {k : Type} [Field k] {l : ℕ}
    (r : k) (a b : TruncAlg2 k l) :
    TruncAlg2.mulFun a (r • b) = r • TruncAlg2.mulFun a b := by
  apply TruncAlg2.ext; intro uv
  change ∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, a.coeff _ * (r * b.coeff _) =
    r * ∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, a.coeff _ * b.coeff _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => (mul_left_comm _ _ _).symm

private lemma TruncAlg2.mulFun_sum_left {k : Type} [Field k] {l : ℕ} {ι : Type} (s : Finset ι)
    (g : ι → TruncAlg2 k l) (b : TruncAlg2 k l) :
    TruncAlg2.mulFun (∑ i ∈ s, g i) b = ∑ i ∈ s, TruncAlg2.mulFun (g i) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply TruncAlg2.ext; intro uv
    change ∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, (0 : k) * b.coeff _ = 0
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, TruncAlg2.mulFun_add_left, ih, Finset.sum_insert ha]

private lemma TruncAlg2.mulFun_sum_right {k : Type} [Field k] {l : ℕ} {ι : Type} (s : Finset ι)
    (a : TruncAlg2 k l) (g : ι → TruncAlg2 k l) :
    TruncAlg2.mulFun a (∑ i ∈ s, g i) = ∑ i ∈ s, TruncAlg2.mulFun a (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply TruncAlg2.ext; intro uv
    change ∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, a.coeff _ * (0 : k) = 0
    simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, TruncAlg2.mulFun_add_right, ih, Finset.sum_insert hx]

private local instance instRingTruncAlg2 {k : Type} [Field k] {l : ℕ} :
    Ring (TruncAlg2 k l) where
  mul := TruncAlg2.mulFun
  one := TruncAlg2.word2 [] []
  natCast n := (n : k) • TruncAlg2.word2 [] []
  intCast n := (n : k) • TruncAlg2.word2 [] []
  left_distrib := TruncAlg2.mulFun_add_right
  right_distrib := TruncAlg2.mulFun_add_left
  zero_mul a := by
    apply TruncAlg2.ext; intro uv
    change ∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, (0 : k) * a.coeff _ = 0
    simp
  mul_zero a := by
    apply TruncAlg2.ext; intro uv
    change ∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, a.coeff _ * (0 : k) = 0
    simp
  one_mul a := by
    change TruncAlg2.mulFun (TruncAlg2.word2 [] []) a = a
    conv_lhs => rw [TruncAlg2.eq_sum_word2 a]
    rw [TruncAlg2.mulFun_sum_right]
    conv_rhs => rw [TruncAlg2.eq_sum_word2 a]
    refine Finset.sum_congr rfl fun uv _ => ?_
    rw [TruncAlg2.mulFun_smul_right, TruncAlg2.word2_mulFun_word2, List.nil_append, List.nil_append]
  mul_one a := by
    change TruncAlg2.mulFun a (TruncAlg2.word2 [] []) = a
    conv_lhs => rw [TruncAlg2.eq_sum_word2 a]
    rw [TruncAlg2.mulFun_sum_left]
    conv_rhs => rw [TruncAlg2.eq_sum_word2 a]
    refine Finset.sum_congr rfl fun uv _ => ?_
    rw [TruncAlg2.mulFun_smul_left, TruncAlg2.word2_mulFun_word2, List.append_nil, List.append_nil]
  mul_assoc a b c := by
    change TruncAlg2.mulFun (TruncAlg2.mulFun a b) c = TruncAlg2.mulFun a (TruncAlg2.mulFun b c)
    conv_lhs =>
      rw [TruncAlg2.eq_sum_word2 a, TruncAlg2.eq_sum_word2 b, TruncAlg2.eq_sum_word2 c]
    conv_rhs =>
      rw [TruncAlg2.eq_sum_word2 a, TruncAlg2.eq_sum_word2 b, TruncAlg2.eq_sum_word2 c]
    simp only [TruncAlg2.mulFun_sum_left, TruncAlg2.mulFun_sum_right,
      TruncAlg2.mulFun_smul_left, TruncAlg2.mulFun_smul_right, TruncAlg2.word2_mulFun_word2,
      List.append_assoc]
  natCast_zero := by
    change ((0 : ℕ) : k) • (TruncAlg2.word2 [] [] : TruncAlg2 k l) = 0
    simp
  natCast_succ n := by
    change ((n + 1 : ℕ) : k) • (TruncAlg2.word2 [] [] : TruncAlg2 k l) =
      (n : k) • TruncAlg2.word2 [] [] + TruncAlg2.word2 [] []
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  intCast_ofNat n := by
    change ((n : ℤ) : k) • (TruncAlg2.word2 [] [] : TruncAlg2 k l) = (n : k) • TruncAlg2.word2 [] []
    simp
  intCast_negSucc n := by
    change ((Int.negSucc n : ℤ) : k) • (TruncAlg2.word2 [] [] : TruncAlg2 k l) =
      -(((n + 1 : ℕ) : k) • TruncAlg2.word2 [] [])
    rw [Int.cast_negSucc, neg_smul]

private local instance instAlgebraTruncAlg2 {k : Type} [Field k] {l : ℕ} :
    Algebra k (TruncAlg2 k l) where
  algebraMap :=
    { toFun := fun c => c • (TruncAlg2.word2 [] [] : TruncAlg2 k l)
      map_one' := one_smul k (TruncAlg2.word2 [] [] : TruncAlg2 k l)
      map_mul' := fun x y => by
        change (x * y) • (TruncAlg2.word2 [] [] : TruncAlg2 k l) =
          TruncAlg2.mulFun (x • TruncAlg2.word2 [] []) (y • TruncAlg2.word2 [] [])
        rw [TruncAlg2.mulFun_smul_left, TruncAlg2.mulFun_smul_right,
          TruncAlg2.word2_mulFun_word2, List.nil_append, smul_smul]
      map_zero' := zero_smul k (TruncAlg2.word2 [] [] : TruncAlg2 k l)
      map_add' := fun x y => add_smul x y (TruncAlg2.word2 [] [] : TruncAlg2 k l) }
  commutes' r a := by
    change TruncAlg2.mulFun (r • (1 : TruncAlg2 k l)) a =
      TruncAlg2.mulFun a (r • (1 : TruncAlg2 k l))
    rw [TruncAlg2.mulFun_smul_left, TruncAlg2.mulFun_smul_right]
    change r • ((1 : TruncAlg2 k l) * a) = r • (a * 1)
    rw [one_mul, mul_one]
  smul_def' r a := by
    change r • a = TruncAlg2.mulFun (r • (1 : TruncAlg2 k l)) a
    rw [TruncAlg2.mulFun_smul_left]
    change r • a = r • ((1 : TruncAlg2 k l) * a)
    rw [one_mul]

private lemma TruncAlg2.word2_mul_word2 {k : Type} [Field k] {l : ℕ}
    (u₁ v₁ u₂ v₂ : List Bool) :
    TruncAlg2.word2 (k := k) (l := l) u₁ v₁ * TruncAlg2.word2 u₂ v₂ =
      TruncAlg2.word2 (u₁ ++ u₂) (v₁ ++ v₂) :=
  TruncAlg2.word2_mulFun_word2 u₁ v₁ u₂ v₂

private lemma TruncAlg2.word2_eq_zero_of_ge {k : Type} [Field k] {l : ℕ}
    {u v : List Bool} (h : l ≤ u.length + v.length) :
    TruncAlg2.word2 (k := k) (l := l) u v = 0 := by
  apply TruncAlg2.ext; intro xy
  have hne : xy.1 ≠ (u, v) := fun heq => by
    have hxy := xy.2; rw [heq] at hxy; dsimp at hxy; omega
  change (if xy.1 = (u, v) then (1 : k) else 0) = 0
  simp [hne]

private lemma TruncAlg2.mul_coeff_eq_zero_of_lt {k : Type} [Field k] {l : ℕ}
    {a b : TruncAlg2 k l} {da db : ℕ}
    (ha : ∀ uv : TruncWord2 l, uv.1.1.length + uv.1.2.length < da → a.coeff uv = 0)
    (hb : ∀ uv : TruncWord2 l, uv.1.1.length + uv.1.2.length < db → b.coeff uv = 0) :
    ∀ uv : TruncWord2 l, uv.1.1.length + uv.1.2.length < da + db → (a * b).coeff uv = 0 := by
  intro uv huv
  change ∑ i ∈ Finset.range _, ∑ j ∈ Finset.range _, a.coeff _ * b.coeff _ = 0
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  have hi' : i ≤ uv.1.1.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ uv.1.2.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hlt : i + j < da
  · rw [ha ⟨(uv.1.1.take i, uv.1.2.take j), _⟩ (by
      simp only [List.length_take, Nat.min_eq_left hi', Nat.min_eq_left hj']; exact hlt),
      zero_mul]
  · rw [hb ⟨(uv.1.1.drop i, uv.1.2.drop j), _⟩ (by
      simp only [List.length_drop]; omega), mul_zero]

private lemma TruncAlg2.pow_coeff_eq_zero_of_lt {k : Type} [Field k] {l : ℕ} (hl : 0 < l)
    {a : TruncAlg2 k l} (ha : a.coeff ⟨([], []), hl⟩ = 0) :
    ∀ m (uv : TruncWord2 l), uv.1.1.length + uv.1.2.length < m → (a ^ m).coeff uv = 0 := by
  intro m
  induction m with
  | zero => intro uv huv; omega
  | succ m ih =>
    intro uv huv
    rw [pow_succ']
    refine TruncAlg2.mul_coeff_eq_zero_of_lt (da := 1) (db := m) ?_ ih uv (by omega)
    intro xy hxy
    have h1 : xy.1.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : xy.1.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have heq : xy = ⟨([], []), hl⟩ := Subtype.ext (Prod.ext h1 h2)
    rw [heq, ha]

private lemma TruncAlg2.pow_eq_zero_of_coeff_nil {k : Type} [Field k] {l : ℕ} (hl : 0 < l)
    {a : TruncAlg2 k l} (ha : a.coeff ⟨([], []), hl⟩ = 0) :
    a ^ l = 0 := by
  apply TruncAlg2.ext; intro uv
  exact TruncAlg2.pow_coeff_eq_zero_of_lt hl ha l uv uv.2

/-! #### Inclusions `inl2`, `inr2`, coproduct `Δ`, and Dynkin map -/

private noncomputable def inl2 {k : Type} [Field k] {l : ℕ} :
    TruncAlg k l →ₐ[k] TruncAlg2 k l where
  toFun a := ∑ w : TruncWord l, a.coeff w • TruncAlg2.word2 w.1 []
  map_one' := by
    by_cases hl : 0 < l
    · rw [Finset.sum_eq_single ⟨[], hl⟩]
      · rw [TruncAlg.coeff_one]; simp; rfl
      · intro w _ hw
        have hne : w.1 ≠ [] := fun h => hw (Subtype.ext h)
        rw [TruncAlg.coeff_one]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply TruncAlg2.ext; intro uv; have := uv.2; omega
  map_mul' a b := by
    have hsingle : ∀ x : List Bool,
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) x).coeff w •
          TruncAlg2.word2 (k := k) (l := l) w.1 []) = TruncAlg2.word2 x [] := by
      intro x
      by_cases hx : x.length < l
      · rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp [TruncAlg.word]
        · intro w _ hwx
          have hne : w.1 ≠ x := fun h => hwx (Subtype.ext h)
          simp [TruncAlg.word, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [TruncAlg2.word2_eq_zero_of_ge (k := k) (by simp; omega)]
        refine Finset.sum_eq_zero fun w _ => ?_
        have hne : w.1 ≠ x := fun h => hx (h ▸ w.2)
        simp [TruncAlg.word, hne]
    have hword : ∀ u v : List Bool,
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) u * TruncAlg.word v).coeff w •
          TruncAlg2.word2 (k := k) (l := l) w.1 []) =
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) u).coeff w •
          TruncAlg2.word2 (k := k) (l := l) w.1 []) *
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) v).coeff w •
          TruncAlg2.word2 (k := k) (l := l) w.1 []) := by
      intro u v
      rw [TruncAlg.word_mul_word, hsingle, hsingle, hsingle, TruncAlg2.word2_mul_word2,
        List.append_nil]
    conv_lhs => rw [TruncAlg.eq_sum_word a, TruncAlg.eq_sum_word b]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      TruncAlg.coeff_sum, TruncAlg.coeff_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmulW :
        TruncAlg2.word2 (k := k) (l := l) u.1 [] * TruncAlg2.word2 v.1 [] =
          ∑ w : TruncWord l,
            (TruncAlg.word (k := k) (l := l) u.1 * TruncAlg.word v.1).coeff w •
              TruncAlg2.word2 w.1 [] := by
      rw [hword u.1 v.1, hsingle u.1, hsingle v.1]
    rw [hmulW, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => by rw [smul_smul, smul_smul, mul_assoc]
  map_zero' := by
    refine Finset.sum_eq_zero fun w _ => by rw [TruncAlg.coeff_zero, zero_smul]
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => add_smul _ _ _
  commutes' c := by
    by_cases hl : 0 < l
    · rw [Finset.sum_eq_single ⟨[], hl⟩]
      · rw [TruncAlg.coeff_algebraMap]; simp; rfl
      · intro w _ hw
        have hne : w.1 ≠ [] := fun h => hw (Subtype.ext h)
        rw [TruncAlg.coeff_algebraMap]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply TruncAlg2.ext; intro uv; have := uv.2; omega

private noncomputable def inr2 {k : Type} [Field k] {l : ℕ} :
    TruncAlg k l →ₐ[k] TruncAlg2 k l where
  toFun a := ∑ w : TruncWord l, a.coeff w • TruncAlg2.word2 [] w.1
  map_one' := by
    by_cases hl : 0 < l
    · rw [Finset.sum_eq_single ⟨[], hl⟩]
      · rw [TruncAlg.coeff_one]; simp; rfl
      · intro w _ hw
        have hne : w.1 ≠ [] := fun h => hw (Subtype.ext h)
        rw [TruncAlg.coeff_one]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply TruncAlg2.ext; intro uv; have := uv.2; omega
  map_mul' a b := by
    have hsingle : ∀ x : List Bool,
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) x).coeff w •
          TruncAlg2.word2 (k := k) (l := l) [] w.1) = TruncAlg2.word2 [] x := by
      intro x
      by_cases hx : x.length < l
      · rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp [TruncAlg.word]
        · intro w _ hwx
          have hne : w.1 ≠ x := fun h => hwx (Subtype.ext h)
          simp [TruncAlg.word, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [TruncAlg2.word2_eq_zero_of_ge (k := k) (by simp; omega)]
        refine Finset.sum_eq_zero fun w _ => ?_
        have hne : w.1 ≠ x := fun h => hx (h ▸ w.2)
        simp [TruncAlg.word, hne]
    have hword : ∀ u v : List Bool,
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) u * TruncAlg.word v).coeff w •
          TruncAlg2.word2 (k := k) (l := l) [] w.1) =
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) u).coeff w •
          TruncAlg2.word2 (k := k) (l := l) [] w.1) *
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) v).coeff w •
          TruncAlg2.word2 (k := k) (l := l) [] w.1) := by
      intro u v
      rw [TruncAlg.word_mul_word, hsingle, hsingle, hsingle, TruncAlg2.word2_mul_word2,
        List.append_nil]
    conv_lhs => rw [TruncAlg.eq_sum_word a, TruncAlg.eq_sum_word b]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      TruncAlg.coeff_sum, TruncAlg.coeff_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmulW :
        TruncAlg2.word2 (k := k) (l := l) [] u.1 * TruncAlg2.word2 [] v.1 =
          ∑ w : TruncWord l,
            (TruncAlg.word (k := k) (l := l) u.1 * TruncAlg.word v.1).coeff w •
              TruncAlg2.word2 [] w.1 := by
      rw [hword u.1 v.1, hsingle u.1, hsingle v.1]
    rw [hmulW, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => by rw [smul_smul, smul_smul, mul_assoc]
  map_zero' := by
    refine Finset.sum_eq_zero fun w _ => by rw [TruncAlg.coeff_zero, zero_smul]
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => add_smul _ _ _
  commutes' c := by
    by_cases hl : 0 < l
    · rw [Finset.sum_eq_single ⟨[], hl⟩]
      · rw [TruncAlg.coeff_algebraMap]; simp; rfl
      · intro w _ hw
        have hne : w.1 ≠ [] := fun h => hw (Subtype.ext h)
        rw [TruncAlg.coeff_algebraMap]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply TruncAlg2.ext; intro uv; have := uv.2; omega

private lemma inl2_word {k : Type} [Field k] {l : ℕ} (w : List Bool) :
    inl2 (TruncAlg.word (k := k) (l := l) w) = TruncAlg2.word2 w [] := by
  change ∑ u : TruncWord l, (TruncAlg.word (k := k) (l := l) w).coeff u •
    TruncAlg2.word2 u.1 [] = _
  by_cases hw : w.length < l
  · rw [Finset.sum_eq_single ⟨w, hw⟩]
    · simp [TruncAlg.word]
    · intro u _ huw
      have hne : u.1 ≠ w := fun h => huw (Subtype.ext h)
      simp [TruncAlg.word, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [TruncAlg2.word2_eq_zero_of_ge (by simp; omega)]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hne : u.1 ≠ w := fun h => hw (h ▸ u.2)
    simp [TruncAlg.word, hne]

private lemma inr2_word {k : Type} [Field k] {l : ℕ} (w : List Bool) :
    inr2 (TruncAlg.word (k := k) (l := l) w) = TruncAlg2.word2 [] w := by
  change ∑ u : TruncWord l, (TruncAlg.word (k := k) (l := l) w).coeff u •
    TruncAlg2.word2 [] u.1 = _
  by_cases hw : w.length < l
  · rw [Finset.sum_eq_single ⟨w, hw⟩]
    · simp [TruncAlg.word]
    · intro u _ huw
      have hne : u.1 ≠ w := fun h => huw (Subtype.ext h)
      simp [TruncAlg.word, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [TruncAlg2.word2_eq_zero_of_ge (by simp; omega)]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hne : u.1 ≠ w := fun h => hw (h ▸ u.2)
    simp [TruncAlg.word, hne]

private lemma commute_inl2_inr2 {k : Type} [Field k] {l : ℕ} (a b : TruncAlg k l) :
    Commute (inl2 a) (inr2 b) := by
  change (∑ u : TruncWord l, a.coeff u • TruncAlg2.word2 u.1 []) *
      (∑ v : TruncWord l, b.coeff v • TruncAlg2.word2 [] v.1) =
    (∑ v : TruncWord l, b.coeff v • TruncAlg2.word2 [] v.1) *
      (∑ u : TruncWord l, a.coeff u • TruncAlg2.word2 u.1 [])
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum,
    smul_smul, TruncAlg2.word2_mul_word2, List.append_nil, List.nil_append]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
    rw [mul_comm]

private lemma inl2_coeff_nil {k : Type} [Field k] {l : ℕ} (hl : 0 < l)
    {a : TruncAlg k l} (ha : a.coeff ⟨[], hl⟩ = 0) :
    (inl2 a).coeff ⟨([], []), hl⟩ = 0 := by
  change (∑ w : TruncWord l, a.coeff w • TruncAlg2.word2 w.1 []).coeff ⟨([], []), hl⟩ = 0
  rw [TruncAlg2.coeff_sum, Finset.sum_eq_single ⟨[], hl⟩]
  · change a.coeff ⟨[], hl⟩ * (if (([] : List Bool), ([] : List Bool)) = ([], []) then 1 else 0) = 0
    simp [ha]
  · intro w _ hw
    have hne : w.1 ≠ [] := fun h => hw (Subtype.ext h)
    change a.coeff w * (if (([] : List Bool), ([] : List Bool)) = (w.1, []) then 1 else 0) = 0
    simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma inr2_coeff_nil {k : Type} [Field k] {l : ℕ} (hl : 0 < l)
    {a : TruncAlg k l} (ha : a.coeff ⟨[], hl⟩ = 0) :
    (inr2 a).coeff ⟨([], []), hl⟩ = 0 := by
  change (∑ w : TruncWord l, a.coeff w • TruncAlg2.word2 [] w.1).coeff ⟨([], []), hl⟩ = 0
  rw [TruncAlg2.coeff_sum, Finset.sum_eq_single ⟨[], hl⟩]
  · change a.coeff ⟨[], hl⟩ * (if (([] : List Bool), ([] : List Bool)) = ([], []) then 1 else 0) = 0
    simp [ha]
  · intro w _ hw
    have hne : w.1 ≠ [] := fun h => hw (Subtype.ext h)
    change a.coeff w * (if (([] : List Bool), ([] : List Bool)) = ([], w.1) then 1 else 0) = 0
    simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private def coprodWord {k : Type} [Field k] {l : ℕ} : List Bool → TruncAlg2 k l
  | [] => TruncAlg2.word2 [] []
  | c :: cs => (TruncAlg2.word2 [c] [] + TruncAlg2.word2 [] [c]) * coprodWord cs

private lemma coprodWord_append {k : Type} [Field k] {l : ℕ} (u v : List Bool) :
    coprodWord (k := k) (l := l) (u ++ v) = coprodWord u * coprodWord v := by
  induction u with
  | nil =>
    change coprodWord v = (1 : TruncAlg2 k l) * coprodWord v
    rw [one_mul]
  | cons c cs ih =>
    simp only [List.cons_append, coprodWord, ih, mul_assoc]

private lemma coprodWord_coeff_eq_zero_of_lt {k : Type} [Field k] {l : ℕ} :
    ∀ (w : List Bool) (uv : TruncWord2 l),
      uv.1.1.length + uv.1.2.length < w.length →
        (coprodWord (k := k) (l := l) w).coeff uv = 0 := by
  intro w
  induction w with
  | nil => intro uv huv; simp at huv
  | cons c cs ih =>
    intro uv huv
    simp only [coprodWord, List.length_cons] at huv ⊢
    refine TruncAlg2.mul_coeff_eq_zero_of_lt (da := 1) (db := cs.length) ?_ ih uv (by omega)
    intro xy hxy
    have h1 : xy.1.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : xy.1.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    change (if xy.1 = ([c], []) then (1 : k) else 0) + (if xy.1 = ([], [c]) then 1 else 0) = 0
    rw [show xy.1 = ([], []) from Prod.ext h1 h2]
    simp

private lemma coprodWord_eq_zero_of_ge {k : Type} [Field k] {l : ℕ}
    {w : List Bool} (hw : l ≤ w.length) :
    coprodWord (k := k) (l := l) w = 0 := by
  apply TruncAlg2.ext; intro uv
  exact coprodWord_coeff_eq_zero_of_lt w uv (lt_of_lt_of_le uv.2 hw)

private noncomputable def coprod {k : Type} [Field k] {l : ℕ} :
    TruncAlg k l →ₐ[k] TruncAlg2 k l where
  toFun a := ∑ w : TruncWord l, a.coeff w • coprodWord w.1
  map_one' := by
    by_cases hl : 0 < l
    · rw [Finset.sum_eq_single ⟨[], hl⟩]
      · rw [TruncAlg.coeff_one]; simp; rfl
      · intro w _ hw
        have hne : w.1 ≠ [] := fun h => hw (Subtype.ext h)
        rw [TruncAlg.coeff_one]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply TruncAlg2.ext; intro uv; have := uv.2; omega
  map_mul' a b := by
    have hsingle : ∀ x : List Bool,
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) x).coeff w •
          coprodWord (k := k) (l := l) w.1) = coprodWord x := by
      intro x
      by_cases hx : x.length < l
      · rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp [TruncAlg.word]
        · intro w _ hwx
          have hne : w.1 ≠ x := fun h => hwx (Subtype.ext h)
          simp [TruncAlg.word, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [coprodWord_eq_zero_of_ge (k := k) (by omega)]
        refine Finset.sum_eq_zero fun w _ => ?_
        have hne : w.1 ≠ x := fun h => hx (h ▸ w.2)
        simp [TruncAlg.word, hne]
    have hword : ∀ u v : List Bool,
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) u * TruncAlg.word v).coeff w •
          coprodWord (k := k) (l := l) w.1) =
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) u).coeff w •
          coprodWord (k := k) (l := l) w.1) *
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) v).coeff w •
          coprodWord (k := k) (l := l) w.1) := by
      intro u v
      rw [TruncAlg.word_mul_word, hsingle, hsingle, hsingle, coprodWord_append]
    conv_lhs => rw [TruncAlg.eq_sum_word a, TruncAlg.eq_sum_word b]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      TruncAlg.coeff_sum, TruncAlg.coeff_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmulW :
        coprodWord (k := k) (l := l) u.1 * coprodWord v.1 =
          ∑ w : TruncWord l,
            (TruncAlg.word (k := k) (l := l) u.1 * TruncAlg.word v.1).coeff w •
              coprodWord w.1 := by
      rw [hword u.1 v.1, hsingle u.1, hsingle v.1]
    rw [hmulW, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => by rw [smul_smul, smul_smul, mul_assoc]
  map_zero' := by
    refine Finset.sum_eq_zero fun w _ => by rw [TruncAlg.coeff_zero, zero_smul]
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => add_smul _ _ _
  commutes' c := by
    by_cases hl : 0 < l
    · rw [Finset.sum_eq_single ⟨[], hl⟩]
      · rw [TruncAlg.coeff_algebraMap]; simp; rfl
      · intro w _ hw
        have hne : w.1 ≠ [] := fun h => hw (Subtype.ext h)
        rw [TruncAlg.coeff_algebraMap]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply TruncAlg2.ext; intro uv; have := uv.2; omega

private lemma coprod_word {k : Type} [Field k] {l : ℕ} (w : List Bool) :
    coprod (TruncAlg.word (k := k) (l := l) w) = coprodWord w := by
  change ∑ u : TruncWord l, (TruncAlg.word (k := k) (l := l) w).coeff u • coprodWord u.1 = _
  by_cases hw : w.length < l
  · rw [Finset.sum_eq_single ⟨w, hw⟩]
    · simp [TruncAlg.word]
    · intro u _ huw
      have hne : u.1 ≠ w := fun h => huw (Subtype.ext h)
      simp [TruncAlg.word, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [coprodWord_eq_zero_of_ge (by omega)]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hne : u.1 ≠ w := fun h => hw (h ▸ u.2)
    simp [TruncAlg.word, hne]

private noncomputable def dynkin2 {k : Type} [Field k] {l : ℕ} :
    TruncAlg2 k l →ₗ[k] TruncAlg k l where
  toFun A :=
    ∑ uv : TruncWord2 l,
      (A.coeff uv * (uv.1.1.length : k) * (-1 : k) ^ uv.1.2.length) •
        TruncAlg.word (uv.1.1 ++ uv.1.2.reverse)
  map_add' A B := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun uv _ => ?_
    rw [← add_smul]; congr 1
    change (A.coeff uv + B.coeff uv) * _ * _ = _
    ring
  map_smul' r A := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun uv _ => ?_
    rw [smul_smul]; congr 1
    change (r * A.coeff uv) * _ * _ = _
    ring

private noncomputable def muS {k : Type} [Field k] {l : ℕ} :
    TruncAlg2 k l →ₗ[k] TruncAlg k l where
  toFun A :=
    ∑ uv : TruncWord2 l,
      (A.coeff uv * (-1 : k) ^ uv.1.2.length) •
        TruncAlg.word (uv.1.1 ++ uv.1.2.reverse)
  map_add' A B := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun uv _ => ?_
    rw [← add_smul]; congr 1
    change (A.coeff uv + B.coeff uv) * _ = _
    ring
  map_smul' r A := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun uv _ => ?_
    rw [smul_smul]; congr 1
    change (r * A.coeff uv) * _ = _
    ring

private lemma dynkin2_word2 {k : Type} [Field k] {l : ℕ} (u v : List Bool) :
    dynkin2 (TruncAlg2.word2 (k := k) (l := l) u v) =
      ((u.length : k) * (-1 : k) ^ v.length) • TruncAlg.word (u ++ v.reverse) := by
  change ∑ xy : TruncWord2 l, _ = _
  by_cases h : u.length + v.length < l
  · rw [Finset.sum_eq_single ⟨(u, v), h⟩]
    · simp [TruncAlg2.word2]
    · intro xy _ hne
      have hne' : xy.1 ≠ (u, v) := fun heq => hne (Subtype.ext heq)
      simp [TruncAlg2.word2, hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [TruncAlg.word_eq_zero_of_ge (by simp; omega), smul_zero]
    refine Finset.sum_eq_zero fun xy _ => ?_
    have hne : xy.1 ≠ (u, v) := fun heq => by
      have hxy := xy.2; rw [heq] at hxy; exact h hxy
    simp [TruncAlg2.word2, hne]

private lemma muS_word2 {k : Type} [Field k] {l : ℕ} (u v : List Bool) :
    muS (TruncAlg2.word2 (k := k) (l := l) u v) =
      ((-1 : k) ^ v.length) • TruncAlg.word (u ++ v.reverse) := by
  change ∑ xy : TruncWord2 l, _ = _
  by_cases h : u.length + v.length < l
  · rw [Finset.sum_eq_single ⟨(u, v), h⟩]
    · simp [TruncAlg2.word2]
    · intro xy _ hne
      have hne' : xy.1 ≠ (u, v) := fun heq => hne (Subtype.ext heq)
      simp [TruncAlg2.word2, hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [TruncAlg.word_eq_zero_of_ge (by simp; omega), smul_zero]
    refine Finset.sum_eq_zero fun xy _ => ?_
    have hne : xy.1 ≠ (u, v) := fun heq => by
      have hxy := xy.2; rw [heq] at hxy; exact h hxy
    simp [TruncAlg2.word2, hne]

private lemma muS_step {k : Type} [Field k] {l : ℕ} (c : Bool) (A : TruncAlg2 k l) :
    muS ((TruncAlg2.word2 [c] [] + TruncAlg2.word2 [] [c]) * A) =
      TruncAlg.word [c] * muS A - muS A * TruncAlg.word [c] := by
  conv_lhs => rw [TruncAlg2.eq_sum_word2 A]
  conv_rhs => rw [TruncAlg2.eq_sum_word2 A]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, map_add, mul_smul_comm, smul_mul_assoc,
    map_smul, add_mul, TruncAlg2.word2_mul_word2, List.singleton_append, List.nil_append,
    muS_word2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun uv _ => ?_
  rw [← smul_sub]
  congr 1
  simp only [List.length_cons, List.reverse_cons, pow_succ, TruncAlg.word_mul_word,
    List.cons_append, List.nil_append, List.append_assoc]
  rw [mul_neg_one, neg_smul, sub_eq_add_neg]

private lemma muS_coprodWord_eq_zero {k : Type} [Field k] {l : ℕ}
    (c : Bool) (cs : List Bool) :
    muS (coprodWord (k := k) (l := l) (c :: cs)) = 0 := by
  induction cs generalizing c with
  | nil =>
    rw [coprodWord, muS_step, coprodWord, muS_word2]
    simp [TruncAlg.word_mul_word]
  | cons c' cs ih =>
    rw [coprodWord, muS_step, ih c']
    simp

private lemma dynkin2_step {k : Type} [Field k] {l : ℕ} (c : Bool) (A : TruncAlg2 k l) :
    dynkin2 ((TruncAlg2.word2 [c] [] + TruncAlg2.word2 [] [c]) * A) =
      TruncAlg.word [c] * dynkin2 A - dynkin2 A * TruncAlg.word [c] +
        TruncAlg.word [c] * muS A := by
  conv_lhs => rw [TruncAlg2.eq_sum_word2 A]
  conv_rhs => rw [TruncAlg2.eq_sum_word2 A]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, map_add, mul_smul_comm, smul_mul_assoc,
    map_smul, add_mul, TruncAlg2.word2_mul_word2, List.singleton_append, List.nil_append,
    dynkin2_word2, muS_word2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun uv _ => ?_
  rw [← smul_sub, ← smul_add]
  congr 1
  simp only [List.length_cons, List.reverse_cons, pow_succ, TruncAlg.word_mul_word,
    List.cons_append, List.nil_append, List.append_assoc, Nat.cast_add, Nat.cast_one]
  rw [add_mul, one_mul, add_smul, mul_neg_one, mul_neg, neg_smul]
  abel

private def lieBracketWord {k : Type} [Field k] {l : ℕ} : List Bool → TruncAlg k l
  | [] => 0
  | [c] => TruncAlg.word [c]
  | c :: c' :: cs =>
    TruncAlg.word [c] * lieBracketWord (c' :: cs) -
      lieBracketWord (c' :: cs) * TruncAlg.word [c]

private lemma dynkin2_coprodWord {k : Type} [Field k] {l : ℕ} (w : List Bool) :
    dynkin2 (coprodWord (k := k) (l := l) w) = lieBracketWord w := by
  induction w with
  | nil =>
    rw [coprodWord, dynkin2_word2]
    simp [lieBracketWord]
  | cons c cs ih =>
    cases cs with
    | nil =>
      rw [coprodWord, dynkin2_step, coprodWord, dynkin2_word2, muS_word2]
      simp [lieBracketWord, TruncAlg.word_mul_word]
    | cons c' cs' =>
      rw [coprodWord, dynkin2_step, ih, muS_coprodWord_eq_zero, mul_zero, add_zero]
      rfl

private lemma lieBracketWord_coeff_eq_zero_of_ne {k : Type} [Field k] {l : ℕ} :
    ∀ (w : List Bool) (u : TruncWord l),
      u.1.length ≠ w.length → (lieBracketWord (k := k) (l := l) w).coeff u = 0 := by
  intro w
  induction w with
  | nil => intro u _; rfl
  | cons c cs ih =>
    cases cs with
    | nil =>
      intro u hu
      change (if u.1 = [c] then (1 : k) else 0) = 0
      have hne : u.1 ≠ [c] := fun h => hu (by rw [h])
      simp [hne]
    | cons c' cs' =>
      intro u hu
      rw [lieBracketWord, TruncAlg.coeff_sub]
      have h1 : (TruncAlg.word (k := k) (l := l) [c] * lieBracketWord (c' :: cs')).coeff u = 0 := by
        change ∑ i ∈ Finset.range (u.1.length + 1),
          (if u.1.take i = [c] then (1 : k) else 0) *
            (lieBracketWord (c' :: cs')).coeff ⟨u.1.drop i, _⟩ = 0
        refine Finset.sum_eq_zero fun i hi => ?_
        have hile : i ≤ u.1.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases ht : u.1.take i = [c]
        · have hlen := congrArg List.length ht
          rw [List.length_take, Nat.min_eq_left hile] at hlen
          have hd : (u.1.drop i).length ≠ (c' :: cs').length := by
            rw [List.length_drop]; simp at hu hlen ⊢; omega
          rw [ih ⟨u.1.drop i, _⟩ hd, mul_zero]
        · simp [ht]
      have h2 : (lieBracketWord (k := k) (l := l) (c' :: cs') * TruncAlg.word [c]).coeff u = 0 := by
        change ∑ i ∈ Finset.range (u.1.length + 1),
          (lieBracketWord (c' :: cs')).coeff ⟨u.1.take i, _⟩ *
            (if u.1.drop i = [c] then (1 : k) else 0) = 0
        refine Finset.sum_eq_zero fun i hi => ?_
        have hile : i ≤ u.1.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hd : u.1.drop i = [c]
        · have hlen := congrArg List.length hd
          rw [List.length_drop] at hlen
          have ht : (u.1.take i).length ≠ (c' :: cs').length := by
            rw [List.length_take, Nat.min_eq_left hile]; simp at hu hlen ⊢; omega
          rw [ih ⟨u.1.take i, _⟩ ht, zero_mul]
        · simp [hd]
      rw [h1, h2, sub_zero]

private lemma dynkin2_inl2_add_inr2 {k : Type} [Field k] {l : ℕ} (a : TruncAlg k l) :
    dynkin2 (inl2 a + inr2 a) =
      ∑ w : TruncWord l, ((w.1.length : k) * a.coeff w) • TruncAlg.word w.1 := by
  rw [map_add]
  have h1 : dynkin2 (inl2 a) =
      ∑ w : TruncWord l, ((w.1.length : k) * a.coeff w) • TruncAlg.word w.1 := by
    change dynkin2 (∑ w : TruncWord l, a.coeff w • TruncAlg2.word2 w.1 []) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, dynkin2_word2, smul_smul]
    simp [mul_comm]
  have h2 : dynkin2 (inr2 a) = 0 := by
    change dynkin2 (∑ w : TruncWord l, a.coeff w • TruncAlg2.word2 [] w.1) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [map_smul, dynkin2_word2]
    simp
  rw [h1, h2, add_zero]

private noncomputable def bchElem (k : Type) [Field k] (l : ℕ) : TruncAlg k l :=
  logAlg k l (expAlg k l (TruncAlg.word [false]) * expAlg k l (TruncAlg.word [true]) - 1)

private lemma bchElem_coeff_nil {k : Type} [Field k] {l : ℕ} (hl : 0 < l) :
    (bchElem k l).coeff ⟨[], hl⟩ = 0 := by
  let G := expAlg k l (TruncAlg.word (k := k) (l := l) [false]) *
    expAlg k l (TruncAlg.word [true])
  have hnil_gen : ∀ c : Bool, (TruncAlg.word (k := k) (l := l) [c]).coeff ⟨[], hl⟩ = 0 := by
    intro c; simp [TruncAlg.word]
  have hnil_exp : ∀ c : Bool,
      (expAlg k l (TruncAlg.word (k := k) (l := l) [c])).coeff ⟨[], hl⟩ = 1 := by
    intro c
    rw [expAlg_eq_sum, TruncAlg.coeff_sum, Finset.sum_eq_single 0]
    · rw [TruncAlg.coeff_smul, pow_zero, TruncAlg.coeff_one]; simp
    · intro m _ hm0
      rw [TruncAlg.coeff_smul,
        TruncAlg.pow_coeff_eq_zero_of_lt hl (hnil_gen c) m ⟨[], hl⟩ (Nat.pos_of_ne_zero hm0),
        mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr hl) h0
  have hGnil : (G - 1).coeff ⟨[], hl⟩ = 0 := by
    rw [TruncAlg.coeff_sub, TruncAlg.coeff_one]
    have hG0 : G.coeff ⟨[], hl⟩ = 1 := by
      rw [TruncAlg.coeff_mul_nil, hnil_exp false, hnil_exp true, mul_one]
    rw [hG0]; simp
  rw [bchElem, logAlg_eq_sum, TruncAlg.coeff_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [TruncAlg.coeff_smul,
    TruncAlg.pow_coeff_eq_zero_of_lt hl hGnil (m + 1) ⟨[], hl⟩ (Nat.succ_pos m), mul_zero]

private lemma bchElem_eq_sum_lieBracket {k : Type} [Field k] {p l : ℕ} [CharP k p]
    (hl1 : 1 ≤ l) (hlp : l < p) :
    bchElem k l =
      ∑ w : TruncWord l,
        (((w.1.length : k)⁻¹) * (bchElem k l).coeff w) • lieBracketWord w.1 := by
  let X : TruncAlg k l := TruncAlg.word [false]
  let Y : TruncAlg k l := TruncAlg.word [true]
  let G := expAlg k l X * expAlg k l Y
  let B := bchElem k l
  have hl0 : 0 < l := by omega
  have hBnil : B.coeff ⟨[], hl0⟩ = 0 := bchElem_coeff_nil hl0
  have hG_sub_nil : (G - 1).coeff ⟨[], hl0⟩ = 0 := by
    have hnil_exp : ∀ c : Bool,
        (expAlg k l (TruncAlg.word (k := k) (l := l) [c])).coeff ⟨[], hl0⟩ = 1 := by
      intro c
      rw [expAlg_eq_sum, TruncAlg.coeff_sum, Finset.sum_eq_single 0]
      · rw [TruncAlg.coeff_smul, pow_zero, TruncAlg.coeff_one]; simp
      · intro m _ hm0
        rw [TruncAlg.coeff_smul,
          TruncAlg.pow_coeff_eq_zero_of_lt hl0 (by simp [TruncAlg.word]) m ⟨[], hl0⟩
            (Nat.pos_of_ne_zero hm0), mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr hl0) h0
    rw [TruncAlg.coeff_sub, TruncAlg.coeff_one]
    have hG0 : G.coeff ⟨[], hl0⟩ = 1 := by
      rw [TruncAlg.coeff_mul_nil, hnil_exp false, hnil_exp true, mul_one]
    rw [hG0]; simp
  have hexpB : expAlg k l B = G := by
    have h := expAlg_logAlg k hl1 hlp (TruncAlg.pow_eq_zero_of_coeff_nil hl0 hG_sub_nil)
    simpa [B, bchElem, G, X, Y] using h
  have hvan2 : ∀ (a b : TruncAlg k l), a.coeff ⟨[], hl0⟩ = 0 → b.coeff ⟨[], hl0⟩ = 0 →
      ∀ i j, l ≤ i + j → (inl2 a) ^ i * (inr2 b) ^ j = 0 := by
    intro a b ha hb i j hij
    apply TruncAlg2.ext; intro uv
    exact TruncAlg2.mul_coeff_eq_zero_of_lt (da := i) (db := j)
      (TruncAlg2.pow_coeff_eq_zero_of_lt hl0 (inl2_coeff_nil hl0 ha) i)
      (TruncAlg2.pow_coeff_eq_zero_of_lt hl0 (inr2_coeff_nil hl0 hb) j)
      uv (lt_of_lt_of_le uv.2 hij)
  have hcoprod_exp : ∀ c : Bool,
      coprod (expAlg k l (TruncAlg.word (k := k) (l := l) [c])) =
        inl2 (expAlg k l (TruncAlg.word [c])) * inr2 (expAlg k l (TruncAlg.word [c])) := by
    intro c
    have h1 : coprod (TruncAlg.word (k := k) (l := l) [c]) =
        inl2 (TruncAlg.word [c]) + inr2 (TruncAlg.word [c]) := by
      rw [coprod_word, coprodWord, coprodWord, inl2_word, inr2_word]
      change (TruncAlg2.word2 [c] [] + TruncAlg2.word2 [] [c]) * (1 : TruncAlg2 k l) = _
      rw [mul_one]
    have hmap : ∀ (f : TruncAlg k l →ₐ[k] TruncAlg2 k l) (z : TruncAlg k l),
        f (expAlg k l z) = expAlg k l (f z) := fun f z => by
      simp only [expAlg, Polynomial.aeval_algHom_apply]
    rw [hmap coprod, h1, expAlg_add_of_commute k hlp (commute_inl2_inr2 _ _)
      (hvan2 _ _ (by simp [TruncAlg.word]) (by simp [TruncAlg.word])), ← hmap inl2, ← hmap inr2]
  have hcoprodG : coprod G = inl2 G * inr2 G := by
    change coprod (expAlg k l X * expAlg k l Y) = _
    rw [map_mul, hcoprod_exp false, hcoprod_exp true, map_mul, map_mul]
    have hc :
        inr2 (expAlg k l X) * inl2 (expAlg k l Y) =
          inl2 (expAlg k l Y) * inr2 (expAlg k l X) :=
      (commute_inl2_inr2 (expAlg k l Y) (expAlg k l X)).symm
    calc
      inl2 (expAlg k l X) * inr2 (expAlg k l X) * (inl2 (expAlg k l Y) * inr2 (expAlg k l Y))
          = inl2 (expAlg k l X) * (inr2 (expAlg k l X) * inl2 (expAlg k l Y)) *
              inr2 (expAlg k l Y) := by
            simp only [mul_assoc]
      _ = inl2 (expAlg k l X) * inl2 (expAlg k l Y) *
            (inr2 (expAlg k l X) * inr2 (expAlg k l Y)) := by
            rw [hc]; simp only [mul_assoc]
  have hprim : coprod B = inl2 B + inr2 B := by
    have hmap_log : coprod (logAlg k l (G - 1)) = logAlg k l (coprod G - 1) := by
      rw [logAlg, logAlg, ← Polynomial.aeval_algHom_apply coprod (G - 1), map_sub, map_one]
    have hmap_exp : ∀ (f : TruncAlg k l →ₐ[k] TruncAlg2 k l),
        f (expAlg k l B) = expAlg k l (f B) := fun f => by
      simp only [expAlg, Polynomial.aeval_algHom_apply]
    have hG2 : coprod G = expAlg k l (inl2 B + inr2 B) := by
      rw [hcoprodG, ← hexpB, hmap_exp inl2, hmap_exp inr2,
        ← expAlg_add_of_commute k hlp (commute_inl2_inr2 B B) (hvan2 B B hBnil hBnil)]
    have hnil_sum : (inl2 B + inr2 B).coeff ⟨([], []), hl0⟩ = 0 := by
      change (inl2 B).coeff ⟨([], []), hl0⟩ + (inr2 B).coeff ⟨([], []), hl0⟩ = 0
      rw [inl2_coeff_nil hl0 hBnil, inr2_coeff_nil hl0 hBnil, add_zero]
    change coprod (logAlg k l (G - 1)) = _
    rw [hmap_log, hG2,
      logAlg_expAlg_sub_one k hl1 hlp (TruncAlg2.pow_eq_zero_of_coeff_nil hl0 hnil_sum)]
  have hdyn_lhs :
      dynkin2 (coprod B) =
        ∑ w : TruncWord l, ((w.1.length : k) * B.coeff w) • TruncAlg.word w.1 := by
    rw [hprim, dynkin2_inl2_add_inr2]
  have hdyn_rhs :
      dynkin2 (coprod B) = ∑ w : TruncWord l, B.coeff w • lieBracketWord w.1 := by
    change dynkin2 (∑ w : TruncWord l, B.coeff w • coprodWord w.1) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => by rw [map_smul, dynkin2_coprodWord]
  have hdyn_eq := hdyn_lhs.symm.trans hdyn_rhs
  apply TruncAlg.ext
  intro u
  by_cases hu0 : u.1.length = 0
  · have hu : u = ⟨[], hl0⟩ := Subtype.ext (List.eq_nil_of_length_eq_zero hu0)
    subst hu
    rw [hBnil, TruncAlg.coeff_sum]
    symm
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [TruncAlg.coeff_smul]
    cases hw : w.1 with
    | nil => rw [lieBracketWord, TruncAlg.coeff_zero, mul_zero]
    | cons c cs =>
      rw [lieBracketWord_coeff_eq_zero_of_ne (c :: cs) ⟨[], hl0⟩ (by simp), mul_zero]
  · have hpos : 0 < u.1.length := Nat.pos_of_ne_zero hu0
    have hne : (u.1.length : k) ≠ 0 :=
      nat_cast_ne_zero_of_lt hpos (lt_trans u.2 hlp)
    have hcu := congrArg (fun a => a.coeff u) hdyn_eq
    rw [TruncAlg.coeff_sum, TruncAlg.coeff_sum] at hcu
    rw [Finset.sum_eq_single u] at hcu
    · simp only [TruncAlg.coeff_smul] at hcu
      change ((u.1.length : k) * B.coeff u) * (if u.1 = u.1 then 1 else 0) = _ at hcu
      simp only [↓reduceIte, mul_one] at hcu
      rw [TruncAlg.coeff_sum]
      have h1 : B.coeff u = ((u.1.length : k)⁻¹) * ∑ w : TruncWord l,
          B.coeff w * (lieBracketWord w.1).coeff u := by
        rw [← hcu, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [TruncAlg.coeff_smul]
      by_cases hlen : u.1.length = w.1.length
      · rw [hlen, mul_assoc]
      · rw [lieBracketWord_coeff_eq_zero_of_ne w.1 u hlen, mul_zero, mul_zero, mul_zero]
    · intro w _ hwu
      rw [TruncAlg.coeff_smul]
      have hne' : u.1 ≠ w.1 := fun h => hwu (Subtype.ext h.symm)
      simp [TruncAlg.word, hne']
    · intro hm; exact absurd (Finset.mem_univ u) hm

private lemma bchElem_coeff_singleton {k : Type} [Field k] {l : ℕ} (hl2 : 2 ≤ l) (c : Bool) :
    (bchElem k l).coeff ⟨[c], by simp; omega⟩ = 1 := by
  have hl1 : 0 < l := by omega
  let X : TruncAlg k l := TruncAlg.word [false]
  let Y : TruncAlg k l := TruncAlg.word [true]
  let G := expAlg k l X * expAlg k l Y
  have hexp_nil : ∀ d : Bool,
      (expAlg k l (TruncAlg.word (k := k) (l := l) [d])).coeff ⟨[], hl1⟩ = 1 := by
    intro d
    rw [expAlg_eq_sum, TruncAlg.coeff_sum, Finset.sum_eq_single 0]
    · rw [TruncAlg.coeff_smul, pow_zero, TruncAlg.coeff_one]; simp
    · intro m _ hm0
      rw [TruncAlg.coeff_smul,
        TruncAlg.pow_coeff_eq_zero_of_lt hl1 (by simp [TruncAlg.word]) m ⟨[], hl1⟩
          (Nat.pos_of_ne_zero hm0), mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr hl1) h0
  have hexp_one : ∀ d : Bool,
      (expAlg k l (TruncAlg.word (k := k) (l := l) [d])).coeff ⟨[c], by simp; omega⟩ =
        if c = d then 1 else 0 := by
    intro d
    rw [expAlg_eq_sum, TruncAlg.coeff_sum, Finset.sum_eq_single 1]
    · rw [TruncAlg.coeff_smul, pow_one]; simp [TruncAlg.word]
    · intro m _ hm1
      by_cases hm0 : m = 0
      · subst hm0
        rw [TruncAlg.coeff_smul, pow_zero, TruncAlg.coeff_one]; simp
      · rw [TruncAlg.coeff_smul,
          TruncAlg.pow_coeff_eq_zero_of_lt hl1 (by simp [TruncAlg.word]) m _ (by simp; omega),
          mul_zero]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  have hGnil : (G - 1).coeff ⟨[], hl1⟩ = 0 := by
    rw [TruncAlg.coeff_sub, TruncAlg.coeff_one]
    have hG0 : G.coeff ⟨[], hl1⟩ = 1 := by
      rw [TruncAlg.coeff_mul_nil, hexp_nil false, hexp_nil true, mul_one]
    rw [hG0]; simp
  have hGone : (G - 1).coeff ⟨[c], by simp; omega⟩ = 1 := by
    rw [TruncAlg.coeff_sub, TruncAlg.coeff_one]
    simp only [List.cons_ne_self, ↓reduceIte, sub_zero]
    rw [TruncAlg.coeff_mul, show ([c] : List Bool).length + 1 = 2 from rfl,
      Finset.sum_range_succ, Finset.sum_range_one]
    have htake0 : (⟨([c] : List Bool).take 0, by simp; omega⟩ : TruncWord l) = ⟨[], hl1⟩ :=
      Subtype.ext rfl
    have hdrop0 : (⟨([c] : List Bool).drop 0, by simp; omega⟩ : TruncWord l) =
        ⟨[c], by simp; omega⟩ := Subtype.ext rfl
    have htake1 : (⟨([c] : List Bool).take 1, by simp; omega⟩ : TruncWord l) =
        ⟨[c], by simp; omega⟩ := Subtype.ext rfl
    have hdrop1 : (⟨([c] : List Bool).drop 1, by simp; omega⟩ : TruncWord l) = ⟨[], hl1⟩ :=
      Subtype.ext rfl
    change (expAlg k l X).coeff ⟨([c] : List Bool).take 0, _⟩ *
        (expAlg k l Y).coeff ⟨([c] : List Bool).drop 0, _⟩ +
      (expAlg k l X).coeff ⟨([c] : List Bool).take 1, _⟩ *
        (expAlg k l Y).coeff ⟨([c] : List Bool).drop 1, _⟩ = 1
    rw [htake0, hdrop0, htake1, hdrop1, hexp_nil false, hexp_nil true, hexp_one false,
      hexp_one true]
    cases c <;> simp
  rw [bchElem, logAlg_eq_sum, TruncAlg.coeff_sum, Finset.sum_eq_single 0]
  · rw [TruncAlg.coeff_smul, pow_one]; simp [G, X, Y, hGone]
  · intro m _ hm0
    rw [TruncAlg.coeff_smul,
      TruncAlg.pow_coeff_eq_zero_of_lt hl1 hGnil (m + 1) _ (by simp; omega), mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-! #### Evaluating BCH in `L` and `Module.End k L` -/

private def evalBracketWord {L : Type} [LieRing L]
    (Y₁ Y₂ : L) : List Bool → L
  | [] => 0
  | [c] => if c then Y₂ else Y₁
  | c :: c' :: cs => ⁅if c then Y₂ else Y₁, evalBracketWord Y₁ Y₂ (c' :: cs)⁆

private noncomputable def bch (k : Type) {L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (l : ℕ) (Y₁ Y₂ : L) : L :=
  ∑ w : TruncWord l,
    (((w.1.length : k)⁻¹) * (bchElem k l).coeff w) • evalBracketWord Y₁ Y₂ w.1

private noncomputable def evalEnd {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {l : ℕ} (hl : LieModule.lowerCentralSeries k L L l = ⊥) (Y₁ Y₂ : L) :
    TruncAlg k l →ₐ[k] Module.End k L where
  toFun a :=
    ∑ w : TruncWord l,
      a.coeff w • (w.1.map (fun c => LieAlgebra.ad k L (if c then Y₂ else Y₁))).prod
  map_one' := by
    by_cases hl1 : 0 < l
    · rw [Finset.sum_eq_single ⟨[], hl1⟩]
      · rw [TruncAlg.coeff_one]; simp
      · intro w _ hw
        have hne : w.1 ≠ [] := fun h => hw (Subtype.ext h)
        rw [TruncAlg.coeff_one]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hl0 : l = 0 := Nat.eq_zero_of_not_pos hl1
      subst hl0
      rw [LieModule.lowerCentralSeries_zero] at hl
      ext x
      have hx : x = 0 := (LieSubmodule.mem_bot x).mp (hl ▸ LieSubmodule.mem_top x)
      simp [hx]
  map_mul' a b := by
    let F : List Bool → Module.End k L := fun w =>
      (w.map (fun c => LieAlgebra.ad k L (if c then Y₂ else Y₁))).prod
    have hF_zero : ∀ w : List Bool, l ≤ w.length → F w = 0 := by
      intro w hw
      have h0 := ad_list_prod_eq_zero hl (xs := w.map (fun c => if c then Y₂ else Y₁)) (by simpa)
      have hmap :
          (w.map (fun c => if c then Y₂ else Y₁)).map (LieAlgebra.ad k L) =
            w.map (fun c => LieAlgebra.ad k L (if c then Y₂ else Y₁)) := by
        rw [List.map_map]; rfl
      rw [hmap] at h0
      exact h0
    have hsingle : ∀ x : List Bool,
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) x).coeff w • F w.1) = F x := by
      intro x
      by_cases hx : x.length < l
      · rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp [TruncAlg.word]
        · intro w _ hwx
          have hne : w.1 ≠ x := fun h => hwx (Subtype.ext h)
          simp [TruncAlg.word, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hF_zero x (by omega)]
        refine Finset.sum_eq_zero fun w _ => ?_
        have hne : w.1 ≠ x := fun h => hx (h ▸ w.2)
        simp [TruncAlg.word, hne]
    have hword : ∀ u v : List Bool,
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) u * TruncAlg.word v).coeff w • F w.1) =
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) u).coeff w • F w.1) *
        (∑ w : TruncWord l, (TruncAlg.word (k := k) (l := l) v).coeff w • F w.1) := by
      intro u v
      rw [TruncAlg.word_mul_word, hsingle, hsingle, hsingle]
      simp [F]
    have hlin : ∀ x : TruncAlg k l,
        (∑ w : TruncWord l, x.coeff w • F w.1) =
          ∑ w : TruncWord l, x.coeff w •
            (∑ u : TruncWord l, (TruncAlg.word (k := k) (l := l) w.1).coeff u • F u.1) :=
      fun x => Finset.sum_congr rfl fun w _ => by rw [hsingle w.1]
    change (∑ w : TruncWord l, (a * b).coeff w • F w.1) =
      (∑ u : TruncWord l, a.coeff u • F u.1) * (∑ v : TruncWord l, b.coeff v • F v.1)
    conv_lhs => rw [TruncAlg.eq_sum_word a, TruncAlg.eq_sum_word b]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      TruncAlg.coeff_sum, TruncAlg.coeff_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hmulF : F u.1 * F v.1 = ∑ w : TruncWord l,
        (TruncAlg.word (k := k) (l := l) u.1 * TruncAlg.word v.1).coeff w • F w.1 := by
      rw [hword u.1 v.1, hsingle u.1, hsingle v.1]
    rw [hmulF, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => by rw [smul_smul, smul_smul, mul_assoc]
  map_zero' := by
    refine Finset.sum_eq_zero fun w _ => by rw [TruncAlg.coeff_zero, zero_smul]
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => add_smul _ _ _
  commutes' c := by
    by_cases hl1 : 0 < l
    · rw [Finset.sum_eq_single ⟨[], hl1⟩]
      · rw [TruncAlg.coeff_algebraMap]; simp [Algebra.algebraMap_eq_smul_one]
      · intro w _ hw
        have hne : w.1 ≠ [] := fun h => hw (Subtype.ext h)
        rw [TruncAlg.coeff_algebraMap]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hl0 : l = 0 := Nat.eq_zero_of_not_pos hl1
      subst hl0
      rw [LieModule.lowerCentralSeries_zero] at hl
      ext x
      have hx : x = 0 := (LieSubmodule.mem_bot x).mp (hl ▸ LieSubmodule.mem_top x)
      simp [hx]

private lemma evalEnd_word {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {l : ℕ} (hl : LieModule.lowerCentralSeries k L L l = ⊥) (Y₁ Y₂ : L) (w : List Bool) :
    evalEnd hl Y₁ Y₂ (TruncAlg.word w) =
      (w.map (fun c => LieAlgebra.ad k L (if c then Y₂ else Y₁))).prod := by
  change ∑ u : TruncWord l, (TruncAlg.word (k := k) (l := l) w).coeff u • _ = _
  by_cases hw : w.length < l
  · rw [Finset.sum_eq_single ⟨w, hw⟩]
    · simp [TruncAlg.word]
    · intro u _ huw
      have hne : u.1 ≠ w := fun h => huw (Subtype.ext h)
      simp [TruncAlg.word, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h0 :=
      ad_list_prod_eq_zero hl (xs := w.map (fun c => if c then Y₂ else Y₁)) (by simp; omega)
    have hmap :
        (w.map (fun c => if c then Y₂ else Y₁)).map (LieAlgebra.ad k L) =
          w.map (fun c => LieAlgebra.ad k L (if c then Y₂ else Y₁)) := by
      rw [List.map_map]; rfl
    rw [hmap] at h0
    rw [h0]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hne : u.1 ≠ w := fun h => hw (h ▸ u.2)
    simp [TruncAlg.word, hne]

private lemma evalEnd_lieBracketWord {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {l : ℕ} (hl : LieModule.lowerCentralSeries k L L l = ⊥) (Y₁ Y₂ : L) (w : List Bool) :
    evalEnd hl Y₁ Y₂ (lieBracketWord w) = LieAlgebra.ad k L (evalBracketWord Y₁ Y₂ w) := by
  induction w with
  | nil => simp [lieBracketWord, evalBracketWord]
  | cons c cs ih =>
    cases cs with
    | nil =>
      rw [lieBracketWord, evalBracketWord, evalEnd_word]
      simp
    | cons c' cs' =>
      rw [lieBracketWord, evalBracketWord, map_sub, map_mul, map_mul, evalEnd_word, ih,
        ad_bracket_eq_commutator]
      simp

private lemma expAd_bch {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {p l : ℕ} [CharP k p] (hl1 : 1 ≤ l) (hlp : l < p)
    (hl : LieModule.lowerCentralSeries k L L l = ⊥) (Y₁ Y₂ : L) :
    expAd (k := k) l (bch k l Y₁ Y₂) = expAd (k := k) l Y₁ * expAd (k := k) l Y₂ := by
  have hl0 : 0 < l := by omega
  have had : LieAlgebra.ad k L (bch k l Y₁ Y₂) = evalEnd hl Y₁ Y₂ (bchElem k l) := by
    rw [bch, map_sum]
    conv_rhs => rw [bchElem_eq_sum_lieBracket hl1 hlp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, map_smul, evalEnd_lieBracketWord]
  have hG_sub_nil :
      (expAlg k l (TruncAlg.word (k := k) (l := l) [false]) *
        expAlg k l (TruncAlg.word [true]) - 1).coeff ⟨[], hl0⟩ = 0 := by
    have hnil_exp : ∀ c : Bool,
        (expAlg k l (TruncAlg.word (k := k) (l := l) [c])).coeff ⟨[], hl0⟩ = 1 := by
      intro c
      rw [expAlg_eq_sum, TruncAlg.coeff_sum, Finset.sum_eq_single 0]
      · rw [TruncAlg.coeff_smul, pow_zero, TruncAlg.coeff_one]; simp
      · intro m _ hm0
        rw [TruncAlg.coeff_smul,
          TruncAlg.pow_coeff_eq_zero_of_lt hl0 (by simp [TruncAlg.word]) m ⟨[], hl0⟩
            (Nat.pos_of_ne_zero hm0), mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr hl0) h0
    rw [TruncAlg.coeff_sub, TruncAlg.coeff_one]
    have hG0 :
        (expAlg k l (TruncAlg.word (k := k) (l := l) [false]) *
          expAlg k l (TruncAlg.word [true])).coeff ⟨[], hl0⟩ = 1 := by
      rw [TruncAlg.coeff_mul_nil, hnil_exp false, hnil_exp true, mul_one]
    rw [hG0]; simp
  have hexpB : expAlg k l (bchElem k l) =
      expAlg k l (TruncAlg.word [false]) * expAlg k l (TruncAlg.word [true]) := by
    have h := expAlg_logAlg k hl1 hlp (TruncAlg.pow_eq_zero_of_coeff_nil hl0 hG_sub_nil)
    simpa [bchElem] using h
  rw [expAd_eq_expAlg (k := k), had]
  have hmap : ∀ z : TruncAlg k l,
      expAlg k l (evalEnd hl Y₁ Y₂ z) = evalEnd hl Y₁ Y₂ (expAlg k l z) := fun z => by
    simp only [expAlg, Polynomial.aeval_algHom_apply]
  rw [hmap, hexpB, map_mul, ← hmap, ← hmap, evalEnd_word, evalEnd_word]
  simp [expAd_eq_expAlg (k := k)]

private lemma coadjointAction_bch {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {p l : ℕ} [CharP k p] (hl1 : 1 ≤ l) (hlp : l < p)
    (hl : LieModule.lowerCentralSeries k L L l = ⊥) (Y₁ Y₂ : L) (f : Module.Dual k L) :
    coadjointAction l (bch k l Y₁ Y₂) f = coadjointAction l Y₁ (coadjointAction l Y₂ f) := by
  have hneg : expAd (k := k) l (-bch k l Y₁ Y₂) =
      expAd (k := k) l (-Y₂) * expAd (k := k) l (-Y₁) := by
    have h2 := expAd_mul_expAd_neg hl1 hlp hl Y₁
    have h3 := expAd_mul_expAd_neg hl1 hlp hl Y₂
    have h4 := expAd_bch hl1 hlp hl Y₁ Y₂
    have h5 : expAd (k := k) l (-bch k l Y₁ Y₂) * expAd (k := k) l (bch k l Y₁ Y₂) = 1 := by
      have := expAd_mul_expAd_neg hl1 hlp hl (-bch k l Y₁ Y₂)
      simpa using this
    calc
      expAd (k := k) l (-bch k l Y₁ Y₂)
          = expAd (k := k) l (-bch k l Y₁ Y₂) *
              (expAd (k := k) l Y₁ * (expAd (k := k) l Y₂ * expAd (k := k) l (-Y₂)) *
                expAd (k := k) l (-Y₁)) := by
            rw [h3, mul_one, h2, mul_one]
      _ = (expAd (k := k) l (-bch k l Y₁ Y₂) * (expAd (k := k) l Y₁ * expAd (k := k) l Y₂)) *
            (expAd (k := k) l (-Y₂) * expAd (k := k) l (-Y₁)) := by
            simp only [mul_assoc]
      _ = expAd (k := k) l (-Y₂) * expAd (k := k) l (-Y₁) := by
            rw [← h4, h5, one_mul]
  ext W
  simp only [coadjointAction, LinearMap.comp_apply, hneg, Module.End.mul_apply]

private lemma evalBracketWord_mem_subalgebra {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (M : LieSubalgebra k L) {Y₁ Y₂ : L} (h₁ : Y₁ ∈ M) (h₂ : Y₂ ∈ M) (w : List Bool) :
    evalBracketWord Y₁ Y₂ w ∈ M := by
  induction w with
  | nil => exact M.zero_mem
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [evalBracketWord]
      cases c <;> assumption
    | cons c' cs' =>
      simp only [evalBracketWord]
      exact M.lie_mem (by cases c <;> assumption) ih

private lemma bch_mem_subalgebra {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (M : LieSubalgebra k L) (l : ℕ) {Y₁ Y₂ : L} (h₁ : Y₁ ∈ M) (h₂ : Y₂ ∈ M) :
    bch k l Y₁ Y₂ ∈ M := by
  rw [bch]
  exact Submodule.sum_mem M.toSubmodule fun w _ =>
    M.smul_mem _ (evalBracketWord_mem_subalgebra M h₁ h₂ w.1)

private lemma bch_sub_add_mem_lcs_one {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {l : ℕ} (hl2 : 2 ≤ l) (Y₁ Y₂ : L) :
    bch k l Y₁ Y₂ - (Y₁ + Y₂) ∈ LieModule.lowerCentralSeries k L L 1 := by
  let wF : TruncWord l := ⟨[false], by simp; omega⟩
  let wT : TruncWord l := ⟨[true], by simp; omega⟩
  have hFT : wF ≠ wT := fun h => by
    have := congrArg Subtype.val h; simp [wF, wT] at this
  have hsplit :
      bch k l Y₁ Y₂ =
        (Y₁ + Y₂) +
          ∑ w ∈ (Finset.univ.erase wF).erase wT,
            (((w.1.length : k)⁻¹) * (bchElem k l).coeff w) • evalBracketWord Y₁ Y₂ w.1 := by
    rw [bch, ← Finset.add_sum_erase _ _ (Finset.mem_univ wF),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hFT.symm, Finset.mem_univ wT⟩)]
    have hF :
        (((wF.1.length : k)⁻¹) * (bchElem k l).coeff wF) • evalBracketWord Y₁ Y₂ wF.1 = Y₁ := by
      simp [wF, evalBracketWord, bchElem_coeff_singleton hl2 false]
    have hT :
        (((wT.1.length : k)⁻¹) * (bchElem k l).coeff wT) • evalBracketWord Y₁ Y₂ wT.1 = Y₂ := by
      simp [wT, evalBracketWord, bchElem_coeff_singleton hl2 true]
    rw [hF, hT, add_assoc]
  rw [hsplit, add_sub_cancel_left]
  refine Submodule.sum_mem (LieModule.lowerCentralSeries k L L 1).toSubmodule fun w hw => ?_
  have hneT : w ≠ wT := (Finset.mem_erase.mp hw).1
  have hneF : w ≠ wF := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
  refine Submodule.smul_mem (LieModule.lowerCentralSeries k L L 1).toSubmodule _ ?_
  cases h : w.1 with
  | nil => exact Submodule.zero_mem _
  | cons c cs =>
    cases cs with
    | nil =>
      exfalso
      cases c
      · exact hneF (Subtype.ext h)
      · exact hneT (Subtype.ext h)
    | cons c' cs' =>
      rw [evalBracketWord]
      exact ad_mem_lcs 0 _ (by simp [LieModule.lowerCentralSeries_zero])

/-! ### Section 5: Part B — Q1 Kirillov induction & Hausdorff closedness -/

private lemma expAd_of_central {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {l : ℕ} (hl1 : 1 ≤ l) {Z : L} (hZ : ∀ W : L, ⁅W, Z⁆ = 0) (Y : L) :
    expAd (k := k) l Y Z = Z := by
  simp only [expAd, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    cases m with
    | zero => exact absurd rfl hm0
    | succ m =>
      rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, hZ Y, map_zero, smul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr hl1) h0

private lemma expAd_of_bracket_central {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    {l : ℕ} (hl2 : 2 ≤ l) {Y Z : L} (hZ : ∀ W : L, ⁅W, Z⁆ = 0)
    {X : L} (hXY : ⁅X, Y⁆ = Z) :
    expAd (k := k) l X Y = Y + Z := by
  simp only [expAd, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  have hsplit : Finset.range l = insert 0 (insert 1 ((Finset.range l).erase 0 |>.erase 1)) := by
    ext m
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hrest :
      ∑ m ∈ ((Finset.range l).erase 0).erase 1,
        ((m.factorial : k)⁻¹) • ((LieAlgebra.ad k L X) ^ m) Y = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm1 : m ≠ 1 := (Finset.mem_erase.mp hm).1
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    have hm2 : 2 ≤ m := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm2
    rw [show r + 2 = r + 1 + 1 by omega, pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply,
      hXY, pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, hZ X, map_zero, smul_zero]
  rw [hrest, add_zero]
  simp [LieAlgebra.ad_apply, hXY]

private lemma expAd_subalgebra {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (M : LieSubalgebra k L) (l : ℕ) (Y : M) (W : M) :
    (expAd (k := k) l Y W : L) = expAd (k := k) l (Y : L) (W : L) := by
  have hpow : ∀ m : ℕ,
      (((LieAlgebra.ad k M Y) ^ m) W : L) = ((LieAlgebra.ad k L (Y : L)) ^ m) (W : L) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, pow_succ', Module.End.mul_apply,
        LieAlgebra.ad_apply]
      exact congrArg (fun z => ⁅(Y : L), z⁆) ih
  simp only [expAd, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun m _ => by rw [M.coe_smul, hpow m]

private lemma eval_bind₁ {k σ τ : Type} [CommSemiring k] (x : τ → k)
    (g : σ → MvPolynomial τ k) (P : MvPolynomial σ k) :
    MvPolynomial.eval x (MvPolynomial.bind₁ g P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (g i)) P :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id k) x g P

private lemma expAd_quotient {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (I : LieIdeal k L) (l : ℕ) (Y W : L) :
    LieSubmodule.Quotient.mk' I (expAd (k := k) l Y W) =
      expAd (k := k) l (LieSubmodule.Quotient.mk' I Y) (LieSubmodule.Quotient.mk' I W) := by
  have hpow : ∀ m : ℕ,
      LieSubmodule.Quotient.mk' I (((LieAlgebra.ad k L Y) ^ m) W) =
        ((LieAlgebra.ad k (L ⧸ I) (LieSubmodule.Quotient.mk' I Y)) ^ m)
          (LieSubmodule.Quotient.mk' I W) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, pow_succ', Module.End.mul_apply,
        LieAlgebra.ad_apply, ← ih]
      rfl
  simp only [expAd, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun m _ => by rw [hpow m]

private lemma coadjointOrbit_zariski_case1 {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] {l d : ℕ} (hl1 : 1 ≤ l)
    (hl : LieModule.lowerCentralSeries k L L l = ⊥)
    (hd : Module.finrank k L = d + 1)
    (b : Module.Basis (Fin (d + 1)) k L) (f : Module.Dual k L)
    (Z : L) (hZne : Z ≠ 0) (hZcent : ∀ W : L, ⁅W, Z⁆ = 0) (hfZ : f Z = 0)
    (ih : ∀ (Q : Type) [LieRing Q] [LieAlgebra k Q] [FiniteDimensional k Q],
      LieModule.lowerCentralSeries k Q Q l = ⊥ →
      Module.finrank k Q = d →
      ∀ (bQ : Module.Basis (Fin d) k Q) (fQ : Module.Dual k Q),
        ∃ S : Finset (MvPolynomial (Fin d) k),
          ∀ gQ : Module.Dual k Q,
            gQ ∈ coadjointOrbit l fQ ↔
              ∀ P ∈ S, MvPolynomial.eval (fun j => gQ (bQ j)) P = 0) :
    ∃ S : Finset (MvPolynomial (Fin (d + 1)) k),
      ∀ g : Module.Dual k L,
        g ∈ coadjointOrbit l f ↔
          ∀ P ∈ S, MvPolynomial.eval (fun i => g (b i)) P = 0 := by
  classical
  let I : LieIdeal k L :=
    { toSubmodule := Submodule.span k {Z}
      lie_mem := fun {x y} hy => by
        change y ∈ Submodule.span k {Z} at hy
        change ⁅x, y⁆ ∈ Submodule.span k {Z}
        rw [Submodule.mem_span_singleton] at hy
        rcases hy with ⟨c, rfl⟩
        rw [lie_smul, hZcent x, smul_zero]
        exact Submodule.zero_mem _ }
  let Q := L ⧸ I
  let π := LieSubmodule.Quotient.mk' I
  have hdimI : Module.finrank k I.toSubmodule = 1 := finrank_span_singleton hZne
  have hdimQ : Module.finrank k Q = d := by
    have h := Submodule.finrank_quotient_add_finrank I.toSubmodule
    change Module.finrank k Q + Module.finrank k I.toSubmodule = Module.finrank k L at h
    omega
  let bQ : Module.Basis (Fin d) k Q := (Module.finBasis k Q).reindex (finCongr hdimQ)
  have hker_f : I.toSubmodule ≤ LinearMap.ker f := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact hfZ
  let fQ : Module.Dual k Q := Submodule.liftQ I.toSubmodule f hker_f
  have hfQ_mk : ∀ W : L, fQ (π W) = f W := fun _ => rfl
  obtain ⟨SQ, hSQ⟩ := ih Q (lcs_quotient_eq_bot I hl) hdimQ bQ fQ
  have hs_ex : ∀ j : Fin d, ∃ W : L, π W = bQ j := fun j =>
    LieSubmodule.Quotient.surjective_mk' I (bQ j)
  let s : Fin d → L := fun j => Classical.choose (hs_ex j)
  have hs : ∀ j : Fin d, π (s j) = bQ j := fun j => Classical.choose_spec (hs_ex j)
  let subst : Fin d → MvPolynomial (Fin (d + 1)) k := fun j =>
    ∑ i : Fin (d + 1), MvPolynomial.C (b.repr (s j) i) * MvPolynomial.X i
  let PZ : MvPolynomial (Fin (d + 1)) k :=
    ∑ i : Fin (d + 1), MvPolynomial.C (b.repr Z i) * MvPolynomial.X i
  have heval_lin : ∀ (g : Module.Dual k L) (W : L),
      MvPolynomial.eval (fun i => g (b i))
        (∑ i : Fin (d + 1), MvPolynomial.C (b.repr W i) * MvPolynomial.X i) = g W := by
    intro g W
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hW : ∑ i : Fin (d + 1), b.repr W i • b i = W := b.sum_repr W
    conv_rhs => rw [← hW, map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  let S : Finset (MvPolynomial (Fin (d + 1)) k) :=
    insert PZ (SQ.image (MvPolynomial.bind₁ subst))
  refine ⟨S, fun g => ?_⟩
  constructor
  · rintro ⟨Y, rfl⟩
    intro P hP
    rw [Finset.mem_insert, Finset.mem_image] at hP
    rcases hP with rfl | ⟨PQ, hPQ, rfl⟩
    · rw [heval_lin]
      simp only [coadjointAction, LinearMap.comp_apply, expAd_of_central hl1 hZcent (-Y), hfZ]
    · rw [eval_bind₁]
      let gQ : Module.Dual k Q := coadjointAction l (π Y) fQ
      have hgQ_eq : ∀ j : Fin d,
          MvPolynomial.eval (fun i => coadjointAction l Y f (b i)) (subst j) = gQ (bQ j) := by
        intro j
        rw [heval_lin, ← hs j]
        simp only [gQ, coadjointAction, LinearMap.comp_apply, ← map_neg]
        change f (expAd (k := k) l (-Y) (s j)) =
          fQ (expAd (k := k) l (LieSubmodule.Quotient.mk' I (-Y))
            (LieSubmodule.Quotient.mk' I (s j)))
        rw [← expAd_quotient, hfQ_mk]
      have hfun :
          (fun j => MvPolynomial.eval (fun i => coadjointAction l Y f (b i)) (subst j)) =
            (fun j => gQ (bQ j)) := funext hgQ_eq
      rw [hfun]
      exact (hSQ gQ).mp ⟨π Y, rfl⟩ PQ hPQ
  · intro hvan
    have hgZ : g Z = 0 := by
      have h0 := hvan PZ (Finset.mem_insert_self _ _)
      rwa [heval_lin] at h0
    have hker_g : I.toSubmodule ≤ LinearMap.ker g := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact hgZ
    let gQ : Module.Dual k Q := Submodule.liftQ I.toSubmodule g hker_g
    have hgQ_mk : ∀ W : L, gQ (π W) = g W := fun _ => rfl
    have hgQ_mem : gQ ∈ coadjointOrbit l fQ := by
      rw [hSQ gQ]
      intro PQ hPQ
      have h0 := hvan (MvPolynomial.bind₁ subst PQ)
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨PQ, hPQ, rfl⟩))
      rw [eval_bind₁] at h0
      have hfun : (fun j => MvPolynomial.eval (fun i => g (b i)) (subst j)) =
          (fun j => gQ (bQ j)) := by
        funext j
        rw [heval_lin, ← hs j, hgQ_mk]
      rw [hfun] at h0
      exact h0
    rcases hgQ_mem with ⟨q, hq⟩
    obtain ⟨Y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' I q
    refine ⟨Y, ?_⟩
    ext W
    rw [← hgQ_mk W, ← hq]
    simp only [coadjointAction, LinearMap.comp_apply, ← map_neg]
    change f (expAd (k := k) l (-Y) W) =
      fQ (expAd (k := k) l (LieSubmodule.Quotient.mk' I (-Y)) (LieSubmodule.Quotient.mk' I W))
    rw [← expAd_quotient, hfQ_mk]

private theorem coadjointOrbit_isZariskiClosed {k : Type} [Field k]
    {p l : ℕ} [CharP k p] (hl2 : 2 ≤ l) (hlp : l < p) :
    ∀ (d : ℕ) (L : Type) [LieRing L] [LieAlgebra k L] [FiniteDimensional k L],
      LieModule.lowerCentralSeries k L L l = ⊥ →
      Module.finrank k L = d →
      ∀ (b : Module.Basis (Fin d) k L) (f : Module.Dual k L),
        ∃ S : Finset (MvPolynomial (Fin d) k),
          ∀ g : Module.Dual k L,
            g ∈ coadjointOrbit l f ↔
              ∀ P ∈ S, MvPolynomial.eval (fun i => g (b i)) P = 0 := by
  classical
  have hl1 : 1 ≤ l := by omega
  intro d
  induction d with
  | zero =>
    intro L _ _ _ _ hd _ f
    have hsub : Subsingleton L := by
      have hbot : (⊤ : Submodule k L) = ⊥ := by
        rw [← Submodule.finrank_eq_zero]
        simpa using hd
      refine ⟨fun x y => ?_⟩
      have hx : x = 0 := (Submodule.mem_bot k).mp (hbot ▸ Submodule.mem_top)
      have hy : y = 0 := (Submodule.mem_bot k).mp (hbot ▸ Submodule.mem_top)
      rw [hx, hy]
    refine ⟨∅, fun g => ?_⟩
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
    refine ⟨0, ?_⟩
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  | succ d ih =>
    intro L _ _ _ hl hd b f
    have hneL : ∃ x : L, x ≠ 0 := ⟨b 0, b.ne_zero 0⟩
    obtain ⟨Z, hZne, hZcent⟩ := exists_nonzero_central hl hneL
    by_cases hfZ : f Z = 0
    · exact coadjointOrbit_zariski_case1 hl1 hl hd b f Z hZne hZcent hfZ ih
    · by_cases hd0 : d = 0
      · subst hd0
        have hcent_all : ∀ x y : L, ⁅x, y⁆ = 0 := by
          intro x y
          have hspan : Submodule.span k {Z} = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            rw [finrank_span_singleton hZne, hd]
          have hy : y ∈ Submodule.span k {Z} := hspan.symm ▸ Submodule.mem_top
          rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
          rw [lie_smul, hZcent x, smul_zero]
        refine ⟨{MvPolynomial.X 0 - MvPolynomial.C (f (b 0))}, fun g => ?_⟩
        simp only [Finset.mem_singleton, forall_eq, map_sub, MvPolynomial.eval_X,
          MvPolynomial.eval_C, sub_eq_zero]
        constructor
        · rintro ⟨Y, rfl⟩
          simp only [coadjointAction, LinearMap.comp_apply,
            expAd_of_central hl1 (fun W => hcent_all W (b 0)) (-Y)]
        · intro hgb
          refine ⟨0, ?_⟩
          ext W
          have hW : W = b.repr W 0 • b 0 := by
            have := b.sum_repr W
            simpa [Fin.sum_univ_one] using this.symm
          rw [hW, map_smul, map_smul, hgb]
          simp only [coadjointAction, LinearMap.comp_apply,
            expAd_of_central hl1 (fun U => hcent_all U (b 0)) (-0)]
      · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
        let IZ : LieIdeal k L :=
          { toSubmodule := Submodule.span k {Z}
            lie_mem := fun {x y} hy => by
              change y ∈ Submodule.span k {Z} at hy
              change ⁅x, y⁆ ∈ Submodule.span k {Z}
              rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
              rw [lie_smul, hZcent x, smul_zero]
              exact Submodule.zero_mem _ }
        let Q := L ⧸ IZ
        let π := LieSubmodule.Quotient.mk' IZ
        have hdimQ : Module.finrank k Q = d := by
          have h := Submodule.finrank_quotient_add_finrank IZ.toSubmodule
          change Module.finrank k Q + Module.finrank k IZ.toSubmodule = Module.finrank k L at h
          rw [finrank_span_singleton hZne] at h
          omega
        have hneQ : ∃ q : Q, q ≠ 0 := by
          have bQ := (Module.finBasis k Q).reindex (finCongr hdimQ)
          exact ⟨bQ ⟨0, hd_pos⟩, bQ.ne_zero ⟨0, hd_pos⟩⟩
        obtain ⟨qY, hqYne, hqYcent⟩ := exists_nonzero_central (lcs_quotient_eq_bot IZ hl) hneQ
        obtain ⟨Y, hπY⟩ := LieSubmodule.Quotient.surjective_mk' IZ qY
        have hY_not_mem : Y ∉ Submodule.span k {Z} := by
          intro hmem
          apply hqYne
          rw [← hπY]
          exact (LieSubmodule.Quotient.mk_eq_zero IZ).mpr hmem
        have hWY_mem : ∀ W : L, ⁅W, Y⁆ ∈ Submodule.span k {Z} := by
          intro W
          have h0 : π ⁅W, Y⁆ = 0 := by
            have hbr : π ⁅W, Y⁆ = ⁅π W, π Y⁆ := rfl
            rw [hbr, hπY, hqYcent (π W)]
          exact (LieSubmodule.Quotient.mk_eq_zero IZ).mp h0
        by_cases hYcent : ∀ W : L, ⁅W, Y⁆ = 0
        · let Z' : L := Y - (f Y * (f Z)⁻¹) • Z
          have hZ'ne : Z' ≠ 0 := by
            intro h0
            apply hY_not_mem
            have hYeq : Y = (f Y * (f Z)⁻¹) • Z := sub_eq_zero.mp h0
            rw [hYeq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          have hZ'cent : ∀ W : L, ⁅W, Z'⁆ = 0 := by
            intro W
            simp only [Z', lie_sub, lie_smul, hYcent W, hZcent W, smul_zero, sub_zero]
          have hfZ' : f Z' = 0 := by
            simp only [Z', map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hfZ,
              mul_one, sub_self]
          exact coadjointOrbit_zariski_case1 hl1 hl hd b f Z' hZ'ne hZ'cent hfZ' ih
        · push Not at hYcent
          rcases hYcent with ⟨X₀, hX₀Y⟩
          rcases Submodule.mem_span_singleton.mp (hWY_mem X₀) with ⟨α, hα⟩
          have hαne : α ≠ 0 := fun h0 => hX₀Y (by rw [← hα, h0, zero_smul])
          let X : L := α⁻¹ • X₀
          have hXY : ⁅X, Y⁆ = Z := by
            simp only [X, smul_lie, ← hα, smul_smul, inv_mul_cancel₀ hαne, one_smul]
          let φ : L →ₗ[k] k :=
            { toFun := fun W => (f Z)⁻¹ * f ⁅W, Y⁆
              map_add' := fun U W => by simp [add_lie, map_add, mul_add]
              map_smul' := fun r W => by simp [smul_lie, map_smul]; ring }
          have hφ_spec : ∀ W : L, ⁅W, Y⁆ = φ W • Z := by
            intro W
            rcases Submodule.mem_span_singleton.mp (hWY_mem W) with ⟨c, hc⟩
            have hφW : φ W = c := by
              change (f Z)⁻¹ * f ⁅W, Y⁆ = c
              rw [← hc, map_smul, smul_eq_mul, ← mul_assoc, mul_comm (f Z)⁻¹, mul_assoc,
                inv_mul_cancel₀ hfZ, mul_one]
            rw [hφW, hc]
          have hφX : φ X = 1 := by
            change (f Z)⁻¹ * f ⁅X, Y⁆ = 1
            rw [hXY, inv_mul_cancel₀ hfZ]
          let 𝔪I : LieIdeal k L :=
            { toSubmodule := LinearMap.ker φ
              lie_mem := fun {U W} _ => by
                change φ ⁅U, W⁆ = 0
                change (f Z)⁻¹ * f ⁅⁅U, W⁆, Y⁆ = 0
                have hbr : ⁅⁅U, W⁆, Y⁆ = 0 := by
                  rw [lie_lie, hφ_spec W, hφ_spec U, lie_smul, lie_smul, hZcent U, hZcent W,
                    smul_zero, smul_zero, sub_self]
                rw [hbr, map_zero, mul_zero] }
          let 𝔪 : LieSubalgebra k L := 𝔪I.toLieSubalgebra
          have hmem_m : ∀ W : L, W ∈ 𝔪 ↔ ⁅W, Y⁆ = 0 := by
            intro W
            change φ W = 0 ↔ ⁅W, Y⁆ = 0
            constructor
            · intro h0; rw [hφ_spec W, h0, zero_smul]
            · intro h0; change (f Z)⁻¹ * f ⁅W, Y⁆ = 0; rw [h0, map_zero, mul_zero]
          have hY_m : Y ∈ 𝔪 := (hmem_m Y).mpr (lie_self Y)
          have hlcs1_le_m : ∀ W ∈ LieModule.lowerCentralSeries k L L 1, W ∈ 𝔪 := by
            have hle : LieModule.lowerCentralSeries k L L 1 ≤ 𝔪I := by
              rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
              intro u _ v _
              exact (hmem_m ⁅u, v⁆).mpr (by
                rw [lie_lie, hφ_spec v, hφ_spec u, lie_smul, lie_smul, hZcent u, hZcent v,
                  smul_zero, smul_zero, sub_self])
            exact fun W hW => hle hW
          have hdim_m : Module.finrank k 𝔪 = d := by
            have hrn := LinearMap.finrank_range_add_finrank_ker φ
            have hrange : LinearMap.range φ = ⊤ := by
              rw [eq_top_iff]
              intro c _
              exact ⟨c • X, by rw [map_smul, hφX, smul_eq_mul, mul_one]⟩
            rw [hrange, finrank_top, Module.finrank_self, hd] at hrn
            change Module.finrank k (LinearMap.ker φ) = d
            omega
          let bM : Module.Basis (Fin d) k 𝔪 := (Module.finBasis k 𝔪).reindex (finCongr hdim_m)
          let fM : Module.Dual k 𝔪 := f.comp 𝔪.incl.toLinearMap
          obtain ⟨SM, hSM⟩ := ih 𝔪 (lcs_subalgebra_eq_bot 𝔪 hl) hdim_m bM fM
          have hact_tX_Y : ∀ (t : k) (h : Module.Dual k L),
              coadjointAction l (t • X) h Y = h Y - t * h Z := by
            intro t h
            simp only [coadjointAction, LinearMap.comp_apply]
            have hbr : ⁅-(t • X), Y⁆ = (-t) • Z := by
              rw [neg_lie, smul_lie, hXY, neg_smul]
            have hZ' : ∀ W : L, ⁅W, (-t) • Z⁆ = 0 := fun W => by
              rw [lie_smul, hZcent W, smul_zero]
            rw [expAd_of_bracket_central hl2 hZ' hbr, map_add, map_smul h (-t) Z, smul_eq_mul]
            ring
          have hact_M_Y : ∀ (M : L), M ∈ 𝔪 → coadjointAction l M f Y = f Y := by
            intro M hM
            simp only [coadjointAction, LinearMap.comp_apply]
            have hMY : ⁅-M, Y⁆ = 0 := by rw [neg_lie, (hmem_m M).mp hM, neg_zero]
            have hpow : ∀ m : ℕ, m ≠ 0 → ((LieAlgebra.ad k L (-M)) ^ m) Y = 0 := by
              intro m hm
              cases m with
              | zero => exact absurd rfl hm
              | succ m =>
                rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, hMY, map_zero]
            simp only [expAd, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
            rw [Finset.sum_eq_single 0]
            · simp
            · intro m _ hm0; rw [hpow m hm0, smul_zero]
            · intro h0; exact absurd (Finset.mem_range.mpr hl1) h0
          have hact_sY_m : ∀ (s : k) (h : Module.Dual k L) (W : L), W ∈ 𝔪 →
              coadjointAction l (s • Y) h W = h W := by
            intro s h W hW
            simp only [coadjointAction, LinearMap.comp_apply]
            have hYW : ⁅-(s • Y), W⁆ = 0 := by
              rw [neg_lie, smul_lie, ← lie_skew, (hmem_m W).mp hW, neg_zero, smul_zero, neg_zero]
            have hpow : ∀ m : ℕ, m ≠ 0 → ((LieAlgebra.ad k L (-(s • Y))) ^ m) W = 0 := by
              intro m hm
              cases m with
              | zero => exact absurd rfl hm
              | succ m =>
                rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, hYW, map_zero]
            simp only [expAd, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
            rw [Finset.sum_eq_single 0]
            · simp
            · intro m _ hm0; rw [hpow m hm0, smul_zero]
            · intro h0; exact absurd (Finset.mem_range.mpr hl1) h0
          have hact_sY_X : ∀ (s : k) (h : Module.Dual k L),
              coadjointAction l (s • Y) h X = h X + s * h Z := by
            intro s h
            simp only [coadjointAction, LinearMap.comp_apply]
            have hbr : ⁅-(s • Y), X⁆ = s • Z := by
              rw [neg_lie, smul_lie, ← lie_skew, hXY, smul_neg, neg_neg]
            have hZ' : ∀ W : L, ⁅W, s • Z⁆ = 0 := fun W => by
              rw [lie_smul, hZcent W, smul_zero]
            rw [expAd_of_bracket_central hl2 hZ' hbr, map_add, map_smul h s Z, smul_eq_mul]
          have hm_orbit_iff : ∀ h : Module.Dual k L,
              (∃ M : L, M ∈ 𝔪 ∧ h = coadjointAction l M f) ↔
                h.comp 𝔪.incl.toLinearMap ∈ coadjointOrbit l fM := by
            intro h
            constructor
            · rintro ⟨M, hM, rfl⟩
              refine ⟨⟨M, hM⟩, ?_⟩
              ext W
              simp only [coadjointAction, LinearMap.comp_apply, fM]
              change f (expAd (k := k) l (-⟨M, hM⟩ : 𝔪) W : L) = f (expAd (k := k) l (-M) (W : L))
              rw [expAd_subalgebra]
              rfl
            · rintro ⟨⟨M, hM⟩, hMeq⟩
              let h₀ : Module.Dual k L := coadjointAction l M f
              have hh₀_m : ∀ W : L, W ∈ 𝔪 → h₀ W = h W := by
                intro W hW
                have hW' := LinearMap.congr_fun hMeq ⟨W, hW⟩
                simp only [coadjointAction, LinearMap.comp_apply, fM] at hW'
                change f (expAd (k := k) l (-M) W) = h W
                have hsub : f (expAd (k := k) l (-⟨M, hM⟩ : 𝔪) ⟨W, hW⟩ : L) = h W := hW'
                rw [expAd_subalgebra] at hsub
                exact hsub
              have hh₀Z : h₀ Z = f Z := by
                simp only [h₀, coadjointAction, LinearMap.comp_apply,
                  expAd_of_central hl1 hZcent (-M)]
              let s : k := (h X - h₀ X) * (f Z)⁻¹
              refine ⟨bch k l (s • Y) M, bch_mem_subalgebra 𝔪 l (𝔪.smul_mem s hY_m) hM, ?_⟩
              rw [coadjointAction_bch hl1 hlp hl (s • Y) M f]
              ext W
              have hdecomp : W = φ W • X + (W - φ W • X) := by abel
              have hW_m : W - φ W • X ∈ 𝔪 := by
                change φ (W - φ W • X) = 0
                rw [map_sub, map_smul, hφX, smul_eq_mul, mul_one, sub_self]
              rw [hdecomp, map_add, map_add, map_smul h (φ W) X,
                map_smul (coadjointAction l (s • Y) h₀) (φ W) X]
              change φ W * h X + h (W - φ W • X) =
                φ W * coadjointAction l (s • Y) h₀ X + coadjointAction l (s • Y) h₀ (W - φ W • X)
              rw [hact_sY_X, hh₀Z, hact_sY_m s h₀ (W - φ W • X) hW_m, hh₀_m _ hW_m]
              simp only [s]
              rw [mul_assoc, inv_mul_cancel₀ hfZ, mul_one, add_sub_cancel]
          have hL_orbit_iff : ∀ g : Module.Dual k L,
              g ∈ coadjointOrbit l f ↔
                (coadjointAction l (-(((f Y - g Y) * (f Z)⁻¹) • X)) g).comp 𝔪.incl.toLinearMap ∈
                  coadjointOrbit l fM := by
            intro g
            let tg : k := (f Y - g Y) * (f Z)⁻¹
            constructor
            · rintro ⟨Y', rfl⟩
              let t₀ : k := φ Y'
              let M : L := bch k l (-(t₀ • X)) Y'
              have hM_m : M ∈ 𝔪 := by
                have hdiff := bch_sub_add_mem_lcs_one (k := k) hl2 (-(t₀ • X)) Y'
                have h1 : M - (-(t₀ • X) + Y') ∈ 𝔪 := hlcs1_le_m _ hdiff
                have h2 : -(t₀ • X) + Y' ∈ 𝔪 := by
                  change φ (-(t₀ • X) + Y') = 0
                  rw [map_add, map_neg, map_smul, hφX, smul_eq_mul, mul_one, neg_add_cancel]
                have hM_eq : M = (M - (-(t₀ • X) + Y')) + (-(t₀ • X) + Y') := by abel
                rw [hM_eq]
                exact 𝔪.add_mem h1 h2
              have hfac : coadjointAction l Y' f =
                  coadjointAction l (t₀ • X) (coadjointAction l M f) := by
                rw [show M = bch k l (-(t₀ • X)) Y' from rfl,
                  coadjointAction_bch hl1 hlp hl (-(t₀ • X)) Y' f]
                have hc :=
                  coadjointAction_neg_cancel hl1 hlp hl (-(t₀ • X)) (coadjointAction l Y' f)
                simpa using hc.symm
              have hgY : coadjointAction l Y' f Y = f Y - t₀ * f Z := by
                rw [hfac, hact_tX_Y, hact_M_Y M hM_m]
                simp only [coadjointAction, LinearMap.comp_apply, expAd_of_central hl1 hZcent (-M)]
              have htg : (f Y - coadjointAction l Y' f Y) * (f Z)⁻¹ = t₀ := by
                rw [hgY, sub_sub_cancel, mul_assoc, mul_inv_cancel₀ hfZ, mul_one]
              dsimp only
              rw [htg, hfac, coadjointAction_neg_cancel hl1 hlp hl (t₀ • X)]
              exact (hm_orbit_iff _).mp ⟨M, hM_m, rfl⟩
            · intro hmem
              obtain ⟨M, hM_m, hMeq⟩ := (hm_orbit_iff _).mpr hmem
              refine ⟨bch k l (tg • X) M, ?_⟩
              dsimp only
              rw [coadjointAction_bch hl1 hlp hl (tg • X) M f, ← hMeq]
              have h := coadjointAction_neg_cancel hl1 hlp hl (-(tg • X)) g
              simpa using h
          let linEval : L → MvPolynomial (Fin (d + 1)) k := fun W =>
            ∑ i : Fin (d + 1), MvPolynomial.C (b.repr W i) * MvPolynomial.X i
          have heval_lin : ∀ (g : Module.Dual k L) (W : L),
              MvPolynomial.eval (fun i => g (b i)) (linEval W) = g W := by
            intro g W
            simp only [linEval, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
            have hW : ∑ i : Fin (d + 1), b.repr W i • b i = W := b.sum_repr W
            conv_rhs => rw [← hW, map_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
          let tPoly : MvPolynomial (Fin (d + 1)) k :=
            MvPolynomial.C ((f Z)⁻¹) * (MvPolynomial.C (f Y) - linEval Y)
          have heval_tPoly : ∀ g : Module.Dual k L,
              MvPolynomial.eval (fun i => g (b i)) tPoly = (f Y - g Y) * (f Z)⁻¹ := by
            intro g
            simp only [tPoly, map_mul, map_sub, MvPolynomial.eval_C, heval_lin]
            ring
          let subst : Fin d → MvPolynomial (Fin (d + 1)) k := fun j =>
            ∑ m ∈ Finset.range l,
              MvPolynomial.C ((m.factorial : k)⁻¹) * tPoly ^ m *
                linEval (((LieAlgebra.ad k L X) ^ m) (bM j : L))
          have heval_subst : ∀ (g : Module.Dual k L) (j : Fin d),
              MvPolynomial.eval (fun i => g (b i)) (subst j) =
                ((coadjointAction l (-(((f Y - g Y) * (f Z)⁻¹) • X)) g).comp
                  𝔪.incl.toLinearMap) (bM j) := by
            intro g j
            simp only [subst, map_sum, map_mul, map_pow, MvPolynomial.eval_C, heval_tPoly,
              heval_lin]
            simp only [coadjointAction, LinearMap.comp_apply, neg_neg,
              expAd, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
              smul_eq_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [smul_pow, LinearMap.smul_apply, map_smul g, smul_eq_mul, mul_assoc]
            rfl
          refine ⟨SM.image (MvPolynomial.bind₁ subst), fun g => ?_⟩
          rw [hL_orbit_iff g, hSM]
          simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          refine forall₂_congr fun P _ => ?_
          rw [eval_bind₁]
          have hfun :
              (fun j => MvPolynomial.eval (fun i => g (b i)) (subst j)) =
                (fun j => ((coadjointAction l (-(((f Y - g Y) * (f Z)⁻¹) • X)) g).comp
                  𝔪.incl.toLinearMap) (bM j)) := funext (heval_subst g)
          rw [hfun]

private theorem coadjointOrbit_isClosed {k L : Type} [Field k] [TopologicalSpace k]
    [IsTopologicalRing k] [T2Space k] {p l d : ℕ} [CharP k p] (hlp : l < p)
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    (hl : LieModule.lowerCentralSeries k L L l = ⊥)
    (b : Module.Basis (Fin d) k L) (f : Module.Dual k L)
    (e : Module.Dual k L ≃ₗ[k] (Fin d → k)) :
    IsClosed (e '' coadjointOrbit l f) := by
  classical
  have hzar :
      ∃ S : Finset (MvPolynomial (Fin d) k),
        ∀ g : Module.Dual k L,
          g ∈ coadjointOrbit l f ↔
            ∀ P ∈ S, MvPolynomial.eval (fun i => g (b i)) P = 0 := by
    by_cases hl0 : l = 0
    · subst hl0
      rw [LieModule.lowerCentralSeries_zero] at hl
      have hsub : Subsingleton L := by
        refine ⟨fun x y => ?_⟩
        have hx : x = 0 := (LieSubmodule.mem_bot x).mp (hl ▸ LieSubmodule.mem_top x)
        have hy : y = 0 := (LieSubmodule.mem_bot y).mp (hl ▸ LieSubmodule.mem_top y)
        rw [hx, hy]
      refine ⟨∅, fun g => ?_⟩
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
      refine ⟨0, ?_⟩
      ext x
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    · by_cases hl1 : l = 1
      · subst hl1
        refine ⟨Finset.univ.image (fun i : Fin d =>
            MvPolynomial.X i - MvPolynomial.C (f (b i))), fun g => ?_⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
          forall_apply_eq_imp_iff, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
        constructor
        · rintro ⟨Y, rfl⟩ i
          simp [coadjointAction, expAd]
        · intro hgb
          refine ⟨0, ?_⟩
          ext W
          have hW : ∑ i : Fin d, b.repr W i • b i = W := b.sum_repr W
          rw [← hW, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, hgb i]
          simp [coadjointAction, expAd]
      · have hl2 : 2 ≤ l := by omega
        have hd : Module.finrank k L = d := by
          rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
        exact coadjointOrbit_isZariskiClosed hl2 hlp d L hl hd b f
  rcases hzar with ⟨S, hS⟩
  let coordPoly : Fin d → MvPolynomial (Fin d) k := fun i =>
    ∑ j : Fin d, MvPolynomial.C (e.symm (Pi.single j 1) (b i)) * MvPolynomial.X j
  have heval_coord : ∀ (x : Fin d → k) (i : Fin d),
      MvPolynomial.eval x (coordPoly i) = e.symm x (b i) := by
    intro x i
    simp only [coordPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hx : x = ∑ j : Fin d, x j • Pi.single j (1 : k) := vec_eq_sum_single x
    conv_rhs => rw [hx, map_sum]
    simp only [LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  let S' : Finset (MvPolynomial (Fin d) k) := S.image (MvPolynomial.bind₁ coordPoly)
  have hset :
      e '' coadjointOrbit l f =
        ⋂ Q ∈ (S' : Set (MvPolynomial (Fin d) k)),
          (fun x : Fin d → k => MvPolynomial.eval x Q) ⁻¹' {0} := by
    ext x
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_coe]
    constructor
    · rintro ⟨g, hg, rfl⟩ Q hQ
      rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
      rw [eval_bind₁]
      have hfun : (fun i => MvPolynomial.eval (e g) (coordPoly i)) = (fun i => g (b i)) := by
        funext i
        rw [heval_coord, e.symm_apply_apply]
      rw [hfun]
      exact (hS g).mp hg P hP
    · intro hvan
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      rw [hS (e.symm x)]
      intro P hP
      have h0 := hvan (MvPolynomial.bind₁ coordPoly P) (Finset.mem_image.mpr ⟨P, hP, rfl⟩)
      rw [eval_bind₁] at h0
      have hfun : (fun i => MvPolynomial.eval x (coordPoly i)) = (fun i => e.symm x (b i)) :=
        funext (heval_coord x)
      rw [hfun] at h0
      exact h0
  rw [hset]
  exact isClosed_biInter fun Q _ => isClosed_singleton.preimage (MvPolynomial.continuous_eval Q)

end OMA.P_mo_261893

theorem OMA.solution : type_of% @OMA.S_mo_261893.main := by
  intro k L _ _ _ _ p _ _ _ _ _ l hlp hnil d b f
  exact ⟨fun e => OMA.P_mo_261893.coadjointOrbit_isClosed hlp hnil b f e,
    OMA.P_mo_261893.stabCoordRing_smooth b f hnil⟩
