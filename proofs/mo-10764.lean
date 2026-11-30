import OMAStatements.S_mo_10764
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Polynomial.Roots

open scoped BigOperators Polynomial

namespace MO10764Disproof

open OMA.S_mo_10764

/-! ### Section 1: Graph K2 and fixCount lower bound -/

private def K2 : FinDigraph where
  numVertices := 2
  adj _ _ := True

private abbrev X2 : DiscreteDynSys := graphSystem K2

private lemma walk_ext {G : FinDigraph} {w₁ w₂ : AperiodicClosedWalk G}
    (hlen : w₁.len = w₂.len)
    (hvert : ∀ (i : ℕ) (hi₁ : i < w₁.len) (hi₂ : i < w₂.len),
      w₁.vertex ⟨i, hi₁⟩ = w₂.vertex ⟨i, hi₂⟩) : w₁ = w₂ := by
  cases w₁; cases w₂
  simp only at hlen
  subst hlen
  congr
  funext i
  exact hvert i.val i.isLt i.isLt

private lemma shift_iter_len {G : FinDigraph} (n : ℕ) (w : AperiodicClosedWalk G) :
    (AperiodicClosedWalk.shift^[n] w).len = w.len := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih

private lemma shift_iter_vertex {G : FinDigraph} (n : ℕ) (w : AperiodicClosedWalk G)
    (i : ℕ) (hi : i < (AperiodicClosedWalk.shift^[n] w).len) :
    (AperiodicClosedWalk.shift^[n] w).vertex ⟨i, hi⟩ =
      w.vertex ⟨(i + n) % w.len, Nat.mod_lt _ w.len_pos⟩ := by
  induction n generalizing w i with
  | zero =>
    have hi' : i < w.len := hi
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.mod_eq_of_lt hi']
  | succ n ih =>
    have h1 := ih w.shift i hi
    change (AperiodicClosedWalk.shift^[n] w.shift).vertex ⟨i, hi⟩ = _
    rw [h1]
    change w.vertex ⟨((i + n) % w.len + 1) % w.len, _⟩ =
      w.vertex ⟨(i + (n + 1)) % w.len, _⟩
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma exists_mul_modEq_one {a n : ℕ} (hcop : Nat.Coprime a n) :
    ∃ u : ℕ, a * u ≡ 1 [MOD n] := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop 0 1
  have hdvd : a ∣ k := Nat.dvd_of_mod_eq_zero hk1
  rcases hdvd with ⟨u, rfl⟩
  exact ⟨u, hk2⟩

private lemma nonconst_aperiodic {p : ℕ} (hp : p.Prime) (v : Fin p → Fin 2)
    (h0 : v ≠ fun _ => 0) (h1 : v ≠ fun _ => 1) :
    ∀ k : ℕ, 0 < k → k < p →
      ∃ i : Fin p, v ⟨(i.val + k) % p, Nat.mod_lt _ hp.pos⟩ ≠ v i := by
  intro k hk0 hkp
  by_contra h
  push Not at h
  have hmul : ∀ m : ℕ, v ⟨(m * k) % p, Nat.mod_lt _ hp.pos⟩ = v ⟨0, hp.pos⟩ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := h ⟨(m * k) % p, Nat.mod_lt _ hp.pos⟩
      have heq : ((m * k) % p + k) % p = ((m + 1) * k) % p := by
        rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]
      have hfin : (⟨((m * k) % p + k) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) =
          ⟨((m + 1) * k) % p, Nat.mod_lt _ hp.pos⟩ := Fin.ext heq
      rw [hfin] at hstep
      exact hstep.trans ih
  have hcop : Nat.Coprime k p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)
  have hall : ∀ i : Fin p, v i = v ⟨0, hp.pos⟩ := by
    intro i
    obtain ⟨t, ht⟩ := exists_mul_modEq_one hcop
    have hmod : (i.val * t * k) % p = i.val := by
      have h1' : (i.val * (k * t)) % p = i.val % p := by
        have hkt : k * t ≡ 1 [MOD p] := ht
        have := hkt.mul_left i.val
        simpa [Nat.ModEq] using this
      rw [Nat.mul_assoc, Nat.mul_comm t k, h1', Nat.mod_eq_of_lt i.isLt]
    have hfin : (⟨(i.val * t * k) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = i := Fin.ext hmod
    rw [← hfin]
    exact hmul (i.val * t)
  match hv0 : v ⟨0, hp.pos⟩ with
  | ⟨0, _⟩ =>
    apply h0
    funext i
    rw [hall i, hv0]
    rfl
  | ⟨1, _⟩ =>
    apply h1
    funext i
    rw [hall i, hv0]
    rfl

private def mkWalk {p : ℕ} (hp : p.Prime) (v : Fin p → Fin 2)
    (h0 : v ≠ fun _ => 0) (h1 : v ≠ fun _ => 1) : AperiodicClosedWalk K2 where
  len := p
  len_pos := hp.pos
  vertex := v
  isWalk _ := trivial
  aperiodic := nonconst_aperiodic hp v h0 h1

private lemma two_pow_sub_two_le_fixCount {p : ℕ} (hp : p.Prime)
    (hfin : (fixedSet X2 p).Finite) :
    2 ^ p - 2 ≤ fixCount X2 p := by
  let S : Finset (Fin p → Fin 2) :=
    Finset.univ \ ({(fun _ => (0 : Fin 2)), (fun _ => (1 : Fin 2))} : Finset (Fin p → Fin 2))
  have hne : (fun _ : Fin p => (0 : Fin 2)) ≠ (fun _ : Fin p => (1 : Fin 2)) := by
    intro heq
    have := congr_fun heq ⟨0, hp.pos⟩
    simp at this
  have hScard : S.card = 2 ^ p - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Finset.card_pair hne]
  let f : {v : Fin p → Fin 2 // v ∈ S} → AperiodicClosedWalk K2 := fun v =>
    mkWalk hp v.1
      (by intro h; exact (Finset.mem_sdiff.mp v.2).2 (by simp [h]))
      (by intro h; exact (Finset.mem_sdiff.mp v.2).2 (by simp [h]))
  have hfinj : Function.Injective f := by
    intro v₁ v₂ heq
    apply Subtype.ext
    have hveq : HEq (f v₁).vertex (f v₂).vertex := by rw [heq]
    exact eq_of_heq hveq
  have hfmem : Set.range f ⊆ fixedSet X2 p := by
    rintro _ ⟨v, rfl⟩
    change AperiodicClosedWalk.shift^[p] (f v) = f v
    apply walk_ext (shift_iter_len p (f v))
    intro i hi₁ hi₂
    rw [shift_iter_vertex]
    congr 1
    apply Fin.ext
    change (i + p) % p = i
    have hi2' : i < p := hi₂
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi2']
  have hcard1 : (Set.range f).ncard ≤ (fixedSet X2 p).ncard :=
    Set.ncard_le_ncard hfmem hfin
  have hcard2 : (Set.range f).ncard = S.card := by
    rw [Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [fixCount, ← hScard, ← hcard2]
  exact hcard1

/-! ### Section 2: Endomorphisms phi r and prime decomposition -/

private def phi (r : ℕ → ℕ) : DiscreteDynSys.Hom X2 X2 where
  toFun := fun (w : AperiodicClosedWalk K2) => AperiodicClosedWalk.shift^[r w.len] w
  comm := fun (w : AperiodicClosedWalk K2) => by
    change AperiodicClosedWalk.shift^[r w.shift.len] (AperiodicClosedWalk.shift w) =
      AperiodicClosedWalk.shift (AperiodicClosedWalk.shift^[r w.len] w)
    have hlen : w.shift.len = w.len := rfl
    rw [hlen, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

private lemma phi_zero : phi (fun _ => 0) = DiscreteDynSys.Hom.id X2 := rfl

private lemma phi_one : phi (fun _ => 1) = DiscreteDynSys.Hom.stepEnd X2 := by
  rfl

private lemma phi_comp (r s : ℕ → ℕ) :
    (phi r).comp (phi s) = phi (fun d => r d + s d) := by
  change DiscreteDynSys.Hom.mk _ _ = DiscreteDynSys.Hom.mk _ _
  congr 1
  funext (w : AperiodicClosedWalk K2)
  change AperiodicClosedWalk.shift^[r (AperiodicClosedWalk.shift^[s w.len] w).len]
      (AperiodicClosedWalk.shift^[s w.len] w) =
    AperiodicClosedWalk.shift^[r w.len + s w.len] w
  rw [shift_iter_len, Function.iterate_add_apply]

private lemma phi_eq_of_modEq {r s : ℕ → ℕ} (h : ∀ d : ℕ, 0 < d → r d ≡ s d [MOD d]) :
    phi r = phi s := by
  change DiscreteDynSys.Hom.mk _ _ = DiscreteDynSys.Hom.mk _ _
  congr 1
  funext (w : AperiodicClosedWalk K2)
  apply walk_ext
  · rw [shift_iter_len, shift_iter_len]
  · intro i hi₁ hi₂
    rw [shift_iter_vertex, shift_iter_vertex]
    congr 1
    apply Fin.ext
    have hmod := h w.len w.len_pos
    exact (Nat.ModEq.add_left i hmod)

private lemma phi_has_inv (r : ℕ → ℕ) :
    ∃ s : ℕ → ℕ, (phi r).comp (phi s) = DiscreteDynSys.Hom.id X2 ∧
      (phi s).comp (phi r) = DiscreteDynSys.Hom.id X2 := by
  let s : ℕ → ℕ := fun d => d - r d % d
  refine ⟨s, ?_, ?_⟩
  · rw [phi_comp, ← phi_zero]
    apply phi_eq_of_modEq
    intro d hd
    have hlt : r d % d < d := Nat.mod_lt _ hd
    change (r d + (d - r d % d)) % d = 0 % d
    rw [Nat.zero_mod, ← Nat.mod_add_mod, show r d % d + (d - r d % d) = d by omega, Nat.mod_self]
  · rw [phi_comp, ← phi_zero]
    apply phi_eq_of_modEq
    intro d hd
    have hlt : r d % d < d := Nat.mod_lt _ hd
    change ((d - r d % d) + r d) % d = 0 % d
    rw [Nat.add_comm, Nat.zero_mod, ← Nat.mod_add_mod,
      show r d % d + (d - r d % d) = d by omega, Nat.mod_self]

private lemma modEq_of_coprime_mul {a b m n : ℕ} (hcop : Nat.Coprime m n)
    (hm : a ≡ b [MOD m]) (hn : a ≡ b [MOD n]) : a ≡ b [MOD m * n] :=
  (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm, hn⟩

private lemma exists_prime_decomp (q : ℕ) (hq : q.Prime) :
    ∃ a b v : ℕ → ℕ,
      (phi a).comp (phi b) = DiscreteDynSys.Hom.stepEnd X2 ∧
      (∀ d : ℕ, 0 < d → q * v d ≡ a d [MOD d]) ∧
      (∀ p : ℕ, p.Prime → p ≠ q → ∃ c : ℕ → ℕ, ∀ d : ℕ, 0 < d → p * c d ≡ b d [MOD d]) := by
  let dq : ℕ → ℕ := fun d => q ^ (d.factorization q)
  let dc : ℕ → ℕ := fun d => d / q ^ (d.factorization q)
  have hmul : ∀ d, dq d * dc d = d := fun d => Nat.ordProj_mul_ordCompl_eq_self d q
  have hcop : ∀ d, 0 < d → Nat.Coprime (dq d) (dc d) := fun d hd =>
    (Nat.coprime_ordCompl hq hd.ne').pow_left _
  have ha_ex : ∀ d : ℕ, ∃ k : ℕ, 0 < d → k ≡ 0 [MOD dq d] ∧ k ≡ 1 [MOD dc d] := by
    intro d
    by_cases hd : 0 < d
    · obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder (hcop d hd) 0 1
      exact ⟨k, fun _ => ⟨hk1, hk2⟩⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  have hb_ex : ∀ d : ℕ, ∃ k : ℕ, 0 < d → k ≡ 1 [MOD dq d] ∧ k ≡ 0 [MOD dc d] := by
    intro d
    by_cases hd : 0 < d
    · obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder (hcop d hd) 1 0
      exact ⟨k, fun _ => ⟨hk1, hk2⟩⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose a ha using ha_ex
  choose b hb using hb_ex
  have hv_ex : ∀ d : ℕ, ∃ k : ℕ, 0 < d → q * k ≡ a d [MOD d] := by
    intro d
    by_cases hd : 0 < d
    · have hcop_q : Nat.Coprime q (dc d) := Nat.coprime_ordCompl hq hd.ne'
      obtain ⟨u, hu⟩ := exists_mul_modEq_one hcop_q
      obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder (hcop d hd) 0 u
      refine ⟨k, fun _ => ?_⟩
      have hmod : q * k ≡ a d [MOD dq d * dc d] := by
        apply modEq_of_coprime_mul (hcop d hd)
        · calc q * k ≡ q * 0 [MOD dq d] := hk1.mul_left q
            _ = 0 := mul_zero q
            _ ≡ a d [MOD dq d] := (ha d hd).1.symm
        · calc q * k ≡ q * u [MOD dc d] := hk2.mul_left q
            _ ≡ 1 [MOD dc d] := hu
            _ ≡ a d [MOD dc d] := (ha d hd).2.symm
      rwa [hmul d] at hmod
    · exact ⟨0, fun h => (hd h).elim⟩
  choose v hv using hv_ex
  refine ⟨a, b, v, ?_, hv, ?_⟩
  · rw [phi_comp, ← phi_one]
    apply phi_eq_of_modEq
    intro d hd
    have hmod : a d + b d ≡ 1 [MOD dq d * dc d] := by
      apply modEq_of_coprime_mul (hcop d hd)
      · calc a d + b d ≡ 0 + 1 [MOD dq d] := (ha d hd).1.add (hb d hd).1
          _ = 1 := zero_add 1
      · calc a d + b d ≡ 1 + 0 [MOD dc d] := (ha d hd).2.add (hb d hd).2
          _ = 1 := add_zero 1
    rwa [hmul d] at hmod
  · intro p hp hpq
    have hc_ex : ∀ d : ℕ, ∃ k : ℕ, 0 < d → p * k ≡ b d [MOD d] := by
      intro d
      by_cases hd : 0 < d
      · have hcop_p : Nat.Coprime p (dq d) :=
          ((Nat.coprime_primes hp hq).mpr hpq).pow_right _
        obtain ⟨w, hw⟩ := exists_mul_modEq_one hcop_p
        obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder (hcop d hd) w 0
        refine ⟨k, fun _ => ?_⟩
        have hmod : p * k ≡ b d [MOD dq d * dc d] := by
          apply modEq_of_coprime_mul (hcop d hd)
          · calc p * k ≡ p * w [MOD dq d] := hk1.mul_left p
              _ ≡ 1 [MOD dq d] := hw
              _ ≡ b d [MOD dq d] := (hb d hd).1.symm
          · calc p * k ≡ p * 0 [MOD dc d] := hk2.mul_left p
              _ = 0 := mul_zero p
              _ ≡ b d [MOD dc d] := (hb d hd).2.symm
        rwa [hmul d] at hmod
      · exact ⟨0, fun h => (hd h).elim⟩
    choose c hc using hc_ex
    exact ⟨c, hc⟩

/-! ### Section 3a and 3b: Matrix charpoly roots of powers and unipotent commutation -/

private def rootsSet (P : ℚ[X]) : Set ℂ :=
  {μ : ℂ | (P.map (algebraMap ℚ ℂ)).IsRoot μ}

private lemma mem_rootsSet_iff_mem_roots {P : ℚ[X]} (hP : P.Monic) (μ : ℂ) :
    μ ∈ rootsSet P ↔ μ ∈ (P.map (algebraMap ℚ ℂ)).roots := by
  have hne : P.map (algebraMap ℚ ℂ) ≠ 0 := (hP.map (algebraMap ℚ ℂ)).ne_zero
  simp [rootsSet, Polynomial.mem_roots hne]

private lemma eval_charpoly_eq_det {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (μ : ℂ) :
    A.charpoly.eval μ = (μ • (1 : Matrix (Fin m) (Fin m) ℂ) - A).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.charmatrix, Matrix.diagonal, Matrix.one_apply]
  split_ifs <;> simp

private lemma isRoot_charpoly_iff_det_sub_eq_zero {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (μ : ℂ) :
    A.charpoly.IsRoot μ ↔ (A - μ • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 := by
  rw [Polynomial.IsRoot, eval_charpoly_eq_det]
  have hneg : μ • (1 : Matrix (Fin m) (Fin m) ℂ) - A =
      -(A - μ • (1 : Matrix (Fin m) (Fin m) ℂ)) := by abel
  rw [hneg, Matrix.det_neg]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact absurd h1 (pow_ne_zero _ (by norm_num))
    · exact h2
  · intro h
    rw [h, mul_zero]

private lemma X_pow_sub_C_pow_eq_prod (p : ℕ) (hp : 0 < p) (ν : ℂ) :
    (Polynomial.X : ℂ[X]) ^ p - Polynomial.C (ν ^ p) =
      ∏ r ∈ Finset.range p,
        (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * r / p) * ν)) := by
  by_cases hν : ν = 0
  · subst hν
    simp [zero_pow hp.ne']
  · let ζ : ℕ → ℂ := fun r => Complex.exp (2 * Real.pi * Complex.I * r / p) * ν
    let f : ℂ[X] := Polynomial.X ^ p - Polynomial.C (ν ^ p)
    let g : ℂ[X] := ∏ r ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ r))
    have hmon_f : f.Monic := by
      have hdeg : (Polynomial.C (ν ^ p) : ℂ[X]).degree < ((Polynomial.X : ℂ[X]) ^ p).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hp)
      exact (Polynomial.monic_X_pow p).sub_of_left hdeg
    have hmon_g : g.Monic := Polynomial.monic_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C _)
    have hdeg_f : f.natDegree = p := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow p
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hp
    have hdeg_g : g.natDegree = p := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C _)]
      simp
    have hinj : Set.InjOn ζ (Finset.range p : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
      have hexp : Complex.exp (2 * Real.pi * Complex.I * r₁ / p) =
          Complex.exp (2 * Real.pi * Complex.I * r₂ / p) := mul_right_cancel₀ hν heq
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨k, hk⟩ := hexp
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hdiff : ((r₁ : ℂ) - (r₂ : ℂ)) / (p : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        have : 2 * Real.pi * Complex.I * ((r₁ : ℂ) - (r₂ : ℂ)) / (p : ℂ) =
            2 * Real.pi * Complex.I * (k : ℂ) := by
          have h1 : 2 * Real.pi * Complex.I * r₁ / p - 2 * Real.pi * Complex.I * r₂ / p =
              (k : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hk
          linear_combination h1
        linear_combination this
      have hdiff' : (r₁ : ℂ) - (r₂ : ℂ) = (k : ℂ) * (p : ℂ) := by
        have := congr_arg (· * (p : ℂ)) hdiff
        field_simp [hp0] at this
        linear_combination this
      have hint : (r₁ : ℤ) - (r₂ : ℤ) = k * (p : ℤ) := by
        exact_mod_cast hdiff'
      have hk0 : k = 0 := by
        by_contra hkn
        have h1 : (p : ℤ) ≤ |k * (p : ℤ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (p : ℤ) from Nat.cast_nonneg p)]
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hkn
          nlinarith
        have h2 : |(r₁ : ℤ) - (r₂ : ℤ)| < (p : ℤ) := by
          rw [abs_lt]; omega
        rw [hint] at h2
        omega
      subst hk0
      simp only [zero_mul] at hint
      omega
    have hdvd : g ∣ f := by
      have hcop : ∀ r ∈ Finset.range p, Polynomial.X - Polynomial.C (ζ r) ∣ f := by
        intro r _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, ζ, mul_pow, ← Complex.exp_nat_mul]
        have hexp : (p : ℂ) * (2 * Real.pi * Complex.I * r / p) =
            (r : ℂ) * (2 * Real.pi * Complex.I) := by
          have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
          field_simp [hp0]
        rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul, sub_self]
      have hpair : (Finset.range p : Set ℕ).Pairwise
          (fun r₁ r₂ => IsCoprime (Polynomial.X - Polynomial.C (ζ r₁))
            (Polynomial.X - Polynomial.C (ζ r₂))) := by
        intro r₁ hr₁ r₂ hr₂ hne
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h => hne (hinj hr₁ hr₂ h))))
      exact Finset.prod_dvd_of_coprime hpair hcop
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_g hmon_f hdvd (by rw [hdeg_f, hdeg_g])

private lemma finset_prod_range_eq_list_prod {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ r ∈ Finset.range n, f r = ((List.range n).map f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ih]

private lemma isRoot_charpoly_pow_iff {m : ℕ} (U : Matrix (Fin m) (Fin m) ℚ)
    {p : ℕ} (hp : 0 < p) (μ : ℂ) :
    μ ∈ rootsSet (U ^ p).charpoly ↔ ∃ ν : ℂ, ν ^ p = μ ∧ ν ∈ rootsSet U.charpoly := by
  let UC : Matrix (Fin m) (Fin m) ℂ := U.map (algebraMap ℚ ℂ)
  have hpow : (U ^ p).map (algebraMap ℚ ℂ) = UC ^ p := by
    change (RingHom.mapMatrix (algebraMap ℚ ℂ)) (U ^ p) =
      ((RingHom.mapMatrix (algebraMap ℚ ℂ)) U) ^ p
    exact map_pow _ U p
  have hcharU : U.charpoly.map (algebraMap ℚ ℂ) = UC.charpoly :=
    (Matrix.charpoly_map U (algebraMap ℚ ℂ)).symm
  have hcharUp : (U ^ p).charpoly.map (algebraMap ℚ ℂ) = (UC ^ p).charpoly := by
    rw [← hpow]
    exact (Matrix.charpoly_map (U ^ p) (algebraMap ℚ ℂ)).symm
  have hdet_eq : ∀ ν : ℂ,
      (UC ^ p - (ν ^ p) • (1 : Matrix (Fin m) (Fin m) ℂ)).det =
        ∏ r ∈ Finset.range p,
          (UC - (Complex.exp (2 * Real.pi * Complex.I * r / p) * ν) • 1).det := by
    intro ν
    have hpoly0 := X_pow_sub_C_pow_eq_prod p hp ν
    rw [finset_prod_range_eq_list_prod] at hpoly0
    have hpoly := congr_arg (Polynomial.aeval UC) hpoly0
    simp only [map_sub, map_list_prod, List.map_map, Polynomial.aeval_X_pow,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at hpoly
    have hdet := congr_arg Matrix.detMonoidHom hpoly
    simp only [Matrix.coe_detMonoidHom, map_list_prod, List.map_map] at hdet
    rw [hdet, finset_prod_range_eq_list_prod]
    congr 1
    apply List.map_congr_left
    intro r _
    simp [Function.comp, Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
  change ((U ^ p).charpoly.map (algebraMap ℚ ℂ)).IsRoot μ ↔ _
  rw [hcharUp, isRoot_charpoly_iff_det_sub_eq_zero]
  constructor
  · intro hdet
    have hdeg : (Polynomial.X ^ p - Polynomial.C μ : ℂ[X]).degree ≠ 0 := by
      have h1 : (Polynomial.X ^ p - Polynomial.C μ : ℂ[X]).natDegree = p := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow p
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hp
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨ν, hνroot⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C μ : ℂ[X]) hdeg
    have hνpow : ν ^ p = μ := by
      simp [Polynomial.IsRoot] at hνroot
      exact sub_eq_zero.mp hνroot
    rw [← hνpow, hdet_eq ν, Finset.prod_eq_zero_iff] at hdet
    obtain ⟨r, _, hr⟩ := hdet
    refine ⟨Complex.exp (2 * Real.pi * Complex.I * r / p) * ν, ?_, ?_⟩
    · rw [mul_pow, ← Complex.exp_nat_mul]
      have hexp : (p : ℂ) * (2 * Real.pi * Complex.I * r / p) =
          (r : ℂ) * (2 * Real.pi * Complex.I) := by
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        field_simp [hp0]
      rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul, hνpow]
    · change (U.charpoly.map (algebraMap ℚ ℂ)).IsRoot _
      rw [hcharU, isRoot_charpoly_iff_det_sub_eq_zero]
      exact hr
  · rintro ⟨ν, rfl, hν⟩
    change (U.charpoly.map (algebraMap ℚ ℂ)).IsRoot ν at hν
    rw [hcharU, isRoot_charpoly_iff_det_sub_eq_zero] at hν
    rw [hdet_eq ν, Finset.prod_eq_zero_iff]
    refine ⟨0, Finset.mem_range.mpr hp, ?_⟩
    simpa using hν

private lemma isUnit_one_add_of_nilpotent {R : Type*} [Ring R] {K : R} {m : ℕ}
    (hK : K ^ m = 0) : IsUnit (1 + K) := by
  let inv : R := ∑ j ∈ Finset.range m, (-K) ^ j
  have hpow : (-K) ^ m = 0 := by
    rw [neg_eq_neg_one_mul, (Commute.neg_one_left K).mul_pow, hK, mul_zero]
  have hneg : -(1 + K) = -K - 1 := by abel
  have h1 : (1 + K) * inv = 1 := by
    have hgeom : (-K - 1) * inv = (-K) ^ m - 1 := mul_geom_sum (-K) m
    have hmul : (-(1 + K)) * inv = -1 := by
      rw [hneg, hgeom, hpow, zero_sub]
    calc (1 + K) * inv = -(-((1 + K) * inv)) := (neg_neg _).symm
      _ = -((-(1 + K)) * inv) := by rw [neg_mul]
      _ = -(-1) := by rw [hmul]
      _ = 1 := neg_neg 1
  have h2 : inv * (1 + K) = 1 := by
    have hgeom : inv * (-K - 1) = (-K) ^ m - 1 := geom_sum_mul (-K) m
    have hmul : inv * (-(1 + K)) = -1 := by
      rw [hneg, hgeom, hpow, zero_sub]
    calc inv * (1 + K) = -(-(inv * (1 + K))) := (neg_neg _).symm
      _ = -(inv * (-(1 + K))) := by rw [mul_neg]
      _ = -(-1) := by rw [hmul]
      _ = 1 := neg_neg 1
  exact ⟨⟨1 + K, inv, h1, h2⟩, rfl⟩

private lemma isUnit_mul_sub_of_nilpotent {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℂ} (hcomm : A * B = B * A)
    (hnil : (A - 1) ^ m = 0) (μ : ℂ)
    (hB : IsUnit (B - μ • (1 : Matrix (Fin m) (Fin m) ℂ))) :
    IsUnit (A * B - μ • (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  obtain ⟨u, hu⟩ := hB
  let C : Matrix (Fin m) (Fin m) ℂ := u.inv
  have hCB : C * (B - μ • 1) = 1 := by rw [← hu]; exact u.inv_val
  have hBC : (B - μ • 1) * C = 1 := by rw [← hu]; exact u.val_inv
  let N : Matrix (Fin m) (Fin m) ℂ := A - 1
  have hNB : N * B = B * N := by
    simp only [N, sub_mul, mul_sub, one_mul, mul_one, hcomm]
  have hN_sub : N * (B - μ • 1) = (B - μ • 1) * N := by
    simp only [mul_sub, sub_mul, hNB, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  have hNC : N * C = C * N := by
    calc N * C = (C * (B - μ • 1)) * (N * C) := by rw [hCB, one_mul]
      _ = C * ((B - μ • 1) * N) * C := by simp only [Matrix.mul_assoc]
      _ = C * (N * (B - μ • 1)) * C := by rw [hN_sub]
      _ = C * N * ((B - μ • 1) * C) := by simp only [Matrix.mul_assoc]
      _ = C * N := by rw [hBC, mul_one]
  have hKcomm : Commute (C * B) N := by
    change C * B * N = N * (C * B)
    calc C * B * N = C * (B * N) := Matrix.mul_assoc _ _ _
      _ = C * (N * B) := by rw [hNB]
      _ = (C * N) * B := (Matrix.mul_assoc _ _ _).symm
      _ = (N * C) * B := by rw [hNC]
      _ = N * (C * B) := Matrix.mul_assoc _ _ _
  have hKnil : (C * B * N) ^ m = 0 := by
    rw [hKcomm.mul_pow, hnil, mul_zero]
  have hfac : A * B - μ • (1 : Matrix (Fin m) (Fin m) ℂ) = (B - μ • 1) * (1 + C * B * N) := by
    have hA : A = 1 + N := by simp [N]
    calc A * B - μ • 1 = (1 + N) * B - μ • 1 := by rw [hA]
      _ = (B - μ • 1) + N * B := by simp only [add_mul, one_mul]; abel
      _ = (B - μ • 1) * 1 + ((B - μ • 1) * C) * (B * N) := by rw [mul_one, hBC, one_mul, hNB]
      _ = (B - μ • 1) * (1 + C * B * N) := by simp only [mul_add, Matrix.mul_assoc]
  rw [hfac]
  exact (hu ▸ u.isUnit).mul (isUnit_one_add_of_nilpotent hKnil)

private lemma isRoot_charpoly_mul_unipotent_iff {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℚ} (hcomm : A * B = B * A)
    (hA : ∀ μ ∈ rootsSet A.charpoly, μ = 1) :
    rootsSet (A * B).charpoly = rootsSet B.charpoly := by
  let AC : Matrix (Fin m) (Fin m) ℂ := A.map (algebraMap ℚ ℂ)
  let BC : Matrix (Fin m) (Fin m) ℂ := B.map (algebraMap ℚ ℂ)
  have hcommC : AC * BC = BC * AC := by
    change (RingHom.mapMatrix (algebraMap ℚ ℂ)) A * (RingHom.mapMatrix (algebraMap ℚ ℂ)) B =
      (RingHom.mapMatrix (algebraMap ℚ ℂ)) B * (RingHom.mapMatrix (algebraMap ℚ ℂ)) A
    rw [← map_mul, ← map_mul, hcomm]
  have hcharA : AC.charpoly = (Polynomial.X - Polynomial.C 1) ^ m := by
    have hmon : AC.charpoly.Monic := Matrix.charpoly_monic AC
    have hdeg : AC.charpoly.natDegree = m := by simp
    have hcard : AC.charpoly.roots.card = m :=
      IsAlgClosed.card_roots_eq_natDegree.trans hdeg
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
      (hcard.trans hdeg.symm)
    have hall : ∀ a ∈ AC.charpoly.roots, a = 1 := by
      intro a ha
      apply hA a
      change (A.charpoly.map (algebraMap ℚ ℂ)).IsRoot a
      rw [← Matrix.charpoly_map]
      exact Polynomial.isRoot_of_mem_roots ha
    have hmap : AC.charpoly.roots.map (fun a => Polynomial.X - Polynomial.C a) =
        Multiset.replicate m (Polynomial.X - Polynomial.C 1) :=
      Multiset.eq_replicate.mpr ⟨by simp [hcard], fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
        rw [hall a ha]⟩
    rw [← hprod, hmap, Multiset.prod_replicate]
  have hnil : (AC - 1) ^ m = 0 := by
    have hch := Matrix.aeval_self_charpoly AC
    rw [hcharA, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_one] at hch
    exact hch
  have hAunit : IsUnit AC := by
    have : AC = 1 + (AC - 1) := by abel
    rw [this]
    exact isUnit_one_add_of_nilpotent hnil
  obtain ⟨uA, huA⟩ := hAunit
  let ACinv : Matrix (Fin m) (Fin m) ℂ := uA.inv
  have hinv_mul : ACinv * AC = 1 := by rw [← huA]; exact uA.inv_val
  have hmul_inv : AC * ACinv = 1 := by rw [← huA]; exact uA.val_inv
  have hinv_comm : ACinv * (AC * BC) = (AC * BC) * ACinv := by
    calc ACinv * (AC * BC) = (ACinv * AC) * BC := (Matrix.mul_assoc _ _ _).symm
      _ = BC := by rw [hinv_mul, one_mul]
      _ = BC * (AC * ACinv) := by rw [hmul_inv, mul_one]
      _ = (BC * AC) * ACinv := (Matrix.mul_assoc _ _ _).symm
      _ = (AC * BC) * ACinv := by rw [hcommC]
  have hinv_comm_sub : Commute (-ACinv) (AC - 1) := by
    change (-ACinv) * (AC - 1) = (AC - 1) * (-ACinv)
    simp only [neg_mul, mul_neg, mul_sub, sub_mul, mul_one, one_mul, hinv_mul, hmul_inv]
    abel
  have hinv_nil : (ACinv - 1) ^ m = 0 := by
    have heq : ACinv - 1 = (-ACinv) * (AC - 1) := by
      simp only [neg_mul, mul_sub, hinv_mul, mul_one]
      abel
    rw [heq, hinv_comm_sub.mul_pow, hnil, mul_zero]
  ext μ
  have hcharAB : (A * B).charpoly.map (algebraMap ℚ ℂ) = (AC * BC).charpoly := by
    have hmulC : (A * B).map (algebraMap ℚ ℂ) = AC * BC :=
      map_mul (RingHom.mapMatrix (algebraMap ℚ ℂ)) A B
    rw [← hmulC]
    exact (Matrix.charpoly_map (A * B) (algebraMap ℚ ℂ)).symm
  have hcharB : B.charpoly.map (algebraMap ℚ ℂ) = BC.charpoly :=
    (Matrix.charpoly_map B (algebraMap ℚ ℂ)).symm
  change ((A * B).charpoly.map (algebraMap ℚ ℂ)).IsRoot μ ↔
    (B.charpoly.map (algebraMap ℚ ℂ)).IsRoot μ
  rw [hcharAB, hcharB, isRoot_charpoly_iff_det_sub_eq_zero, isRoot_charpoly_iff_det_sub_eq_zero]
  have hiff : ∀ M : Matrix (Fin m) (Fin m) ℂ, M.det = 0 ↔ ¬ IsUnit M := by
    intro M
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rw [hiff, hiff, not_iff_not]
  constructor
  · intro hAB
    have h1 := isUnit_mul_sub_of_nilpotent hinv_comm hinv_nil μ hAB
    have heq : ACinv * (AC * BC) = BC := by
      rw [← Matrix.mul_assoc, hinv_mul, one_mul]
    rwa [heq] at h1
  · intro hB
    exact isUnit_mul_sub_of_nilpotent hcommC hnil μ hB

/-! ### Section 3c: Zloc, denExp, slope equation, and integrality of coefficients -/

private def Zloc (ℓ : ℕ) (hℓ : ℓ.Prime) : Subring ℚ where
  carrier := {x : ℚ | ¬ ℓ ∣ x.den}
  mul_mem' {x y} hx hy h := by
    have hd := dvd_trans h (Rat.mul_den_dvd x y)
    rcases hℓ.dvd_mul.mp hd with h1 | h2
    · exact hx h1
    · exact hy h2
  one_mem' := by
    show ¬ ℓ ∣ (1 : ℚ).den
    rw [Rat.den_ofNat]
    exact hℓ.not_dvd_one
  add_mem' {x y} hx hy h := by
    have hd := dvd_trans h (Rat.add_den_dvd x y)
    rcases hℓ.dvd_mul.mp hd with h1 | h2
    · exact hx h1
    · exact hy h2
  zero_mem' := by
    show ¬ ℓ ∣ (0 : ℚ).den
    rw [Rat.den_ofNat]
    exact hℓ.not_dvd_one
  neg_mem' {x} hx := by
    show ¬ ℓ ∣ (-x).den
    simpa using hx

private lemma mem_Zloc_of_isIntegral {ℓ : ℕ} (hℓ : ℓ.Prime) {x : ℚ}
    (hx : IsIntegral (Zloc ℓ hℓ) x) : x ∈ Zloc ℓ hℓ := by
  by_contra hnot
  have hdiv : ℓ ∣ x.den := by simpa [Zloc] using hnot
  obtain ⟨p, hpmon, hpeval⟩ := hx
  let n : ℕ := p.natDegree
  have hsum : x ^ n + ∑ i ∈ Finset.range n, ((p.coeff i : Zloc ℓ hℓ) : ℚ) * x ^ i = 0 := by
    have h1 := Polynomial.eval₂_eq_sum_range (algebraMap (Zloc ℓ hℓ) ℚ) x (p := p)
    rw [Finset.sum_range_succ, hpmon.coeff_natDegree, map_one, one_mul, add_comm] at h1
    rw [h1] at hpeval
    exact hpeval
  let D : ℕ := ∏ i ∈ Finset.range n, ((p.coeff i : Zloc ℓ hℓ) : ℚ).den
  have hDnot : ¬ ℓ ∣ D := by
    intro hD
    obtain ⟨i, _, hi⟩ := (hℓ.prime.dvd_finsetProd_iff _).mp hD
    exact (p.coeff i).2 hi
  have hxrel : (x.den : ℚ) * x = (x.num : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num]
  have hclear : (D : ℚ) * (x.num : ℚ) ^ n +
      ∑ i ∈ Finset.range n,
        ((D / ((p.coeff i : Zloc ℓ hℓ) : ℚ).den : ℕ) : ℚ) *
          (((p.coeff i : Zloc ℓ hℓ) : ℚ).num : ℚ) * (x.num : ℚ) ^ i *
          (x.den : ℚ) ^ (n - i) = 0 := by
    have hmul := congr_arg (fun t : ℚ => (D : ℚ) * (x.den : ℚ) ^ n * t) hsum
    simp only [mul_zero, mul_add, Finset.mul_sum] at hmul
    rw [← hmul]
    congr 1
    · rw [mul_assoc, ← mul_pow, hxrel]
    · apply Finset.sum_congr rfl
      intro i hi
      have hil : i < n := Finset.mem_range.mp hi
      set c : ℚ := ((p.coeff i : Zloc ℓ hℓ) : ℚ)
      have hcdvd : c.den ∣ D := Finset.dvd_prod_of_mem _ hi
      have hDcast : ((D / c.den : ℕ) : ℚ) * (c.den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hcdvd
      have hcnum : (c.den : ℚ) * c = (c.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
      have hpow : (x.den : ℚ) ^ n = (x.den : ℚ) ^ i * (x.den : ℚ) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hil)]
      calc ((D / c.den : ℕ) : ℚ) * (c.num : ℚ) * (x.num : ℚ) ^ i * (x.den : ℚ) ^ (n - i)
          = ((D / c.den : ℕ) : ℚ) * ((c.den : ℚ) * c) * ((x.den : ℚ) * x) ^ i *
              (x.den : ℚ) ^ (n - i) := by rw [hcnum, hxrel]
        _ = (((D / c.den : ℕ) : ℚ) * (c.den : ℚ)) * ((x.den : ℚ) ^ i * (x.den : ℚ) ^ (n - i)) *
              (c * x ^ i) := by rw [mul_pow]; ring
        _ = (D : ℚ) * (x.den : ℚ) ^ n * (c * x ^ i) := by rw [hDcast, ← hpow]
  have hclearZ : (D : ℤ) * x.num ^ n +
      ∑ i ∈ Finset.range n,
        ((D / ((p.coeff i : Zloc ℓ hℓ) : ℚ).den : ℕ) : ℤ) *
          ((p.coeff i : Zloc ℓ hℓ) : ℚ).num * x.num ^ i * (x.den : ℤ) ^ (n - i) = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    exact hclear
  have hℓZ : (ℓ : ℤ) ∣ (D : ℤ) * x.num ^ n := by
    have hsumdvd : (ℓ : ℤ) ∣ ∑ i ∈ Finset.range n,
        ((D / ((p.coeff i : Zloc ℓ hℓ) : ℚ).den : ℕ) : ℤ) *
          ((p.coeff i : Zloc ℓ hℓ) : ℚ).num * x.num ^ i * (x.den : ℤ) ^ (n - i) := by
      apply Finset.dvd_sum
      intro i hi
      have hil : i < n := Finset.mem_range.mp hi
      have h1 : (ℓ : ℤ) ∣ (x.den : ℤ) := Int.natCast_dvd_natCast.mpr hdiv
      have h2 : (ℓ : ℤ) ∣ (x.den : ℤ) ^ (n - i) := dvd_pow h1 (by omega)
      exact dvd_mul_of_dvd_right h2 _
    have heq : (D : ℤ) * x.num ^ n = -(∑ i ∈ Finset.range n,
        ((D / ((p.coeff i : Zloc ℓ hℓ) : ℚ).den : ℕ) : ℤ) *
          ((p.coeff i : Zloc ℓ hℓ) : ℚ).num * x.num ^ i * (x.den : ℤ) ^ (n - i)) := by
      linarith
    rw [heq]
    exact dvd_neg.mpr hsumdvd
  have hℓprimeZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  rcases hℓprimeZ.dvd_or_dvd hℓZ with hD | hnum
  · exact hDnot (Int.natCast_dvd_natCast.mp hD)
  · have hnum1 : (ℓ : ℤ) ∣ x.num := hℓprimeZ.dvd_of_dvd_pow hnum
    have hnumNat : ℓ ∣ x.num.natAbs := Int.natCast_dvd.mp hnum1
    have hgcd : ℓ ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hnumNat hdiv
    rw [x.reduced] at hgcd
    exact hℓ.not_dvd_one hgcd

private def denExp (ℓ : ℕ) (x : ℚ) : ℕ :=
  x.den.factorization ℓ

private lemma mem_Zloc_mul_pow_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (x : ℚ) {a b : ℕ} (hb : 0 < b) :
    (ℓ : ℚ) ^ a * x ^ b ∈ Zloc ℓ hℓ ↔ b * denExp ℓ x ≤ a := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [denExp, zero_pow hb.ne', (Zloc ℓ hℓ).zero_mem]
  · set k : ℕ := x.den.factorization ℓ
    set q' : ℕ := x.den / ℓ ^ (x.den.factorization ℓ)
    have hqeq : ℓ ^ k * q' = x.den := Nat.ordProj_mul_ordCompl_eq_self x.den ℓ
    have hq'not : ¬ ℓ ∣ q' := by
      have hcop := Nat.coprime_ordCompl hℓ x.den_nz
      exact (hℓ.coprime_iff_not_dvd.mp hcop)
    have hnum_not : 0 < k → ¬ (ℓ : ℤ) ∣ x.num := by
      intro hk hdiv
      have hℓd : ℓ ∣ x.den := by
        rw [← hqeq]
        exact dvd_mul_of_dvd_left (dvd_pow_self ℓ hk.ne') _
      have hgcd := Nat.dvd_gcd (Int.natCast_dvd.mp hdiv) hℓd
      rw [x.reduced] at hgcd
      exact hℓ.not_dvd_one hgcd
    have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    constructor
    · intro hmem
      by_contra hlt
      push Not at hlt
      change a < b * k at hlt
      have hkpos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0', mul_zero] at hlt
        omega
      set y : ℚ := (ℓ : ℚ) ^ a * x ^ b
      have hy_rel : (y.num : ℚ) * ((ℓ : ℚ) ^ (b * k - a) * (q' : ℚ) ^ b) =
          (x.num : ℚ) ^ b * (y.den : ℚ) := by
        have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
        have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        have hy_eq : (y.den : ℚ) * y = (y.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
        have hpow_d : (x.den : ℚ) ^ b = (ℓ : ℚ) ^ (b * k) * (q' : ℚ) ^ b := by
          rw [← hqeq]; push_cast; rw [mul_pow, ← pow_mul, mul_comm k b]
        have hpow_split : (ℓ : ℚ) ^ (b * k) = (ℓ : ℚ) ^ a * (ℓ : ℚ) ^ (b * k - a) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
        calc (y.num : ℚ) * ((ℓ : ℚ) ^ (b * k - a) * (q' : ℚ) ^ b)
            = (y.den : ℚ) * ((ℓ : ℚ) ^ a * ((x.num : ℚ) / (x.den : ℚ)) ^ b) *
                ((ℓ : ℚ) ^ (b * k - a) * (q' : ℚ) ^ b) := by rw [← hy_eq, ← hx_eq]
          _ = (y.den : ℚ) * (x.num : ℚ) ^ b *
                (((ℓ : ℚ) ^ a * (ℓ : ℚ) ^ (b * k - a)) * (q' : ℚ) ^ b / (x.den : ℚ) ^ b) := by
              rw [div_pow]; ring
          _ = (x.num : ℚ) ^ b * (y.den : ℚ) := by
              rw [← hpow_split, ← hpow_d, div_self (pow_ne_zero b hden0), mul_one, mul_comm]
      have hy_relZ : y.num * ((ℓ : ℤ) ^ (b * k - a) * (q' : ℤ) ^ b) =
          x.num ^ b * (y.den : ℤ) := by
        exact_mod_cast hy_rel
      have hℓprimeZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
      have hdiv_rhs : (ℓ : ℤ) ∣ x.num ^ b * (y.den : ℤ) := by
        rw [← hy_relZ]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
      rcases hℓprimeZ.dvd_or_dvd hdiv_rhs with h1 | h2
      · exact hnum_not hkpos (hℓprimeZ.dvd_of_dvd_pow h1)
      · exact hmem (Int.natCast_dvd_natCast.mp h2)
    · intro hle
      change b * k ≤ a at hle
      set y : ℚ := (ℓ : ℚ) ^ a * x ^ b
      have hy_eq : y = ((ℓ : ℚ) ^ (a - b * k) * (x.num : ℚ) ^ b) / (q' : ℚ) ^ b := by
        have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
        have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        have hq'0 : (q' : ℚ) ≠ 0 := by
          intro h0
          have hq'z : q' = 0 := Nat.cast_eq_zero.mp h0
          rw [hq'z, mul_zero] at hqeq
          exact x.den_nz hqeq.symm
        have hpow_d : (x.den : ℚ) ^ b = (ℓ : ℚ) ^ (b * k) * (q' : ℚ) ^ b := by
          rw [← hqeq]; push_cast; rw [mul_pow, ← pow_mul, mul_comm k b]
        have hpow_a : (ℓ : ℚ) ^ a = (ℓ : ℚ) ^ (a - b * k) * (ℓ : ℚ) ^ (b * k) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [show y = (ℓ : ℚ) ^ a * ((x.num : ℚ) / (x.den : ℚ)) ^ b by rw [← hx_eq],
          div_pow, hpow_d, hpow_a]
        field_simp [hℓ0, hq'0]
      change ¬ ℓ ∣ y.den
      intro hdiv
      have hnumZ : y.num * (q' : ℤ) ^ b = ((ℓ : ℤ) ^ (a - b * k) * x.num ^ b) * (y.den : ℤ) := by
        have hq'0 : (q' : ℚ) ≠ 0 := by
          intro h0
          have hq'z : q' = 0 := Nat.cast_eq_zero.mp h0
          rw [hq'z, mul_zero] at hqeq
          exact x.den_nz hqeq.symm
        have h1 : (y.den : ℚ) * y = (y.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
        have h2 : (y.num : ℚ) * (q' : ℚ) ^ b =
            ((ℓ : ℚ) ^ (a - b * k) * (x.num : ℚ) ^ b) * (y.den : ℚ) := by
          rw [← h1, hy_eq]
          field_simp [hq'0]
        exact_mod_cast h2
      have hℓprimeZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
      have hdvd_lhs : (ℓ : ℤ) ∣ y.num * (q' : ℤ) ^ b := by
        rw [hnumZ]
        exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdiv) _
      rcases hℓprimeZ.dvd_or_dvd hdvd_lhs with h1 | h2
      · have hgcd := Nat.dvd_gcd (Int.natCast_dvd.mp h1) hdiv
        rw [y.reduced] at hgcd
        exact hℓ.not_dvd_one hgcd
      · exact hq'not (Int.natCast_dvd_natCast.mp (hℓprimeZ.dvd_of_dvd_pow h2))

private lemma isIntegral_pow_iff {R A : Type*} [CommRing R] [Nontrivial R] [CommRing A] [Algebra R A]
    {q : ℕ} (hq : 0 < q) (x : A) :
    IsIntegral R (x ^ q) ↔ IsIntegral R x := by
  constructor
  · rintro ⟨p, hpmon, hpeval⟩
    refine ⟨p.comp (Polynomial.X ^ q),
      hpmon.comp (Polynomial.monic_X_pow q) (by rw [Polynomial.natDegree_X_pow]; exact hq.ne'), ?_⟩
    rw [Polynomial.eval₂_comp]
    simpa [Polynomial.eval₂_X_pow] using hpeval
  · intro hx
    exact hx.pow q

private lemma isIntegral_rat_of_complex {ℓ : ℕ} (hℓ : ℓ.Prime) {x : ℚ}
    (hx : IsIntegral (Zloc ℓ hℓ) (algebraMap ℚ ℂ x)) : IsIntegral (Zloc ℓ hℓ) x := by
  obtain ⟨p, hpmon, hpeval⟩ := hx
  refine ⟨p, hpmon, ?_⟩
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂]
  exact hpeval

private lemma slope_iff_roots_isIntegral {ℓ : ℕ} (hℓ : ℓ.Prime)
    {P : ℚ[X]} {m : ℕ} (hPmon : P.Monic) (hPdeg : P.natDegree = m) (_hm : 0 < m)
    {a b : ℕ} (hb : 0 < b) :
    (∀ j ∈ Finset.Icc 1 m, b * denExp ℓ (P.coeff (m - j)) ≤ j * a) ↔
      (∀ α ∈ rootsSet P, IsIntegral (Zloc ℓ hℓ) ((ℓ : ℂ) ^ a * α ^ b)) := by
  have hdegθ : (Polynomial.X ^ b - Polynomial.C ((ℓ : ℂ) ^ a) : ℂ[X]).degree ≠ 0 := by
    have h1 : (Polynomial.X ^ b - Polynomial.C ((ℓ : ℂ) ^ a) : ℂ[X]).natDegree = b := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow b
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hb
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨θ, hθroot⟩ := IsAlgClosed.exists_root _ hdegθ
  have hθpow : θ ^ b = (ℓ : ℂ) ^ a := by
    simp [Polynomial.IsRoot] at hθroot
    exact sub_eq_zero.mp hθroot
  have hθne : θ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hb.ne'] at hθpow
    exact (pow_ne_zero a (Nat.cast_ne_zero.mpr hℓ.ne_zero)) hθpow.symm
  constructor
  · intro hslope α hα
    set β : ℂ := θ * α
    have hβpow : β ^ b = (ℓ : ℂ) ^ a * α ^ b := by
      rw [mul_pow, hθpow]
    rw [← hβpow]
    suffices hβ : IsIntegral (Zloc ℓ hℓ) β from hβ.pow b
    let IC := integralClosure (Zloc ℓ hℓ) ℂ
    have hcoeff_int : ∀ j ∈ Finset.range m,
        ((algebraMap ℚ ℂ (P.coeff j)) * θ ^ (m - j)) ∈ IC := by
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      have hj1 : m - j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsl := hslope (m - j) hj1
      have hsub : m - (m - j) = j := by omega
      rw [hsub] at hsl
      have hmem : (ℓ : ℚ) ^ ((m - j) * a) * (P.coeff j) ^ b ∈ Zloc ℓ hℓ :=
        (mem_Zloc_mul_pow_iff hℓ (P.coeff j) hb).mpr hsl
      change IsIntegral (Zloc ℓ hℓ) ((algebraMap ℚ ℂ (P.coeff j)) * θ ^ (m - j))
      rw [← isIntegral_pow_iff hb]
      have hpow_eq : ((algebraMap ℚ ℂ (P.coeff j)) * θ ^ (m - j)) ^ b =
          algebraMap (Zloc ℓ hℓ) ℂ ⟨(ℓ : ℚ) ^ ((m - j) * a) * (P.coeff j) ^ b, hmem⟩ := by
        rw [mul_pow, ← pow_mul, mul_comm (m - j) b, pow_mul, hθpow, ← pow_mul, mul_comm a (m - j)]
        change (algebraMap ℚ ℂ (P.coeff j)) ^ b * (ℓ : ℂ) ^ ((m - j) * a) =
          algebraMap ℚ ℂ ((ℓ : ℚ) ^ ((m - j) * a) * (P.coeff j) ^ b)
        simp [mul_comm]
      rw [hpow_eq]
      exact isIntegral_algebraMap
    let Q : IC[X] := Polynomial.X ^ m +
      ∑ j : Fin m,
        Polynomial.C (⟨(algebraMap ℚ ℂ (P.coeff j.val)) * θ ^ (m - j.val),
          hcoeff_int j.val (Finset.mem_range.mpr j.isLt)⟩ : IC) * Polynomial.X ^ j.val
    have hQmon : Q.Monic := by
      have hdeg_sum : (∑ j : Fin m,
          Polynomial.C (⟨(algebraMap ℚ ℂ (P.coeff j.val)) * θ ^ (m - j.val),
            hcoeff_int j.val (Finset.mem_range.mpr j.isLt)⟩ : IC) * Polynomial.X ^ j.val).degree <
          ((Polynomial.X : IC[X]) ^ m).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        exact (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr (fun j _ =>
          lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr j.isLt))
      exact (Polynomial.monic_X_pow m).add_of_left hdeg_sum
    have hQeval : Polynomial.eval₂ (algebraMap IC ℂ) β Q = 0 := by
      have hα_root : (P.map (algebraMap ℚ ℂ)).eval α = 0 := hα
      have hPsum : α ^ m + ∑ j : Fin m, (algebraMap ℚ ℂ (P.coeff j.val)) * α ^ j.val = 0 := by
        have h1 := Polynomial.eval_eq_sum_range (p := P.map (algebraMap ℚ ℂ)) α
        have hdegC : (P.map (algebraMap ℚ ℂ)).natDegree = m := by
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hPdeg]
        rw [hdegC, Finset.sum_range_succ, Polynomial.coeff_map,
          show P.coeff m = 1 by rw [← hPdeg]; exact hPmon.coeff_natDegree,
          map_one, one_mul, add_comm] at h1
        rw [← hα_root, h1]
        congr 1
        rw [Finset.sum_fin_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        simp [hjm]
      have hmul := congr_arg (fun t : ℂ => θ ^ m * t) hPsum
      simp only [mul_zero, mul_add, Finset.mul_sum] at hmul
      simp only [Q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C]
      rw [← hmul]
      congr 1
      · simp [β, mul_pow]
      · apply Finset.sum_congr rfl
        intro j _
        change (algebraMap ℚ ℂ (P.coeff j.val) * θ ^ (m - j.val)) * (θ * α) ^ j.val =
          θ ^ m * (algebraMap ℚ ℂ (P.coeff j.val) * α ^ j.val)
        rw [mul_pow]
        have hθsplit : θ ^ m = θ ^ (m - j.val) * θ ^ j.val := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt j.isLt)]
        rw [hθsplit]
        ring
    have hIC : IsIntegral IC β := ⟨Q, hQmon, hQeval⟩
    exact isIntegral_trans β hIC
  · intro hroots j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    let IC := integralClosure (Zloc ℓ hℓ) ℂ
    let PC : ℂ[X] := P.map (algebraMap ℚ ℂ)
    have hPCmon : PC.Monic := hPmon.map (algebraMap ℚ ℂ)
    have hPCdeg : PC.natDegree = m := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hPdeg]
    have hPCcard : PC.roots.card = m :=
      IsAlgClosed.card_roots_eq_natDegree.trans hPCdeg
    have hPCprod : (PC.roots.map (fun α => Polynomial.X - Polynomial.C α)).prod = PC :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPCmon (hPCcard.trans hPCdeg.symm)
    have hmult_mem : ∀ s : Multiset ℂ, (∀ x ∈ s, x ∈ IC) →
        ∀ k : ℕ, ((s.map (fun x => Polynomial.X - Polynomial.C x)).prod).coeff k ∈ IC := by
      intro s
      refine Multiset.induction_on s ?_ ?_
      · intro _ k
        simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
        split_ifs
        · exact IC.one_mem
        · exact IC.zero_mem
      · intro a s ih hall k
        simp only [Multiset.map_cons, Multiset.prod_cons]
        have ha : a ∈ IC := hall a (Multiset.mem_cons_self a s)
        have ih' := ih (fun x hx => hall x (Multiset.mem_cons_of_mem hx))
        set F := (s.map (fun x => Polynomial.X - Polynomial.C x)).prod
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        apply IC.sub_mem
        · cases k with
          | zero => simp [IC.zero_mem]
          | succ k => simp [ih' k]
        · exact IC.mul_mem ha (ih' k)
    let Q : ℂ[X] := ((PC.roots.map (fun α => θ * α)).map
      (fun x => Polynomial.X - Polynomial.C x)).prod
    have hQcoeff_mem : ∀ k : ℕ, Q.coeff k ∈ IC := by
      apply hmult_mem
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨α, hα, rfl⟩
      have hαset : α ∈ rootsSet P := (mem_rootsSet_iff_mem_roots hPmon α).mpr hα
      have hint_pow : IsIntegral (Zloc ℓ hℓ) ((θ * α) ^ b) := by
        rw [mul_pow, hθpow]
        exact hroots α hαset
      exact (isIntegral_pow_iff hb (θ * α)).mp hint_pow
    have hcomp_prod : ∀ s : Multiset ℂ,
        (((s.map (fun α => θ * α)).map (fun x => Polynomial.X - Polynomial.C x)).prod).comp
          (Polynomial.C θ * Polynomial.X) =
        Polynomial.C (θ ^ s.card) * (s.map (fun α => Polynomial.X - Polynomial.C α)).prod := by
      intro s
      refine Multiset.induction_on s ?_ ?_
      · simp
      · intro a s ih
        simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp,
          Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Multiset.card_cons,
          pow_succ', ih, map_mul]
        ring
    have hQcomp : Q.comp (Polynomial.C θ * Polynomial.X) = Polynomial.C (θ ^ m) * PC := by
      have h1 := hcomp_prod PC.roots
      rw [hPCcard, hPCprod] at h1
      exact h1
    have hcoeff_comp : ∀ (F : ℂ[X]) (k : ℕ),
        (F.comp (Polynomial.C θ * Polynomial.X)).coeff k = F.coeff k * θ ^ k := by
      intro F k
      rw [Polynomial.comp_eq_sum_left]
      simp only [Polynomial.sum_def, Polynomial.finsetSum_coeff, mul_pow, ← map_pow,
        ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      split_ifs with hk
      · rfl
      · have h0 : F.coeff k = 0 := by simpa [Polynomial.mem_support_iff] using hk
        rw [h0, zero_mul]
    have hcoeff_rel : Q.coeff (m - j) * θ ^ (m - j) =
        θ ^ m * algebraMap ℚ ℂ (P.coeff (m - j)) := by
      have h1 := congr_arg (fun F : ℂ[X] => F.coeff (m - j)) hQcomp
      rw [hcoeff_comp, Polynomial.coeff_C_mul, Polynomial.coeff_map] at h1
      exact h1
    have hQcoeff_eq : Q.coeff (m - j) = θ ^ j * algebraMap ℚ ℂ (P.coeff (m - j)) := by
      apply mul_right_cancel₀ (pow_ne_zero (m - j) hθne)
      rw [hcoeff_rel]
      have hpow : θ ^ m = θ ^ j * θ ^ (m - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjm]
      rw [hpow]
      ring
    have hpow_int : IsIntegral (Zloc ℓ hℓ)
        (algebraMap ℚ ℂ ((ℓ : ℚ) ^ (j * a) * (P.coeff (m - j)) ^ b)) := by
      have h1 : IsIntegral (Zloc ℓ hℓ) ((Q.coeff (m - j)) ^ b) :=
        (hQcoeff_mem (m - j)).pow b
      have heq : (Q.coeff (m - j)) ^ b =
          algebraMap ℚ ℂ ((ℓ : ℚ) ^ (j * a) * (P.coeff (m - j)) ^ b) := by
        rw [hQcoeff_eq, mul_pow, ← pow_mul, mul_comm j b, pow_mul, hθpow, ← pow_mul, mul_comm a j]
        simp
      rwa [heq] at h1
    have hrat_int : IsIntegral (Zloc ℓ hℓ) ((ℓ : ℚ) ^ (j * a) * (P.coeff (m - j)) ^ b) :=
      isIntegral_rat_of_complex hℓ hpow_int
    have hmem : (ℓ : ℚ) ^ (j * a) * (P.coeff (m - j)) ^ b ∈ Zloc ℓ hℓ :=
      mem_Zloc_of_isIntegral hℓ hrat_int
    exact (mem_Zloc_mul_pow_iff hℓ (P.coeff (m - j)) hb).mp hmem

private def scaledSlope (ℓ m : ℕ) (P : ℚ[X]) : ℕ :=
  (Finset.Icc 1 m).sup (fun j => (m.factorial / j) * denExp ℓ (P.coeff (m - j)))

private lemma scaledSlope_le_iff {ℓ m : ℕ} (P : ℚ[X]) (b c : ℕ) :
    b * scaledSlope ℓ m P ≤ m.factorial * c ↔
      ∀ j ∈ Finset.Icc 1 m, b * denExp ℓ (P.coeff (m - j)) ≤ j * c := by
  constructor
  · intro hle j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hjdvd : j ∣ m.factorial := Nat.dvd_factorial hj1 hjm
    have hqpos : 0 < m.factorial / j :=
      Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos m) hjdvd) hj1
    have hsup : (m.factorial / j) * denExp ℓ (P.coeff (m - j)) ≤ scaledSlope ℓ m P :=
      Finset.le_sup (f := fun j => (m.factorial / j) * denExp ℓ (P.coeff (m - j))) hj
    have h1 : (m.factorial / j) * (b * denExp ℓ (P.coeff (m - j))) ≤
        (m.factorial / j) * (j * c) := by
      have hmul : m.factorial / j * j = m.factorial := Nat.div_mul_cancel hjdvd
      calc (m.factorial / j) * (b * denExp ℓ (P.coeff (m - j)))
          = b * ((m.factorial / j) * denExp ℓ (P.coeff (m - j))) := by ring
        _ ≤ b * scaledSlope ℓ m P := Nat.mul_le_mul_left b hsup
        _ ≤ m.factorial * c := hle
        _ = (m.factorial / j * j) * c := by rw [hmul]
        _ = (m.factorial / j) * (j * c) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hqpos
  · intro hall
    have hsup : scaledSlope ℓ m P * b ≤ m.factorial * c := by
      rw [scaledSlope]
      -- prove bound on every element of Icc 1 m
      suffices h : ∀ j ∈ Finset.Icc 1 m,
          ((m.factorial / j) * denExp ℓ (P.coeff (m - j))) * b ≤ m.factorial * c by
        by_cases hb0 : b = 0
        · simp [hb0]
        · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
          have hfin : (Finset.Icc 1 m).sup
              (fun j => (m.factorial / j) * denExp ℓ (P.coeff (m - j))) ≤
              (m.factorial * c) / b := by
            rw [Finset.sup_le_iff]
            intro j hj
            exact (Nat.le_div_iff_mul_le hbpos).mpr (h j hj)
          exact le_trans (Nat.mul_le_mul_right b hfin) (Nat.div_mul_le_self _ b)
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      have hjdvd : j ∣ m.factorial := Nat.dvd_factorial hj1 hjm
      have hmul : m.factorial / j * j = m.factorial := Nat.div_mul_cancel hjdvd
      calc ((m.factorial / j) * denExp ℓ (P.coeff (m - j))) * b
          = (m.factorial / j) * (b * denExp ℓ (P.coeff (m - j))) := by ring
        _ ≤ (m.factorial / j) * (j * c) := Nat.mul_le_mul_left _ (hall j hj)
        _ = (m.factorial / j * j) * c := by ring
        _ = m.factorial * c := by rw [hmul]
    simpa [mul_comm] using hsup

private lemma scaledSlope_eq_mul_of_root_powers {ℓ m q : ℕ} (hℓ : ℓ.Prime)
    (hm : 0 < m) (hq : 0 < q) {P Q : ℚ[X]}
    (hPmon : P.Monic) (hPdeg : P.natDegree = m)
    (hQmon : Q.Monic) (hQdeg : Q.natDegree = m)
    (hroots : rootsSet P = (fun ν : ℂ => ν ^ q) '' rootsSet Q) :
    scaledSlope ℓ m P = q * scaledSlope ℓ m Q := by
  have hiff : ∀ a b : ℕ, 0 < b →
      (b * scaledSlope ℓ m P ≤ m.factorial * (q * a) ↔
        b * scaledSlope ℓ m Q ≤ m.factorial * a) := by
    intro a b hb
    rw [scaledSlope_le_iff P b (q * a), scaledSlope_le_iff Q b a,
      slope_iff_roots_isIntegral hℓ hPmon hPdeg hm hb,
      slope_iff_roots_isIntegral hℓ hQmon hQdeg hm hb]
    constructor
    · intro hP ν hν
      have hmem : ν ^ q ∈ rootsSet P := by rw [hroots]; exact ⟨ν, hν, rfl⟩
      have hint := hP (ν ^ q) hmem
      have heq : (ℓ : ℂ) ^ (q * a) * (ν ^ q) ^ b = ((ℓ : ℂ) ^ a * ν ^ b) ^ q := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm a q, mul_comm q b]
      rw [heq] at hint
      exact (isIntegral_pow_iff hq _).mp hint
    · intro hQ μ hμ
      rw [hroots] at hμ
      rcases hμ with ⟨ν, hν, rfl⟩
      have hint := hQ ν hν
      have heq : (ℓ : ℂ) ^ (q * a) * (ν ^ q) ^ b = ((ℓ : ℂ) ^ a * ν ^ b) ^ q := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm a q, mul_comm q b]
      rw [heq]
      exact hint.pow q
  have hle1 : scaledSlope ℓ m P ≤ q * scaledSlope ℓ m Q := by
    have h1 := (hiff (scaledSlope ℓ m Q) m.factorial (Nat.factorial_pos m)).mpr (le_refl _)
    exact Nat.le_of_mul_le_mul_left h1 (Nat.factorial_pos m)
  have hle2 : q * scaledSlope ℓ m Q ≤ scaledSlope ℓ m P := by
    have h1 := (hiff (scaledSlope ℓ m P) (q * m.factorial)
      (mul_pos hq (Nat.factorial_pos m))).mp (le_of_eq (by ring))
    have h2 : m.factorial * (q * scaledSlope ℓ m Q) ≤ m.factorial * scaledSlope ℓ m P := by
      linarith
    exact Nat.le_of_mul_le_mul_left h2 (Nat.factorial_pos m)
  exact le_antisymm hle1 hle2

private lemma den_eq_one_of_scaledSlope_zero {m : ℕ} {P : ℚ[X]}
    (hPmon : P.Monic) (hPdeg : P.natDegree = m)
    (hzero : ∀ ℓ : ℕ, ℓ.Prime → scaledSlope ℓ m P = 0) :
    ∀ k : ℕ, (P.coeff k).den = 1 := by
  intro k
  by_cases hkm : m < k
  · have h0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h0]
  · by_cases hkeq : k = m
    · subst hkeq
      rw [← hPdeg, hPmon.coeff_natDegree]
      rfl
    · have hklt : k < m := by omega
      have hpos : (P.coeff k).den ≠ 0 := (P.coeff k).den_nz
      by_contra hne1
      obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hsl := hzero ℓ hℓ
      have hj : m - k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle : (m.factorial / (m - k)) * denExp ℓ (P.coeff (m - (m - k))) ≤ scaledSlope ℓ m P :=
        Finset.le_sup (f := fun j => (m.factorial / j) * denExp ℓ (P.coeff (m - j))) hj
      rw [hsl, Nat.sub_sub_self (le_of_lt hklt)] at hle
      have hdiv_pos : 0 < m.factorial / (m - k) :=
        Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos m) (Nat.dvd_factorial (by omega) (by omega)))
          (by omega)
      have hden0 : denExp ℓ (P.coeff k) = 0 := by
        have hmul0 : (m.factorial / (m - k)) * denExp ℓ (P.coeff k) = 0 := Nat.eq_zero_of_le_zero hle
        rcases mul_eq_zero.mp hmul0 with h1 | h2
        · omega
        · exact h2
      have hfac_pos : 0 < (P.coeff k).den.factorization ℓ :=
        Nat.Prime.factorization_pos_of_dvd hℓ hpos hℓdvd
      rw [denExp] at hden0
      omega

private lemma int_coeffs_of_inf_root_powers {m : ℕ} (hm : 0 < m) {P : ℚ[X]}
    (hPmon : P.Monic) (hPdeg : P.natDegree = m)
    (hinf : ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ q.Prime ∧
      ∃ Q : ℚ[X], Q.Monic ∧ Q.natDegree = m ∧
        rootsSet P = (fun ν : ℂ => ν ^ q) '' rootsSet Q) :
    (∀ k : ℕ, (P.coeff k).den = 1) ∧
    (∀ (q : ℕ) (Q : ℚ[X]), 0 < q → Q.Monic → Q.natDegree = m →
      rootsSet P = (fun ν : ℂ => ν ^ q) '' rootsSet Q →
      ∀ k : ℕ, (Q.coeff k).den = 1) := by
  have hPslope : ∀ ℓ : ℕ, ℓ.Prime → scaledSlope ℓ m P = 0 := by
    intro ℓ hℓ
    by_contra hne0
    have hpos : 0 < scaledSlope ℓ m P := Nat.pos_of_ne_zero hne0
    obtain ⟨q, hqge, hq, Q, hQmon, hQdeg, hroots⟩ := hinf (scaledSlope ℓ m P + 1)
    have heq := scaledSlope_eq_mul_of_root_powers hℓ hm hq.pos hPmon hPdeg hQmon hQdeg hroots
    have hdvd : q ∣ scaledSlope ℓ m P := ⟨scaledSlope ℓ m Q, heq⟩
    have hqle : q ≤ scaledSlope ℓ m P := Nat.le_of_dvd hpos hdvd
    omega
  refine ⟨den_eq_one_of_scaledSlope_zero hPmon hPdeg hPslope, ?_⟩
  intro q Q hq hQmon hQdeg hroots
  apply den_eq_one_of_scaledSlope_zero hQmon hQdeg
  intro ℓ hℓ
  have heq := scaledSlope_eq_mul_of_root_powers hℓ hm hq hPmon hPdeg hQmon hQdeg hroots
  rw [hPslope ℓ hℓ] at heq
  rcases mul_eq_zero.mp heq.symm with h1 | h2
  · omega
  · exact h2

/-! ### Section 3d: Coefficient bound, norm <= 1, and uniform Kronecker exponent -/

private lemma coeff_norm_le_of_roots_le {P : ℂ[X]} {m : ℕ} {R : ℝ}
    (hPmon : P.Monic) (hPdeg : P.natDegree = m) (hR : 1 ≤ R)
    (hroots : ∀ α ∈ P.roots, ‖α‖ ≤ R) :
    ∀ k : ℕ, ‖P.coeff k‖ ≤ (1 + R) ^ m := by
  have hcard : P.roots.card = m :=
    IsAlgClosed.card_roots_eq_natDegree.trans hPdeg
  have hprod : (P.roots.map (fun α => Polynomial.X - Polynomial.C α)).prod = P :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPmon (hcard.trans hPdeg.symm)
  rw [← hprod, ← hcard]
  have hR0 : 0 ≤ R := by linarith
  have hmult : ∀ s : Multiset ℂ, (∀ α ∈ s, ‖α‖ ≤ R) →
      ∀ k : ℕ, ‖((s.map (fun α => Polynomial.X - Polynomial.C α)).prod).coeff k‖ ≤
        (1 + R) ^ s.card := by
    intro s
    refine Multiset.induction_on s ?_ ?_
    · intro _ k
      simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero,
        Polynomial.coeff_one]
      split_ifs <;> norm_num
    · intro a s ih hall k
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
      have ha : ‖a‖ ≤ R := hall a (Multiset.mem_cons_self a s)
      have ih' := ih (fun α hα => hall α (Multiset.mem_cons_of_mem hα))
      set F := (s.map (fun α => Polynomial.X - Polynomial.C α)).prod
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have h1 : ‖(Polynomial.X * F).coeff k‖ ≤ (1 + R) ^ s.card := by
        cases k with
        | zero => simp; positivity
        | succ k => simp [ih' k]
      have h2 : ‖a * F.coeff k‖ ≤ R * (1 + R) ^ s.card := by
        rw [norm_mul]
        exact mul_le_mul ha (ih' k) (norm_nonneg _) hR0
      calc ‖(Polynomial.X * F).coeff k - a * F.coeff k‖
          ≤ ‖(Polynomial.X * F).coeff k‖ + ‖a * F.coeff k‖ := norm_sub_le _ _
        _ ≤ (1 + R) ^ s.card + R * (1 + R) ^ s.card := add_le_add h1 h2
        _ = (1 + R) ^ s.card * (1 + R) := by ring
  exact hmult P.roots hroots

private lemma roots_norm_le_one_of_inf_root_powers {m : ℕ} (hm : 0 < m) {P : ℚ[X]}
    (hPmon : P.Monic) (hPdeg : P.natDegree = m)
    (hinf : ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ q.Prime ∧
      ∃ Q : ℚ[X], Q.Monic ∧ Q.natDegree = m ∧
        rootsSet P = (fun ν : ℂ => ν ^ q) '' rootsSet Q) :
    ∀ μ ∈ rootsSet P, ‖μ‖ ≤ 1 := by
  have hQint := (int_coeffs_of_inf_root_powers hm hPmon hPdeg hinf).2
  let PC : ℂ[X] := P.map (algebraMap ℚ ℂ)
  have hPCmon : PC.Monic := hPmon.map (algebraMap ℚ ℂ)
  have hPCdeg : PC.natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hPdeg]
  have hPCcard : PC.roots.card = m :=
    IsAlgClosed.card_roots_eq_natDegree.trans hPCdeg
  have hPCne : PC.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h0
    rw [h0] at hPCcard
    simp at hPCcard
    omega
  let Mmax : ℝ := PC.roots.toFinset.sup' hPCne (fun μ => ‖μ‖)
  have hMmax_le : ∀ μ ∈ rootsSet P, ‖μ‖ ≤ Mmax := by
    intro μ hμ
    have hmem : μ ∈ PC.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((mem_rootsSet_iff_mem_roots hPmon μ).mp hμ)
    exact Finset.le_sup' (f := fun μ : ℂ => ‖μ‖) hmem
  have hMmax_mem : ∃ μ ∈ rootsSet P, ‖μ‖ = Mmax := by
    obtain ⟨μ, hμ, heq⟩ := Finset.exists_mem_eq_sup' hPCne (fun μ : ℂ => ‖μ‖)
    exact ⟨μ, (mem_rootsSet_iff_mem_roots hPmon μ).mpr (Multiset.mem_toFinset.mp hμ), heq.symm⟩
  let R : ℝ := max 1 Mmax
  have hR1 : 1 ≤ R := le_max_left 1 Mmax
  let B : ℤ := ⌈(1 + R) ^ m⌉
  let box : Finset (Fin m → ℤ) :=
    Fintype.piFinset (fun _ : Fin m => Finset.Icc (-B) B)
  have hseq : ∀ n : ℕ, ∃ q : ℕ, n ≤ q ∧ q.Prime ∧
      ∃ Q : ℚ[X], Q.Monic ∧ Q.natDegree = m ∧
        rootsSet P = (fun ν : ℂ => ν ^ q) '' rootsSet Q := hinf
  -- build strictly increasing sequence of primes of length box.card + 1
  have hbuild : ∀ k : ℕ, ∃ (qs : Fin k → ℕ) (Qs : Fin k → ℚ[X]),
      StrictMono qs ∧
      ∀ i : Fin k, (qs i).Prime ∧ (Qs i).Monic ∧ (Qs i).natDegree = m ∧
        rootsSet P = (fun ν : ℂ => ν ^ (qs i)) '' rootsSet (Qs i) := by
    intro k
    induction k with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨qs, Qs, hmono, hprop⟩ := ih
      let bound : ℕ := if hk : 0 < k then qs ⟨k - 1, by omega⟩ + 1 else 2
      obtain ⟨q, hqge, hq, Q, hQmon, hQdeg, hroots⟩ := hinf bound
      refine ⟨Fin.snoc qs q, Fin.snoc Qs Q, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro j hij
          exact absurd hij (not_lt_of_ge (Fin.le_last j))
        · intro j
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have hk : 0 < k := Nat.pos_of_ne_zero (by intro h0; subst h0; exact i'.elim0)
            have hbound : bound = qs ⟨k - 1, by omega⟩ + 1 := dif_pos hk
            have hle : qs i' ≤ qs ⟨k - 1, by omega⟩ := by
              by_cases heq : i' = ⟨k - 1, by omega⟩
              · rw [heq]
              · exact le_of_lt (hmono (show i' < ⟨k - 1, by omega⟩ by
                  apply Fin.lt_def.mpr
                  dsimp only
                  have := i'.isLt
                  have : i'.val ≠ k - 1 := fun h => heq (Fin.ext h)
                  omega))
            omega
          · intro hij
            simp only [Fin.snoc_castSucc]
            exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa using ⟨hq, hQmon, hQdeg, hroots⟩
        · simpa using hprop i'
  obtain ⟨qs, Qs, hmono, hprop⟩ := hbuild (box.card + 1)
  let enc : Fin (box.card + 1) → (Fin m → ℤ) := fun i j => ((Qs i).coeff j.val).num
  have henc_mem : ∀ i : Fin (box.card + 1), enc i ∈ box := by
    intro i
    obtain ⟨hq, hQmon, hQdeg, hroots⟩ := hprop i
    have hden := hQint (qs i) (Qs i) hq.pos hQmon hQdeg hroots
    have hQroots_le : ∀ ν ∈ ((Qs i).map (algebraMap ℚ ℂ)).roots, ‖ν‖ ≤ R := by
      intro ν hν
      have hνset : ν ∈ rootsSet (Qs i) := (mem_rootsSet_iff_mem_roots hQmon ν).mpr hν
      have hpow : ν ^ (qs i) ∈ rootsSet P := by rw [hroots]; exact ⟨ν, hνset, rfl⟩
      have hle : ‖ν‖ ^ (qs i) ≤ R := by
        rw [← norm_pow]
        exact le_trans (hMmax_le _ hpow) (le_max_right 1 Mmax)
      by_contra hgt
      push Not at hgt
      have h1 : 1 < ‖ν‖ := lt_of_le_of_lt hR1 hgt
      have h2 : R < ‖ν‖ ^ (qs i) := lt_of_lt_of_le hgt
        (le_self_pow₀ (le_of_lt h1) hq.ne_zero)
      linarith
    have hQmonC : ((Qs i).map (algebraMap ℚ ℂ)).Monic := hQmon.map (algebraMap ℚ ℂ)
    have hQdegC : ((Qs i).map (algebraMap ℚ ℂ)).natDegree = m := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hQdeg]
    have hcoeff_bd := coeff_norm_le_of_roots_le hQmonC hQdegC hR1 hQroots_le
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hbd := hcoeff_bd j.val
    rw [Polynomial.coeff_map] at hbd
    have hq_eq : ((Qs i).coeff j.val : ℚ) = (((Qs i).coeff j.val).num : ℚ) := by
      have h1 := Rat.num_div_den ((Qs i).coeff j.val)
      rw [hden j.val, Nat.cast_one, div_one] at h1
      exact h1.symm
    have hcast : (algebraMap ℚ ℂ) ((Qs i).coeff j.val) = (((Qs i).coeff j.val).num : ℂ) := by
      rw [hq_eq]; simp
    rw [hcast, Complex.norm_intCast] at hbd
    have hleB : |(enc i j : ℝ)| ≤ (B : ℝ) := le_trans hbd (Int.le_ceil _)
    have habs : |enc i j| ≤ B := by exact_mod_cast hleB
    exact abs_le.mp habs
  have hcard_lt : Fintype.card {x // x ∈ box} < Fintype.card (Fin (box.card + 1)) := by
    simp
  obtain ⟨i₁, i₂, hne, heq_enc⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (f := fun i => (⟨enc i, henc_mem i⟩ : {x // x ∈ box})) hcard_lt
  have henc_eq : enc i₁ = enc i₂ := congr_arg Subtype.val heq_enc
  clear heq_enc
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · exact this i₂ i₁ hne.symm henc_eq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  obtain ⟨hq₁, hQ₁mon, hQ₁deg, hroots₁⟩ := hprop i₁
  obtain ⟨hq₂, hQ₂mon, hQ₂deg, hroots₂⟩ := hprop i₂
  have hden₁ := hQint (qs i₁) (Qs i₁) hq₁.pos hQ₁mon hQ₁deg hroots₁
  have hden₂ := hQint (qs i₂) (Qs i₂) hq₂.pos hQ₂mon hQ₂deg hroots₂
  have hQeq : Qs i₁ = Qs i₂ := by
    ext k
    by_cases hkm : k < m
    · have h1 := Rat.num_div_den ((Qs i₁).coeff k)
      have h2 := Rat.num_div_den ((Qs i₂).coeff k)
      rw [hden₁ k, Nat.cast_one, div_one] at h1
      rw [hden₂ k, Nat.cast_one, div_one] at h2
      rw [← h1, ← h2]
      have hnum : enc i₁ ⟨k, hkm⟩ = enc i₂ ⟨k, hkm⟩ := congr_fun henc_eq ⟨k, hkm⟩
      exact congr_arg Int.cast hnum
    · by_cases hkeq : k = m
      · subst hkeq
        rw [show (Qs i₁).coeff k = 1 by rw [← hQ₁deg]; exact hQ₁mon.coeff_natDegree,
          show (Qs i₂).coeff k = 1 by rw [← hQ₂deg]; exact hQ₂mon.coeff_natDegree]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hqlt : qs i₁ < qs i₂ := hmono hlt
  -- Now compare Mmax with max norm of roots of Qs i₁
  let QC : ℂ[X] := (Qs i₁).map (algebraMap ℚ ℂ)
  have hQCdeg : QC.natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hQ₁deg]
  have hQCcard : QC.roots.card = m :=
    IsAlgClosed.card_roots_eq_natDegree.trans hQCdeg
  have hQCne : QC.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h0
    rw [h0] at hQCcard
    simp at hQCcard
    omega
  let Nmax : ℝ := QC.roots.toFinset.sup' hQCne (fun ν => ‖ν‖)
  have hNmax_le : ∀ ν ∈ rootsSet (Qs i₁), ‖ν‖ ≤ Nmax := by
    intro ν hν
    exact Finset.le_sup' (f := fun ν : ℂ => ‖ν‖)
      (Multiset.mem_toFinset.mpr ((mem_rootsSet_iff_mem_roots hQ₁mon ν).mp hν))
  have hNmax_mem : ∃ ν ∈ rootsSet (Qs i₁), ‖ν‖ = Nmax := by
    obtain ⟨ν, hν, heq⟩ := Finset.exists_mem_eq_sup' hQCne (fun ν : ℂ => ‖ν‖)
    exact ⟨ν, (mem_rootsSet_iff_mem_roots hQ₁mon ν).mpr (Multiset.mem_toFinset.mp hν), heq.symm⟩
  have hNmax_nn : 0 ≤ Nmax := by
    obtain ⟨ν, _, hν⟩ := hNmax_mem; rw [← hν]; exact norm_nonneg ν
  have hMmax_eq : ∀ (q : ℕ), rootsSet P = (fun ν : ℂ => ν ^ q) '' rootsSet (Qs i₁) →
      Mmax = Nmax ^ q := by
    intro q hreq
    apply le_antisymm
    · obtain ⟨μ, hμ, hμeq⟩ := hMmax_mem
      rw [hreq] at hμ
      rcases hμ with ⟨ν, hν, rfl⟩
      rw [← hμeq, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg ν) (hNmax_le ν hν) q
    · obtain ⟨ν, hν, hνeq⟩ := hNmax_mem
      have hpow : ν ^ q ∈ rootsSet P := by rw [hreq]; exact ⟨ν, hν, rfl⟩
      rw [← hνeq, ← norm_pow]
      exact hMmax_le (ν ^ q) hpow
  have hpow1 : Mmax = Nmax ^ qs i₁ := hMmax_eq (qs i₁) hroots₁
  have hpow2 : Mmax = Nmax ^ qs i₂ := hMmax_eq (qs i₂) (hQeq ▸ hroots₂)
  have hNle1 : Nmax ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hlt_pow : Nmax ^ qs i₁ < Nmax ^ qs i₂ := pow_lt_pow_right₀ hgt hqlt
    linarith
  have hMle1 : Mmax ≤ 1 := by
    rw [hpow1]
    exact pow_le_one₀ hNmax_nn hNle1
  intro μ hμ
  exact le_trans (hMmax_le μ hμ) hMle1

private lemma exists_uniform_exp (m : ℕ) (hm : 0 < m) :
    ∃ E : ℕ, 0 < E ∧
      ∀ M : Matrix (Fin m) (Fin m) ℚ,
        IsUnit M →
        (∀ k : ℕ, (M.charpoly.coeff k).den = 1) →
        (∀ μ ∈ rootsSet M.charpoly, ‖μ‖ ≤ 1) →
        ∀ μ ∈ rootsSet M.charpoly, μ ^ E = 1 := by
  let B : ℤ := (2 : ℤ) ^ m
  let coeffsBox : Finset (Fin m → ℤ) :=
    Fintype.piFinset (fun _ : Fin m => Finset.Icc (-B) B)
  let mkPoly : (Fin m → ℤ) → ℂ[X] := fun c =>
    Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (c j : ℂ) * Polynomial.X ^ j.val
  let U : Finset ℂ := coeffsBox.biUnion (fun c => (mkPoly c).roots.toFinset)
  let E : ℕ := U.card.factorial
  refine ⟨E, Nat.factorial_pos _, ?_⟩
  intro M hMunit hMden hMnorm α hα
  have hα_ne : α ≠ 0 := by
    intro h0
    subst h0
    have hMC : M.charpoly.map (algebraMap ℚ ℂ) = (M.map (algebraMap ℚ ℂ)).charpoly :=
      (Matrix.charpoly_map M (algebraMap ℚ ℂ)).symm
    have hdet0 : ((M.map (algebraMap ℚ ℂ)) - (0 : ℂ) • 1).det = 0 := by
      rw [← isRoot_charpoly_iff_det_sub_eq_zero, ← hMC]
      exact hα
    simp only [zero_smul, sub_zero] at hdet0
    have hdetQ : (algebraMap ℚ ℂ) M.det = 0 := by
      have : (M.map (algebraMap ℚ ℂ)).det = (algebraMap ℚ ℂ) M.det :=
        (RingHom.map_det (algebraMap ℚ ℂ) M).symm
      rw [← this]
      exact hdet0
    have hdetQ0 : M.det = 0 := (algebraMap ℚ ℂ).injective (by simpa using hdetQ)
    have hdetu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMunit
    exact hdetu.ne_zero hdetQ0
  -- Show α ^ t ∈ U for all t ≥ 1
  have hpow_mem : ∀ t : ℕ, 0 < t → α ^ t ∈ U := by
    intro t ht
    let P : ℚ[X] := (M ^ t).charpoly
    have hPmon : P.Monic := Matrix.charpoly_monic (M ^ t)
    have hPdeg : P.natDegree = m := by simp [P]
    have hProots_norm : ∀ μ ∈ rootsSet P, ‖μ‖ ≤ 1 := by
      intro μ hμ
      rcases (isRoot_charpoly_pow_iff M ht μ).mp hμ with ⟨ν, rfl, hν⟩
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg ν) (hMnorm ν hν)
    have hPden : ∀ k : ℕ, (P.coeff k).den = 1 := by
      apply den_eq_one_of_scaledSlope_zero hPmon hPdeg
      intro ℓ hℓ
      have hMslope0 : ∀ j ∈ Finset.Icc 1 m, 1 * denExp ℓ (M.charpoly.coeff (m - j)) ≤ j * 0 := by
        intro j _
        simp [denExp, hMden]
      have hMdeg : M.charpoly.natDegree = m := by simp
      have hMroots_int := (slope_iff_roots_isIntegral hℓ (Matrix.charpoly_monic M)
        hMdeg hm Nat.one_pos).mp hMslope0
      have hProots_int : ∀ μ ∈ rootsSet P, IsIntegral (Zloc ℓ hℓ) ((ℓ : ℂ) ^ 0 * μ ^ 1) := by
        intro μ hμ
        rcases (isRoot_charpoly_pow_iff M ht μ).mp hμ with ⟨ν, rfl, hν⟩
        have hνint := hMroots_int ν hν
        simp only [pow_zero, one_mul, pow_one] at hνint ⊢
        exact hνint.pow t
      have hPslope := (slope_iff_roots_isIntegral hℓ hPmon hPdeg hm Nat.one_pos).mpr hProots_int
      have hle := (scaledSlope_le_iff P 1 0).mpr hPslope
      simp only [one_mul, mul_zero] at hle
      exact Nat.eq_zero_of_le_zero hle
    let c : Fin m → ℤ := fun j => (P.coeff j.val).num
    have hc_mem : c ∈ coeffsBox := by
      have hPmonC : (P.map (algebraMap ℚ ℂ)).Monic := hPmon.map (algebraMap ℚ ℂ)
      have hPdegC : (P.map (algebraMap ℚ ℂ)).natDegree = m := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hPdeg]
      have hbd := coeff_norm_le_of_roots_le hPmonC hPdegC (le_refl 1)
        (fun μ hμ => hProots_norm μ ((mem_rootsSet_iff_mem_roots hPmon μ).mpr hμ))
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have hbj := hbd j.val
      rw [Polynomial.coeff_map] at hbj
      have hq_eq : (P.coeff j.val : ℚ) = ((P.coeff j.val).num : ℚ) := by
        have h1 := Rat.num_div_den (P.coeff j.val)
        rw [hPden j.val, Nat.cast_one, div_one] at h1
        exact h1.symm
      have hcast : (algebraMap ℚ ℂ) (P.coeff j.val) = ((P.coeff j.val).num : ℂ) := by
        rw [hq_eq]; simp
      rw [hcast, Complex.norm_intCast] at hbj
      have h11 : (1 + 1 : ℝ) ^ m = (B : ℝ) := by norm_num [B]
      rw [h11] at hbj
      have habs : |c j| ≤ B := by exact_mod_cast hbj
      exact abs_le.mp habs
    have hPeq : P.map (algebraMap ℚ ℂ) = mkPoly c := by
      ext k
      simp only [mkPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_map]
      by_cases hkm : k < m
      · have hne : k ≠ m := ne_of_lt hkm
        rw [if_neg hne, zero_add]
        have hsum : ∑ j : Fin m, (if k = j.val then (c j : ℂ) else 0) = (c ⟨k, hkm⟩ : ℂ) := by
          rw [Finset.sum_eq_single ⟨k, hkm⟩]
          · simp
          · intro j _ hj
            rw [if_neg (fun h => hj (Fin.ext h.symm))]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]
        have h1 := Rat.num_div_den (P.coeff k)
        rw [hPden k, Nat.cast_one, div_one] at h1
        change (algebraMap ℚ ℂ) (P.coeff k) = ((P.coeff k).num : ℂ)
        rw [← h1]; simp
      · by_cases hkeq : k = m
        · subst hkeq
          rw [if_pos rfl]
          have hsum : ∑ j : Fin k, (if k = j.val then (c j : ℂ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            rw [if_neg (ne_of_gt j.isLt)]
          rw [hsum, add_zero, ← hPdeg, hPmon.coeff_natDegree, map_one]
        · rw [if_neg hkeq, zero_add]
          have hsum : ∑ j : Fin m, (if k = j.val then (c j : ℂ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            rw [if_neg (by omega)]
          rw [hsum, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    rw [Finset.mem_biUnion]
    refine ⟨c, hc_mem, ?_⟩
    rw [Multiset.mem_toFinset, ← hPeq]
    have hαt : α ^ t ∈ rootsSet P := (isRoot_charpoly_pow_iff M ht (α ^ t)).mpr ⟨α, rfl, hα⟩
    exact (mem_rootsSet_iff_mem_roots hPmon (α ^ t)).mp hαt
  have hcard_lt : Fintype.card {x // x ∈ U} < Fintype.card (Fin (U.card + 1)) := by simp
  obtain ⟨i₁, i₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (f := fun i : Fin (U.card + 1) =>
        (⟨α ^ (i.val + 1), hpow_mem (i.val + 1) (Nat.succ_pos _)⟩ : {x // x ∈ U})) hcard_lt
  have hpow_eq : α ^ (i₁.val + 1) = α ^ (i₂.val + 1) := congr_arg Subtype.val heq
  clear heq
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · exact this i₂ i₁ hne.symm hpow_eq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hd_pos : 1 ≤ i₂.val - i₁.val := by
    have : i₁.val < i₂.val := hlt; omega
  have hd_le : i₂.val - i₁.val ≤ U.card := by
    have := i₂.isLt; omega
  have h1 : α ^ (i₂.val - i₁.val) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero (i₁.val + 1) hα_ne)
    rw [← pow_add, mul_one]
    have hadd : i₁.val + 1 + (i₂.val - i₁.val) = i₂.val + 1 := by
      have : i₁.val < i₂.val := hlt; omega
    rw [hadd, hpow_eq]
  have hdvd : (i₂.val - i₁.val) ∣ E := Nat.dvd_factorial hd_pos hd_le
  rcases hdvd with ⟨r, hr⟩
  rw [hr, pow_mul, h1, one_pow]

/-! ### Section 4: Trace bound and final contradiction -/

private lemma norm_trace_le_of_roots_norm_le_one {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℚ)
    (hroots : ∀ μ ∈ rootsSet M.charpoly, ‖μ‖ ≤ 1) :
    ‖(M.trace : ℂ)‖ ≤ (m : ℝ) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let MC : Matrix (Fin m) (Fin m) ℂ := M.map (algebraMap ℚ ℂ)
  have htrC : (M.trace : ℂ) = MC.trace := by
    simp [MC, Matrix.trace, Matrix.diag]
  have hcharC : M.charpoly.map (algebraMap ℚ ℂ) = MC.charpoly :=
    (Matrix.charpoly_map M (algebraMap ℚ ℂ)).symm
  have hmon : MC.charpoly.Monic := Matrix.charpoly_monic MC
  have hdeg : MC.charpoly.natDegree = m := by simp
  have hcard : MC.charpoly.roots.card = m :=
    IsAlgClosed.card_roots_eq_natDegree.trans hdeg
  have hprod : (MC.charpoly.roots.map (fun α => Polynomial.X - Polynomial.C α)).prod = MC.charpoly :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (hcard.trans hdeg.symm)
  have hcoeff_sum : ∀ s : Multiset ℂ, 0 < s.card →
      ((s.map (fun α => Polynomial.X - Polynomial.C α)).prod).coeff (s.card - 1) = -s.sum := by
    intro s
    refine Multiset.induction_on s ?_ ?_
    · intro h; simp at h
    · intro a s ih _
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_sub_cancel,
        Multiset.sum_cons]
      set F := (s.map (fun α => Polynomial.X - Polynomial.C α)).prod
      have hFmon : F.Monic :=
        Polynomial.monic_multiset_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)
      have hFdeg : F.natDegree = s.card := by
        rw [Polynomial.natDegree_multiset_prod_of_monic _ (fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨b, _, rfl⟩
          exact Polynomial.monic_X_sub_C b)]
        simp
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hFc : F.coeff s.card = 1 := by
        rw [← hFdeg]; exact hFmon.coeff_natDegree
      by_cases hs : s.card = 0
      · have hs0 : s = 0 := Multiset.card_eq_zero.mp hs
        subst hs0
        simp [F]
      · have hspos : 0 < s.card := Nat.pos_of_ne_zero hs
        have hX : (Polynomial.X * F).coeff s.card = F.coeff (s.card - 1) := by
          cases hsc : s.card with
          | zero => omega
          | succ k => simp
        rw [hX, ih hspos, hFc, mul_one]
        ring
  have htr_eq : MC.trace = MC.charpoly.roots.sum := by
    have h1 := Matrix.trace_eq_neg_charpoly_coeff MC
    simp only [Fintype.card_fin] at h1
    have h2 := hcoeff_sum MC.charpoly.roots (by omega)
    rw [hprod, hcard] at h2
    rw [h1, h2, neg_neg]
  rw [htrC, htr_eq]
  have hsum_le : ∀ s : Multiset ℂ, (∀ α ∈ s, ‖α‖ ≤ 1) → ‖s.sum‖ ≤ (s.card : ℝ) := by
    intro s
    refine Multiset.induction_on s ?_ ?_
    · intro _; simp
    · intro a s ih hall
      simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      have ha : ‖a‖ ≤ 1 := hall a (Multiset.mem_cons_self a s)
      have ih' := ih (fun α hα => hall α (Multiset.mem_cons_of_mem hα))
      calc ‖a + s.sum‖ ≤ ‖a‖ + ‖s.sum‖ := norm_add_le _ _
        _ ≤ 1 + (s.card : ℝ) := add_le_add ha ih'
        _ = (s.card : ℝ) + 1 := add_comm _ _
  have hle := hsum_le MC.charpoly.roots (fun α hα => by
    apply hroots α
    change (M.charpoly.map (algebraMap ℚ ℂ)).IsRoot α
    rw [hcharC]
    exact Polynomial.isRoot_of_mem_roots hα)
  rwa [hcard] at hle

private lemma trace_stepEnd_bound {P : DiscreteDynSys → Prop}
    (H : RationalHomologyTheory P) (hX : P X2) (k : ℕ)
    [FiniteDimensional ℚ (H.obj k X2 hX)] (n : ℕ) (hn : 0 < n) :
    ‖(LinearMap.trace ℚ (H.obj k X2 hX)
        ((H.map k hX hX (DiscreteDynSys.Hom.stepEnd X2)) ^ n) : ℂ)‖ ≤
      (Module.finrank ℚ (H.obj k X2 hX) : ℝ) := by
  set m := Module.finrank ℚ (H.obj k X2 hX)
  by_cases hm : m = 0
  · have : Subsingleton (H.obj k X2 hX) :=
      Module.finrank_zero_iff.mp hm
    have h0 : LinearMap.trace ℚ (H.obj k X2 hX)
        ((H.map k hX hX (DiscreteDynSys.Hom.stepEnd X2)) ^ n) = 0 := by
      have heq : (H.map k hX hX (DiscreteDynSys.Hom.stepEnd X2)) ^ n = 0 :=
        Subsingleton.elim _ _
      rw [heq, map_zero]
    rw [h0, hm]
    simp
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    let bas : Module.Basis (Fin m) ℚ (H.obj k X2 hX) := Module.finBasis ℚ (H.obj k X2 hX)
    let mat : DiscreteDynSys.Hom X2 X2 → Matrix (Fin m) (Fin m) ℚ :=
      fun f => LinearMap.toMatrix bas bas (H.map k hX hX f)
    have hmat_id : mat (DiscreteDynSys.Hom.id X2) = 1 := by
      simp [mat, H.map_id]
    have hmat_comp : ∀ g f : DiscreteDynSys.Hom X2 X2,
        mat (g.comp f) = mat g * mat f := by
      intro g f
      change LinearMap.toMatrix bas bas (H.map k hX hX (g.comp f)) = _
      rw [H.map_comp, LinearMap.toMatrix_comp bas bas bas]
    have hmat_phi_pow : ∀ (r : ℕ → ℕ) (t : ℕ),
        (mat (phi r)) ^ t = mat (phi (fun d => t * r d)) := by
      intro r t
      induction t with
      | zero =>
        simp [phi_zero, hmat_id]
      | succ t ih =>
        rw [pow_succ, ih, ← hmat_comp, phi_comp]
        congr 2
        funext d
        ring
    have hmat_phi_comm : ∀ r s : ℕ → ℕ, mat (phi r) * mat (phi s) = mat (phi s) * mat (phi r) := by
      intro r s
      rw [← hmat_comp, ← hmat_comp, phi_comp, phi_comp]
      congr 2
      funext d
      exact Nat.add_comm (r d) (s d)
    have hmat_phi_unit : ∀ r : ℕ → ℕ, IsUnit (mat (phi r)) := by
      intro r
      obtain ⟨s, hrs, hsr⟩ := phi_has_inv r
      refine ⟨⟨mat (phi r), mat (phi s), ?_, ?_⟩, rfl⟩
      · rw [← hmat_comp, hrs, hmat_id]
      · rw [← hmat_comp, hsr, hmat_id]
    obtain ⟨E, hEpos, hEprop⟩ := exists_uniform_exp m hmpos
    let Mstep : Matrix (Fin m) (Fin m) ℚ := mat (DiscreteDynSys.Hom.stepEnd X2)
    have hMstep_roots : ∀ α ∈ rootsSet Mstep.charpoly, ‖α‖ ≤ 1 := by
      have hME_inf : ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ q.Prime ∧
          ∃ Q : ℚ[X], Q.Monic ∧ Q.natDegree = m ∧
            rootsSet (Mstep ^ E).charpoly = (fun ν : ℂ => ν ^ q) '' rootsSet Q := by
        intro N
        obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes N
        obtain ⟨a, b, v, hab, hqv, hbp⟩ := exists_prime_decomp q hq
        have hMb_inf : ∀ L : ℕ, ∃ p : ℕ, L ≤ p ∧ p.Prime ∧
            ∃ Q : ℚ[X], Q.Monic ∧ Q.natDegree = m ∧
              rootsSet (mat (phi b)).charpoly = (fun ν : ℂ => ν ^ p) '' rootsSet Q := by
          intro L
          obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max L (q + 1))
          have hpq : p ≠ q := by omega
          obtain ⟨c, hpc⟩ := hbp p hp hpq
          refine ⟨p, le_trans (le_max_left _ _) hpge, hp, (mat (phi c)).charpoly,
            Matrix.charpoly_monic _, by simp, ?_⟩
          have hpow : mat (phi c) ^ p = mat (phi b) := by
            rw [hmat_phi_pow]
            congr 1
            exact phi_eq_of_modEq hpc
          ext μ
          rw [← hpow, isRoot_charpoly_pow_iff _ hp.pos μ]
          simp [Set.mem_image, and_comm]
        have hMb_den := (int_coeffs_of_inf_root_powers hmpos
          (Matrix.charpoly_monic (mat (phi b))) (by simp) hMb_inf).1
        have hMb_norm := roots_norm_le_one_of_inf_root_powers hmpos
          (Matrix.charpoly_monic (mat (phi b))) (by simp) hMb_inf
        have hMb_E : ∀ μ ∈ rootsSet (mat (phi b)).charpoly, μ ^ E = 1 :=
          hEprop (mat (phi b)) (hmat_phi_unit b) hMb_den hMb_norm
        have hMbE_unip : ∀ μ ∈ rootsSet (mat (phi b) ^ E).charpoly, μ = 1 := by
          intro μ hμ
          rcases (isRoot_charpoly_pow_iff _ hEpos μ).mp hμ with ⟨ν, rfl, hν⟩
          exact hMb_E ν hν
        have hstep_eq : Mstep = mat (phi b) * mat (phi a) := by
          rw [hmat_phi_comm b a, ← hmat_comp, hab]
        have hcomm_ba : Commute (mat (phi b)) (mat (phi a)) := hmat_phi_comm b a
        have hstepE : Mstep ^ E = (mat (phi b) ^ E) * (mat (phi a) ^ E) := by
          rw [hstep_eq]
          exact hcomm_ba.mul_pow E
        have hcommE : (mat (phi b) ^ E) * (mat (phi a) ^ E) =
            (mat (phi a) ^ E) * (mat (phi b) ^ E) :=
          (hcomm_ba.pow_left E).pow_right E
        have hMa_pow : mat (phi v) ^ q = mat (phi a) := by
          rw [hmat_phi_pow]
          congr 1
          exact phi_eq_of_modEq hqv
        have hMaE_pow : (mat (phi v) ^ E) ^ q = mat (phi a) ^ E := by
          rw [← pow_mul, mul_comm E q, pow_mul, hMa_pow]
        refine ⟨q, hqge, hq, (mat (phi v) ^ E).charpoly,
          Matrix.charpoly_monic _, by simp, ?_⟩
        rw [hstepE, isRoot_charpoly_mul_unipotent_iff hcommE hMbE_unip, ← hMaE_pow]
        ext μ
        rw [isRoot_charpoly_pow_iff _ hq.pos μ]
        simp [Set.mem_image, and_comm]
      have hME_norm := roots_norm_le_one_of_inf_root_powers hmpos
        (Matrix.charpoly_monic (Mstep ^ E)) (by simp) hME_inf
      intro α hα
      have hαE : α ^ E ∈ rootsSet (Mstep ^ E).charpoly :=
        (isRoot_charpoly_pow_iff Mstep hEpos (α ^ E)).mpr ⟨α, rfl, hα⟩
      have hle : ‖α‖ ^ E ≤ 1 := by
        rw [← norm_pow]; exact hME_norm (α ^ E) hαE
      by_contra hgt
      push Not at hgt
      have hgt1 : 1 < ‖α‖ ^ E := one_lt_pow₀ hgt hEpos.ne'
      linarith
    have hMstep_n_roots : ∀ μ ∈ rootsSet (Mstep ^ n).charpoly, ‖μ‖ ≤ 1 := by
      intro μ hμ
      rcases (isRoot_charpoly_pow_iff Mstep hn μ).mp hμ with ⟨α, rfl, hα⟩
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg α) (hMstep_roots α hα)
    have htr_eq : LinearMap.trace ℚ (H.obj k X2 hX)
        ((H.map k hX hX (DiscreteDynSys.Hom.stepEnd X2)) ^ n) = (Mstep ^ n).trace := by
      rw [LinearMap.trace_eq_matrix_trace ℚ bas]
      congr 1
      change (LinearMap.toMatrixAlgEquiv bas) ((H.map k hX hX (DiscreteDynSys.Hom.stepEnd X2)) ^ n) =
        ((LinearMap.toMatrixAlgEquiv bas) (H.map k hX hX (DiscreteDynSys.Hom.stepEnd X2))) ^ n
      exact map_pow _ _ n
    rw [htr_eq]
    exact norm_trace_le_of_roots_norm_le_one hmpos (Mstep ^ n) hMstep_n_roots

end MO10764Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_10764.main) := by
  rintro ⟨P, H, hG, _⟩
  obtain ⟨hX, hFin, hFD, N, _, hLef⟩ := hG MO10764Disproof.K2
  let C : ℕ := ∑ k ∈ Finset.range N, Module.finrank ℚ (H.obj k MO10764Disproof.X2 hX)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (C + 3)
  have hfix : 2 ^ p - 2 ≤ OMA.S_mo_10764.fixCount MO10764Disproof.X2 p :=
    MO10764Disproof.two_pow_sub_two_le_fixCount hp (hFin p hp.pos)
  have htr := hLef p hp.pos
  have hbd_complex : ‖(OMA.S_mo_10764.fixCount MO10764Disproof.X2 p : ℂ)‖ ≤ (C : ℝ) := by
    have htrC : (OMA.S_mo_10764.fixCount MO10764Disproof.X2 p : ℂ) =
        ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k *
          (LinearMap.trace ℚ (H.obj k MO10764Disproof.X2 hX)
            ((H.map k hX hX (OMA.S_mo_10764.DiscreteDynSys.Hom.stepEnd MO10764Disproof.X2)) ^ p) : ℂ) := by
      have h1 := congr_arg (algebraMap ℚ ℂ) htr
      simpa using h1
    rw [htrC]
    calc ‖∑ k ∈ Finset.range N, (-1 : ℂ) ^ k *
            (LinearMap.trace ℚ (H.obj k MO10764Disproof.X2 hX)
              ((H.map k hX hX (OMA.S_mo_10764.DiscreteDynSys.Hom.stepEnd MO10764Disproof.X2)) ^ p) : ℂ)‖
        ≤ ∑ k ∈ Finset.range N, ‖(-1 : ℂ) ^ k *
            (LinearMap.trace ℚ (H.obj k MO10764Disproof.X2 hX)
              ((H.map k hX hX (OMA.S_mo_10764.DiscreteDynSys.Hom.stepEnd MO10764Disproof.X2)) ^ p) : ℂ)‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.range N, ‖(LinearMap.trace ℚ (H.obj k MO10764Disproof.X2 hX)
            ((H.map k hX hX (OMA.S_mo_10764.DiscreteDynSys.Hom.stepEnd MO10764Disproof.X2)) ^ p) : ℂ)‖ := by
          apply Finset.sum_congr rfl
          intro k _
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      _ ≤ ∑ k ∈ Finset.range N, (Module.finrank ℚ (H.obj k MO10764Disproof.X2 hX) : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          have := hFD k
          exact MO10764Disproof.trace_stepEnd_bound H hX k p hp.pos
      _ = (C : ℝ) := by simp [C]
  have hfix_le_C : OMA.S_mo_10764.fixCount MO10764Disproof.X2 p ≤ C := by
    rw [Complex.norm_natCast] at hbd_complex
    exact_mod_cast hbd_complex
  have h2p : p < 2 ^ p := Nat.lt_two_pow_self
  omega

