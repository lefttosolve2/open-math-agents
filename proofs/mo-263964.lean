import OMAStatements.S_mo_263964
import Mathlib

namespace OMA.S_mo_263964

open Polynomial

private def basisSeq (lam : ℂ) (d : ℕ) : ℕ → ℂ :=
  fun n => (n.choose d : ℂ) * lam ^ (n - d)

private def shiftOp : Module.End ℂ (ℕ → ℂ) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def shiftSub (lam : ℂ) : Module.End ℂ (ℕ → ℂ) :=
  shiftOp - lam • (1 : Module.End ℂ (ℕ → ℂ))

private lemma shiftSub_apply (lam : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    shiftSub lam f n = f (n + 1) - lam * f n := rfl

private lemma shiftOp_pow_apply (m : ℕ) (f : ℕ → ℂ) (n : ℕ) :
    ((shiftOp ^ m) f) n = f (n + m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((shiftOp ^ m) f) (n + 1) = f (n + (m + 1))
    rw [ih, add_assoc, add_comm 1 m]

private lemma shiftSub_basisSeq_zero (lam : ℂ) :
    shiftSub lam (basisSeq lam 0) = 0 := by
  ext n
  rw [shiftSub_apply]
  simp only [Pi.zero_apply, basisSeq, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one,
    one_mul, pow_succ', sub_self]

private lemma shiftSub_basisSeq_succ (lam : ℂ) (d : ℕ) :
    shiftSub lam (basisSeq lam (d + 1)) = basisSeq lam d := by
  ext n
  rw [shiftSub_apply]
  dsimp only [basisSeq]
  by_cases hnd : n < d
  · have h1 : n + 1 < d + 1 := by omega
    have h2 : n < d + 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hnd, Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]
  · push Not at hnd
    by_cases heq : n = d
    · subst heq
      simp
    · have hgt : d + 1 ≤ n := by omega
      have hpow : lam * lam ^ (n - (d + 1)) = lam ^ (n - d) := by
        rw [← pow_succ', show n - (d + 1) + 1 = n - d by omega]
      have hch : ((n + 1).choose (d + 1) : ℂ) = (n.choose d : ℂ) + (n.choose (d + 1) : ℂ) := by
        exact_mod_cast Nat.choose_succ_succ n d
      rw [show n + 1 - (d + 1) = n - d by omega, hch]
      calc ((n.choose d : ℂ) + (n.choose (d + 1) : ℂ)) * lam ^ (n - d) -
            lam * ((n.choose (d + 1) : ℂ) * lam ^ (n - (d + 1)))
          = (n.choose d : ℂ) * lam ^ (n - d) +
            (n.choose (d + 1) : ℂ) * (lam ^ (n - d) - lam * lam ^ (n - (d + 1))) := by ring
        _ = (n.choose d : ℂ) * lam ^ (n - d) := by rw [hpow]; ring

private lemma shiftSub_pow_basisSeq_eq_zero (lam : ℂ) (d : ℕ) :
    ((shiftSub lam) ^ (d + 1)) (basisSeq lam d) = 0 := by
  induction d with
  | zero => simpa using shiftSub_basisSeq_zero lam
  | succ d ih =>
    rw [pow_succ, Module.End.mul_apply, shiftSub_basisSeq_succ]
    exact ih

private lemma shiftSub_pow_basisSeq_self (lam : ℂ) (d : ℕ) :
    ((shiftSub lam) ^ d) (basisSeq lam d) = basisSeq lam 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Module.End.mul_apply, shiftSub_basisSeq_succ]
    exact ih

private lemma shiftSub_pow_basisSeq_lt (lam : ℂ) {m d : ℕ} (hmd : m < d) :
    ((shiftSub lam) ^ d) (basisSeq lam m) = 0 := by
  have hd : d = (d - (m + 1)) + (m + 1) := by omega
  rw [hd, pow_add, Module.End.mul_apply, shiftSub_pow_basisSeq_eq_zero, map_zero]

private noncomputable abbrev V : Submodule ℂ (ℕ → ℂ) :=
  Submodule.span ℂ (Set.range fun p : ℂ × ℕ => basisSeq p.1 p.2)

private lemma basisSeq_mem_V (lam : ℂ) (d : ℕ) : basisSeq lam d ∈ V :=
  Submodule.subset_span ⟨(lam, d), rfl⟩

private lemma exists_preimage_shiftSub_basisSeq (lam mu : ℂ) (d : ℕ) :
    ∃ h ∈ V, shiftSub lam h = basisSeq mu d := by
  by_cases hlm : mu = lam
  · subst hlm
    exact ⟨basisSeq mu (d + 1), basisSeq_mem_V mu (d + 1), shiftSub_basisSeq_succ mu d⟩
  · have hne : mu - lam ≠ 0 := sub_ne_zero.2 hlm
    have hdecomp : shiftSub lam = shiftSub mu + (mu - lam) • (1 : Module.End ℂ (ℕ → ℂ)) := by
      ext f n
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, shiftSub_apply]
      ring
    induction d with
    | zero =>
      refine ⟨(mu - lam)⁻¹ • basisSeq mu 0, V.smul_mem _ (basisSeq_mem_V mu 0), ?_⟩
      rw [map_smul, hdecomp, LinearMap.add_apply, shiftSub_basisSeq_zero, zero_add,
        LinearMap.smul_apply, Module.End.one_apply, smul_smul, inv_mul_cancel₀ hne, one_smul]
    | succ d ih =>
      obtain ⟨h', hh'V, hh'eq⟩ := ih
      refine ⟨(mu - lam)⁻¹ • (basisSeq mu (d + 1) - h'),
        V.smul_mem _ (V.sub_mem (basisSeq_mem_V mu (d + 1)) hh'V), ?_⟩
      rw [map_smul, map_sub, hh'eq, hdecomp, LinearMap.add_apply, shiftSub_basisSeq_succ,
        LinearMap.smul_apply, Module.End.one_apply, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hne, one_smul]

private lemma mem_V_of_shiftSub_mem_V (lam : ℂ) (f : ℕ → ℂ)
    (hf : shiftSub lam f ∈ V) : f ∈ V := by
  have hex : ∃ h ∈ V, shiftSub lam h = shiftSub lam f := by
    refine Submodule.span_induction
      (p := fun g _ => ∃ h ∈ V, shiftSub lam h = g) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨mu, d⟩, rfl⟩
      exact exists_preimage_shiftSub_basisSeq lam mu d
    · exact ⟨0, V.zero_mem, map_zero _⟩
    · rintro x y _ _ ⟨hx, hxV, hxEq⟩ ⟨hy, hyV, hyEq⟩
      exact ⟨hx + hy, V.add_mem hxV hyV, by rw [map_add, hxEq, hyEq]⟩
    · rintro a x _ ⟨hx, hxV, hxEq⟩
      exact ⟨a • hx, V.smul_mem a hxV, by rw [map_smul, hxEq]⟩
  obtain ⟨h, hhV, hhEq⟩ := hex
  have hker : shiftSub lam (f - h) = 0 := by
    rw [map_sub, hhEq, sub_self]
  have hgeom : f - h = ((f - h) 0) • basisSeq lam 0 := by
    ext n
    induction n with
    | zero => simp [basisSeq]
    | succ n ih =>
      have hn := congrFun hker n
      rw [shiftSub_apply, Pi.zero_apply] at hn
      have hstep : (f - h) (n + 1) = lam * (f - h) n := sub_eq_zero.1 hn
      rw [hstep, ih]
      simp only [Pi.smul_apply, smul_eq_mul, basisSeq, Nat.choose_zero_right, Nat.sub_zero,
        Nat.cast_one, one_mul, pow_succ']
      ring
  have hf_eq : f = h + (f - h) := by abel
  rw [hf_eq, hgeom]
  exact V.add_mem hhV (V.smul_mem _ (basisSeq_mem_V lam 0))

private lemma mem_V_of_aeval_eq_zero :
    ∀ (k : ℕ) (P : Polynomial ℂ), P ≠ 0 → P.natDegree ≤ k →
      ∀ f : ℕ → ℂ, Polynomial.aeval shiftOp P f = 0 → f ∈ V := by
  intro k
  induction k with
  | zero =>
    intro P hP hdeg f hf
    have hPeq : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hc0 : P.coeff 0 ≠ 0 := by
      intro hc
      apply hP
      rw [hPeq, hc, map_zero]
    rw [hPeq, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at hf
    have hf0 : P.coeff 0 • f = 0 := by simpa using hf
    have : f = 0 := (smul_eq_zero.1 hf0).resolve_left hc0
    rw [this]
    exact V.zero_mem
  | succ k ih =>
    intro P hP hdeg f hf
    by_cases h0 : P.natDegree = 0
    · exact ih P hP (by omega) f hf
    · have hpos : 0 < P.degree := Polynomial.degree_pos_of_ne_zero_of_nonunit hP (by
        intro hu
        exact h0 (Polynomial.natDegree_eq_zero_of_isUnit hu))
      obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root P (ne_of_gt hpos)
      have hdvd : Polynomial.X - Polynomial.C lam ∣ P := Polynomial.dvd_iff_isRoot.2 hlam
      obtain ⟨Q, hQeq⟩ := hdvd
      have hQne : Q ≠ 0 := by
        intro hQ0; rw [hQ0, mul_zero] at hQeq; exact hP hQeq
      have hQdeg : Q.natDegree ≤ k := by
        have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero lam) hQne
        rw [← hQeq, Polynomial.natDegree_X_sub_C] at hmul
        omega
      have hQeval : Polynomial.aeval shiftOp Q (shiftSub lam f) = 0 := by
        have hX : Polynomial.aeval shiftOp (Polynomial.X - Polynomial.C lam) = shiftSub lam := by
          simp [shiftSub, Algebra.algebraMap_eq_smul_one]
        have hcomp : Polynomial.aeval shiftOp P =
            Polynomial.aeval shiftOp Q * Polynomial.aeval shiftOp (Polynomial.X - Polynomial.C lam) := by
          rw [hQeq, mul_comm, map_mul]
        rw [hcomp, hX, Module.End.mul_apply] at hf
        exact hf
      exact mem_V_of_shiftSub_mem_V lam f (ih Q hQne hQdeg _ hQeval)

private lemma LinRec_mem_V {f : ℕ → ℂ} (hf : LinRec f) : f ∈ V := by
  obtain ⟨r, c, hc⟩ := hf
  let P : Polynomial ℂ := Polynomial.X ^ r - ∑ i : Fin r, Polynomial.C (c i) * Polynomial.X ^ i.val
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff r) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcoeff
    have hsum0 : ∑ i : Fin r, c i * (if r = i.val then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [ne_of_gt i.isLt]
    rw [hsum0, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hPzero : Polynomial.aeval shiftOp P f = 0 := by
    ext n
    simp only [P, map_sub, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      LinearMap.sub_apply, LinearMap.sum_apply, Pi.sub_apply, Pi.zero_apply,
      Finset.sum_apply, shiftOp_pow_apply]
    have hsum : ∑ i : Fin r, ((algebraMap ℂ (Module.End ℂ (ℕ → ℂ))) (c i) * shiftOp ^ i.val) f n =
        ∑ i : Fin r, c i * f (n + i.val) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply,
        Pi.smul_apply, smul_eq_mul, shiftOp_pow_apply]
    rw [hsum, hc n, sub_self]
  exact mem_V_of_aeval_eq_zero P.natDegree P hPne le_rfl f hPzero

private lemma aeval_sub_basisSeq (lam : ℂ) :
    ∀ (Q : Polynomial ℂ) (m : ℕ),
      ∃ g ∈ Submodule.span ℂ ((fun k : ℕ => basisSeq lam k) '' Set.Iio m),
        Polynomial.aeval shiftOp Q (basisSeq lam m) = Q.eval lam • basisSeq lam m + g := by
  intro Q
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro m
    obtain ⟨gp, hgp, hpeq⟩ := ihp m
    obtain ⟨gq, hgq, hqeq⟩ := ihq m
    refine ⟨gp + gq, Submodule.add_mem _ hgp hgq, ?_⟩
    rw [map_add, LinearMap.add_apply, hpeq, hqeq, Polynomial.eval_add, add_smul]
    abel
  | monomial n a =>
    intro m
    have hX : ∀ k : ℕ, ∃ g ∈ Submodule.span ℂ ((fun j : ℕ => basisSeq lam j) '' Set.Iio k),
        shiftOp (basisSeq lam k) = lam • basisSeq lam k + g := by
      intro k
      cases k with
      | zero =>
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        have h := shiftSub_basisSeq_zero lam
        have : shiftOp (basisSeq lam 0) - lam • basisSeq lam 0 = 0 := h
        rw [sub_eq_zero.1 this, add_zero]
      | succ k =>
        refine ⟨basisSeq lam k, Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩, ?_⟩
        have h : shiftOp (basisSeq lam (k + 1)) - lam • basisSeq lam (k + 1) = basisSeq lam k :=
          shiftSub_basisSeq_succ lam k
        rw [← h]; abel
    have hpow : ∀ r k : ℕ, ∃ g ∈ Submodule.span ℂ ((fun j : ℕ => basisSeq lam j) '' Set.Iio k),
        (shiftOp ^ r) (basisSeq lam k) = lam ^ r • basisSeq lam k + g := by
      intro r
      induction r with
      | zero =>
        intro k
        exact ⟨0, Submodule.zero_mem _, by simp⟩
      | succ r ihr =>
        intro k
        obtain ⟨g1, hg1, h1⟩ := ihr k
        obtain ⟨g2, hg2, h2⟩ := hX k
        have hspan_closed : ∀ y ∈ Submodule.span ℂ ((fun j : ℕ => basisSeq lam j) '' Set.Iio k),
            shiftOp y ∈ Submodule.span ℂ ((fun j : ℕ => basisSeq lam j) '' Set.Iio k) := by
          intro y hy
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨j, hj, rfl⟩
            obtain ⟨gj, hgj, hjeq⟩ := hX j
            rw [hjeq]
            have hsub : Submodule.span ℂ ((fun t : ℕ => basisSeq lam t) '' Set.Iio j) ≤
                Submodule.span ℂ ((fun t : ℕ => basisSeq lam t) '' Set.Iio k) :=
              Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_of_lt hj)))
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩))
              (hsub hgj)
          · rw [map_zero]; exact Submodule.zero_mem _
          · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
        refine ⟨lam ^ r • g2 + shiftOp g1,
          Submodule.add_mem _ (Submodule.smul_mem _ _ hg2) (hspan_closed g1 hg1), ?_⟩
        rw [pow_succ', Module.End.mul_apply, h1, map_add, map_smul, h2, smul_add, smul_smul,
          ← pow_succ]
        abel
    obtain ⟨g, hg, heq⟩ := hpow n m
    refine ⟨a • g, Submodule.smul_mem _ a hg, ?_⟩
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, heq, smul_add, smul_smul, Polynomial.eval_monomial]

private lemma basisSeq_linearIndependent :
    LinearIndependent ℂ (fun p : ℂ × ℕ => basisSeq p.1 p.2) := by
  rw [linearIndependent_iff']
  intro s c hsum
  by_contra hnot
  push Not at hnot
  obtain ⟨q0, hq0s, hq0ne⟩ := hnot
  let lam : ℂ := q0.1
  let ds : Finset ℕ := (s.filter (fun p => p.1 = lam ∧ c p ≠ 0)).image Prod.snd
  have hds_ne : ds.Nonempty := by
    refine ⟨q0.2, Finset.mem_image.2 ⟨q0, Finset.mem_filter.2 ⟨hq0s, rfl, hq0ne⟩, rfl⟩⟩
  let d : ℕ := ds.max' hds_ne
  have hd_mem : (lam, d) ∈ s ∧ c (lam, d) ≠ 0 := by
    have hmem := Finset.mem_image.1 (Finset.max'_mem ds hds_ne)
    rcases hmem with ⟨⟨mu, m⟩, hfilt, rfl⟩
    have hf := Finset.mem_filter.1 hfilt
    have hmu : mu = lam := hf.2.1
    subst hmu
    exact ⟨hf.1, hf.2.2⟩
  have hd_max : ∀ m : ℕ, (lam, m) ∈ s → c (lam, m) ≠ 0 → m ≤ d := by
    intro m hm hcm
    exact Finset.le_max' ds m (Finset.mem_image.2 ⟨(lam, m), Finset.mem_filter.2 ⟨hm, rfl, hcm⟩, rfl⟩)
  let others : Finset ℂ := (s.image Prod.fst).filter (fun mu => mu ≠ lam)
  let M : ℕ := s.sup Prod.snd + 1
  let Q : Polynomial ℂ := ∏ mu ∈ others, (Polynomial.X - Polynomial.C mu) ^ M
  have hQeval : Q.eval lam ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun mu hmu => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hne : mu ≠ lam := (Finset.mem_filter.1 hmu).2
    exact pow_ne_zero M (sub_ne_zero.2 hne.symm)
  have hQ_kills_other : ∀ p ∈ s, p.1 ≠ lam → Polynomial.aeval shiftOp Q (basisSeq p.1 p.2) = 0 := by
    intro p hp hne
    have hp_mem : p.1 ∈ others :=
      Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨p, hp, rfl⟩, hne⟩
    have hle : p.2 + 1 ≤ M := Nat.succ_le_succ (Finset.le_sup (f := Prod.snd) hp)
    have hdvd : (Polynomial.X - Polynomial.C p.1) ^ (p.2 + 1) ∣ Q :=
      dvd_trans (pow_dvd_pow _ hle) (Finset.dvd_prod_of_mem _ hp_mem)
    obtain ⟨R, hReq⟩ := hdvd
    have hX : Polynomial.aeval shiftOp ((Polynomial.X - Polynomial.C p.1) ^ (p.2 + 1)) =
        (shiftSub p.1) ^ (p.2 + 1) := by
      simp [shiftSub, Algebra.algebraMap_eq_smul_one]
    rw [hReq, mul_comm, map_mul, Module.End.mul_apply, hX,
      shiftSub_pow_basisSeq_eq_zero, map_zero]
  have hT_zero : ((shiftSub lam) ^ d)
      (Polynomial.aeval shiftOp Q (∑ p ∈ s, c p • basisSeq p.1 p.2)) = 0 := by
    rw [hsum, map_zero, map_zero]
  rw [map_sum, map_sum] at hT_zero
  have hterm : ∀ p ∈ s,
      ((shiftSub lam) ^ d) (Polynomial.aeval shiftOp Q (c p • basisSeq p.1 p.2)) =
        if p = (lam, d) then (c (lam, d) * Q.eval lam) • basisSeq lam 0 else 0 := by
    intro p hp
    rw [map_smul, map_smul]
    by_cases hpq : p = (lam, d)
    · subst hpq
      simp only [↓reduceIte]
      obtain ⟨g, hg, hQeq⟩ := aeval_sub_basisSeq lam Q d
      rw [hQeq, map_add, map_smul, shiftSub_pow_basisSeq_self]
      have hg0 : ((shiftSub lam) ^ d) g = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨k, hk, rfl⟩
          exact shiftSub_pow_basisSeq_lt lam hk
        · exact map_zero _
        · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
        · intro a x _ hx; rw [map_smul, hx, smul_zero]
      rw [hg0, add_zero, smul_smul]
    · simp only [hpq, ↓reduceIte]
      by_cases hpl : p.1 = lam
      · by_cases hcp : c p = 0
        · rw [hcp, zero_smul]
        · have hplt : p.2 < d := by
            have hle : p.2 ≤ d := hd_max p.2 (by rwa [← hpl]) (by rwa [← hpl])
            have hne : p.2 ≠ d := by
              intro hEq
              apply hpq
              exact Prod.ext hpl hEq
            omega
          obtain ⟨g, hg, hQeq⟩ := aeval_sub_basisSeq lam Q p.2
          have hp_eq : basisSeq p.1 p.2 = basisSeq lam p.2 := by rw [hpl]
          rw [hp_eq, hQeq, map_add, map_smul, shiftSub_pow_basisSeq_lt lam hplt, smul_zero, zero_add]
          have hg0 : ((shiftSub lam) ^ d) g = 0 := by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
            · rintro _ ⟨k, hk, rfl⟩
              exact shiftSub_pow_basisSeq_lt lam (lt_trans hk hplt)
            · exact map_zero _
            · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
            · intro a x _ hx; rw [map_smul, hx, smul_zero]
          rw [hg0, smul_zero]
      · rw [hQ_kills_other p hp hpl, map_zero, smul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hd_mem.1] at hT_zero
  have h0 := congrFun hT_zero 0
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, basisSeq, Nat.choose_zero_right,
    Nat.sub_zero, Nat.cast_one, pow_zero, mul_one] at h0
  exact mul_ne_zero hd_mem.2 hQeval h0

private lemma nat_choose_triple (n a b j : ℕ) (_h : a + b + j ≤ n) :
    n.choose (a + j) * (a + j).choose a * (n - (a + j)).choose b =
      n.choose (a + b) * (a + b).choose a * (n - (a + b)).choose j := by
  have h1 : n.choose (a + j) * (a + j).choose a = n.choose a * (n - a).choose j := by
    have := Nat.choose_mul (n := n) (k := a + j) (s := a) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  have h2 : n.choose (a + b) * (a + b).choose a = n.choose a * (n - a).choose b := by
    have := Nat.choose_mul (n := n) (k := a + b) (s := a) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  have h3 : (n - a).choose j * (n - (a + j)).choose b = (n - a).choose b * (n - (a + b)).choose j := by
    have ha : (n - a).choose (j + b) * (j + b).choose j = (n - a).choose j * (n - a - j).choose b := by
      have := Nat.choose_mul (n := n - a) (k := j + b) (s := j) (by omega)
      simpa [Nat.add_sub_cancel_left] using this
    have hb : (n - a).choose (b + j) * (b + j).choose b = (n - a).choose b * (n - a - b).choose j := by
      have := Nat.choose_mul (n := n - a) (k := b + j) (s := b) (by omega)
      simpa [Nat.add_sub_cancel_left] using this
    have hsymm : (b + j).choose j = (b + j).choose b := by
      have := Nat.choose_symm (n := b + j) (k := b) (by omega)
      simpa [Nat.add_sub_cancel_left] using this
    rw [Nat.sub_add_eq, Nat.sub_add_eq, ← ha, ← hb, add_comm j b, hsymm]
  calc n.choose (a + j) * (a + j).choose a * (n - (a + j)).choose b
      = n.choose a * ((n - a).choose j * (n - (a + j)).choose b) := by rw [h1, mul_assoc]
    _ = n.choose a * ((n - a).choose b * (n - (a + b)).choose j) := by rw [h3]
    _ = n.choose (a + b) * (a + b).choose a * (n - (a + b)).choose j := by rw [← mul_assoc, h2]

private lemma hmul_basisSeq (lam mu : ℂ) (a b : ℕ) :
    hmul (basisSeq lam a) (basisSeq mu b) = ((a + b).choose a : ℂ) • basisSeq (lam + mu) (a + b) := by
  ext n
  simp only [hmul, basisSeq, Pi.smul_apply, smul_eq_mul]
  by_cases hnab : n < a + b
  · rw [Nat.choose_eq_zero_of_lt hnab]
    simp only [Nat.cast_zero, zero_mul, mul_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hia : i < a
    · simp [Nat.choose_eq_zero_of_lt hia]
    · have hnb : n - i < b := by omega
      simp [Nat.choose_eq_zero_of_lt hnb]
  · push Not at hnab
    let m : ℕ := n - (a + b)
    let S : Finset ℕ := (Finset.range (n + 1)).filter (fun i => a ≤ i ∧ i ≤ a + m)
    have hsub :
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * ((i.choose a : ℂ) * lam ^ (i - a)) *
            (((n - i).choose b : ℂ) * mu ^ (n - i - b)) =
        ∑ i ∈ S,
          (n.choose i : ℂ) * ((i.choose a : ℂ) * lam ^ (i - a)) *
            (((n - i).choose b : ℂ) * mu ^ (n - i - b)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_
      rw [Finset.mem_range] at hi
      simp only [S, Finset.mem_filter, Finset.mem_range, not_and] at hni
      by_cases hia : i < a
      · simp [Nat.choose_eq_zero_of_lt hia]
      · have hnb : n - i < b := by
          have : ¬ i ≤ a + m := (hni hi) (by omega)
          omega
        simp [Nat.choose_eq_zero_of_lt hnb]
    have hsum_eq :
        ∑ i ∈ S,
          (n.choose i : ℂ) * ((i.choose a : ℂ) * lam ^ (i - a)) *
            (((n - i).choose b : ℂ) * mu ^ (n - i - b)) =
        ∑ j ∈ Finset.range (m + 1),
          (n.choose (a + j) : ℂ) * (((a + j).choose a : ℂ) * lam ^ j) *
            (((n - (a + j)).choose b : ℂ) * mu ^ (m - j)) := by
      symm
      refine Finset.sum_bij (fun j _ => a + j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        simp only [S, Finset.mem_filter, Finset.mem_range]
        omega
      · intro j1 _ j2 _ hEq
        omega
      · intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_range] at hi
        exact ⟨i - a, Finset.mem_range.2 (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        have h1 : a + j - a = j := by omega
        have h2 : n - (a + j) - b = m - j := by omega
        rw [h1, h2]
    rw [hsub, hsum_eq]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (n.choose (a + j) : ℂ) * (((a + j).choose a : ℂ) * lam ^ j) *
          (((n - (a + j)).choose b : ℂ) * mu ^ (m - j)) =
        ((a + b).choose a : ℂ) * (n.choose (a + b) : ℂ) *
          (lam ^ j * mu ^ (m - j) * (m.choose j : ℂ)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hch : ((n.choose (a + j) * (a + j).choose a * (n - (a + j)).choose b : ℕ) : ℂ) =
          ((n.choose (a + b) * (a + b).choose a * m.choose j : ℕ) : ℂ) := by
        exact_mod_cast nat_choose_triple n a b j (by omega)
      push_cast at hch
      calc (n.choose (a + j) : ℂ) * (((a + j).choose a : ℂ) * lam ^ j) *
            (((n - (a + j)).choose b : ℂ) * mu ^ (m - j))
          = ((n.choose (a + j) : ℂ) * ((a + j).choose a : ℂ) * ((n - (a + j)).choose b : ℂ)) *
              (lam ^ j * mu ^ (m - j)) := by ring
        _ = ((n.choose (a + b) : ℂ) * ((a + b).choose a : ℂ) * (m.choose j : ℂ)) *
              (lam ^ j * mu ^ (m - j)) := by rw [hch]
        _ = ((a + b).choose a : ℂ) * (n.choose (a + b) : ℂ) *
              (lam ^ j * mu ^ (m - j) * (m.choose j : ℂ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow]
    ring

private lemma hmul_add_left (f1 f2 g : ℕ → ℂ) : hmul (f1 + f2) g = hmul f1 g + hmul f2 g := by
  ext n
  simp only [hmul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma hmul_add_right (f g1 g2 : ℕ → ℂ) : hmul f (g1 + g2) = hmul f g1 + hmul f g2 := by
  ext n
  simp only [hmul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma hmul_smul_left (c : ℂ) (f g : ℕ → ℂ) : hmul (c • f) g = c • hmul f g := by
  ext n
  simp only [hmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma hmul_smul_right (c : ℂ) (f g : ℕ → ℂ) : hmul f (c • g) = c • hmul f g := by
  ext n
  simp only [hmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma hmul_zero_left (g : ℕ → ℂ) : hmul 0 g = 0 := by
  ext n; simp [hmul]

private lemma hmul_zero_right (f : ℕ → ℂ) : hmul f 0 = 0 := by
  ext n; simp [hmul]

private lemma hmul_mem_V {f g : ℕ → ℂ} (hf : f ∈ V) (hg : g ∈ V) : hmul f g ∈ V := by
  refine Submodule.span_induction (p := fun x _ => hmul x g ∈ V) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨lam, a⟩, rfl⟩
    refine Submodule.span_induction (p := fun y _ => hmul (basisSeq lam a) y ∈ V) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨⟨mu, b⟩, rfl⟩
      rw [hmul_basisSeq]
      exact V.smul_mem _ (basisSeq_mem_V (lam + mu) (a + b))
    · rw [hmul_zero_right]; exact V.zero_mem
    · intro x y _ _ hx hy; rw [hmul_add_right]; exact V.add_mem hx hy
    · intro c x _ hx; rw [hmul_smul_right]; exact V.smul_mem c hx
  · rw [hmul_zero_left]; exact V.zero_mem
  · intro x y _ _ hx hy; rw [hmul_add_left]; exact V.add_mem hx hy
  · intro c x _ hx; rw [hmul_smul_left]; exact V.smul_mem c hx

private noncomputable def D : V →ₗ[ℂ] ℂ :=
  (Module.Basis.span basisSeq_linearIndependent).constr ℂ
    (fun p : ℂ × ℕ => if p.2 = 0 then (p.1.im : ℂ) else 0)

private lemma D_basisSeq (lam : ℂ) (d : ℕ) :
    D ⟨basisSeq lam d, basisSeq_mem_V lam d⟩ = if d = 0 then (lam.im : ℂ) else 0 := by
  have h := Module.Basis.constr_basis (Module.Basis.span basisSeq_linearIndependent) ℂ
    (fun p : ℂ × ℕ => if p.2 = 0 then (p.1.im : ℂ) else 0) (lam, d)
  have hspan : (Module.Basis.span basisSeq_linearIndependent) (lam, d) =
      ⟨basisSeq lam d, basisSeq_mem_V lam d⟩ := by
    ext n
    simp [Module.Basis.span_apply]
  rw [hspan] at h
  exact h

private lemma D_hmul {f g : ℕ → ℂ} (hf : f ∈ V) (hg : g ∈ V) :
    D ⟨hmul f g, hmul_mem_V hf hg⟩ = D ⟨f, hf⟩ * g 0 + f 0 * D ⟨g, hg⟩ := by
  refine Submodule.span_induction
    (p := fun x hx => D ⟨hmul x g, hmul_mem_V hx hg⟩ = D ⟨x, hx⟩ * g 0 + x 0 * D ⟨g, hg⟩)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨lam, a⟩, rfl⟩
    refine Submodule.span_induction
      (p := fun y hy =>
        D ⟨hmul (basisSeq lam a) y, hmul_mem_V (basisSeq_mem_V lam a) hy⟩ =
          D ⟨basisSeq lam a, basisSeq_mem_V lam a⟩ * y 0 + basisSeq lam a 0 * D ⟨y, hy⟩)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨⟨mu, b⟩, rfl⟩
      have hsub : (⟨hmul (basisSeq lam a) (basisSeq mu b),
          hmul_mem_V (basisSeq_mem_V lam a) (basisSeq_mem_V mu b)⟩ : V) =
          ((a + b).choose a : ℂ) • ⟨basisSeq (lam + mu) (a + b), basisSeq_mem_V (lam + mu) (a + b)⟩ := by
        ext n
        exact congrFun (hmul_basisSeq lam mu a b) n
      rw [hsub, map_smul, smul_eq_mul, D_basisSeq, D_basisSeq, D_basisSeq]
      cases a with
      | zero =>
        cases b with
        | zero => simp [basisSeq]
        | succ b => simp [basisSeq]
      | succ a =>
        cases b with
        | zero => simp [basisSeq]
        | succ b => simp [basisSeq]
    · have h0 : (⟨hmul (basisSeq lam a) 0, hmul_mem_V (basisSeq_mem_V lam a) V.zero_mem⟩ : V) = 0 := by
        ext n; simp [hmul]
      have hz : (⟨0, V.zero_mem⟩ : V) = 0 := rfl
      rw [h0, hz, map_zero]
      simp
    · intro x y hx hy ihx ihy
      have hadd : (⟨hmul (basisSeq lam a) (x + y),
          hmul_mem_V (basisSeq_mem_V lam a) (V.add_mem hx hy)⟩ : V) =
          ⟨hmul (basisSeq lam a) x, hmul_mem_V (basisSeq_mem_V lam a) hx⟩ +
          ⟨hmul (basisSeq lam a) y, hmul_mem_V (basisSeq_mem_V lam a) hy⟩ := by
        ext n; exact congrFun (hmul_add_right _ x y) n
      have hxy : (⟨x + y, V.add_mem hx hy⟩ : V) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [hadd, map_add, ihx, ihy, hxy, map_add, Pi.add_apply]
      ring
    · intro c x hx ihx
      have hsm : (⟨hmul (basisSeq lam a) (c • x),
          hmul_mem_V (basisSeq_mem_V lam a) (V.smul_mem c hx)⟩ : V) =
          c • ⟨hmul (basisSeq lam a) x, hmul_mem_V (basisSeq_mem_V lam a) hx⟩ := by
        ext n; exact congrFun (hmul_smul_right c _ x) n
      have hcx : (⟨c • x, V.smul_mem c hx⟩ : V) = c • ⟨x, hx⟩ := rfl
      rw [hsm, map_smul, smul_eq_mul, ihx, hcx, map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
      ring
  · have h0 : (⟨hmul 0 g, hmul_mem_V V.zero_mem hg⟩ : V) = 0 := by
      ext n; simp [hmul]
    have hz : (⟨0, V.zero_mem⟩ : V) = 0 := rfl
    rw [h0, hz, map_zero]
    simp
  · intro x y hx hy ihx ihy
    have hadd : (⟨hmul (x + y) g, hmul_mem_V (V.add_mem hx hy) hg⟩ : V) =
        ⟨hmul x g, hmul_mem_V hx hg⟩ + ⟨hmul y g, hmul_mem_V hy hg⟩ := by
      ext n; exact congrFun (hmul_add_left x y g) n
    have hxy : (⟨x + y, V.add_mem hx hy⟩ : V) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hadd, map_add, ihx, ihy, hxy, map_add, Pi.add_apply]
    ring
  · intro c x hx ihx
    have hsm : (⟨hmul (c • x) g, hmul_mem_V (V.smul_mem c hx) hg⟩ : V) =
        c • ⟨hmul x g, hmul_mem_V hx hg⟩ := by
      ext n; exact congrFun (hmul_smul_left c x g) n
    have hcx : (⟨c • x, V.smul_mem c hx⟩ : V) = c • ⟨x, hx⟩ := rfl
    rw [hsm, map_smul, smul_eq_mul, ihx, hcx, map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
    ring

private lemma npow_zero_le_V : npow ℂ 0 ≤ V := by
  rw [npow, Submodule.span_le]
  intro f hf
  exact LinRec_mem_V hf

private lemma npow_one_le_V_and_zero {f : ℕ → ℂ} (hf : f ∈ npow ℂ 1) : f ∈ V ∧ f 0 = 0 := by
  refine Submodule.span_induction (p := fun x _ => x ∈ V ∧ x 0 = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨g, h, hgrec, hg0, hh, rfl⟩
    refine ⟨hmul_mem_V (LinRec_mem_V hgrec) (npow_zero_le_V hh), ?_⟩
    simp [hmul, hg0]
  · exact ⟨V.zero_mem, rfl⟩
  · rintro x y _ _ ⟨hxV, hx0⟩ ⟨hyV, hy0⟩
    exact ⟨V.add_mem hxV hyV, by simp [hx0, hy0]⟩
  · rintro c x _ ⟨hxV, hx0⟩
    exact ⟨V.smul_mem c hxV, by simp [hx0]⟩

private lemma D_eq_zero_of_mem_npow_two {f : ℕ → ℂ} (hf : f ∈ npow ℂ 2) :
    ∃ hV : f ∈ V, D ⟨f, hV⟩ = 0 := by
  refine Submodule.span_induction (p := fun x _ => ∃ hV : x ∈ V, D ⟨x, hV⟩ = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨g, h, hgrec, hg0, hh, rfl⟩
    have hgV : g ∈ V := LinRec_mem_V hgrec
    obtain ⟨hhV, hh0⟩ := npow_one_le_V_and_zero hh
    refine ⟨hmul_mem_V hgV hhV, ?_⟩
    rw [D_hmul hgV hhV, hg0, hh0, mul_zero, zero_mul, add_zero]
  · exact ⟨V.zero_mem, map_zero D⟩
  · rintro x y _ _ ⟨hxV, hxD⟩ ⟨hyV, hyD⟩
    refine ⟨V.add_mem hxV hyV, ?_⟩
    have hxy : (⟨x + y, V.add_mem hxV hyV⟩ : V) = ⟨x, hxV⟩ + ⟨y, hyV⟩ := rfl
    rw [hxy, map_add, hxD, hyD, add_zero]
  · rintro c x _ ⟨hxV, hxD⟩
    refine ⟨V.smul_mem c hxV, ?_⟩
    have hcx : (⟨c • x, V.smul_mem c hxV⟩ : V) = c • ⟨x, hxV⟩ := rfl
    rw [hcx, map_smul, hxD, smul_zero]

private lemma mem_mpow_of_vanish :
    ∀ (m : ℕ) (f : ℕ → ℂ), (∀ n < m, f n = 0) → f ∈ mpow ℂ m := by
  intro m
  induction m with
  | zero =>
    intro f _
    simp [mpow]
  | succ m ih =>
    intro f hf
    let g : ℕ → ℂ := fun n => f (n + 1) / ((n + 1 : ℕ) : ℂ)
    have hg : g ∈ mpow ℂ m := ih g fun n hn => by
      dsimp only [g]
      rw [hf (n + 1) (Nat.succ_lt_succ hn), zero_div]
    have hfeq : f = hmul (basisSeq 0 1) g := by
      ext n
      cases n with
      | zero =>
        rw [hf 0 (Nat.zero_lt_succ m)]
        simp [hmul, basisSeq]
      | succ n =>
        unfold hmul
        rw [Finset.sum_eq_single 1]
        · simp only [basisSeq, Nat.choose_one_right, Nat.sub_self, pow_zero, mul_one,
            Nat.add_sub_cancel, Nat.cast_one]
          have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
          dsimp only [g]
          rw [mul_div_cancel₀ _ hne]
        · intro i _ hi1
          have hzero : basisSeq 0 1 i = 0 := by
            unfold basisSeq
            cases i with
            | zero => simp
            | succ i =>
              cases i with
              | zero => exact (hi1 rfl).elim
              | succ i => simp
          rw [hzero, mul_zero, zero_mul]
        · intro h1
          exact (h1 (Finset.mem_range.2 (by omega))).elim
    apply Submodule.subset_span
    exact ⟨basisSeq 0 1, g, by simp [basisSeq], hg, hfeq⟩

private theorem main_disproof :
    ¬ (∀ (k : Type) [Field k],
      (∀ i : ℕ, ∃ j : ℕ, ∀ f : ℕ → k, f ∈ npow k j → LinRec f ∧ f ∈ mpow k i) ∧
      (∀ j : ℕ, ∃ i : ℕ, ∀ f : ℕ → k, LinRec f → f ∈ mpow k i → f ∈ npow k j)) := by
  intro hall
  obtain ⟨_, h2⟩ := hall ℂ
  obtain ⟨i, hi⟩ := h2 2
  let m : ℕ := max i 1
  let f : ℕ → ℂ := basisSeq Complex.I 0 - ∑ d ∈ Finset.range m, (Complex.I ^ d) • basisSeq 0 d
  have hf_val : ∀ n : ℕ, f n = if n < m then 0 else Complex.I ^ n := by
    intro n
    dsimp only [f]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisSeq,
      Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul]
    have hsum : ∑ d ∈ Finset.range m, Complex.I ^ d * ((n.choose d : ℂ) * (0 : ℂ) ^ (n - d)) =
        if n < m then Complex.I ^ n else 0 := by
      by_cases hnm : n < m
      · rw [if_pos hnm, Finset.sum_eq_single n]
        · simp
        · intro d _ hdn
          by_cases hnd : n < d
          · simp [Nat.choose_eq_zero_of_lt hnd]
          · have hpos : 0 < n - d := by omega
            simp [zero_pow hpos.ne']
        · intro hn
          exact (hn (Finset.mem_range.2 hnm)).elim
      · rw [if_neg hnm]
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [Finset.mem_range] at hd
        have hpos : 0 < n - d := by omega
        simp [zero_pow hpos.ne']
    rw [hsum]
    split_ifs <;> simp
  have hf_rec : LinRec f := by
    refine ⟨m + 1, fun k : Fin (m + 1) => if k.val = m then Complex.I else 0, fun n => ?_⟩
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp only [Fin.val_last, ↓reduceIte, hf_val]
      have h1 : ¬ (n + (m + 1) < m) := by omega
      have h2 : ¬ (n + m < m) := by omega
      rw [if_neg h1, if_neg h2, show n + (m + 1) = (n + m) + 1 by omega, pow_succ']
    · intro k _ hk
      have hkval : k.val ≠ m := by
        intro hEq
        exact hk (Fin.ext hEq)
      simp [hkval]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hf_mpow : f ∈ mpow ℂ i := mem_mpow_of_vanish i f fun n hn => by
    rw [hf_val, if_pos (lt_of_lt_of_le hn (le_max_left i 1))]
  have hf_npow : f ∈ npow ℂ 2 := hi f hf_rec hf_mpow
  obtain ⟨hfV, hDf0⟩ := D_eq_zero_of_mem_npow_two hf_npow
  have hf_elem : (⟨f, hfV⟩ : V) =
      ⟨basisSeq Complex.I 0, basisSeq_mem_V Complex.I 0⟩ -
      ∑ d ∈ Finset.range m, (Complex.I ^ d) • ⟨basisSeq 0 d, basisSeq_mem_V 0 d⟩ := by
    ext n
    simp [f]
  rw [hf_elem, map_sub, map_sum, D_basisSeq] at hDf0
  have hsum0 : ∑ d ∈ Finset.range m, D ((Complex.I ^ d) • ⟨basisSeq 0 d, basisSeq_mem_V 0 d⟩) = 0 := by
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [map_smul, D_basisSeq]
    split_ifs <;> simp
  rw [hsum0, sub_zero] at hDf0
  simp at hDf0

end OMA.S_mo_263964

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263964.main) := OMA.S_mo_263964.main_disproof
