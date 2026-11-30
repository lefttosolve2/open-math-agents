import OMAStatements.S_mo_397393
import Mathlib

namespace OMA.S_mo_397393.Proof

private lemma sl2_cube_eq_one_iff {K : Type} [Field K]
    (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    A ^ 3 = 1 ↔ A = 1 ∨ A.1 0 0 + A.1 1 1 = -1 := by
  set t := A.1 0 0 + A.1 1 1
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have h := A.2
    rw [Matrix.det_fin_two] at h
    exact h
  have hsq : A.1 * A.1 = t • A.1 - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, t]
    · linear_combination -hdet
    · ring
    · ring
    · linear_combination -hdet
  have hcube : A.1 * A.1 * A.1 = (t ^ 2 - 1) • A.1 - t • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [hsq, sub_mul, smul_mul_assoc, hsq, one_mul]
    ext i j
    simp [t]
    ring
  have hpow3 : (A ^ 3).1 = A.1 * A.1 * A.1 := by
    simp [pow_succ, pow_zero]
  constructor
  · intro h3
    have h3' : (t ^ 2 - 1) • A.1 - t • (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
      rw [← hcube, ← hpow3, h3]; rfl
    by_cases ht : t = -1
    · exact Or.inr ht
    · left
      have ht1 : t + 1 ≠ 0 := fun h => ht (by linear_combination h)
      have hlin : (t + 1) • ((t - 1) • A.1 - (1 : Matrix (Fin 2) (Fin 2) K)) = 0 := by
        ext i j
        have hij := congr_fun (congr_fun h3' i) j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
        linear_combination hij
      have hA : (t - 1) • A.1 = (1 : Matrix (Fin 2) (Fin 2) K) := by
        have hzero : (t - 1) • A.1 - (1 : Matrix (Fin 2) (Fin 2) K) = 0 :=
          (smul_eq_zero.mp hlin).resolve_left ht1
        exact sub_eq_zero.mp hzero
      have h00 := congr_fun (congr_fun hA 0) 0
      have h11 := congr_fun (congr_fun hA 1) 1
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at h00 h11
      have htr : (t - 2) * (t + 1) = 0 := by
        linear_combination h00 + h11
      have ht2 : t = 2 := by
        rcases mul_eq_zero.mp htr with h | h
        · linear_combination h
        · exact absurd h ht1
      apply Subtype.ext
      have h1 : (t - 1 : K) = 1 := by linear_combination ht2
      rw [h1, one_smul] at hA
      exact hA
  · rintro (rfl | ht)
    · simp
    · apply Subtype.ext
      rw [hpow3, hcube, ht]
      ext i j
      simp

private lemma card_mul_eq_zero {K : Type} [Field K] [Fintype K] [DecidableEq K] :
    Fintype.card {p : K × K // p.1 * p.2 = 0} = 2 * Fintype.card K - 1 := by
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [Fintype.card_subtype]
  have heq : Finset.univ.filter (fun p : K × K => p.1 * p.2 = 0) =
      (Finset.univ.image (fun y : K => ((0 : K), y))) ∪
      (Finset.univ.image (fun x : K => (x, (0 : K)))) := by
    ext ⟨x, y⟩
    simp [mul_eq_zero, eq_comm]
  rw [heq, Finset.card_union]
  have hA : (Finset.univ.image (fun y : K => ((0 : K), y))).card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_univ]
  have hB : (Finset.univ.image (fun x : K => (x, (0 : K)))).card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]
  have hAB : (Finset.univ.image (fun y : K => ((0 : K), y)) ∩
      Finset.univ.image (fun x : K => (x, (0 : K)))) = {((0 : K), (0 : K))} := by
    ext ⟨x, y⟩
    simp [and_comm, eq_comm]
  rw [hA, hB, hAB, Finset.card_singleton]
  omega

private lemma card_mul_eq_ne_zero {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {r : K} (hr : r ≠ 0) :
    Fintype.card {p : K × K // p.1 * p.2 = r} = Fintype.card K - 1 := by
  let e : {p : K × K // p.1 * p.2 = r} ≃ {x : K // x ≠ 0} :=
    { toFun := fun ⟨p, hp⟩ => ⟨p.1, fun h0 => hr (by rw [← hp, h0, zero_mul])⟩
      invFun := fun ⟨x, hx⟩ => ⟨(x, x⁻¹ * r), by rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]⟩
      left_inv := fun ⟨⟨x, y⟩, hp⟩ => by
        apply Subtype.ext
        have hx : x ≠ 0 := fun h0 => hr (by rw [← hp, h0, zero_mul])
        simp only [Prod.mk.injEq, true_and]
        rw [← hp, inv_mul_cancel_left₀ hx]
      right_inv := fun ⟨x, hx⟩ => by rfl }
  have h0 : Fintype.card {x : K // x = 0} = 1 := Fintype.card_unique
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, h0]

private lemma card_trace_neg_one {K : Type} [Field K] [Fintype K] [DecidableEq K] :
    Fintype.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A.1 0 0 + A.1 1 1 = -1} =
      ∑ a : K, Fintype.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)} := by
  let e : {A : Matrix.SpecialLinearGroup (Fin 2) K // A.1 0 0 + A.1 1 1 = -1} ≃
      Σ a : K, {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)} :=
    { toFun := fun ⟨A, htr⟩ =>
        ⟨A.1 0 0, ⟨(A.1 0 1, A.1 1 0), by
          have hdet := A.2
          rw [Matrix.det_fin_two] at hdet
          linear_combination -hdet + A.1 0 0 * htr⟩⟩
      invFun := fun ⟨a, ⟨⟨b, c⟩, hbc⟩⟩ =>
        ⟨⟨!![a, b; c, -1 - a], by
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -hbc⟩, by
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
          ring⟩
      left_inv := fun ⟨A, htr⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp
        linear_combination -htr
      right_inv := fun ⟨a, ⟨⟨b, c⟩, hbc⟩⟩ => by rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]

private lemma card_sl2_cube_mod_three_two {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hchar : (3 : K) ≠ 0) (hmod : Fintype.card K % 3 = 2) :
    Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} =
      Fintype.card K ^ 2 - Fintype.card K + 1 := by
  rw [Nat.card_eq_fintype_card]
  have h1 : Fintype.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} =
      1 + Fintype.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A.1 0 0 + A.1 1 1 = -1} := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun A : Matrix.SpecialLinearGroup (Fin 2) K => A = 1))
        (Finset.univ.filter (fun A : Matrix.SpecialLinearGroup (Fin 2) K => A.1 0 0 + A.1 1 1 = -1)) := by
      rw [Finset.disjoint_left]
      intro A hA1 hAtr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA1 hAtr
      subst hA1
      simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at hAtr
      apply hchar
      linear_combination hAtr
    have hunion : Finset.univ.filter (fun A : Matrix.SpecialLinearGroup (Fin 2) K => A ^ 3 = 1) =
        Finset.univ.filter (fun A : Matrix.SpecialLinearGroup (Fin 2) K => A = 1) ∪
        Finset.univ.filter (fun A : Matrix.SpecialLinearGroup (Fin 2) K => A.1 0 0 + A.1 1 1 = -1) := by
      ext A
      simp [sl2_cube_eq_one_iff]
    rw [Fintype.card_subtype, hunion, Finset.card_union_of_disjoint hdisj,
      ← Fintype.card_subtype, ← Fintype.card_subtype]
    have hcard1 : Fintype.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A = 1} = 1 :=
      Fintype.card_unique
    rw [hcard1]
  rw [h1, card_trace_neg_one]
  have hno_root : ∀ a : K, -(a ^ 2 + a + 1) ≠ 0 := by
    intro a ha
    have ha' : a ^ 2 + a + 1 = 0 := by linear_combination -ha
    have ha3 : a ^ 3 = 1 := by linear_combination (a - 1) * ha'
    have ha1 : a ≠ 1 := by
      intro h; subst h; apply hchar; linear_combination ha'
    have ha0 : a ≠ 0 := by
      intro h; subst h; simp at ha'
    let u : Kˣ := Units.mk0 a ha0
    have hu3 : u ^ 3 = 1 := by ext; exact ha3
    have hu1 : u ≠ 1 := by intro h; apply ha1; exact congr_arg Units.val h
    have hord_dvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    have hord_ne1 : orderOf u ≠ 1 := by rwa [ne_eq, orderOf_eq_one_iff]
    have hord3 : orderOf u = 3 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hord_dvd with h | h
      · exact absurd h hord_ne1
      · exact h
    have hdvd_card : 3 ∣ Fintype.card Kˣ := by
      rw [← hord3]; exact orderOf_dvd_card
    rw [Fintype.card_units] at hdvd_card
    omega
  have hsum : ∑ a : K, Fintype.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)} =
      Fintype.card K * (Fintype.card K - 1) := by
    calc ∑ a : K, Fintype.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)}
        = ∑ _a : K, (Fintype.card K - 1) := by
            refine Finset.sum_congr rfl fun a _ => card_mul_eq_ne_zero (hno_root a)
      _ = Fintype.card K * (Fintype.card K - 1) := by simp
  rw [hsum]
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  zify [hq, Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card K)]
  ring

private lemma card_sl2_cube_mod_three_one {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hchar : (3 : K) ≠ 0) (hmod : Fintype.card K % 3 = 1) :
    Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} =
      Fintype.card K ^ 2 + Fintype.card K + 1 := by
  rw [Nat.card_eq_fintype_card]
  have h1 : Fintype.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} =
      1 + Fintype.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A.1 0 0 + A.1 1 1 = -1} := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun A : Matrix.SpecialLinearGroup (Fin 2) K => A = 1))
        (Finset.univ.filter (fun A : Matrix.SpecialLinearGroup (Fin 2) K => A.1 0 0 + A.1 1 1 = -1)) := by
      rw [Finset.disjoint_left]
      intro A hA1 hAtr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA1 hAtr
      subst hA1
      simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at hAtr
      apply hchar
      linear_combination hAtr
    have hunion : Finset.univ.filter (fun A : Matrix.SpecialLinearGroup (Fin 2) K => A ^ 3 = 1) =
        Finset.univ.filter (fun A : Matrix.SpecialLinearGroup (Fin 2) K => A = 1) ∪
        Finset.univ.filter (fun A : Matrix.SpecialLinearGroup (Fin 2) K => A.1 0 0 + A.1 1 1 = -1) := by
      ext A
      simp [sl2_cube_eq_one_iff]
    rw [Fintype.card_subtype, hunion, Finset.card_union_of_disjoint hdisj,
      ← Fintype.card_subtype, ← Fintype.card_subtype]
    have hcard1 : Fintype.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A = 1} = 1 :=
      Fintype.card_unique
    rw [hcard1]
  rw [h1, card_trace_neg_one]
  have hdvd : 3 ∣ Fintype.card Kˣ := by
    rw [Fintype.card_units]; omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  set ω : K := (u : K)
  have hω3 : ω ^ 3 = 1 := by
    have : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
    exact congr_arg Units.val this
  have hω1 : ω ≠ 1 := by
    intro h
    have : u = 1 := Units.ext h
    rw [this, orderOf_one] at hu
    omega
  have hω_root : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hω1
    · exact h
  have hω_ne : ω ≠ ω ^ 2 := by
    intro h
    have : ω * (ω - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h0 | h1'
    · exact u.ne_zero h0
    · exact hω1 (sub_eq_zero.mp h1')
  have hroot_iff : ∀ a : K, -(a ^ 2 + a + 1) = 0 ↔ a = ω ∨ a = ω ^ 2 := by
    intro a
    constructor
    · intro ha
      have hfac : (a - ω) * (a - ω ^ 2) = 0 := by
        linear_combination -ha + (-a + ω - 1) * hω_root
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    · rintro (rfl | rfl)
      · linear_combination -hω_root
      · linear_combination -(ω ^ 2 - ω + 1) * hω_root
  let R : Finset K := {ω, ω ^ 2}
  have hRcard : R.card = 2 := Finset.card_pair hω_ne
  have hsum : ∑ a : K, Fintype.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)} =
      ∑ a ∈ R, Fintype.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)} +
      ∑ a ∈ Rᶜ, Fintype.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)} := by
    rw [Finset.sum_add_sum_compl]
  rw [hsum]
  have hsumR : ∑ a ∈ R, Fintype.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)} =
      2 * (2 * Fintype.card K - 1) := by
    calc ∑ a ∈ R, Fintype.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)}
        = ∑ _a ∈ R, (2 * Fintype.card K - 1) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have h0 : -(a ^ 2 + a + 1) = 0 := (hroot_iff a).mpr (by simpa [R] using ha)
            rw [h0]; exact card_mul_eq_zero
      _ = 2 * (2 * Fintype.card K - 1) := by simp [hRcard]
  have hsumRc : ∑ a ∈ Rᶜ, Fintype.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)} =
      (Fintype.card K - 2) * (Fintype.card K - 1) := by
    calc ∑ a ∈ Rᶜ, Fintype.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)}
        = ∑ _a ∈ Rᶜ, (Fintype.card K - 1) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have hne : -(a ^ 2 + a + 1) ≠ 0 := by
              intro h0
              have := (hroot_iff a).mp h0
              have : a ∈ R := by simpa [R] using this
              exact (Finset.mem_compl.mp ha) this
            exact card_mul_eq_ne_zero hne
      _ = (Fintype.card K - 2) * (Fintype.card K - 1) := by
            simp [Finset.card_compl, hRcard]
  rw [hsumR, hsumRc]
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  zify [hq2, show 1 ≤ Fintype.card K by omega, show 1 ≤ 2 * Fintype.card K by omega]
  ring

private lemma exists_prime_mod_three_two (M : ℕ) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 3 = 2 := by
  set n := max M 2
  set m := 3 * n.factorial - 1
  have hfac : 2 ≤ n.factorial := by
    have : 2 ≤ n := le_max_right M 2
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ n.factorial := Nat.factorial_le this
  have hm_mod : m % 3 = 2 := by omega
  have hex : ∀ k : ℕ, k % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p % 3 = 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      set p := k.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ k := Nat.minFac_dvd k
      by_cases hpmod : p % 3 = 2
      · exact ⟨p, hp, hpdvd, hpmod⟩
      · have hpne0 : p % 3 ≠ 0 := by
          intro h0
          have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
          have : 3 ∣ k := dvd_trans h3dvd hpdvd
          omega
        have hp1 : p % 3 = 1 := by omega
        obtain ⟨q, hq⟩ := hpdvd
        have hqlt : q < k := by
          have hp2 : 2 ≤ p := hp.two_le
          have hqpos : 0 < q := by
            by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hq; omega
          nlinarith
        have hqmod : q % 3 = 2 := by
          have : (p * q) % 3 = (p % 3 * (q % 3)) % 3 := Nat.mul_mod p q 3
          rw [← hq, hk, hp1, one_mul] at this
          omega
        obtain ⟨r, hrp, hrdvd, hrmod⟩ := ih q hqlt hqmod
        exact ⟨r, hrp, dvd_trans hrdvd ⟨p, by linarith⟩, hrmod⟩
  obtain ⟨p, hp, hpdvd, hpmod⟩ := hex m hm_mod
  refine ⟨p, ?_, hp, hpmod⟩
  by_contra hle
  push Not at hle
  have hpn : p ≤ n := le_trans hle (le_max_left M 2)
  have hpfac : p ∣ n.factorial := hp.dvd_factorial.mpr hpn
  have hp3fac : p ∣ 3 * n.factorial := dvd_mul_of_dvd_right hpfac 3
  have hp1 : p ∣ 1 := by
    have hsub : 3 * n.factorial - m = 1 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hp3fac hpdvd
  exact hp.not_dvd_one hp1

private lemma poly_eq_of_infinitely_many_nat_roots (P Q : Polynomial ℝ)
    (hinf : ∀ M : ℕ, ∃ n : ℕ, M < n ∧ P.eval (n : ℝ) = Q.eval (n : ℝ)) :
    P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℝ := (P - Q).roots.toFinset
  have hex_bound : ∃ M : ℕ, ∀ x ∈ S, x ≤ (M : ℝ) := by
    by_cases hS : S.Nonempty
    · obtain ⟨M, hM⟩ := exists_nat_gt (S.max' hS)
      exact ⟨M, fun x hx => le_trans (Finset.le_max' S x hx) (le_of_lt hM)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      exact ⟨0, fun x hx => by simp [hS] at hx⟩
  obtain ⟨M, hM⟩ := hex_bound
  obtain ⟨n, hn, heval⟩ := hinf M
  have hroot : (n : ℝ) ∈ (P - Q).roots := by
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub, heval, sub_self]
  have hmem : (n : ℝ) ∈ S := Multiset.mem_toFinset.mpr hroot
  have hle := hM (n : ℝ) hmem
  have hlt : (M : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
  linarith

end OMA.S_mo_397393.Proof

theorem OMA.solution : type_of% @OMA.S_mo_397393.main := by
  rintro ⟨P, N, hP⟩
  open OMA.S_mo_397393.Proof in
  have hP1 : P = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    apply poly_eq_of_infinitely_many_nat_roots
    intro M
    obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (max (max N M) 3 + 1)
    have : Fact p.Prime := ⟨hp⟩
    have hp3 : 3 < p := by omega
    have hpN : N < p := by omega
    refine ⟨p ^ 2, ?_, ?_⟩
    · have : M < p := by omega
      nlinarith
    · let : Fintype (GaloisField p 2) := Fintype.ofFinite (GaloisField p 2)
      let : DecidableEq (GaloisField p 2) := Classical.decEq (GaloisField p 2)
      have hcharK : ringChar (GaloisField p 2) = p :=
        ringChar.eq (GaloisField p 2) p
      have hchar3 : (3 : GaloisField p 2) ≠ 0 := by
        intro h3
        have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff (GaloisField p 2) p 3).mp h3
        have : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
        omega
      have hcardK : Fintype.card (GaloisField p 2) = p ^ 2 := by
        rw [← Nat.card_eq_fintype_card]
        simpa using GaloisField.card p 2 (by decide)
      have hmod1 : Fintype.card (GaloisField p 2) % 3 = 1 := by
        rw [hcardK]
        have hpm : p % 3 = 1 ∨ p % 3 = 2 := by
          have : p % 3 ≠ 0 := by
            intro h0
            have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
            rcases (Nat.dvd_prime hp).mp h3p with h | h <;> omega
          omega
        rcases hpm with h | h
        · rw [sq, Nat.mul_mod, h]
        · rw [sq, Nat.mul_mod, h]
      have heval := hP (GaloisField p 2) (by rw [hcharK]; exact hpN)
      rw [card_sl2_cube_mod_three_one hchar3 hmod1, hcardK] at heval
      rw [← heval]
      simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  have hP2 : P = Polynomial.X ^ 2 - Polynomial.X + 1 := by
    apply poly_eq_of_infinitely_many_nat_roots
    intro M
    obtain ⟨p, hpM, hp, hpmod⟩ := exists_prime_mod_three_two (max (max N M) 3)
    have : Fact p.Prime := ⟨hp⟩
    have hp3 : 3 < p := by omega
    have hpN : N < p := by omega
    refine ⟨p, by omega, ?_⟩
    have hcharK : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
    have hchar3 : (3 : ZMod p) ≠ 0 := by
      intro h3
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
      have : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      omega
    have hcardK : Fintype.card (ZMod p) = p := ZMod.card p
    have hmod2 : Fintype.card (ZMod p) % 3 = 2 := by rw [hcardK]; exact hpmod
    have heval := hP (ZMod p) (by rw [hcharK]; exact hpN)
    rw [card_sl2_cube_mod_three_two hchar3 hmod2, hcardK] at heval
    rw [← heval]
    have hp1' : p ≤ p ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
    push_cast [hp1']
    simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
  have hEq : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℝ) =
      Polynomial.X ^ 2 - Polynomial.X + 1 := hP1.symm.trans hP2
  have hval := congr_arg (Polynomial.eval (1 : ℝ)) hEq
  norm_num at hval
