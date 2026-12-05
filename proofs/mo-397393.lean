import OMAStatements.S_mo_397393
import Mathlib

/-!
# Non-polynomiality of `SL₂(K)` elements of order dividing 3 (MathOverflow 397393)

For every finite field `K` of characteristic `> 3`, an element `A ∈ SL₂(K)` satisfies
`A ^ 3 = 1` iff `A = 1` or `tr(A) = -1`. Explicit counting gives
`|{A ∈ SL₂(K) | A ^ 3 = 1}| = |K|^2 - |K| + 1 + r * |K|`, where `r` is the number of
roots of `a^2 + a + 1 = 0` in `K`. Choosing infinitely many primes `p ≡ 2 (mod 3)` gives
`r = 0` over `ZMod p` (count `p^2 - p + 1`) and `r = 2` over `GaloisField p 2` (count
`(p^2)^2 + p^2 + 1`), ruling out any matching polynomial `P : ℝ[X]` above threshold `N`.
-/

namespace OMA.P397393

private lemma list_prod_mod3_eq_one {l : List ℕ} (hl : ∀ p ∈ l, p % 3 = 1) :
    l.prod % 3 = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a % 3 = 1 := hl a (List.mem_cons_self)
    have ht : t.prod % 3 = 1 := ih fun p hp => hl p (List.mem_cons_of_mem a hp)
    rw [List.prod_cons, Nat.mul_mod, ha, ht]

private lemma exists_prime_gt_and_mod3 (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p % 3 = 2 := by
  let m : ℕ := max N 3
  have hm3 : 3 ≤ m := le_max_right N 3
  have hmN : N ≤ m := le_max_left N 3
  have hfac6 : 6 ≤ m.factorial := by
    simpa [Nat.factorial] using Nat.factorial_le hm3
  let M : ℕ := 3 * m.factorial - 1
  have hM17 : 17 ≤ M := by omega
  have hMmod : M % 3 = 2 := by
    have hmul : 3 * m.factorial = M + 1 := by omega
    omega
  have hMne0 : M ≠ 0 := by omega
  by_contra hnone
  push Not at hnone
  have hall1 : ∀ p ∈ M.primeFactorsList, p % 3 = 1 := by
    intro p hp
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hpDvd : p ∣ M := Nat.dvd_of_mem_primeFactorsList hp
    have hp_gt : N < p := by
      by_contra hle
      have hpm : p ≤ m := (Nat.le_of_not_lt hle).trans hmN
      have hpf : p ∣ m.factorial := Nat.dvd_factorial hpPrime.pos hpm
      have hp3f : p ∣ 3 * m.factorial := dvd_mul_of_dvd_right hpf 3
      have hsum : M + 1 = 3 * m.factorial := by omega
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hpDvd).mp (hsum ▸ hp3f)
      exact hpPrime.ne_one (Nat.dvd_one.mp hp1)
    have hp3 : p ≠ 3 := by
      rintro rfl
      omega
    have hp_ne0 : p % 3 ≠ 0 := by
      intro h0
      rcases (Nat.dvd_prime hpPrime).mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h3
      · omega
      · exact hp3 h3.symm
    have hp_ne2 : p % 3 ≠ 2 := hnone p hp_gt hpPrime
    omega
  have hprod : M.primeFactorsList.prod % 3 = 1 := list_prod_mod3_eq_one hall1
  rw [Nat.prod_primeFactorsList hMne0] at hprod
  omega

private lemma sl2_sq_eq {K : Type*} [Field K] (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    (A : Matrix (Fin 2) (Fin 2) K) ^ 2 =
      ((A : Matrix (Fin 2) (Fin 2) K) 0 0 + (A : Matrix (Fin 2) (Fin 2) K) 1 1) •
        (A : Matrix (Fin 2) (Fin 2) K) - 1 := by
  let M : Matrix (Fin 2) (Fin 2) K := A
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have hd : Matrix.det M = 1 := A.prop
    rwa [Matrix.det_fin_two] at hd
  change M ^ 2 = (M 0 0 + M 1 1) • M - 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma sl2_cube_eq {K : Type*} [Field K] (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    let t := (A : Matrix (Fin 2) (Fin 2) K) 0 0 + (A : Matrix (Fin 2) (Fin 2) K) 1 1
    (A : Matrix (Fin 2) (Fin 2) K) ^ 3 =
      (t ^ 2 - 1) • (A : Matrix (Fin 2) (Fin 2) K) - t • (1 : Matrix (Fin 2) (Fin 2) K) := by
  intro t
  have hsq : (A : Matrix (Fin 2) (Fin 2) K) ^ 2 =
      t • (A : Matrix (Fin 2) (Fin 2) K) - 1 := sl2_sq_eq A
  calc (A : Matrix (Fin 2) (Fin 2) K) ^ 3
      = (A : Matrix (Fin 2) (Fin 2) K) * (A : Matrix (Fin 2) (Fin 2) K) ^ 2 := by rw [pow_succ']
    _ = (A : Matrix (Fin 2) (Fin 2) K) * (t • (A : Matrix (Fin 2) (Fin 2) K) - 1) := by rw [hsq]
    _ = t • ((A : Matrix (Fin 2) (Fin 2) K) ^ 2) - (A : Matrix (Fin 2) (Fin 2) K) := by
        rw [mul_sub, Matrix.mul_smul, mul_one, sq]
    _ = t • (t • (A : Matrix (Fin 2) (Fin 2) K) - 1) - (A : Matrix (Fin 2) (Fin 2) K) := by rw [hsq]
    _ = (t ^ 2 - 1) • (A : Matrix (Fin 2) (Fin 2) K) - t • (1 : Matrix (Fin 2) (Fin 2) K) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring

private lemma sl2_cube_eq_one_iff {K : Type*} [Field K] (h3 : 3 < ringChar K)
    (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    A ^ 3 = 1 ↔
      A = 1 ∨ (A : Matrix (Fin 2) (Fin 2) K) 0 0 + (A : Matrix (Fin 2) (Fin 2) K) 1 1 = -1 := by
  have h3ne0 : (3 : K) ≠ 0 := by
    intro h
    have hd := ringChar.dvd (by simpa using h : ((3 : ℕ) : K) = 0)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  constructor
  · intro hA3
    by_cases ht : (A : Matrix (Fin 2) (Fin 2) K) 0 0 + (A : Matrix (Fin 2) (Fin 2) K) 1 1 = -1
    · exact Or.inr ht
    · left
      let t := (A : Matrix (Fin 2) (Fin 2) K) 0 0 + (A : Matrix (Fin 2) (Fin 2) K) 1 1
      have hmat : (t ^ 2 - 1) • (A : Matrix (Fin 2) (Fin 2) K) -
          t • (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
        rw [← sl2_cube_eq A]
        exact congrArg Subtype.val hA3
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) hmat
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) hmat
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at h00 h11
      have htr : (t + 1) ^ 2 * (t - 2) = 0 := by
        have hsum : (t ^ 2 - 1) * t - 2 * t = 2 := by
          linear_combination h00 + h11
        linear_combination hsum
      have ht1 : t + 1 ≠ 0 := by
        intro h0
        exact ht (eq_neg_of_add_eq_zero_left h0)
      have ht2 : t = 2 := by
        rcases mul_eq_zero.mp htr with hsq0 | h20
        · exact False.elim (pow_ne_zero 2 ht1 hsq0)
        · exact sub_eq_zero.mp h20
      have h3mat : (3 : K) • (A : Matrix (Fin 2) (Fin 2) K) =
          (3 : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
        have ht2sq : t ^ 2 - 1 = (3 : K) := by rw [ht2]; norm_num
        have ht2p1 : t + 1 = (3 : K) := by rw [ht2]; norm_num
        ext i j
        have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) hmat
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
        rw [ht2sq] at hij
        have hij' : (3 : K) * (A : Matrix (Fin 2) (Fin 2) K) i j =
            (t + 1) * (1 : Matrix (Fin 2) (Fin 2) K) i j := by
          linear_combination hij
        rwa [ht2p1] at hij'
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) h3mat
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      exact mul_left_cancel₀ h3ne0 hij
  · rintro (rfl | ht)
    · simp
    · apply Subtype.ext
      change (A : Matrix (Fin 2) (Fin 2) K) ^ 3 = 1
      have h3m := sl2_cube_eq A
      dsimp only at h3m
      rw [h3m, ht]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring

private lemma sl2_cube_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h3 : 3 < ringChar K) :
    (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} : ℝ) =
      (Fintype.card K : ℝ) ^ 2 - (Fintype.card K : ℝ) + 1 +
        (Nat.card {a : K // a ^ 2 + a + 1 = 0} : ℝ) * (Fintype.card K : ℝ) := by
  have h3ne0 : (3 : K) ≠ 0 := by
    intro h
    have hd := ringChar.dvd (by simpa using h : ((3 : ℕ) : K) = 0)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  have hdisj : (1 : K) + (1 : K) ≠ -1 := by
    intro h
    apply h3ne0
    linear_combination h
  let S_tr := {A : Matrix.SpecialLinearGroup (Fin 2) K //
    (A : Matrix (Fin 2) (Fin 2) K) 0 0 + (A : Matrix (Fin 2) (Fin 2) K) 1 1 = -1}
  have e1 : {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} ≃ Option S_tr :=
    { toFun := fun ⟨A, hA⟩ =>
        if hA1 : A = 1 then none else some ⟨A, ((sl2_cube_eq_one_iff h3 A).mp hA).resolve_left hA1⟩
      invFun := fun
        | none => ⟨1, by simp⟩
        | some ⟨A, hAtr⟩ => ⟨A, (sl2_cube_eq_one_iff h3 A).mpr (Or.inr hAtr)⟩
      left_inv := fun ⟨A, hA⟩ => by
        by_cases hA1 : A = 1
        · subst hA1; simp
        · simp [hA1]
      right_inv := fun
        | none => by simp
        | some ⟨A, hAtr⟩ => by
          have hA1 : A ≠ 1 := by
            rintro rfl
            simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at hAtr
            exact hdisj hAtr
          simp [hA1] }
  let Pair (u : K) := {p : K × K // p.1 * p.2 = u}
  have e2 : S_tr ≃ Σ a : K, Pair (-(a ^ 2 + a + 1)) :=
    { toFun := fun ⟨A, htr⟩ =>
        ⟨A.1 0 0, ⟨(A.1 0 1, A.1 1 0), by
          have hd := A.prop
          rw [Matrix.det_fin_two] at hd
          have h11 : A.1 1 1 = -1 - A.1 0 0 := eq_sub_of_add_eq' htr
          rw [h11] at hd
          linear_combination -hd⟩⟩
      invFun := fun ⟨a, ⟨⟨b, c⟩, hbc⟩⟩ =>
        ⟨⟨!![a, b; c, -1 - a], by
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
            Matrix.cons_val_one]
          linear_combination -hbc⟩, by
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
            Matrix.cons_val_one]
          ring⟩
      left_inv := fun ⟨A, htr⟩ => by
        ext i j
        have h11 : A.1 1 1 = -1 - A.1 0 0 := eq_sub_of_add_eq' htr
        fin_cases i <;> fin_cases j <;> simp [h11]
      right_inv := fun ⟨a, ⟨⟨b, c⟩, hbc⟩⟩ => by
        simp }
  have hcard_ne0 : Fintype.card {b : K // b ≠ 0} = Fintype.card K - 1 := by
    have e0 : {x : K // x = 0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, rfl⟩
        left_inv := fun ⟨_, hx⟩ => Subtype.ext hx.symm
        right_inv := fun () => rfl }
    rw [Fintype.card_subtype_compl (fun x : K => x = 0), Fintype.card_congr e0, Fintype.card_unit]
  have hPair_ne : ∀ {u : K}, u ≠ 0 → Fintype.card (Pair u) = Fintype.card K - 1 := by
    intro u hu
    have ep : Pair u ≃ {b : K // b ≠ 0} :=
      { toFun := fun ⟨⟨b, c⟩, hbc⟩ => ⟨b, fun hb => by rw [hb, zero_mul] at hbc; exact hu hbc.symm⟩
        invFun := fun ⟨b, hb⟩ => ⟨(b, u / b), mul_div_cancel₀ u hb⟩
        left_inv := fun ⟨⟨b, c⟩, hbc⟩ => by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · dsimp
            have hb : b ≠ 0 := fun hb => by rw [hb, zero_mul] at hbc; exact hu hbc.symm
            exact ((eq_div_iff_mul_eq hb).mpr (by rw [mul_comm, hbc])).symm
        right_inv := fun ⟨b, hb⟩ => rfl }
    rw [Fintype.card_congr ep, hcard_ne0]
  have hPair_eq : Fintype.card (Pair (0 : K)) = Fintype.card K + (Fintype.card K - 1) := by
    have ep : Pair (0 : K) ≃ K ⊕ {b : K // b ≠ 0} :=
      { toFun := fun ⟨⟨b, c⟩, hbc⟩ =>
          if hb : b = 0 then Sum.inl c else Sum.inr ⟨b, hb⟩
        invFun := fun
          | Sum.inl c => ⟨(0, c), zero_mul c⟩
          | Sum.inr ⟨b, _⟩ => ⟨(b, 0), mul_zero b⟩
        left_inv := fun ⟨⟨b, c⟩, hbc⟩ => by
          by_cases hb : b = 0
          · subst hb; simp
          · have hc : c = 0 := (mul_eq_zero.mp hbc).resolve_left hb
            subst hc; simp [hb]
        right_inv := fun
          | Sum.inl c => by simp
          | Sum.inr ⟨b, hb⟩ => by simp [hb] }
    rw [Fintype.card_congr ep, Fintype.card_sum, hcard_ne0]
  have hcard_Str : Fintype.card S_tr =
      ∑ a : K, (if a ^ 2 + a + 1 = 0 then Fintype.card K + (Fintype.card K - 1)
        else Fintype.card K - 1) := by
    rw [Fintype.card_congr e2, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ^ 2 + a + 1 = 0
    · have h0 : -(a ^ 2 + a + 1) = 0 := by rw [ha, neg_zero]
      rw [if_pos ha, h0, hPair_eq]
    · have hne : -(a ^ 2 + a + 1) ≠ 0 := neg_ne_zero.mpr ha
      rw [if_neg ha, hPair_ne hne]
  let q : ℕ := Fintype.card K
  have hqpos : 1 ≤ q := Fintype.card_pos
  have hcard_eq : Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} =
      1 + q * (q - 1) + Nat.card {a : K // a ^ 2 + a + 1 = 0} * q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr e1, Fintype.card_option, hcard_Str]
    have hsplit : (∑ a : K, if a ^ 2 + a + 1 = 0 then q + (q - 1) else q - 1) =
        ∑ a : K, ((q - 1) + if a ^ 2 + a + 1 = 0 then q else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> omega
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    ring
  rw [hcard_eq]
  push_cast [hqpos]
  ring

private lemma zmod_root_count {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hpmod : p % 3 = 2) :
    Nat.card {a : ZMod p // a ^ 2 + a + 1 = 0} = 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro a _ ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  have ha1 : a ≠ 1 := by
    rintro rfl
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by linear_combination ha
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  have ha3 : a ^ 3 = 1 := by
    have : a ^ 3 - 1 = (a - 1) * (a ^ 2 + a + 1) := by ring
    rw [ha, mul_zero] at this
    exact sub_eq_zero.mp this
  let u : (ZMod p)ˣ := Units.mk0 a ha0
  have hu3 : u ^ 3 = 1 := Units.ext (by simpa [u] using ha3)
  have hup : u ^ (p - 1) = 1 := by
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient p, Nat.totient_prime Fact.out]
    rw [← hcard]
    exact pow_card_eq_one
  have hdiv : p - 1 = 3 * ((p - 1) / 3) + 1 := by omega
  have hu1 : u = 1 := by
    have h1 := hup
    rw [hdiv, pow_add, pow_mul, hu3, one_pow, one_mul, pow_one] at h1
    exact h1
  exact ha1 (congrArg Units.val hu1)

open Classical in
private lemma gf2_root_count {p : ℕ} [Fact p.Prime] (hpmod : p % 3 = 2) :
    Nat.card {a : GaloisField p 2 // a ^ 2 + a + 1 = 0} = 2 := by
  let K := GaloisField p 2
  have : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by norm_num)
  have hUcard : Fintype.card Kˣ = p ^ 2 - 1 := by
    rw [Fintype.card_units, hKcard]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmod1 : p ^ 2 % 3 = 1 := by
    rw [sq, Nat.mul_mod, hpmod]
  have hdvd3 : 3 ∣ p ^ 2 - 1 := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = p ^ 2 - 1 := by
    rw [← hUcard, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  let m := (p ^ 2 - 1) / 3
  have hm_pos : 0 < m := by
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  have hm_lt : m < p ^ 2 - 1 := by omega
  have h3m : 3 * m = p ^ 2 - 1 := by omega
  let u : Kˣ := g ^ m
  have hu3 : u ^ 3 = 1 := by
    dsimp [u]
    rw [← pow_mul, mul_comm, h3m, ← hord, pow_orderOf_eq_one]
  have hu1 : u ≠ 1 := by
    intro h
    dsimp [u] at h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hord] at hd
    have hle := Nat.le_of_dvd hm_pos hd
    omega
  let a : K := u
  have ha1 : a ≠ 1 := fun h => hu1 (Units.ext h)
  have ha3 : a ^ 3 = 1 := congrArg Units.val hu3
  have ha_root : a ^ 2 + a + 1 = 0 := by
    have hf : (a - 1) * (a ^ 2 + a + 1) = 0 := by
      calc (a - 1) * (a ^ 2 + a + 1) = a ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr ha3
    exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr ha1)
  have ha2_root : (a ^ 2) ^ 2 + a ^ 2 + 1 = 0 := by
    have : (a ^ 2) ^ 2 + a ^ 2 + 1 = a * a ^ 3 + a ^ 2 + 1 := by ring
    rw [this, ha3, mul_one]
    linear_combination ha_root
  have ha_ne_a2 : a ≠ a ^ 2 := by
    intro h
    have : a * (a - 1) = 0 := by linear_combination -h
    have ha0 : a ≠ 0 := u.ne_zero
    exact ha1 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha0))
  have hset : (Finset.univ.filter fun x : K => x ^ 2 + x + 1 = 0) = {a, a ^ 2} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      have hfac : (x - a) * (x - a ^ 2) = 0 := by
        calc (x - a) * (x - a ^ 2)
            = x ^ 2 - (a + a ^ 2) * x + a ^ 3 := by ring
          _ = x ^ 2 + x + 1 := by
            have had : a + a ^ 2 = -1 := by linear_combination ha_root
            rw [had, ha3]
            ring
          _ = 0 := hx
      rcases mul_eq_zero.mp hfac with hxa | hxa2
      · exact Or.inl (sub_eq_zero.mp hxa)
      · exact Or.inr (sub_eq_zero.mp hxa2)
    · rintro (rfl | rfl) <;> assumption
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, Finset.card_pair ha_ne_a2]

private lemma eval_at_zmod (P : Polynomial ℝ) (N p : ℕ) [Fact p.Prime]
    (hNp : N < p) (hp3 : 3 < p) (hpmod : p % 3 = 2)
    (hP : ∀ (K : Type) [Field K] [Fintype K], N < ringChar K →
      (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} : ℝ) =
        P.eval (Fintype.card K : ℝ)) :
    P.eval (Nat.cast p : ℝ) = (Nat.cast p : ℝ) ^ 2 - (Nat.cast p : ℝ) + 1 := by
  have hchar : N < ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]
    exact hNp
  have hchar3 : 3 < ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]
    exact hp3
  have hcard := sl2_cube_card (K := ZMod p) hchar3
  have hr := zmod_root_count hp3 hpmod
  have hZcard : Fintype.card (ZMod p) = p := ZMod.card p
  rw [hr, hZcard] at hcard
  have hPe := hP (ZMod p) hchar
  rw [hZcard] at hPe
  push_cast at hcard hPe
  linarith

open Classical in
private lemma eval_at_gf2 (P : Polynomial ℝ) (N p : ℕ) [Fact p.Prime]
    (hNp : N < p) (hp3 : 3 < p) (hpmod : p % 3 = 2)
    (hP : ∀ (K : Type) [Field K] [Fintype K], N < ringChar K →
      (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} : ℝ) =
        P.eval (Fintype.card K : ℝ)) :
    P.eval ((Nat.cast p : ℝ) ^ 2) =
      ((Nat.cast p : ℝ) ^ 2) ^ 2 + (Nat.cast p : ℝ) ^ 2 + 1 := by
  let K := GaloisField p 2
  have : Fintype K := Fintype.ofFinite K
  have hcharP : CharP K p := ⟨fun x => by
    rw [← map_natCast (algebraMap (ZMod p) K) x, map_eq_zero_iff _ (RingHom.injective _)]
    exact CharP.cast_eq_zero_iff (ZMod p) p x⟩
  have hchar_gf : ringChar K = p := by
    rw [ringChar.eq_iff]
    exact hcharP
  have hchar : N < ringChar K := by
    rw [hchar_gf]
    exact hNp
  have hchar3 : 3 < ringChar K := by
    rw [hchar_gf]
    exact hp3
  have hcard := sl2_cube_card (K := K) hchar3
  have hr := gf2_root_count hpmod
  have hGcard : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by norm_num)
  rw [hr, hGcard] at hcard
  have hPe := hP K hchar
  rw [hGcard] at hPe
  push_cast at hcard hPe
  linarith

end OMA.P397393

theorem OMA.solution : type_of% @OMA.S_mo_397393.main := by
  rintro ⟨P, N, hP⟩
  let seq : ℕ → ℕ := Nat.rec
    (Classical.choose (OMA.P397393.exists_prime_gt_and_mod3 (max N 3)))
    (fun _ p => Classical.choose (OMA.P397393.exists_prime_gt_and_mod3 p))
  have hseq_gt : ∀ k : ℕ, max N 3 < seq k ∧ (seq k).Prime ∧ seq k % 3 = 2 := by
    intro k
    induction k with
    | zero =>
      exact Classical.choose_spec (OMA.P397393.exists_prime_gt_and_mod3 (max N 3))
    | succ k ih =>
      have hsp := Classical.choose_spec (OMA.P397393.exists_prime_gt_and_mod3 (seq k))
      exact ⟨lt_trans ih.1 hsp.1, hsp.2⟩
  have hseq_mono : StrictMono seq := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    exact (Classical.choose_spec (OMA.P397393.exists_prime_gt_and_mod3 (seq k))).1
  let sR : ℕ → ℝ := fun k => Nat.cast (seq k)
  have hsR_inj : Function.Injective sR := fun a b hab =>
    hseq_mono.injective (Nat.cast_injective hab)
  have hP1 : ∀ k : ℕ, P.eval (sR k) = sR k ^ 2 - sR k + 1 := by
    intro k
    obtain ⟨hNk, hp, hmod⟩ := hseq_gt k
    exact @OMA.P397393.eval_at_zmod P N (seq k) ⟨hp⟩
      (lt_of_le_of_lt (le_max_left N 3) hNk) (lt_of_le_of_lt (le_max_right N 3) hNk) hmod hP
  have hP2 : ∀ k : ℕ, P.eval (sR k ^ 2) = (sR k ^ 2) ^ 2 + sR k ^ 2 + 1 := by
    intro k
    obtain ⟨hNk, hp, hmod⟩ := hseq_gt k
    exact @OMA.P397393.eval_at_gf2 P N (seq k) ⟨hp⟩
      (lt_of_le_of_lt (le_max_left N 3) hNk) (lt_of_le_of_lt (le_max_right N 3) hNk) hmod hP
  let Q1 : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.X + 1
  let Q2 : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.X + 1
  have heq1 : P = Q1 := by
    by_contra hne
    have hnz : P - Q1 ≠ 0 := sub_ne_zero.mpr hne
    let S : Finset ℝ := (Finset.range ((P - Q1).natDegree + 1)).image sR
    have hScard : S.card = (P - Q1).natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hsR_inj, Finset.card_range]
    have hSroots : ∀ r ∈ S, r ∈ (P - Q1).roots := by
      intro r hr
      rw [Finset.mem_image] at hr
      obtain ⟨k, _, rfl⟩ := hr
      rw [Polynomial.mem_roots hnz, Polynomial.IsRoot, Polynomial.eval_sub, hP1 k]
      simp [Q1]
    have hle := Finset.card_le_card (Finset.subset_iff.mpr fun r hr =>
      Multiset.mem_toFinset.mpr (hSroots r hr))
    have hdeg := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P - Q1))
    omega
  have heq2 : P = Q2 := by
    by_contra hne
    have hnz : P - Q2 ≠ 0 := sub_ne_zero.mpr hne
    have hinj2 : Function.Injective (fun k : ℕ => sR k ^ 2) := by
      intro a b hab
      have hsq : sR a = sR b := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (seq a), Nat.cast_nonneg (α := ℝ) (seq b)]
      exact hsR_inj hsq
    let S : Finset ℝ := (Finset.range ((P - Q2).natDegree + 1)).image (fun k => sR k ^ 2)
    have hScard : S.card = (P - Q2).natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hinj2, Finset.card_range]
    have hSroots : ∀ r ∈ S, r ∈ (P - Q2).roots := by
      intro r hr
      rw [Finset.mem_image] at hr
      obtain ⟨k, _, rfl⟩ := hr
      rw [Polynomial.mem_roots hnz, Polynomial.IsRoot, Polynomial.eval_sub, hP2 k]
      simp [Q2]
    have hle := Finset.card_le_card (Finset.subset_iff.mpr fun r hr =>
      Multiset.mem_toFinset.mpr (hSroots r hr))
    have hdeg := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P - Q2))
    omega
  have hQ : Q1 = Q2 := heq1.symm.trans heq2
  have h1 := congrArg (fun f : Polynomial ℝ => f.eval 1) hQ
  simp [Q1, Q2] at h1
