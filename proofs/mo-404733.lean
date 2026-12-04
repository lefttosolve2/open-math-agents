import OMAStatements.S_mo_404733

namespace OMA.P_mo_404733

open scoped BigOperators
open Matrix Equiv.Perm

/-! ### Part 1: Zolotarev's lemma for odd moduli -/

private lemma odd_units_pow (s : ℤˣ) {k : ℕ} (hk : Odd k) : s ^ k = s := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · exact hk.neg_one_pow

private lemma finEquiv_val {m : ℕ} [NeZero m] (x : ZMod m) :
    ((ZMod.finEquiv m).symm x).val = x.val := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => rfl

private lemma finEquiv_apply_eq_natCast {m : ℕ} [NeZero m] (i : Fin m) :
    ZMod.finEquiv m i = (i.val : ZMod m) := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (k + 1) i)).symm

private lemma natCast_toNat_emod {n : ℕ} [NeZero n] (x : ℤ) :
    (((x % (n : ℤ)).toNat : ℕ) : ZMod n) = (x : ZMod n) := by
  have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnn : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x hn
  rw [← Int.cast_natCast (R := ZMod n), Int.toNat_of_nonneg hnn, ZMod.intCast_mod]

private lemma val_intCast_emod {n : ℕ} [NeZero n] (x : ℤ) :
    ((x % (n : ℤ) : ℤ) : ZMod n).val = (x % (n : ℤ)).toNat := by
  have hn0 : 0 < n := NeZero.pos n
  have hlt : (x % (n : ℤ)).toNat < n := by
    have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < n)
    omega
  rw [ZMod.intCast_mod, ← natCast_toNat_emod x, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {q : ℝ} (hq0 : q ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, q ^ (f i) = q ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq0]

private lemma finRotate_eq_conj_addRight (m : ℕ) [NeZero m] :
    (ZMod.finEquiv m).toEquiv.symm.permCongr (Equiv.addRight (1 : ZMod m)) = finRotate m := by
  apply Equiv.ext
  intro i
  change (ZMod.finEquiv m).symm (ZMod.finEquiv m i + 1) = finRotate m i
  rw [finRotate_apply, ← map_one (ZMod.finEquiv m), ← map_add, RingEquiv.symm_apply_apply]

private lemma addRight_natCast_eq_pow (m : ℕ) (k : ℕ) :
    Equiv.addRight (k : ZMod m) = (Equiv.addRight (1 : ZMod m)) ^ k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, pow_zero]
    ext x
    simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, ← ih]
    ext x
    change x + ((k : ZMod m) + 1) = (x + 1) + (k : ZMod m)
    ring

private lemma sign_addRight_eq_one (m : ℕ) [NeZero m] (hm : Odd m) (c : ZMod m) :
    Equiv.Perm.sign (Equiv.addRight c) = 1 := by
  have h1 : Equiv.Perm.sign (Equiv.addRight (1 : ZMod m)) = 1 := by
    rw [← Equiv.Perm.sign_permCongr (ZMod.finEquiv m).toEquiv.symm,
      finRotate_eq_conj_addRight, sign_finRotate]
    rcases hm with ⟨k, rfl⟩
    simp [pow_mul]
  rw [← ZMod.natCast_zmod_val c, addRight_natCast_eq_pow, map_pow, h1, one_pow]

private lemma nat_mul_add_mod_mul (m n X Y : ℕ) (hY : Y < n) :
    (X * n + Y) % (m * n) = (X % m) * n + Y := by
  by_cases hm : m = 0
  · subst hm; simp
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  have hlt : (X % m) * n + Y < m * n := by
    have h1 : X % m + 1 ≤ m := Nat.mod_lt X hm0
    nlinarith
  have hEq : X * n + Y = (X / m) * (m * n) + ((X % m) * n + Y) := by
    have hdm := Nat.div_add_mod X m
    nlinarith
  rw [hEq, Nat.mul_add_mod_of_lt hlt]

private lemma sign_mulAction_mul (m n : ℕ) [NeZero m] [NeZero n] (hm : Odd m) (hn : Odd n)
    (u : (ZMod (m * n))ˣ) :
    Equiv.Perm.sign (MulAction.toPerm u : Equiv.Perm (ZMod (m * n))) =
      Equiv.Perm.sign (MulAction.toPerm (Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom u) : Equiv.Perm (ZMod m)) *
      Equiv.Perm.sign (MulAction.toPerm (Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom u) : Equiv.Perm (ZMod n)) := by
  have hm0 : 0 < m := NeZero.pos m
  have hn0 : 0 < n := NeZero.pos n
  have hmn0 : 0 < m * n := Nat.mul_pos hm0 hn0
  have : NeZero (m * n) := ⟨Nat.ne_of_gt hmn0⟩
  set um : (ZMod m)ˣ := Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom u
  set un : (ZMod n)ˣ := Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom u
  set a0 : ℕ := (u : ZMod (m * n)).val
  have ha0_mn : (a0 : ZMod (m * n)) = (u : ZMod (m * n)) := ZMod.natCast_zmod_val _
  have ha0_m : (a0 : ZMod m) = (um : ZMod m) := by
    change (a0 : ZMod m) = ZMod.castHom (dvd_mul_right m n) (ZMod m) (u : ZMod (m * n))
    rw [← ha0_mn, map_natCast]
  have ha0_n : (a0 : ZMod n) = (un : ZMod n) := by
    change (a0 : ZMod n) = ZMod.castHom (dvd_mul_left n m) (ZMod n) (u : ZMod (m * n))
    rw [← ha0_mn, map_natCast]
  let e : ZMod (m * n) ≃ Fin m × Fin n :=
    { toFun := fun x =>
        (⟨x.val / n, (Nat.div_lt_iff_lt_mul hn0).mpr x.val_lt⟩,
         ⟨x.val % n, Nat.mod_lt _ hn0⟩)
      invFun := fun p => ((p.1.val * n + p.2.val : ℕ) : ZMod (m * n))
      left_inv := fun x => by
        dsimp
        have h : x.val / n * n + x.val % n = x.val := by
          rw [mul_comm]; exact Nat.div_add_mod x.val n
        rw [h, ZMod.natCast_zmod_val]
      right_inv := fun ⟨q, r⟩ => by
        dsimp
        have hlt : q.val * n + r.val < m * n := by
          have h1 : q.val + 1 ≤ m := q.isLt
          nlinarith [r.isLt]
        have hv : ((q.val * n + r.val : ℕ) : ZMod (m * n)).val = q.val * n + r.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        apply Prod.ext
        · apply Fin.ext
          change (((q.val * n + r.val : ℕ) : ZMod (m * n)).val / n) = q.val
          rw [hv, mul_comm q.val n, Nat.mul_add_div hn0, Nat.div_eq_of_lt r.isLt, add_zero]
        · apply Fin.ext
          change (((q.val * n + r.val : ℕ) : ZMod (m * n)).val % n) = r.val
          rw [hv, mul_comm q.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt] }
  let hperm : Equiv.Perm (Fin n) :=
    (ZMod.finEquiv n).toEquiv.symm.permCongr (MulAction.toPerm un : Equiv.Perm (ZMod n))
  let gperm : Fin n → Equiv.Perm (Fin m) := fun r =>
    (ZMod.finEquiv m).toEquiv.symm.permCongr
      (Equiv.addRight ((a0 * r.val / n : ℕ) : ZMod m) * (MulAction.toPerm um : Equiv.Perm (ZMod m)))
  have hdecomp : e.permCongr (MulAction.toPerm u : Equiv.Perm (ZMod (m * n))) =
      Equiv.prodCongrRight (fun _ : Fin m => hperm) * Equiv.prodCongrLeft gperm := by
    apply Equiv.ext
    rintro ⟨q, r⟩
    have h1 : ((a0 : ZMod (m * n)) * ((q.val * n + r.val : ℕ) : ZMod (m * n))).val =
        ((a0 * q.val + a0 * r.val / n) % m) * n + (a0 * r.val % n) := by
      rw [← Nat.cast_mul, ZMod.val_natCast]
      have hsplit : a0 * (q.val * n + r.val) =
          (a0 * q.val + a0 * r.val / n) * n + (a0 * r.val % n) := by
        have hdm := Nat.div_add_mod (a0 * r.val) n
        nlinarith
      rw [hsplit]
      exact nat_mul_add_mod_mul m n _ _ (Nat.mod_lt _ hn0)
    apply Prod.ext
    · apply Fin.ext
      change ((u : ZMod (m * n)) * ((q.val * n + r.val : ℕ) : ZMod (m * n))).val / n =
        ((ZMod.finEquiv m).symm ((um : ZMod m) * ZMod.finEquiv m q + ((a0 * r.val / n : ℕ) : ZMod m))).val
      rw [← ha0_mn, ← ha0_m, finEquiv_val, finEquiv_apply_eq_natCast, h1,
        mul_comm ((a0 * q.val + a0 * r.val / n) % m) n, Nat.mul_add_div hn0,
        Nat.div_eq_of_lt (Nat.mod_lt _ hn0), add_zero, ← Nat.cast_mul, ← Nat.cast_add,
        ZMod.val_natCast]
    · apply Fin.ext
      change ((u : ZMod (m * n)) * ((q.val * n + r.val : ℕ) : ZMod (m * n))).val % n =
        ((ZMod.finEquiv n).symm ((un : ZMod n) * ZMod.finEquiv n r)).val
      rw [← ha0_mn, ← ha0_n, finEquiv_val, finEquiv_apply_eq_natCast, h1,
        mul_comm ((a0 * q.val + a0 * r.val / n) % m) n, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (Nat.mod_lt _ hn0), ← Nat.cast_mul, ZMod.val_natCast]
  have hsign := congrArg Equiv.Perm.sign hdecomp
  rw [Equiv.Perm.sign_permCongr, map_mul, Equiv.Perm.sign_prodCongrRight,
    Equiv.Perm.sign_prodCongrLeft] at hsign
  have hsh : Equiv.Perm.sign hperm = Equiv.Perm.sign (MulAction.toPerm un : Equiv.Perm (ZMod n)) := by
    exact Equiv.Perm.sign_permCongr _ _
  have hsg : ∀ r : Fin n, Equiv.Perm.sign (gperm r) =
      Equiv.Perm.sign (MulAction.toPerm um : Equiv.Perm (ZMod m)) := fun r => by
    dsimp [gperm]
    rw [Equiv.Perm.sign_permCongr, map_mul, sign_addRight_eq_one m hm, one_mul]
  rw [hsign]
  simp only [hsh, hsg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [odd_units_pow _ hm, odd_units_pow _ hn, mul_comm]

private lemma zolotarev_prime (p : ℕ) [Fact p.Prime] (hp : Odd p) (a : ℤ)
    (u : (ZMod p)ˣ) (hu : (u : ZMod p) = a) :
    ((Equiv.Perm.sign (MulAction.toPerm u : Equiv.Perm (ZMod p)) : ℤˣ) : ℤ) =
      legendreSym p a := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have h2 := hp_prime.two_le
    rcases hp with ⟨k, rfl⟩
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hg_ne_one : g ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hord
    omega
  have hcycle : (MulAction.toPerm g : Equiv.Perm (ZMod p)).IsCycle := by
    refine ⟨1, ?_, ?_⟩
    · simp only [MulAction.toPerm_apply, Units.smul_def, smul_eq_mul, mul_one]
      intro h
      exact hg_ne_one (Units.ext h)
    · intro y hy
      simp only [MulAction.toPerm_apply, Units.smul_def, smul_eq_mul] at hy
      have hy0 : y ≠ 0 := by
        intro h; subst h; simp at hy
      let uy : (ZMod p)ˣ := Units.mk0 y hy0
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg uy)
      refine ⟨k, ?_⟩
      have hact : ((MulAction.toPerm g : Equiv.Perm (ZMod p)) ^ k) 1 = (g ^ k) • (1 : ZMod p) := by
        have h1 : (MulAction.toPerm g : Equiv.Perm (ZMod p)) ^ k =
            MulAction.toPerm (g ^ k) := by
          change (MulAction.toPermHom (ZMod p)ˣ (ZMod p) g) ^ k =
            MulAction.toPermHom (ZMod p)ˣ (ZMod p) (g ^ k)
          exact (map_zpow (MulAction.toPermHom (ZMod p)ˣ (ZMod p)) g k).symm
        rw [h1, MulAction.toPerm_apply]
      rw [hact, hk, Units.smul_def, smul_eq_mul, mul_one]
      rfl
  have hsupp : (MulAction.toPerm g : Equiv.Perm (ZMod p)).support = Finset.univ.erase 0 := by
    ext x
    simp only [Equiv.Perm.mem_support, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h h0; subst h0; simp at h
    · intro hx hgx
      have : (g : ZMod p) = 1 := mul_right_cancel₀ hx (by simpa using hgx)
      exact hg_ne_one (Units.ext this)
  have hsign_g : Equiv.Perm.sign (MulAction.toPerm g : Equiv.Perm (ZMod p)) = -1 := by
    rw [hcycle.sign, hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
    rcases hp with ⟨k, rfl⟩
    simp [pow_mul]
  have hleg_g : legendreSym p ((g : ZMod p).val : ℤ) = -1 := by
    have hgz : (((g : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      exact Units.ne_zero g
    have hne1 : legendreSym p ((g : ZMod p).val : ℤ) ≠ 1 := by
      intro h1
      have hpow := legendreSym.eq_pow p ((g : ZMod p).val : ℤ)
      rw [h1, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val] at hpow
      have hgu : g ^ (p / 2) = 1 := Units.ext (by simpa using hpow.symm)
      have hdvd : orderOf g ∣ p / 2 := orderOf_dvd_of_pow_eq_one hgu
      rw [hord] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    rcases legendreSym.eq_one_or_neg_one p hgz with h | h
    · exact absurd h hne1
    · exact h
  obtain ⟨k0, hk0⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  let k : ℕ := (k0 % (orderOf g : ℤ)).toNat
  have hgk : g ^ k = u := by
    have hpos : (0 : ℤ) < orderOf g := by omega
    have hmod_nn : 0 ≤ k0 % (orderOf g : ℤ) := Int.emod_nonneg k0 (ne_of_gt hpos)
    have hdiv : k0 = (orderOf g : ℤ) * (k0 / (orderOf g : ℤ)) + (k : ℤ) := by
      have := Int.mul_ediv_add_emod k0 (orderOf g : ℤ)
      omega
    rw [← hk0, hdiv, _root_.zpow_add, _root_.zpow_mul, zpow_natCast, pow_orderOf_eq_one,
      _root_.one_zpow, one_mul, zpow_natCast]
  have hperm_u : (MulAction.toPerm u : Equiv.Perm (ZMod p)) =
      (MulAction.toPerm g : Equiv.Perm (ZMod p)) ^ k := by
    rw [← hgk]
    change MulAction.toPermHom (ZMod p)ˣ (ZMod p) (g ^ k) =
      (MulAction.toPermHom (ZMod p)ˣ (ZMod p) g) ^ k
    exact map_pow (MulAction.toPermHom (ZMod p)ˣ (ZMod p)) g k
  rw [hperm_u, map_pow, hsign_g]
  have hmod : (a : ZMod p) = (((g : ZMod p).val : ℤ) ^ k : ZMod p) := by
    rw [← hu, ← hgk, Units.val_pow_eq_pow_val]
    simp
  have hleg_a : legendreSym p a = legendreSym p (((g : ZMod p).val : ℤ) ^ k) := by
    rw [legendreSym.mod p a, legendreSym.mod p (((g : ZMod p).val : ℤ) ^ k)]
    have hval : (a % (p : ℤ)) = (((g : ZMod p).val : ℤ) ^ k) % (p : ℤ) := by
      have h1 : ((a % (p : ℤ) : ℤ) : ZMod p) = ((((g : ZMod p).val : ℤ) ^ k % (p : ℤ) : ℤ) : ZMod p) := by
        simpa [ZMod.intCast_mod] using hmod
      have hp0 : (p : ℤ) ≠ 0 := by omega
      have hlt1 : (a % (p : ℤ)).toNat < p := by
        have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < p)
        omega
      have hlt2 : ((((g : ZMod p).val : ℤ) ^ k) % (p : ℤ)).toNat < p := by
        have := Int.emod_lt_of_pos (((g : ZMod p).val : ℤ) ^ k) (by omega : (0 : ℤ) < p)
        omega
      have hnn1 := Int.emod_nonneg a hp0
      have hnn2 := Int.emod_nonneg (((g : ZMod p).val : ℤ) ^ k) hp0
      have hv1 : ((a % (p : ℤ) : ℤ) : ZMod p).val = (a % (p : ℤ)).toNat := val_intCast_emod a
      have hv2 : ((((g : ZMod p).val : ℤ) ^ k % (p : ℤ) : ℤ) : ZMod p).val =
          ((((g : ZMod p).val : ℤ) ^ k) % (p : ℤ)).toNat :=
        val_intCast_emod (((g : ZMod p).val : ℤ) ^ k)
      have hveq := congrArg ZMod.val h1
      rw [hv1, hv2] at hveq
      omega
    rw [hval]
  rw [hleg_a, jacobiSym.legendreSym.to_jacobiSym, jacobiSym.pow_left,
    ← jacobiSym.legendreSym.to_jacobiSym, hleg_g]
  simp

private lemma zolotarev_odd : ∀ (n : ℕ) [NeZero n], Odd n → ∀ (a : ℤ) (u : (ZMod n)ˣ),
    (u : ZMod n) = a →
    ((Equiv.Perm.sign (MulAction.toPerm u : Equiv.Perm (ZMod n)) : ℤˣ) : ℤ) = jacobiSym a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro inst hn a u hu
    by_cases h1 : n = 1
    · subst h1
      have hsub : Subsingleton (ZMod 1) := inferInstance
      have hperm : (MulAction.toPerm u : Equiv.Perm (ZMod 1)) = 1 := Subsingleton.elim _ _
      rw [hperm, map_one, jacobiSym.one_right]
      rfl
    · have hn1 : 1 < n := by
        rcases hn with ⟨k, rfl⟩
        omega
      obtain ⟨p, m, hp_prime, hp_odd, hm_odd, hm_pos, hm_lt, rfl⟩ :
          ∃ p m : ℕ, p.Prime ∧ Odd p ∧ Odd m ∧ 0 < m ∧ m < n ∧ p * m = n := by
        have hp_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hpm : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hpdvd
        have hodd_pm : Odd (n.minFac * (n / n.minFac)) := by rwa [hpm]
        have hp_o : Odd n.minFac := (Nat.odd_mul.mp hodd_pm).1
        have hm_o : Odd (n / n.minFac) := (Nat.odd_mul.mp hodd_pm).2
        have hm_p : 0 < n / n.minFac := by rcases hm_o with ⟨k, hk⟩; omega
        have hm_l : n / n.minFac < n := by
          have hp2 : 2 ≤ n.minFac := hp_pr.two_le
          nlinarith
        exact ⟨n.minFac, n / n.minFac, hp_pr, hp_o, hm_o, hm_p, hm_l, hpm⟩
      have : Fact p.Prime := ⟨hp_prime⟩
      have : NeZero p := ⟨hp_prime.ne_zero⟩
      have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
      rw [sign_mulAction_mul p m hp_odd hm_odd u, Units.val_mul]
      have hup : ((Units.map (ZMod.castHom (dvd_mul_right p m) (ZMod p)).toMonoidHom u : (ZMod p)ˣ) : ZMod p) = a := by
        change ZMod.castHom (dvd_mul_right p m) (ZMod p) (u : ZMod (p * m)) = a
        rw [hu, map_intCast]
      have hum : ((Units.map (ZMod.castHom (dvd_mul_left m p) (ZMod m)).toMonoidHom u : (ZMod m)ˣ) : ZMod m) = a := by
        change ZMod.castHom (dvd_mul_left m p) (ZMod m) (u : ZMod (p * m)) = a
        rw [hu, map_intCast]
      rw [zolotarev_prime p hp_odd a _ hup, ih m hm_lt hm_odd a _ hum,
        jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mul_right' a hp_prime.ne_zero (Nat.ne_of_gt hm_pos)]

/-! ### Part 2: Elementary matrix determinant identities -/

private lemma det_vecMulVec_one_sub_one (n : ℕ) [NeZero n] (v : Fin n → ℝ) :
    (Matrix.vecMulVec v (fun _ => (1 : ℝ)) - 1).det =
      (-1 : ℝ) ^ (n - 1) * ((∑ i, v i) - 1) := by
  have hn : 0 < n := NeZero.pos n
  let z : Fin n := ⟨0, hn⟩
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec v (fun _ => (1 : ℝ)) - 1
  let L : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if i = j then 1 else if i = z then 1 else 0
  let R : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if i = j then 1 else if i = z then -1 else 0
  have hL_tri : L.BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hiz : i ≠ z := fun h => by
      subst h
      exact Nat.not_lt_zero j.val hij
    simp [L, hne, hiz]
  have hR_tri : R.BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hiz : i ≠ z := fun h => by
      subst h
      exact Nat.not_lt_zero j.val hij
    simp [R, hne, hiz]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL_tri]
    simp [L]
  have hR_det : R.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hR_tri]
    simp [R]
  have hBR : ∀ i j : Fin n, (B * R) i j =
      if j = z then v i - (if i = z then 1 else 0)
      else (if i = z then 1 else 0) - (if i = j then 1 else 0) := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hj : j = z
    · subst hj
      rw [Finset.sum_eq_single z]
      · simp [B, R, Matrix.vecMulVec_apply, Matrix.one_apply]
      · intro k _ hkz
        have hk : R k z = 0 := by
          simp [R, hkz]
        simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsum : ∑ k : Fin n, B i k * R k j = B i z * R z j + B i j * R j j := by
        rw [← Finset.sum_subset (s₁ := {z, j}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (Ne.symm hj)]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [R, hk.1, hk.2]
      rw [hsum, if_neg hj]
      simp [B, R, hj, Ne.symm hj, Matrix.vecMulVec_apply, Matrix.one_apply]
  have hLBR_entry : ∀ i j : Fin n, (L * (B * R)) i j =
      if i = z then (if j = z then (∑ k, v k) - 1 else 0)
      else (if j = z then v i else if i = j then -1 else 0) := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hi : i = z
    · subst hi
      have hrow : ∀ k : Fin n, L z k = 1 := fun k => by
        by_cases hk : z = k <;> simp [L, hk]
      simp_rw [hrow, one_mul, hBR]
      simp only [if_true]
      by_cases hj : j = z
      · subst hj
        simp only [if_true, Finset.sum_sub_distrib]
        have h1 : ∑ x : Fin n, (if x = z then (1 : ℝ) else 0) = 1 := by simp
        rw [h1]
      · simp only [if_neg hj, Finset.sum_sub_distrib]
        have h1 : ∑ x : Fin n, (if x = z then (1 : ℝ) else 0) = 1 := by simp
        have h2 : ∑ x : Fin n, (if x = j then (1 : ℝ) else 0) = 1 := by simp
        rw [h1, h2, sub_self]
    · rw [Finset.sum_eq_single i]
      · simp only [L, Matrix.of_apply, if_pos rfl, one_mul, hBR, if_neg hi]
        split_ifs <;> ring
      · intro k _ hki
        have : L i k = 0 := by simp [L, Ne.symm hki, hi]
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hLBR_tri : (L * (B * R)).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := hij
    have hne : i ≠ j := ne_of_lt hij'
    have hjz : j ≠ z := fun h => by
      subst h
      exact Nat.not_lt_zero i.val hij'
    rw [hLBR_entry]
    split_ifs <;> simp_all
  have hdet_eq : B.det = (L * (B * R)).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hL_det, hR_det, one_mul, mul_one]
  rw [hdet_eq, Matrix.det_of_isLowerTriangular (L * (B * R)) hLBR_tri]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z)]
  have hz_diag : (L * (B * R)) z z = (∑ k, v k) - 1 := by simp [hLBR_entry]
  have hrest : ∀ i ∈ Finset.univ.erase z, (L * (B * R)) i i = -1 := fun i hi => by
    have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
    simp [hLBR_entry, hiz]
  rw [hz_diag, Finset.prod_congr rfl hrest, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin, mul_comm]

private lemma det_T_matrix (n : ℕ) [NeZero n] (q : ℝ) :
    (Matrix.of fun r s : Fin n => if s.val ≤ r.val then (1 : ℝ) else q⁻¹).det =
      (1 - q⁻¹) ^ (n - 1) := by
  have hn : 0 < n := NeZero.pos n
  let z : Fin n := ⟨0, hn⟩
  let T : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r s => if s.val ≤ r.val then (1 : ℝ) else q⁻¹
  let L : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if i = j then 1 else if j.val + 1 = i.val then -1 else 0
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := hij
    have hne : i ≠ j := ne_of_lt hij'
    have h1 : j.val + 1 ≠ i.val := by omega
    simp [L, hne, h1]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    simp [L]
  have hLT_entry : ∀ i j : Fin n, (L * T) i j =
      if i = z then (if j = z then 1 else q⁻¹)
      else if i = j then 1 - q⁻¹ else 0 := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hi : i = z
    · subst hi
      rw [Finset.sum_eq_single z]
      · change (if z = z then (1 : ℝ) else if z.val + 1 = z.val then -1 else 0) *
            (if j.val ≤ z.val then (1 : ℝ) else q⁻¹) =
            if z = z then (if j = z then 1 else q⁻¹) else if z = j then 1 - q⁻¹ else 0
        rw [if_pos rfl, if_pos rfl, one_mul]
        by_cases hj : j = z
        · subst hj; simp
        · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
          have hnot : ¬ j.val ≤ z.val := by dsimp [z]; omega
          rw [if_neg hnot, if_neg hj]
      · intro k _ hkz
        have : L z k = 0 := by
          change (if z = k then (1 : ℝ) else if k.val + 1 = z.val then -1 else 0) = 0
          rw [if_neg (Ne.symm hkz), if_neg (by dsimp [z]; omega)]
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      let prev : Fin n := ⟨i.val - 1, by omega⟩
      have hne_prev : prev ≠ i := fun h => by
        have := congrArg Fin.val h
        dsimp [prev] at this
        omega
      have hsum : ∑ k : Fin n, L i k * T k j = L i prev * T prev j + L i i * T i j := by
        rw [← Finset.sum_subset (s₁ := {prev, i}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne_prev]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hk1 : i ≠ k := Ne.symm hk.2
          have hk2 : k.val + 1 ≠ i.val := fun h => hk.1 (Fin.ext (by dsimp [prev]; omega))
          simp [L, hk1, hk2]
      rw [hsum, if_neg hi]
      have hLprev : L i prev = -1 := by
        simp [L, Ne.symm hne_prev, prev, Nat.sub_add_cancel hipos]
      have hLi : L i i = 1 := by simp [L]
      rw [hLprev, hLi]
      simp only [T, Matrix.of_apply, neg_one_mul, one_mul, prev]
      by_cases hij : i = j
      · subst hij
        have h1 : ¬ i.val ≤ i.val - 1 := by omega
        simp [h1]
        ring
      · have hneval : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases hle : j.val ≤ i.val
        · have hle2 : j.val ≤ i.val - 1 := by omega
          simp [hij, hle, hle2]
        · have hle2 : ¬ j.val ≤ i.val - 1 := by omega
          simp [hij, hle, hle2]
  have hLT_tri : (L * T).BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hiz : i ≠ z := fun h => by
      subst h
      exact Nat.not_lt_zero j.val hij
    rw [hLT_entry, if_neg hiz, if_neg hne]
  have hdet_eq : T.det = (L * T).det := by
    rw [Matrix.det_mul, hL_det, one_mul]
  rw [hdet_eq, Matrix.det_of_isUpperTriangular hLT_tri]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z)]
  have hz_diag : (L * T) z z = 1 := by simp [hLT_entry]
  have hrest : ∀ i ∈ Finset.univ.erase z, (L * T) i i = 1 - q⁻¹ := fun i hi => by
    have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
    simp [hLT_entry, hiz]
  rw [hz_diag, one_mul, Finset.prod_congr rfl hrest, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]

/-! ### Part 3: Proof of Identity 1 -/

private lemma qint_combo {q : ℝ} (hq0 : q ≠ 0) (e0 c : ℤ) :
    q ^ c * OMA.S_mo_404733.qint q e0 - (1 + q ^ c) * OMA.S_mo_404733.qint q (e0 + c) +
      OMA.S_mo_404733.qint q (e0 + 2 * c) = 0 := by
  simp only [OMA.S_mo_404733.qint]
  have h1 : q ^ (e0 + c) = q ^ e0 * q ^ c := zpow_add₀ hq0 e0 c
  have h2 : q ^ (e0 + 2 * c) = q ^ e0 * (q ^ c * q ^ c) := by
    rw [zpow_add₀ hq0, two_mul, zpow_add₀ hq0]
  rw [h1, h2]
  ring

private lemma det_M1_noncoprime_a (a : ℤ) (n : ℕ) (hn : Odd n) (q : ℝ) (hq0 : q ≠ 0)
    (hgcd : a.gcd n ≠ 1) :
    (Matrix.of fun j k : Fin n =>
        OMA.S_mo_404733.qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)).det = 0 := by
  set d := a.gcd n
  have hd_dvd_n : d ∣ n := Int.ofNat_dvd.mp (Int.gcd_dvd_right a (n : ℤ))
  have hd_dvd_a : (d : ℤ) ∣ a := Int.gcd_dvd_left a (n : ℤ)
  have hd_odd : Odd d := hn.of_dvd_nat hd_dvd_n
  have hd3 : 3 ≤ d := by
    rcases hd_odd with ⟨t, ht⟩
    omega
  set m := n / d
  have hdm : d * m = n := Nat.mul_div_cancel' hd_dvd_n
  have hm0 : 0 < m := by
    rcases hn with ⟨t, ht⟩
    nlinarith
  have h2m_lt : 2 * m < n := by nlinarith
  have hm_lt : m < n := by omega
  have h0_lt : 0 < n := by omega
  let i0 : Fin n := ⟨0, h0_lt⟩
  let i1 : Fin n := ⟨m, hm_lt⟩
  let i2 : Fin n := ⟨2 * m, h2m_lt⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  obtain ⟨c, hc⟩ := hd_dvd_a
  have ham : a * (m : ℤ) = c * (n : ℤ) := by
    have hdm' : (d : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast hdm
    calc a * (m : ℤ) = (d : ℤ) * c * (m : ℤ) := by rw [hc]
      _ = c * ((d : ℤ) * (m : ℤ)) := by ring
      _ = c * (n : ℤ) := by rw [hdm']
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j k => OMA.S_mo_404733.qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)
  let v : Fin n → ℝ := fun i =>
    if i = i0 then q ^ c else if i = i1 then -(1 + q ^ c) else if i = i2 then 1 else 0
  have hv_ne : v ≠ 0 := by
    intro h
    have := congrFun h i2
    simp [v, h02.symm, h12.symm] at this
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨v, hv_ne, ?_⟩
  ext k
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  have hsum : ∑ i : Fin n, v i * M i k =
      v i0 * M i0 k + v i1 * M i1 k + v i2 * M i2 k := by
    rw [← Finset.sum_subset (s₁ := {i0, i1, i2}) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      ring
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [v, hi.1, hi.2.1, hi.2.2]
  rw [hsum]
  simp only [v, if_pos rfl, if_true, if_neg h01.symm, if_neg h02.symm, if_neg h12.symm, M,
    Matrix.of_apply, i0, i1, i2, Nat.cast_zero, zero_add]
  have hn_ne : (n : ℤ) ≠ 0 := by omega
  set e0 : ℤ := (a * 1 - (a + 1) * (k + 1 : ℤ)) / (n : ℤ)
  have he1 : (a * ((m : ℤ) + 1) - (a + 1) * (k + 1 : ℤ)) / (n : ℤ) = e0 + c := by
    have hnum : a * ((m : ℤ) + 1) - (a + 1) * (k + 1 : ℤ) =
        (a * 1 - (a + 1) * (k + 1 : ℤ)) + c * (n : ℤ) := by linarith
    rw [hnum, Int.add_mul_ediv_right _ _ hn_ne]
  have he2 : (a * ((2 * m : ℕ) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / (n : ℤ) = e0 + 2 * c := by
    have hnum : a * ((2 * m : ℕ) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ) =
        (a * 1 - (a + 1) * (k + 1 : ℤ)) + (2 * c) * (n : ℤ) := by
      push_cast; linarith
    rw [hnum, Int.add_mul_ediv_right _ _ hn_ne]
  rw [he1, he2]
  have hcomb := qint_combo hq0 e0 c
  rw [← hcomb]
  ring

private lemma det_M1_noncoprime_a1 (a : ℤ) (n : ℕ) (hn : Odd n) (q : ℝ) (hq0 : q ≠ 0)
    (hgcd : (a + 1).gcd n ≠ 1) :
    (Matrix.of fun j k : Fin n =>
        OMA.S_mo_404733.qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)).det = 0 := by
  set d := (a + 1).gcd n
  have hd_dvd_n : d ∣ n := Int.ofNat_dvd.mp (Int.gcd_dvd_right (a + 1) (n : ℤ))
  have hd_dvd_a1 : (d : ℤ) ∣ (a + 1) := Int.gcd_dvd_left (a + 1) (n : ℤ)
  have hd_odd : Odd d := hn.of_dvd_nat hd_dvd_n
  have hd3 : 3 ≤ d := by
    rcases hd_odd with ⟨t, ht⟩
    omega
  set m := n / d
  have hdm : d * m = n := Nat.mul_div_cancel' hd_dvd_n
  have hm0 : 0 < m := by
    rcases hn with ⟨t, ht⟩
    nlinarith
  have h2m_lt : 2 * m < n := by nlinarith
  have hm_lt : m < n := by omega
  have h0_lt : 0 < n := by omega
  let k0 : Fin n := ⟨0, h0_lt⟩
  let k1 : Fin n := ⟨m, hm_lt⟩
  let k2 : Fin n := ⟨2 * m, h2m_lt⟩
  have h01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
  have h02 : k0 ≠ k2 := fun h => by have := congrArg Fin.val h; dsimp [k0, k2] at this; omega
  have h12 : k1 ≠ k2 := fun h => by have := congrArg Fin.val h; dsimp [k1, k2] at this; omega
  obtain ⟨c, hc⟩ := hd_dvd_a1
  have ha1m : (a + 1) * (m : ℤ) = c * (n : ℤ) := by
    have hdm' : (d : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast hdm
    calc (a + 1) * (m : ℤ) = (d : ℤ) * c * (m : ℤ) := by rw [hc]
      _ = c * ((d : ℤ) * (m : ℤ)) := by ring
      _ = c * (n : ℤ) := by rw [hdm']
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j k => OMA.S_mo_404733.qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)
  let v : Fin n → ℝ := fun k =>
    if k = k0 then q ^ (-c) else if k = k1 then -(1 + q ^ (-c)) else if k = k2 then 1 else 0
  have hv_ne : v ≠ 0 := by
    intro h
    have := congrFun h k2
    simp [v, h02.symm, h12.symm] at this
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv_ne, ?_⟩
  ext j
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hsum : ∑ k : Fin n, M j k * v k =
      M j k0 * v k0 + M j k1 * v k1 + M j k2 * v k2 := by
    rw [← Finset.sum_subset (s₁ := {k0, k1, k2}) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      ring
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [v, hk.1, hk.2.1, hk.2.2]
  rw [hsum]
  simp only [v, if_pos rfl, if_true, if_neg h01.symm, if_neg h02.symm, if_neg h12.symm, M,
    Matrix.of_apply, k0, k1, k2, Nat.cast_zero, zero_add]
  have hn_ne : (n : ℤ) ≠ 0 := by omega
  set e0 : ℤ := (a * (j + 1 : ℤ) - (a + 1) * 1) / (n : ℤ)
  have he1 : (a * (j + 1 : ℤ) - (a + 1) * ((m : ℤ) + 1)) / (n : ℤ) = e0 + (-c) := by
    have hnum : a * (j + 1 : ℤ) - (a + 1) * ((m : ℤ) + 1) =
        (a * (j + 1 : ℤ) - (a + 1) * 1) + (-c) * (n : ℤ) := by linarith
    rw [hnum, Int.add_mul_ediv_right _ _ hn_ne]
  have he2 : (a * (j + 1 : ℤ) - (a + 1) * ((2 * m : ℕ) + 1 : ℤ)) / (n : ℤ) = e0 + 2 * (-c) := by
    have hnum : a * (j + 1 : ℤ) - (a + 1) * ((2 * m : ℕ) + 1 : ℤ) =
        (a * (j + 1 : ℤ) - (a + 1) * 1) + (2 * (-c)) * (n : ℤ) := by
      push_cast; linarith
    rw [hnum, Int.add_mul_ediv_right _ _ hn_ne]
  rw [he1, he2]
  have hcomb := qint_combo hq0 e0 (-c)
  rw [← hcomb]
  ring

private lemma unit_of_int_gcd_eq_one (n : ℕ) [NeZero n] (a : ℤ) (h : a.gcd n = 1) :
    ∃ u : (ZMod n)ˣ, (u : ZMod n) = a := by
  have hn0 : 0 < n := NeZero.pos n
  set r : ℕ := (a % (n : ℤ)).toNat
  have hr_eq : (r : ℤ) = a % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have hcop : Nat.Coprime r n := by
    have h1 : (r : ℤ).gcd n = a.gcd n := by
      rw [hr_eq, Int.gcd_emod]
    rw [Int.gcd_natCast_natCast] at h1
    exact h1.trans h
  refine ⟨ZMod.unitOfCoprime r hcop, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ← Int.cast_natCast, hr_eq, ZMod.intCast_mod]

private lemma det_M1_coprime (a : ℤ) (n : ℕ) (hn : Odd n) (hn3 : 3 ≤ n) (q : ℝ)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (ha : a.gcd n = 1) (ha1 : (a + 1).gcd n = 1) :
    (Matrix.of fun j k : Fin n =>
        OMA.S_mo_404733.qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)).det =
      -(jacobiSym (a * (a + 1)) n : ℝ) * q ^ ((1 - 3 * (n : ℤ)) / 2) := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hn_pos_z : (0 : ℤ) < n := by omega
  have hn_ne_z : (n : ℤ) ≠ 0 := by omega
  have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  have h1qi : (1 : ℝ) - q⁻¹ ≠ 0 := by
    intro h
    have : q⁻¹ = 1 := (sub_eq_zero.mp h).symm
    exact hq1 (inv_eq_one.mp this)
  obtain ⟨ua, hua⟩ := unit_of_int_gcd_eq_one n a ha
  obtain ⟨ua1, hua1⟩ := unit_of_int_gcd_eq_one n (a + 1) ha1
  let zmodOfFin : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  let shift1 : Equiv.Perm (ZMod n) := Equiv.addRight (1 : ZMod n)
  let σ : Equiv.Perm (Fin n) :=
    zmodOfFin.symm.permCongr ((MulAction.toPerm ua : Equiv.Perm (ZMod n)) * shift1)
  let τ : Equiv.Perm (Fin n) :=
    zmodOfFin.symm.permCongr ((MulAction.toPerm ua1 : Equiv.Perm (ZMod n)) * shift1)
  have hσ_val : ∀ j : Fin n, ((σ j).val : ℤ) = (a * (j + 1 : ℤ)) % (n : ℤ) := by
    intro j
    have hcast : ((σ j).val : ZMod n) = (a * (j + 1 : ℤ) : ZMod n) := by
      have h1 : (σ j).val = ((ua : ZMod n) * (ZMod.finEquiv n j + 1)).val := finEquiv_val _
      rw [h1, ZMod.natCast_zmod_val, hua, finEquiv_apply_eq_natCast]
      push_cast; ring
    have hmod_nn := Int.emod_nonneg (a * (j + 1 : ℤ)) hn_ne_z
    have hmod_lt := Int.emod_lt_of_pos (a * (j + 1 : ℤ)) hn_pos_z
    have hcast2 : (((a * (j + 1 : ℤ)) % (n : ℤ)).toNat : ZMod n) = (a * (j + 1 : ℤ) : ZMod n) := by
      simpa using natCast_toNat_emod (n := n) (a * (j + 1 : ℤ))
    have heq : ((σ j).val : ZMod n).val = (((a * (j + 1 : ℤ)) % (n : ℤ)).toNat : ZMod n).val := by
      rw [hcast, hcast2]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (σ j).isLt,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at heq
    omega
  have hτ_val : ∀ k : Fin n, ((τ k).val : ℤ) = ((a + 1) * (k + 1 : ℤ)) % (n : ℤ) := by
    intro k
    have hcast : ((τ k).val : ZMod n) = ((a + 1) * (k + 1 : ℤ) : ZMod n) := by
      have h1 : (τ k).val = ((ua1 : ZMod n) * (ZMod.finEquiv n k + 1)).val := finEquiv_val _
      rw [h1, ZMod.natCast_zmod_val, hua1, finEquiv_apply_eq_natCast]
      push_cast; ring
    have hmod_nn := Int.emod_nonneg ((a + 1) * (k + 1 : ℤ)) hn_ne_z
    have hmod_lt := Int.emod_lt_of_pos ((a + 1) * (k + 1 : ℤ)) hn_pos_z
    have hcast2 : ((((a + 1) * (k + 1 : ℤ)) % (n : ℤ)).toNat : ZMod n) =
        ((a + 1) * (k + 1 : ℤ) : ZMod n) := by
      simpa using natCast_toNat_emod (n := n) ((a + 1) * (k + 1 : ℤ))
    have heq : ((τ k).val : ZMod n).val = ((((a + 1) * (k + 1 : ℤ)) % (n : ℤ)).toNat : ZMod n).val := by
      rw [hcast, hcast2]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (τ k).isLt,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at heq
    omega
  let Q : Fin n → ℤ := fun j => (a * (j + 1 : ℤ)) / (n : ℤ)
  let P : Fin n → ℤ := fun k => ((a + 1) * (k + 1 : ℤ)) / (n : ℤ)
  have hQ_eq : ∀ j : Fin n, Q j * (n : ℤ) + ((σ j).val : ℤ) = a * (j + 1 : ℤ) := fun j => by
    rw [hσ_val j]
    have := Int.mul_ediv_add_emod (a * (j + 1 : ℤ)) (n : ℤ)
    linarith
  have hP_eq : ∀ k : Fin n, P k * (n : ℤ) + ((τ k).val : ℤ) = (a + 1) * (k + 1 : ℤ) := fun k => by
    rw [hτ_val k]
    have := Int.mul_ediv_add_emod ((a + 1) * (k + 1 : ℤ)) (n : ℤ)
    linarith
  let E : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j k => q ^ ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / (n : ℤ))
  let T : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r s => if s.val ≤ r.val then (1 : ℝ) else q⁻¹
  let DQ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j => q ^ (Q j))
  let DP : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun k => q ^ (-P k))
  have hE_factor : E = DQ * (T.submatrix σ τ) * DP := by
    ext j k
    change q ^ ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / (n : ℤ)) =
      (DQ * T.submatrix σ τ * DP) j k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [T, Matrix.of_apply, Matrix.submatrix_apply]
    have hdiff : a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ) =
        (((σ j).val : ℤ) - ((τ k).val : ℤ)) + (Q j - P k) * (n : ℤ) := by
      linarith [hQ_eq j, hP_eq k]
    rw [hdiff, Int.add_mul_ediv_right _ _ hn_ne_z]
    have hσlt : ((σ j).val : ℤ) < n := by exact_mod_cast (σ j).isLt
    have hτlt : ((τ k).val : ℤ) < n := by exact_mod_cast (τ k).isLt
    by_cases hle : (τ k).val ≤ (σ j).val
    · rw [if_pos hle, mul_one]
      have hdiv0 : (((σ j).val : ℤ) - ((τ k).val : ℤ)) / (n : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by omega)
      rw [hdiv0, zero_add, sub_eq_add_neg, zpow_add₀ hq0]
    · rw [if_neg hle]
      have hdiv1 : (((σ j).val : ℤ) - ((τ k).val : ℤ)) / (n : ℤ) = -1 := by
        have h1 : ((σ j).val : ℤ) - ((τ k).val : ℤ) =
            (((σ j).val : ℤ) - ((τ k).val : ℤ) + n) + (-1) * (n : ℤ) := by ring
        rw [h1, Int.add_mul_ediv_right _ _ hn_ne_z,
          Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      rw [hdiv1]
      have hexp : (-1 : ℤ) + (Q j - P k) = Q j + (-1) + (-P k) := by ring
      rw [hexp, zpow_add₀ hq0, zpow_add₀ hq0, _root_.zpow_neg_one]
  -- Step 3a: Compute det(E)
  have hsum_QP : ∑ j : Fin n, Q j - ∑ k : Fin n, P k = -(((n : ℤ) + 1) / 2) := by
    have h1 : (∑ j : Fin n, Q j) * (n : ℤ) + ∑ j : Fin n, ((σ j).val : ℤ) =
        a * ∑ j : Fin n, (j + 1 : ℤ) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hQ_eq j
    have h2 : (∑ k : Fin n, P k) * (n : ℤ) + ∑ k : Fin n, ((τ k).val : ℤ) =
        (a + 1) * ∑ k : Fin n, (k + 1 : ℤ) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hP_eq k
    have hσ_sum : ∑ j : Fin n, ((σ j).val : ℤ) = ∑ r : Fin n, (r.val : ℤ) :=
      Fintype.sum_equiv σ _ _ fun _ => rfl
    have hτ_sum : ∑ k : Fin n, ((τ k).val : ℤ) = ∑ r : Fin n, (r.val : ℤ) :=
      Fintype.sum_equiv τ _ _ fun _ => rfl
    have hgauss : ∑ j : Fin n, (j + 1 : ℤ) = (n : ℤ) * (((n : ℤ) + 1) / 2) := by
      have hnat2 : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          ring
      have hnat : ∑ j : Fin n, (j.val + 1) = n * (n + 1) / 2 := by
        have htr : ∑ j : Fin n, (j.val + 1) = ∑ i ∈ Finset.range n, (i + 1) :=
          Fin.sum_univ_eq_sum_range (fun i => i + 1) n
        rw [htr]
        have := hnat2 n
        omega
      have hcast : ∑ j : Fin n, (j + 1 : ℤ) = ((∑ j : Fin n, (j.val + 1) : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hcast, hnat]
      rcases hn with ⟨m, rfl⟩
      have hdiv1 : (2 * m + 1) * (2 * m + 1 + 1) / 2 = (2 * m + 1) * (m + 1) := by
        have : (2 * m + 1) * (2 * m + 1 + 1) = ((2 * m + 1) * (m + 1)) * 2 := by ring
        rw [this, Nat.mul_div_cancel _ (by omega)]
      have hdiv2 : ((2 * m + 1 : ℕ) + 1 : ℤ) / 2 = (m + 1 : ℤ) := by omega
      rw [hdiv1, hdiv2]
      push_cast; ring
    have hsub : (∑ j : Fin n, Q j - ∑ k : Fin n, P k) * (n : ℤ) =
        -((n : ℤ) * (((n : ℤ) + 1) / 2)) := by
      linarith [h1, h2, hσ_sum, hτ_sum, hgauss]
    exact mul_right_cancel₀ hn_ne_z (by linarith)
  have hsign_στ : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℝ) =
      (jacobiSym (a * (a + 1)) n : ℝ) := by
    have hs1 : Equiv.Perm.sign σ = Equiv.Perm.sign (MulAction.toPerm ua : Equiv.Perm (ZMod n)) := by
      dsimp [σ]
      rw [Equiv.Perm.sign_permCongr, map_mul, sign_addRight_eq_one n hn, mul_one]
    have hs2 : Equiv.Perm.sign τ = Equiv.Perm.sign (MulAction.toPerm ua1 : Equiv.Perm (ZMod n)) := by
      dsimp [τ]
      rw [Equiv.Perm.sign_permCongr, map_mul, sign_addRight_eq_one n hn, mul_one]
    rw [hs1, hs2, ← Int.cast_mul, zolotarev_odd n hn a ua hua, zolotarev_odd n hn (a + 1) ua1 hua1,
      jacobiSym.mul_left]
  have hdet_E : E.det = (jacobiSym (a * (a + 1)) n : ℝ) * (1 - q⁻¹) ^ (n - 1) *
      q ^ (-(((n : ℤ) + 1) / 2)) := by
    rw [hE_factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    have hsubm : (T.submatrix σ τ).det =
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℝ) * T.det := by
      have : T.submatrix σ τ = (T.submatrix id τ).submatrix σ id := by ext i j; rfl
      rw [this, Matrix.det_permute, Matrix.det_permute']
      simp [mul_assoc]
    rw [hsubm, hsign_στ, det_T_matrix n q]
    have hprodQ : ∏ j : Fin n, q ^ (Q j) = q ^ (∑ j : Fin n, Q j) :=
      prod_zpow_eq_zpow_sum Finset.univ hq0 Q
    have hprodP : ∏ k : Fin n, q ^ (-P k) = q ^ (-(∑ k : Fin n, P k)) := by
      rw [prod_zpow_eq_zpow_sum Finset.univ hq0 (fun k => -P k), Finset.sum_neg_distrib]
    rw [hprodQ, hprodP]
    have hcomb : q ^ (∑ j : Fin n, Q j) * q ^ (-(∑ k : Fin n, P k)) =
        q ^ (-(((n : ℤ) + 1) / 2)) := by
      rw [← zpow_add₀ hq0, ← sub_eq_add_neg, hsum_QP]
    calc q ^ (∑ j : Fin n, Q j) * ((jacobiSym (a * (a + 1)) n : ℝ) * (1 - q⁻¹) ^ (n - 1)) *
          q ^ (-(∑ k : Fin n, P k))
        = (jacobiSym (a * (a + 1)) n : ℝ) * (1 - q⁻¹) ^ (n - 1) *
            (q ^ (∑ j : Fin n, Q j) * q ^ (-(∑ k : Fin n, P k))) := by ring
      _ = _ := by rw [hcomb]
  -- Step 3b: Explicit vector v with E *ᵥ v = 1 and ∑ v = q
  let q' : Fin n → ℤ := fun r => Q (σ.symm r)
  let p' : Fin n → ℤ := fun s => P (τ.symm s)
  let lastFin : Fin n := ⟨n - 1, by omega⟩
  let w : Fin n → ℝ := fun s =>
    if hs : s.val = 0 then
      (q ^ (-q' s) - q⁻¹ * q ^ (-q' lastFin)) / (1 - q⁻¹)
    else
      (q ^ (-q' s) - q ^ (-q' ⟨s.val - 1, by omega⟩)) / (1 - q⁻¹)
  have hTw : ∀ r : Fin n, ∑ s : Fin n, T r s * w s = q ^ (-q' r) := by
    intro r
    have hscaled : (1 - q⁻¹) * ∑ s : Fin n, T r s * w s = (1 - q⁻¹) * q ^ (-q' r) := by
      rw [Finset.mul_sum]
      let x : ℕ → ℝ := fun i => if hi : i < n then q ^ (-q' ⟨i, hi⟩) else 0
      have hterm : ∀ s : Fin n, (1 - q⁻¹) * (T r s * w s) =
          (if s.val ≤ r.val then (1 : ℝ) else q⁻¹) *
            (if s.val = 0 then x 0 - q⁻¹ * x (n - 1) else x s.val - x (s.val - 1)) := by
        intro s
        dsimp only [T, Matrix.of_apply, w, x]
        by_cases hs : s.val = 0
        · rw [dif_pos hs, if_pos hs]
          have h0 : s = ⟨0, hn0⟩ := Fin.ext hs
          have hlast : (⟨n - 1, by omega⟩ : Fin n) = lastFin := rfl
          rw [dif_pos hn0, dif_pos (by omega : n - 1 < n), h0, hlast]
          field_simp [h1qi]
        · rw [dif_neg hs, if_neg hs, dif_pos s.isLt, dif_pos (by omega : s.val - 1 < n)]
          field_simp [h1qi]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun i =>
          (if i ≤ r.val then (1 : ℝ) else q⁻¹) *
            (if i = 0 then x 0 - q⁻¹ * x (n - 1) else x i - x (i - 1))) n]
      have hsplit : Finset.range n = Finset.range (r.val + 1) ∪ Finset.Ico (r.val + 1) n := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (r.val + 1)) (Finset.Ico (r.val + 1) n) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hpart1 : ∑ i ∈ Finset.range (r.val + 1),
          (if i ≤ r.val then (1 : ℝ) else q⁻¹) *
            (if i = 0 then x 0 - q⁻¹ * x (n - 1) else x i - x (i - 1)) =
          x r.val - q⁻¹ * x (n - 1) := by
        have hstep : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1),
            (if i = 0 then x 0 - q⁻¹ * x (n - 1) else x i - x (i - 1)) =
            x k - q⁻¹ * x (n - 1) := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_range_succ, ihk, if_neg (Nat.succ_ne_zero k)]
            simp only [Nat.add_sub_cancel]
            ring
        calc ∑ i ∈ Finset.range (r.val + 1),
              (if i ≤ r.val then (1 : ℝ) else q⁻¹) *
                (if i = 0 then x 0 - q⁻¹ * x (n - 1) else x i - x (i - 1))
            = ∑ i ∈ Finset.range (r.val + 1),
                (if i = 0 then x 0 - q⁻¹ * x (n - 1) else x i - x (i - 1)) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mem_range] at hi
              rw [if_pos (by omega), one_mul]
          _ = x r.val - q⁻¹ * x (n - 1) := hstep r.val
      have hpart2 : ∑ i ∈ Finset.Ico (r.val + 1) n,
          (if i ≤ r.val then (1 : ℝ) else q⁻¹) *
            (if i = 0 then x 0 - q⁻¹ * x (n - 1) else x i - x (i - 1)) =
          q⁻¹ * (x (n - 1) - x r.val) := by
        have hcongr : ∑ i ∈ Finset.Ico (r.val + 1) n,
            (if i ≤ r.val then (1 : ℝ) else q⁻¹) *
              (if i = 0 then x 0 - q⁻¹ * x (n - 1) else x i - x (i - 1)) =
            q⁻¹ * ∑ i ∈ Finset.Ico (r.val + 1) n, (x i - x (i - 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          rw [if_neg (by omega), if_neg (by omega)]
        rw [hcongr]
        congr 1
        have htelesc : ∀ a0 b0 : ℕ, a0 ≤ b0 →
            ∑ i ∈ Finset.Ico (a0 + 1) (b0 + 1), (x i - x (i - 1)) = x b0 - x a0 := by
          intro a0 b0 hab
          induction b0 with
          | zero =>
            have ha0 : a0 = 0 := by omega
            subst ha0; simp
          | succ b0 ihb =>
            by_cases h : a0 ≤ b0
            · rw [Finset.sum_Ico_succ_top (by omega), ihb h]
              simp only [Nat.add_sub_cancel]
              ring
            · have ha0 : a0 = b0 + 1 := by omega
              subst ha0; simp
        have hle_r : r.val ≤ n - 1 := by omega
        have htel := htelesc r.val (n - 1) hle_r
        rwa [Nat.sub_add_cancel hn0] at htel
      rw [hpart1, hpart2]
      have hxr : x r.val = q ^ (-q' r) := by simp [x, r.isLt]
      rw [hxr]
      ring
    exact mul_left_cancel₀ h1qi hscaled
  let v : Fin n → ℝ := fun k => q ^ (P k) * w (τ k)
  have hEv : E *ᵥ v = fun _ => (1 : ℝ) := by
    ext j
    simp only [Matrix.mulVec, dotProduct]
    have hentry : ∀ k : Fin n, E j k * v k = q ^ (Q j) * (T (σ j) (τ k) * w (τ k)) := by
      intro k
      rw [hE_factor, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.submatrix_apply, v]
      have hcancel : q ^ (-P k) * q ^ (P k) = 1 := by
        rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
      calc q ^ (Q j) * T (σ j) (τ k) * q ^ (-P k) * (q ^ (P k) * w (τ k))
          = q ^ (Q j) * (T (σ j) (τ k) * w (τ k)) * (q ^ (-P k) * q ^ (P k)) := by ring
        _ = q ^ (Q j) * (T (σ j) (τ k) * w (τ k)) := by rw [hcancel, mul_one]
    simp_rw [hentry, ← Finset.mul_sum]
    have hreindex : ∑ k : Fin n, T (σ j) (τ k) * w (τ k) = ∑ s : Fin n, T (σ j) s * w s :=
      Fintype.sum_equiv τ _ _ fun _ => rfl
    rw [hreindex, hTw (σ j)]
    have hq'j : q' (σ j) = Q j := by simp [q']
    rw [hq'j, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
  -- Step 3c: Compute ∑ k, v k = q via the cyclic shift bijection
  have hsum_v : ∑ k : Fin n, v k = q := by
    have hscaled : (1 - q⁻¹) * ∑ k : Fin n, v k = (1 - q⁻¹) * q := by
      have h1 : ∑ k : Fin n, v k = ∑ s : Fin n, q ^ (p' s) * w s :=
        Fintype.sum_equiv τ _ _ fun k => by simp [v, p']
      rw [h1, Finset.mul_sum]
      let f1 : Fin n → ℤ := fun s => p' s - q' s
      let f2 : Fin n → ℤ := fun s =>
        if s.val = 0 then p' s - q' lastFin - 1
        else p' s - q' ⟨s.val - 1, by omega⟩
      have hterm : ∀ s : Fin n, (1 - q⁻¹) * (q ^ (p' s) * w s) = q ^ (f1 s) - q ^ (f2 s) := by
        intro s
        dsimp only [w, f1, f2]
        by_cases hs : s.val = 0
        · rw [dif_pos hs, if_pos hs]
          have hmul : (1 - q⁻¹) * (q ^ (p' s) * ((q ^ (-q' s) - q⁻¹ * q ^ (-q' lastFin)) / (1 - q⁻¹))) =
              q ^ (p' s) * q ^ (-q' s) - q ^ (p' s) * q⁻¹ * q ^ (-q' lastFin) := by
            field_simp [h1qi]
          rw [hmul, ← zpow_add₀ hq0, ← sub_eq_add_neg]
          congr 1
          rw [← _root_.zpow_neg_one, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
          congr 1; ring
        · rw [dif_neg hs, if_neg hs]
          have hmul : (1 - q⁻¹) * (q ^ (p' s) * ((q ^ (-q' s) - q ^ (-q' ⟨s.val - 1, by omega⟩)) / (1 - q⁻¹))) =
              q ^ (p' s) * q ^ (-q' s) - q ^ (p' s) * q ^ (-q' ⟨s.val - 1, by omega⟩) := by
            field_simp [h1qi]
          rw [hmul, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← sub_eq_add_neg, ← sub_eq_add_neg]
      simp_rw [hterm, Finset.sum_sub_distrib]
      let φ : Equiv.Perm (Fin n) :=
        zmodOfFin.symm.permCongr (Equiv.addRight (-(a + 1 : ZMod n)))
      have hφ_val : ∀ s : Fin n, ((φ s).val : ℤ) = ((s.val : ℤ) - (a + 1)) % (n : ℤ) := by
        intro s
        have hcast : ((φ s).val : ZMod n) = ((s.val : ℤ) - (a + 1) : ZMod n) := by
          have h1 : (φ s).val = (ZMod.finEquiv n s + -(a + 1 : ZMod n)).val := finEquiv_val _
          rw [h1, ZMod.natCast_zmod_val, finEquiv_apply_eq_natCast]
          push_cast; ring
        have hmod_nn := Int.emod_nonneg ((s.val : ℤ) - (a + 1)) hn_ne_z
        have hmod_lt := Int.emod_lt_of_pos ((s.val : ℤ) - (a + 1)) hn_pos_z
        have hcast2 : ((((s.val : ℤ) - (a + 1)) % (n : ℤ)).toNat : ZMod n) =
            ((s.val : ℤ) - (a + 1) : ZMod n) := by
          simpa using natCast_toNat_emod (n := n) ((s.val : ℤ) - (a + 1))
        have heq : ((φ s).val : ZMod n).val =
            ((((s.val : ℤ) - (a + 1)) % (n : ℤ)).toNat : ZMod n).val := by
          rw [hcast, hcast2]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (φ s).isLt,
          ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at heq
        omega
      let z0 : Fin n := ⟨0, hn0⟩
      let sStar : Fin n := φ.symm z0
      have hsStar_val : (sStar.val : ℤ) = (a + 1) % (n : ℤ) := by
        have h0 := hφ_val sStar
        rw [Equiv.apply_symm_apply] at h0
        have h0' : ((sStar.val : ℤ) - (a + 1)) % (n : ℤ) = 0 := by simpa [z0] using h0.symm
        have hdvd : (n : ℤ) ∣ (sStar.val : ℤ) - (a + 1) := Int.dvd_of_emod_eq_zero h0'
        obtain ⟨t, ht⟩ := hdvd
        have h1 : (sStar.val : ℤ) = (a + 1) + (n : ℤ) * t := by linarith
        have hlt : (sStar.val : ℤ) < n := by exact_mod_cast sStar.isLt
        have hnn : (0 : ℤ) ≤ sStar.val := Nat.cast_nonneg _
        have hmod : (sStar.val : ℤ) % (n : ℤ) = (a + 1) % (n : ℤ) := by
          rw [h1, Int.add_mul_emod_self_left]
        rw [Int.emod_eq_of_lt hnn hlt] at hmod
        exact hmod
      have hsStar_ne : sStar ≠ z0 := by
        intro h
        have hv : (sStar.val : ℤ) = 0 := by rw [h]; rfl
        rw [hv] at hsStar_val
        have hdvd : (n : ℤ) ∣ (a + 1) := Int.dvd_of_emod_eq_zero hsStar_val.symm
        have hdvd_gcd : n ∣ (a + 1).gcd n := Int.dvd_gcd (Int.natAbs_dvd.mpr hdvd) dvd_rfl
        rw [ha1] at hdvd_gcd
        have := Nat.le_of_dvd (by omega) hdvd_gcd
        omega
      have hf_eq : ∀ s : Fin n, s ≠ sStar → f2 s = f1 (φ s) := by
        intro s hsne
        have hφ_ne : φ s ≠ z0 := by
          intro h
          apply hsne
          dsimp only [sStar]
          rw [← h, Equiv.symm_apply_apply]
        have hr'_pos : 0 < (φ s).val := Nat.pos_of_ne_zero (fun h => hφ_ne (Fin.ext h))
        have hr'_lt : ((φ s).val : ℤ) < n := by exact_mod_cast (φ s).isLt
        set d : ℤ := ((s.val : ℤ) - (a + 1)) / (n : ℤ)
        have hdiv_s : (s.val : ℤ) - (a + 1) = d * (n : ℤ) + ((φ s).val : ℤ) := by
          rw [hφ_val s]
          have := Int.mul_ediv_add_emod ((s.val : ℤ) - (a + 1)) (n : ℤ)
          linarith
        -- Compute p' (φ s) = p' s + d
        have hp'_shift : p' (φ s) = p' s + d := by
          set k := τ.symm s
          have hτk : τ k = s := Equiv.apply_symm_apply τ s
          have hk_eq : P k * (n : ℤ) + (s.val : ℤ) = (a + 1) * (k.val + 1 : ℤ) := by
            have := hP_eq k
            rw [hτk] at this
            exact this
          have hk_sub : (a + 1) * (k.val : ℤ) = (P k + d) * (n : ℤ) + ((φ s).val : ℤ) := by
            linarith
          have hk_pos : 0 < k.val := by
            by_contra hk0
            have hk0' : k.val = 0 := by omega
            rw [hk0', Nat.cast_zero, mul_zero] at hk_sub
            have hdvd : (n : ℤ) ∣ ((φ s).val : ℤ) := ⟨-(P k + d), by linarith⟩
            have hle := Int.le_of_dvd (by omega) hdvd
            omega
          let k' : Fin n := ⟨k.val - 1, by omega⟩
          have hk'_eq : (a + 1) * (k'.val + 1 : ℤ) = (P k + d) * (n : ℤ) + ((φ s).val : ℤ) := by
            have : (k'.val : ℤ) + 1 = (k.val : ℤ) := by
              dsimp [k']; omega
            rw [this, hk_sub]
          have hτk' : τ k' = φ s := by
            apply Fin.ext
            have hv := hτ_val k'
            have hmod : ((a + 1) * (k'.val + 1 : ℤ)) % (n : ℤ) = ((φ s).val : ℤ) := by
              rw [hk'_eq, add_comm, Int.add_mul_emod_self_right,
                Int.emod_eq_of_lt (by omega) hr'_lt]
            omega
          have hPk' : P k' = P k + d := by
            dsimp [P]
            rw [hk'_eq, add_comm, Int.add_mul_ediv_right _ _ hn_ne_z,
              Int.ediv_eq_zero_of_lt (by omega) hr'_lt, zero_add]
          have hsym : τ.symm (φ s) = k' := by rw [← hτk', Equiv.symm_apply_apply]
          dsimp [p']
          rw [hsym, hPk']
        -- Compute q' (φ s) = q' t + b + d
        have hq'_shift : ∀ (t : Fin n) (b : ℤ),
            (t.val : ℤ) = b * (n : ℤ) + (s.val : ℤ) - 1 →
            q' (φ s) = q' t + b + d := by
          intro t b htb
          set j := σ.symm t
          have hσj : σ j = t := Equiv.apply_symm_apply σ t
          have hj_eq : Q j * (n : ℤ) + (t.val : ℤ) = a * (j.val + 1 : ℤ) := by
            have := hQ_eq j
            rw [hσj] at this
            exact this
          have hj_sub : a * (j.val : ℤ) = (Q j + b + d) * (n : ℤ) + ((φ s).val : ℤ) := by
            linarith
          have hj_pos : 0 < j.val := by
            by_contra hj0
            have hj0' : j.val = 0 := by omega
            rw [hj0', Nat.cast_zero, mul_zero] at hj_sub
            have hdvd : (n : ℤ) ∣ ((φ s).val : ℤ) := ⟨-(Q j + b + d), by linarith⟩
            have hle := Int.le_of_dvd (by omega) hdvd
            omega
          let j' : Fin n := ⟨j.val - 1, by omega⟩
          have hj'_eq : a * (j'.val + 1 : ℤ) = (Q j + b + d) * (n : ℤ) + ((φ s).val : ℤ) := by
            have : (j'.val : ℤ) + 1 = (j.val : ℤ) := by
              dsimp [j']; omega
            rw [this, hj_sub]
          have hσj' : σ j' = φ s := by
            apply Fin.ext
            have hv := hσ_val j'
            have hmod : (a * (j'.val + 1 : ℤ)) % (n : ℤ) = ((φ s).val : ℤ) := by
              rw [hj'_eq, add_comm, Int.add_mul_emod_self_right,
                Int.emod_eq_of_lt (by omega) hr'_lt]
            omega
          have hQj' : Q j' = Q j + b + d := by
            dsimp [Q]
            rw [hj'_eq, add_comm, Int.add_mul_ediv_right _ _ hn_ne_z,
              Int.ediv_eq_zero_of_lt (by omega) hr'_lt, zero_add]
          have hsym : σ.symm (φ s) = j' := by rw [← hσj', Equiv.symm_apply_apply]
          dsimp [q']
          rw [hsym, hQj']
        dsimp only [f1, f2]
        by_cases hs0 : s.val = 0
        · rw [if_pos hs0]
          have hq's := hq'_shift lastFin 1 (by dsimp [lastFin]; omega)
          linarith
        · rw [if_neg hs0]
          have hq's := hq'_shift ⟨s.val - 1, by omega⟩ 0 (by dsimp; omega)
          linarith
      -- Value at sStar: f1 (φ sStar) = f1 z0 = 1 and f2 sStar = 0
      have hf1_z0 : f1 z0 = 1 := by
        have hσ_last : σ lastFin = z0 := by
          apply Fin.ext
          have hv := hσ_val lastFin
          have h1 : (lastFin.val + 1 : ℤ) = n := by dsimp [lastFin]; omega
          rw [h1, Int.mul_emod_left] at hv
          dsimp [z0]; omega
        have hτ_last : τ lastFin = z0 := by
          apply Fin.ext
          have hv := hτ_val lastFin
          have h1 : (lastFin.val + 1 : ℤ) = n := by dsimp [lastFin]; omega
          rw [h1, Int.mul_emod_left] at hv
          dsimp [z0]; omega
        have hq'0 : q' z0 = a := by
          have hsym : σ.symm z0 = lastFin := by rw [← hσ_last, Equiv.symm_apply_apply]
          dsimp [q', Q]
          rw [hsym]
          have h1 : (lastFin.val + 1 : ℤ) = n := by dsimp [lastFin]; omega
          rw [h1, Int.mul_ediv_cancel _ hn_ne_z]
        have hp'0 : p' z0 = a + 1 := by
          have hsym : τ.symm z0 = lastFin := by rw [← hτ_last, Equiv.symm_apply_apply]
          dsimp [p', P]
          rw [hsym]
          have h1 : (lastFin.val + 1 : ℤ) = n := by dsimp [lastFin]; omega
          rw [h1, Int.mul_ediv_cancel _ hn_ne_z]
        dsimp [f1]; linarith
      have hf2_sStar : f2 sStar = 0 := by
        have hsStar_pos : 0 < sStar.val :=
          Nat.pos_of_ne_zero (fun h => hsStar_ne (Fin.ext h))
        have hz0_add : ((z0 : ℕ) + 1 : ℤ) = 1 := by simp [z0]
        have hτ0 : τ z0 = sStar := by
          apply Fin.ext
          have hv := hτ_val z0
          rw [hz0_add, mul_one] at hv
          omega
        have hσ0 : σ z0 = ⟨sStar.val - 1, by omega⟩ := by
          apply Fin.ext
          have hv := hσ_val z0
          rw [hz0_add, mul_one] at hv
          have hdm := Int.mul_ediv_add_emod (a + 1) (n : ℤ)
          rw [← hsStar_val] at hdm
          have ha_eq : a = ((a + 1) / (n : ℤ)) * (n : ℤ) + ((sStar.val : ℤ) - 1) := by linarith
          have hlt : ((sStar.val : ℤ) - 1) < n := by
            have := sStar.isLt; omega
          have hmod : a % (n : ℤ) = (sStar.val : ℤ) - 1 := by
            rw [ha_eq, add_comm, Int.add_mul_emod_self_right,
              Int.emod_eq_of_lt (by omega) hlt]
          rw [hmod] at hv
          dsimp
          omega
        have hp'_sStar : p' sStar = (a + 1) / (n : ℤ) := by
          have hsym : τ.symm sStar = z0 := by rw [← hτ0, Equiv.symm_apply_apply]
          dsimp [p', P]
          rw [hsym, hz0_add, mul_one]
        have hq'_prev : q' ⟨sStar.val - 1, by omega⟩ = (a + 1) / (n : ℤ) := by
          have hsym : σ.symm ⟨sStar.val - 1, by omega⟩ = z0 := by
            rw [← hσ0, Equiv.symm_apply_apply]
          dsimp [q', Q]
          rw [hsym, hz0_add, mul_one]
          have hdm := Int.mul_ediv_add_emod (a + 1) (n : ℤ)
          rw [← hsStar_val] at hdm
          have ha_eq : a = ((sStar.val : ℤ) - 1) + ((a + 1) / (n : ℤ)) * (n : ℤ) := by linarith
          have hlt : ((sStar.val : ℤ) - 1) < n := by
            have := sStar.isLt; omega
          conv_lhs => rw [ha_eq]
          rw [Int.add_mul_ediv_right _ _ hn_ne_z,
            Int.ediv_eq_zero_of_lt (by omega) hlt, zero_add]
        dsimp only [f2]
        rw [if_neg (Nat.ne_of_gt hsStar_pos), hp'_sStar, hq'_prev, sub_self]
      have hre : ∑ s : Fin n, q ^ (f1 s) = ∑ s : Fin n, q ^ (f1 (φ s)) :=
        (Fintype.sum_equiv φ _ _ fun _ => rfl).symm
      rw [hre, ← Finset.sum_sub_distrib, Finset.sum_eq_single sStar]
      · have hφs : φ sStar = z0 := Equiv.apply_symm_apply φ z0
        rw [hφs, hf1_z0, hf2_sStar, zpow_one, zpow_zero]
        field_simp [hq0]
      · intro s _ hs
        rw [hf_eq s hs, sub_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact mul_left_cancel₀ h1qi hscaled
  -- Step 3d: Assemble det(M1) from det(J - E) = det(E) * det(vecMulVec v 1 - 1)
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have hM1_eq : (Matrix.of fun j k : Fin n =>
      OMA.S_mo_404733.qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)) =
      (1 - q)⁻¹ • (J - E) := by
    ext j k
    simp [OMA.S_mo_404733.qint, J, E, div_eq_inv_mul]
  have hJE : J - E = E * (Matrix.vecMulVec v (fun _ => (1 : ℝ)) - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    congr 1
    ext j k
    have hjk := congrFun hEv j
    simpa [J, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct] using hjk.symm
  rw [hM1_eq, Matrix.det_smul, Fintype.card_fin, hJE, Matrix.det_mul,
    det_vecMulVec_one_sub_one n v, hsum_v, hdet_E]
  rcases hn with ⟨m, rfl⟩
  have hneg1 : (-1 : ℝ) ^ (2 * m + 1 - 1) = 1 := by
    have : 2 * m + 1 - 1 = 2 * m := by omega
    rw [this, pow_mul]
    norm_num
  rw [hneg1, one_mul]
  have h1qi_eq : 1 - q⁻¹ = q⁻¹ * (q - 1) := by field_simp [hq0]
  have hpow_even : (q - 1) ^ (2 * m + 1 - 1) = (1 - q) ^ (2 * m + 1 - 1) := by
    have : 2 * m + 1 - 1 = 2 * m := by omega
    rw [this, pow_mul, pow_mul]
    congr 1
    ring
  have h1qi_pow : (1 - q⁻¹) ^ (2 * m + 1 - 1) = (q⁻¹) ^ (2 * m) * (1 - q) ^ (2 * m) := by
    rw [h1qi_eq, mul_pow, hpow_even]
    have : 2 * m + 1 - 1 = 2 * m := by omega
    rw [this]
  rw [h1qi_pow]
  have hinv_pow : ((1 - q)⁻¹) ^ (2 * m + 1) * (1 - q) ^ (2 * m) * (q - 1) = -1 := by
    rw [pow_succ, inv_pow]
    have hne : (1 - q) ^ (2 * m) ≠ 0 := pow_ne_zero _ h1q
    field_simp [h1q, hne]
    ring
  have hq_exp : (q⁻¹) ^ (2 * m) * q ^ (-(((2 * m + 1 : ℕ) + 1 : ℤ) / 2)) =
      q ^ ((1 - 3 * ((2 * m + 1 : ℕ) : ℤ)) / 2) := by
    rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hq0]
    congr 1
    omega
  calc ((1 - q)⁻¹) ^ (2 * m + 1) *
        ((jacobiSym (a * (a + 1)) (2 * m + 1) : ℝ) *
          ((q⁻¹) ^ (2 * m) * (1 - q) ^ (2 * m)) *
          q ^ (-(((2 * m + 1 : ℕ) + 1 : ℤ) / 2)) * (q - 1))
      = (jacobiSym (a * (a + 1)) (2 * m + 1) : ℝ) *
          (((1 - q)⁻¹) ^ (2 * m + 1) * (1 - q) ^ (2 * m) * (q - 1)) *
          ((q⁻¹) ^ (2 * m) * q ^ (-(((2 * m + 1 : ℕ) + 1 : ℤ) / 2))) := by ring
    _ = -(jacobiSym (a * (a + 1)) (2 * m + 1) : ℝ) *
          q ^ ((1 - 3 * ((2 * m + 1 : ℕ) : ℤ)) / 2) := by
      rw [hinv_pow, hq_exp]; ring

private lemma det_M1 (a : ℤ) (n : ℕ) (hn : Odd n) (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (Matrix.of fun j k : Fin n =>
        OMA.S_mo_404733.qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)).det =
      -(jacobiSym (a * (a + 1)) n : ℝ) * q ^ ((1 - 3 * (n : ℤ)) / 2) := by
  by_cases h1 : n = 1
  · subst h1
    rw [Matrix.det_fin_one, jacobiSym.one_right]
    simp only [Matrix.of_apply, Fin.val_zero, Nat.cast_zero, zero_add, mul_one,
      Nat.cast_one, Int.ediv_one, OMA.S_mo_404733.qint, Int.cast_one]
    have hexp : a - (a + 1) = -1 := by ring
    have hrhs : (1 - 3 : ℤ) / 2 = -1 := by omega
    rw [hexp, hrhs, _root_.zpow_neg_one]
    have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    field_simp [hq0, h1q]
    ring
  · have hn3 : 3 ≤ n := by
      rcases hn with ⟨m, rfl⟩
      omega
    have hn_ne : n ≠ 0 := by omega
    by_cases ha : a.gcd n = 1
    · by_cases ha1 : (a + 1).gcd n = 1
      · exact det_M1_coprime a n hn hn3 q hq0 hq1 ha ha1
      · rw [det_M1_noncoprime_a1 a n hn q hq0 ha1]
        have hj0 : jacobiSym (a * (a + 1)) n = 0 := by
          rw [jacobiSym.mul_left, (jacobiSym.eq_zero_iff).mpr ⟨hn_ne, ha1⟩, mul_zero]
        simp [hj0]
    · rw [det_M1_noncoprime_a a n hn q hq0 ha]
      have hj0 : jacobiSym (a * (a + 1)) n = 0 := by
        rw [jacobiSym.mul_left, (jacobiSym.eq_zero_iff).mpr ⟨hn_ne, ha⟩, zero_mul]
      simp [hj0]

/-! ### Part 4: Identity 2 as a corollary of Identity 1 -/

private lemma qint_neg_eq (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (m : ℤ) :
    OMA.S_mo_404733.qint q (-m) = (-q⁻¹) * OMA.S_mo_404733.qint q⁻¹ m := by
  simp only [OMA.S_mo_404733.qint, _root_.inv_zpow, ← _root_.zpow_neg]
  have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  have h1qi : (1 : ℝ) - q⁻¹ ≠ 0 := by
    intro h
    exact hq1 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
  field_simp [hq0, h1q, h1qi]
  ring

private lemma det_M2 (a : ℤ) (n : ℕ) (hn : Odd n) (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (Matrix.of fun j k : Fin n =>
        OMA.S_mo_404733.qint q (-((-((a + 1) * (j + 1 : ℤ) - a * (k + 1 : ℤ))) / n))).det =
      (jacobiSym (a * (a + 1)) n : ℝ) * q ^ (((n : ℤ) - 1) / 2) := by
  have hqi0 : q⁻¹ ≠ 0 := inv_ne_zero hq0
  have hqi1 : q⁻¹ ≠ 1 := fun h => hq1 (inv_eq_one.mp h)
  let M1_inv : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j k =>
      OMA.S_mo_404733.qint q⁻¹ ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)
  have hM2_eq : (Matrix.of fun j k : Fin n =>
      OMA.S_mo_404733.qint q (-((-((a + 1) * (j + 1 : ℤ) - a * (k + 1 : ℤ))) / n))) =
      (-q⁻¹) • M1_invᵀ := by
    ext j k
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, M1_inv]
    have hneg : -((a + 1) * (j + 1 : ℤ) - a * (k + 1 : ℤ)) =
        a * (k + 1 : ℤ) - (a + 1) * (j + 1 : ℤ) := by ring
    rw [hneg, qint_neg_eq q hq0 hq1]
  rw [hM2_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose,
    det_M1 a n hn q⁻¹ hqi0 hqi1]
  rw [hn.neg_pow, inv_pow, ← zpow_natCast, ← _root_.zpow_neg, _root_.inv_zpow, ← _root_.zpow_neg]
  have hexp : -(n : ℤ) + -((1 - 3 * (n : ℤ)) / 2) = ((n : ℤ) - 1) / 2 := by
    rcases hn with ⟨m, rfl⟩
    omega
  calc -(q ^ (-(n : ℤ))) *
        (-(jacobiSym (a * (a + 1)) n : ℝ) * q ^ (-((1 - 3 * (n : ℤ)) / 2)))
      = (jacobiSym (a * (a + 1)) n : ℝ) * (q ^ (-(n : ℤ)) * q ^ (-((1 - 3 * (n : ℤ)) / 2))) := by
        ring
    _ = (jacobiSym (a * (a + 1)) n : ℝ) * q ^ (((n : ℤ) - 1) / 2) := by
      rw [← zpow_add₀ hq0, hexp]

end OMA.P_mo_404733

theorem OMA.solution : type_of% @OMA.S_mo_404733.main := by
  intro a n hn q hq0 hq1
  exact ⟨OMA.P_mo_404733.det_M1 a n hn q hq0 hq1,
    OMA.P_mo_404733.det_M2 a n hn q hq0 hq1⟩
