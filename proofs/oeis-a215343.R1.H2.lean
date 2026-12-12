import OMAReductions.R_oeis_a215343_R1

open Polynomial

private noncomputable def cv (h x : ℕ) := ((cyclotomic h ℤ).eval (x : ℤ)).natAbs

private lemma root_cv {h r : ℕ} (d : r ∣ cv h 2) : (cyclotomic h (ZMod r)).IsRoot 2 := by
  rw [IsRoot.def, ← map_cyclotomic_int, eval_map,
    show (2 : ZMod r) = Int.castRingHom (ZMod r) 2 by simp,
    eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.mpr d)

private lemma cv_dvd {h : ℕ} : cv h 2 ∣ 2 ^ h - 1 := by
  have t := Int.natAbs_dvd_natAbs.mpr (eval_dvd (cyclotomic.dvd_X_pow_sub_one h ℤ) (x := (2 : ℤ)))
  rwa [eval_sub, eval_pow, eval_X, eval_one,
    show (2 : ℤ) ^ h - 1 = ((2 ^ h - 1 : ℕ) : ℤ) by rw [Nat.cast_sub Nat.one_le_two_pow]; simp,
    Int.natAbs_natCast] at t

private lemma good_prime {h r : ℕ} (hh : h ≠ 0) (hp : r.Prime) (d : r ∣ cv h 2) (nd : ¬r ∣ h) : h ∣ r - 1 := by
  have : Fact r.Prime := ⟨hp⟩
  have : NeZero (h : ZMod r) := NeZero.of_not_dvd _ nd
  have w := isRoot_cyclotomic_iff.mp (root_cv d)
  exact w.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one (w.ne_zero hh)

private lemma bad_prime {h r : ℕ} (hh : h ≠ 0) (hp : r.Prime) (d : r ∣ cv h 2) (bad : r ∣ h) :
    ∃ k m : ℕ, ¬r ∣ m ∧ h = r ^ (k + 1) * m ∧ 1 < m ∧ m ∣ r - 1 := by
  have : Fact r.Prime := ⟨hp⟩
  obtain ⟨_ | k, m, hn, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hh r hp.ne_one
  · simp_all
  · have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
    have : NeZero (m : ZMod r) := NeZero.of_not_dvd _ hn
    have v := isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp (he ▸ root_cv d)
    have hm1 : m ≠ 1 := by
      rintro rfl
      have : (2 : ZMod r) = 1 := by simpa using v.pow_eq_one
      exact one_ne_zero (by linear_combination this : (1 : ZMod r) = 0)
    exact ⟨k, m, hn, he, by omega, v.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one (v.ne_zero hm.ne')⟩

private lemma large_cv {h r k m : ℕ} (H : 6 < h) (hr : r.Prime)
    (hm : 1 < m) (hmr : m < r) (nd : ¬r ∣ m) (eqn : h = r ^ (k + 1) * m) : r < cv h 2 := by
  have hr2p : r < 2 ^ r := Nat.lt_two_pow_self
  have ht : 1 < r ^ k * m := by nlinarith [Nat.one_le_pow k r hr.pos]
  have he : h = r ^ k * m * r := by rw [eqn]; ring
  by_cases rt : r ∣ r ^ k * m
  · have e : cv h 2 = cv (r ^ k * m) (2 ^ r) := by
      simpa [he, cv, expand_eval] using
        congrArg (fun P : ℤ[X] => (P.eval 2).natAbs) (cyclotomic_expand_eq_cyclotomic hr rt ℤ).symm
    have lb : 2 ^ r - 1 < cv (r ^ k * m) (2 ^ r) :=
      sub_one_lt_natAbs_cyclotomic_eval ht (q := 2 ^ r) (by omega)
    omega
  · have hk : k = 0 := by by_contra hn; exact rt (dvd_mul_of_dvd_left (dvd_pow_self _ hn) _)
    subst k
    have e : cv m (2 ^ r) = cv h 2 * cv m 2 := by
      simpa [eqn, mul_comm, cv, expand_eval, Int.natAbs_mul] using
        congrArg (fun P : ℤ[X] => (P.eval 2).natAbs) (cyclotomic_expand_eq_cyclotomic_mul hr nd ℤ)
    by_cases hm2 : m = 2
    · subst m
      have b : cv 2 (2 ^ r) = 2 ^ r + 1 := by
        simpa [cv, cyclotomic_two] using Int.natAbs_natCast (2 ^ r + 1)
      have c : cv 2 2 = 3 := by norm_num [cv, cyclotomic_two]
      have exp : ∀ a ≥ 4, 3 * a < 2 ^ a := fun a ha =>
        Nat.le_induction (by decide) (fun n _ ih => by rw [pow_succ]; omega) a ha
      have h6 : 6 < r * 2 := by rw [eqn] at H; simpa using H
      have := exp r (by omega)
      rw [b, c] at e; omega
    · have htot : 2 ≤ m.totient := by
        by_contra! h'
        have hle : m ≤ 2 := Nat.le_of_dvd (by decide) (Nat.dvd_two_of_totient_le_one (by omega) (by omega))
        omega
      have lb : (2 ^ r - 1) ^ m.totient < cv m (2 ^ r) :=
        sub_one_pow_totient_lt_natAbs_cyclotomic_eval hm (q := 2 ^ r) (by omega)
      have ub : cv m 2 ≤ 2 ^ r - 1 :=
        (Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))) cv_dvd).trans
          (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hmr.le) 1)
      have sq : (2 ^ r - 1) ^ 2 ≤ (2 ^ r - 1) ^ m.totient := Nat.pow_le_pow_right (by omega) htot
      have pm : r ≤ 2 ^ r - 1 := by omega
      by_contra! c
      nlinarith [Nat.mul_le_mul c ub, Nat.mul_le_mul_right (2 ^ r - 1) pm]

private lemma divcap {h r t : ℕ} (ht : 0 < t) (hp : r.Prime) (hr : r ≠ 2)
    (he : h = t * r) (d : r ∣ cv h 2) : ¬r ^ 2 ∣ cv h 2 := by
  have : Fact r.Prime := ⟨hp⟩
  have tlt : t < h := by rw [he]; nlinarith [hp.one_lt]
  have ed := Int.natAbs_dvd_natAbs.mpr (eval_dvd
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (n := h) (d := t)
      (Nat.mem_properDivisors.mpr ⟨he ▸ dvd_mul_right t r, tlt⟩)) (x := (2 : ℤ)))
  have zz (a : ℕ) : (2 : ℤ) ^ a - 1 = ((2 ^ a - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; simp
  have prod : (2 ^ t - 1) * cv h 2 ∣ 2 ^ h - 1 := by
    rwa [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_sub, eval_pow, eval_X, eval_one,
      zz, zz, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at ed
  have h2 : r ∣ 2 ^ t - 1 := by
    have div := d.trans cv_dvd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow] at div ⊢
    simpa [he, pow_mul, ZMod.pow_card] using div
  have vp := padicValNat.pow_sub_pow (hp.odd_of_ne_two hr) (Nat.one_lt_pow ht.ne' (by decide)) h2
    (fun dm => hr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow dm))) hp.ne_zero
  rw [one_pow, ← pow_mul, ← he, padicValNat_self] at vp
  intro sq
  have v : r ^ (padicValNat r (2 ^ t - 1) + 2) ∣ 2 ^ h - 1 :=
    pow_add r _ 2 ▸ (Nat.mul_dvd_mul pow_padicValNat_dvd sq).trans prod
  have := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) (by decide)))).mp v
  omega

private lemma biggest {h r s : ℕ} (H : 6 < h) (hr : r.Prime) (d : r ∣ cv h 2) (bh : r ∣ h)
    (hs : s.Prime) (sh : s ∣ h) : s ≤ r := by
  obtain ⟨k, m, _, eqn, hm, div⟩ := bad_prime (by omega) hr d bh
  rcases hs.dvd_mul.mp (eqn ▸ sh) with a | b
  · exact ((Nat.prime_dvd_prime_iff_eq hs hr).mp (hs.dvd_of_dvd_pow a)).le
  · exact (Nat.le_of_dvd (by omega) b).trans
      ((Nat.le_of_dvd (by have := hr.one_lt; omega) div).trans (Nat.sub_le _ _))

private lemma grow_prime {h : ℕ} (H : 6 < h) : ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ h - 1 ∧ h ∣ q - 1 := by
  have one : 1 < cv h 2 := by simpa [cv] using sub_one_lt_natAbs_cyclotomic_eval (by omega : 1 < h) (by decide : (2 : ℕ) ≠ 1)
  by_contra! contra
  have allbad (r : ℕ) (hp : r.Prime) (d : r ∣ cv h 2) : r ∣ h := by
    by_contra hd; exact contra r hp (d.trans cv_dvd) (good_prime (by omega) hp d hd)
  let r := (cv h 2).minFac
  have hp : r.Prime := Nat.minFac_prime (by omega)
  have d : r ∣ cv h 2 := Nat.minFac_dvd _
  have hb := allbad r hp d
  obtain ⟨k, m, nd, eqn, hm, dm⟩ := bad_prime (by omega) hp d hb
  have mr := Nat.le_of_dvd (by have := hp.one_lt; omega) dm
  have hr2 : r ≠ 2 := by omega
  have big := large_cv H hp hm (by omega) nd eqn
  obtain ⟨a, ha⟩ := d
  have ag : 1 < a := by by_contra!; interval_cases a <;> simp_all
  let s := a.minFac
  have sp : s.Prime := Nat.minFac_prime (by omega)
  have da : s ∣ a := Nat.minFac_dvd _
  have sd : s ∣ cv h 2 := ha ▸ dvd_mul_of_dvd_right da r
  have sb := allbad s sp sd
  have sa : r ∣ a := le_antisymm (biggest H hp (Nat.minFac_dvd _) hb sp sb) (biggest H sp sd sb hp hb) ▸ da
  exact divcap (Nat.mul_pos (pow_pos hp.pos k) (by omega : 0 < m)) hp hr2 (by rw [eqn]; ring)
    (Nat.minFac_dvd _) (by rw [ha, pow_two]; exact Nat.mul_dvd_mul_left _ sa)

private lemma step_psp {x : ℕ} (X : Nat.FermatPsp x 2) :
    ∃ q a : ℕ, x < x * q ∧ q = 1 + (x - 1) * a ∧ Nat.FermatPsp (x * q) 2 := by
  have small : 7 < x := by
    by_contra! h
    exact (by decide : ∀ i : Fin 8, ¬ Nat.FermatPsp i.1 2) ⟨x, by omega⟩ X
  obtain ⟨q, hq, d, a, ha⟩ := grow_prime (h := x - 1) (by omega)
  have qp := hq.one_lt
  have qe : q = 1 + (x - 1) * a := by omega
  have ap : 0 < a := by by_contra!; simp_all
  have qx : x < q := by
    have : (x - 1) * 1 ≤ (x - 1) * a := Nat.mul_le_mul_left _ ap
    have neq : q ≠ x := fun e => X.2.1 (e ▸ hq)
    omega
  have cp : x.Coprime q := (hq.coprime_iff_not_dvd.mpr fun bad =>
    (not_le_of_gt qx) (Nat.le_of_dvd (by omega) bad)).symm
  have grow : x < x * q := lt_mul_of_one_lt_right (by omega) qp
  have ex : x * q - 1 = (x - 1) * (1 + x * a) := by
    zify [show 1 ≤ x by omega, show 1 ≤ x * q by nlinarith] at qe ⊢
    linear_combination x * qe
  refine ⟨q, a, grow, qe,
    (cp.mul_dvd_of_dvd_of_dvd X.1 d).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 ⟨_, ex⟩),
    Nat.not_prime_mul X.2.2.ne' qp.ne', lt_trans X.2.2 grow⟩

theorem OMA.solution : OMA.R_oeis_a215343_R1.H2 := by
  intro p P
  have unb : ∀ B : ℕ, ∃ x k : ℕ, B ≤ x ∧ Nat.FermatPsp x 2 ∧ x = p * (1 + (p - 1) * k) := by
    intro B; induction B with
    | zero => exact ⟨p, 0, by omega, P, by simp⟩
    | succ B ih =>
      obtain ⟨x, k, le, X, he⟩ := ih
      obtain ⟨q, a, gt, qe, Y⟩ := step_psp X
      have e : x - 1 = (p - 1) * (1 + p * k) := by
        have := P.2.2; have := X.2.2
        zify [show 1 ≤ p by omega, show 1 ≤ x by omega] at he ⊢; linear_combination he
      exact ⟨x * q, k + (1 + (p - 1) * k) * (1 + p * k) * a, by omega, Y, by rw [qe, e, he]; ring⟩
  rw [Set.infinite_iff_exists_gt]; intro B
  obtain ⟨x, k, lb, X, e⟩ := unb (B + p ^ 2 + 1)
  have hp := P.2.2
  have hp1 : 1 + (p - 1) = p := by omega
  have hk : 2 ≤ k := by by_contra!; interval_cases k <;> simp_all <;> nlinarith
  refine ⟨x, ⟨X, k - 1, by omega, ?_⟩, by omega⟩
  rw [e, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  zify [show 1 ≤ p by omega, show 1 ≤ k by omega,
    Nat.mul_le_mul (Nat.sub_le k 1) (Nat.le_self_pow two_ne_zero p)]
  ring
