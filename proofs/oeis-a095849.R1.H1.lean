import OMAReductions.R_oeis_a095849_R1

namespace OMA
open OMA.R_oeis_a095849_R1

private inductive Wit where
  | swap (q : ℕ) (R : List (ℕ × ℕ))
  | trade (U V : List (ℕ × ℕ))

private structure Entry where
  j : ℕ
  p : ℕ
  e : ℕ
  trades : List (List (ℕ × ℕ) × ℕ)
  points : List (ℕ × Wit)
  listedS : List ℕ

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 32).all (fun d => decide (d < 2 ∨ d * d > p ∨ p % d ≠ 0))

private theorem isPrimeB_sound {p : ℕ} (hp : p ≤ 1021) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨h2, hall⟩
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun m hm2 hmp hm => ?_⟩
  obtain ⟨k, hk⟩ := hm
  have hk1 : k ≠ 1 := by intro h; subst h; simp at hk; omega
  have hk0 : k ≠ 0 := by intro h; subst h; simp at hk; omega
  have hmin : min m k * min m k ≤ p := by
    rcases le_total m k with hmk | hkm
    · rw [min_eq_left hmk]; calc m * m ≤ m * k := Nat.mul_le_mul_left m hmk
        _ = p := hk.symm
    · rw [min_eq_right hkm]; calc k * k ≤ m * k := Nat.mul_le_mul_right k hkm
        _ = p := hk.symm
  have hmin2 : 2 ≤ min m k := by omega
  have hmin32 : min m k < 32 := by nlinarith
  have hmem : min m k ∈ List.range 32 := List.mem_range.mpr hmin32
  have hbad := hall (min m k) hmem
  have hdvd : min m k ∣ p := by
    rcases le_total m k with hmk | hkm
    · rw [min_eq_left hmk]; exact ⟨k, hk⟩
    · rw [min_eq_right hkm]; exact ⟨m, by rw [mul_comm]; exact hk⟩
  have hmod : p % min m k = 0 := Nat.mod_eq_zero_of_dvd hdvd
  omega

private def logAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, p, j => if j < p then 0 else 1 + logAux fuel p (j / p)

private def logB (p j : ℕ) : ℕ := logAux 11 p j

private theorem logAux_eq (fuel p j : ℕ) (hp : 2 ≤ p) (hbound : j < p ^ fuel) :
    logAux fuel p j = Nat.log p j := by
  induction fuel generalizing j with
  | zero =>
    simp only [pow_zero] at hbound
    have hj0 : j = 0 := by omega
    subst hj0
    simp [logAux]
  | succ fuel ih =>
    unfold logAux
    split_ifs with hlt
    · exact (Nat.log_eq_zero_iff.mpr (Or.inl hlt)).symm
    · have hp1 : 1 < p := by omega
      have hle : p ≤ j := by omega
      have hdiv : j / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [pow_succ, mul_comm] using hbound
      rw [ih (j / p) hdiv, Nat.log_of_one_lt_of_le hp1 hle]
      omega

private theorem logB_eq {p j : ℕ} (hp : 2 ≤ p) (hj : j ≤ 1021) : logB p j = Nat.log p j := by
  apply logAux_eq 11 p j hp
  calc j ≤ 1021 := hj
    _ < 2 ^ 11 := by norm_num
    _ ≤ p ^ 11 := Nat.pow_le_pow_left hp 11

private def valAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, p, s => if s % p == 0 then 1 + valAux fuel p (s / p) else 0

private def valB (p s : ℕ) : ℕ := valAux 11 p s

private theorem valAux_eq (fuel p s : ℕ) (hp : p.Prime) (hs0 : 0 < s) (hbound : s < p ^ fuel) :
    valAux fuel p s = s.factorization p := by
  induction fuel generalizing s with
  | zero =>
    simp only [pow_zero] at hbound
    omega
  | succ fuel ih =>
    unfold valAux
    split_ifs with hmod
    · simp only [beq_iff_eq] at hmod
      have hdvd : p ∣ s := Nat.dvd_of_mod_eq_zero hmod
      have hsdiv0 : 0 < s / p := Nat.div_pos (Nat.le_of_dvd hs0 hdvd) hp.pos
      have hsdiv_lt : s / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul hp.pos]
        simpa [pow_succ, mul_comm] using hbound
      rw [ih (s / p) hsdiv0 hsdiv_lt]
      have hmul : s = p * (s / p) := (Nat.mul_div_cancel' hdvd).symm
      conv_rhs => rw [hmul]
      rw [Nat.factorization_mul hp.ne_zero hsdiv0.ne', Finsupp.add_apply, hp.factorization_self]
    · simp only [beq_iff_eq] at hmod
      have hndvd : ¬ p ∣ s := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
      exact (Nat.factorization_eq_zero_of_not_dvd hndvd).symm

private theorem valB_eq {p s : ℕ} (hp : p.Prime) (hs0 : 0 < s) (hs : s ≤ 1021) :
    valB p s = s.factorization p := by
  apply valAux_eq 11 p s hp hs0
  calc s ≤ 1021 := hs
    _ < 2 ^ 11 := by norm_num
    _ ≤ p ^ 11 := Nat.pow_le_pow_left hp.two_le 11

private theorem lcm_finset_fac_le {α : Type*} (S : Finset α) (f : α → ℕ) (p M : ℕ)
    (hpos : ∀ x ∈ S, f x ≠ 0) (hle : ∀ x ∈ S, (f x).factorization p ≤ M) :
    (S.lcm f).factorization p ≤ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.lcm_insert]
    have ha0 : f a ≠ 0 := hpos a (Finset.mem_insert_self a S)
    have hS0 : S.lcm f ≠ 0 := by
      intro hz
      rw [Finset.lcm_eq_zero_iff] at hz
      rcases hz with ⟨x, hx, hx0⟩
      exact hpos x (Finset.mem_insert_of_mem hx) hx0
    change (Nat.lcm (f a) (S.lcm f)).factorization p ≤ M
    rw [Nat.factorization_lcm ha0 hS0, Finsupp.sup_apply]
    exact max_le (hle a (Finset.mem_insert_self a S))
      (ih (fun x hx => hpos x (Finset.mem_insert_of_mem hx))
          (fun x hx => hle x (Finset.mem_insert_of_mem hx)))

private theorem lcmUpto_factorization {j p : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    (Nat.lcmUpto j).factorization p = Nat.log p j := by
  apply le_antisymm
  · apply lcm_finset_fac_le (Finset.Icc 1 j) id p (Nat.log p j)
    · intro x hx; simp only [Finset.mem_Icc, id_eq] at hx ⊢; omega
    · intro x hx
      simp only [Finset.mem_Icc, id_eq] at hx ⊢
      have hd : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
      have hle : p ^ x.factorization p ≤ j := (Nat.le_of_dvd (by omega) hd).trans hx.2
      exact Nat.le_log_of_pow_le hp.one_lt hle
  · have hle : p ^ Nat.log p j ≤ j := Nat.pow_log_le_self p (by omega)
    have hpos : 1 ≤ p ^ Nat.log p j := Nat.one_le_pow _ _ hp.pos
    have hd : p ^ Nat.log p j ∣ Nat.lcmUpto j :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
    exact (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero j)).mp hd

private theorem lcmUpto_eq_of_coprime_mul {j a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : Nat.Coprime a b) (hab : a * b = j + 1) :
    Nat.lcmUpto (j + 1) = Nat.lcmUpto j := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro x hx
    simp only [Finset.mem_Icc, id_eq] at hx ⊢
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · have haj : a ≤ j := by nlinarith
      have hbj : b ≤ j := by nlinarith
      have hda : a ∣ Nat.lcmUpto j := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, haj⟩)
      have hdb : b ∣ Nat.lcmUpto j := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, hbj⟩)
      rw [← hab]
      exact hcop.mul_dvd_of_dvd_of_dvd hda hdb
    · exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)
  · apply Finset.lcm_dvd
    intro x hx
    simp only [Finset.mem_Icc, id_eq] at hx ⊢
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)

private theorem lcmUpto_succ_dvd_mul {j p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) (hpe : p ^ e = j + 1) :
    Nat.lcmUpto (j + 1) ∣ Nat.lcmUpto j * p := by
  apply Finset.lcm_dvd
  intro x hx
  simp only [Finset.mem_Icc, id_eq] at hx ⊢
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hlt_pow : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right (by omega) (by omega)
    have hle_j : p ^ (e - 1) ≤ j := by omega
    have h1 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
    have hd : p ^ (e - 1) ∣ Nat.lcmUpto j := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h1, hle_j⟩)
    have hmul : p ^ (e - 1) * p = j + 1 := by
      rw [← pow_succ, show e - 1 + 1 = e by omega, hpe]
    rw [← hmul]
    exact Nat.mul_dvd_mul_right hd p
  · exact dvd_mul_of_dvd_left (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)) p

private theorem lcmUpto_succ_eq_mul_of_primePow {j p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hpe : p ^ e = j + 1) : Nat.lcmUpto (j + 1) = Nat.lcmUpto j * p := by
  have hj1 : 1 ≤ j := by
    have : 2 ≤ p ^ e := calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    omega
  apply Nat.eq_of_factorization_eq (Nat.lcmUpto_ne_zero _)
    (Nat.mul_ne_zero (Nat.lcmUpto_ne_zero _) hp.ne_zero)
  intro q
  by_cases hq : q.Prime
  · rw [lcmUpto_factorization hq (by omega), Nat.factorization_mul (Nat.lcmUpto_ne_zero _) hp.ne_zero,
      Finsupp.add_apply, lcmUpto_factorization hq hj1]
    by_cases hqp : q = p
    · subst hqp
      rw [hp.factorization_self, ← hpe, Nat.log_pow hp.one_lt]
      have hlt_pow : q ^ (e - 1) ≤ j := by
        have : q ^ (e - 1) < q ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
        omega
      have hgt_pow : j < q ^ e := by omega
      have hlogj : Nat.log q j = e - 1 := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ (by
            rw [Nat.succ_eq_add_one, show e - 1 + 1 = e by omega]
            exact (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr hgt_pow)
        · exact Nat.le_log_of_pow_le hp.one_lt hlt_pow
      rw [hlogj]; omega
    · rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))]
      rw [add_zero]
      apply le_antisymm
      · have hle : q ^ Nat.log q (j + 1) ≤ j + 1 := Nat.pow_log_le_self q (by omega)
        have hne : q ^ Nat.log q (j + 1) ≠ j + 1 := by
          intro heq
          rw [← hpe] at heq
          have hpe2 : 2 ≤ p ^ e := calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
          have hlogpos : 1 ≤ Nat.log q (p ^ e) := by
            by_contra h0
            have hz : Nat.log q (p ^ e) = 0 := by omega
            rw [hz, pow_zero] at heq
            omega
          have hd : q ∣ p ^ e := by
            rw [← heq]
            exact dvd_pow_self q (by omega)
          exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd))
        exact Nat.le_log_of_pow_le hq.one_lt (by omega)
      · exact Nat.log_mono_right (by omega)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

private def prodPow (L : List (ℕ × ℕ)) : ℕ :=
  L.foldl (fun acc x => acc * x.1 ^ x.2) 1

private theorem prodPow_eq_prod_map (L : List (ℕ × ℕ)) :
    prodPow L = (L.map (fun x => x.1 ^ x.2)).prod := by
  have hgen : ∀ (L : List (ℕ × ℕ)) (init : ℕ),
      L.foldl (fun acc x => acc * x.1 ^ x.2) init = init * (L.map (fun x => x.1 ^ x.2)).prod := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]
  simpa [prodPow] using hgen L 1

private theorem prodPow_pos (L : List (ℕ × ℕ)) (h : ∀ x ∈ L, x.1.Prime) : 0 < prodPow L := by
  rw [prodPow_eq_prod_map]
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (h a List.mem_cons_self).pos _)
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem prodPow_fac (L : List (ℕ × ℕ)) (hpr : ∀ x ∈ L, x.1.Prime)
    (hnd : (L.map Prod.fst).Nodup) (p : ℕ) :
    (prodPow L).factorization p =
      match L.find? (fun x => x.1 == p) with
      | some x => x.2
      | none => 0 := by
  rw [prodPow_eq_prod_map]
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.nodup_cons, List.mem_map] at hnd ⊢
    have ha : a.1.Prime := hpr a List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime := fun x hx => hpr x (List.mem_cons_of_mem _ hx)
    have htpos : 0 < (t.map (fun x => x.1 ^ x.2)).prod := by
      rw [← prodPow_eq_prod_map]; exact prodPow_pos t ht
    rw [Nat.factorization_mul (pow_pos ha.pos _).ne' htpos.ne', Finsupp.add_apply,
      ha.factorization_pow, Finsupp.single_apply, ih ht hnd.2]
    simp only [List.find?_cons]
    by_cases hap : a.1 = p
    · subst hap
      simp only [beq_self_eq_true, ↓reduceIte]
      have hnone : t.find? (fun x => x.1 == a.1) = none := by
        rw [List.find?_eq_none]
        intro x hx
        simp only [beq_iff_eq]
        intro hxa
        exact hnd.1 ⟨x, hx, hxa⟩
      rw [hnone]; simp
    · have hbeq : (a.1 == p) = false := beq_false_of_ne hap
      rw [hbeq, if_neg hap, zero_add]

private theorem prodPow_dvd {n : ℕ} (hn : n ≠ 0) (L : List (ℕ × ℕ))
    (hpr : ∀ x ∈ L, x.1.Prime) (hnd : (L.map Prod.fst).Nodup)
    (hle : ∀ x ∈ L, x.2 ≤ n.factorization x.1) : prodPow L ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (prodPow_pos L hpr).ne' hn]
  intro p
  rw [prodPow_fac L hpr hnd p]
  cases hf : L.find? (fun x => x.1 == p) with
  | none => exact Nat.zero_le _
  | some x =>
    have hmem : x ∈ L := List.mem_of_find?_eq_some hf
    have hxp : x.1 = p := by
      have := List.find?_some hf
      simpa [beq_iff_eq] using this
    rw [← hxp]
    exact hle x hmem

private theorem deep_swap_multi {n q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (R : List (ℕ × ℕ))
    (hpr : ∀ x ∈ R, x.1.Prime)
    (hnd : (R.map Prod.fst).Nodup)
    (hne : ∀ x ∈ R, x.1 ≠ q)
    (hle : ∀ x ∈ R, 1 ≤ x.2 ∧ x.2 ≤ n.factorization x.1)
    (hsz : q < prodPow R)
    (hpow : ∀ x ∈ R, q ^ (n.factorization q + 1) < x.1 ^ (n.factorization x.1 - x.2 + 1)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧
      (n.divisors.card ≤ m.divisors.card ∨
        ∃ d ∈ m.divisors \ n.divisors, ∀ c ∈ n.divisors \ m.divisors, d < c) := by
  have hRpos : 0 < prodPow R := prodPow_pos R hpr
  have hRdvd : prodPow R ∣ n := prodPow_dvd hn.ne' R hpr hnd (fun x hx => (hle x hx).2)
  let m := (n / prodPow R) * q
  have hm_mul : m * prodPow R = n * q := by
    dsimp only [m]
    rw [mul_right_comm, Nat.div_mul_cancel hRdvd]
  have hm_pos : 0 < m := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hn hRdvd) hRpos) hq.pos
  have hm_lt : m < n := by
    apply Nat.lt_of_mul_lt_mul_right (a := prodPow R)
    rw [hm_mul]
    exact Nat.mul_lt_mul_of_pos_left hsz hn
  have hfac_eq : ∀ p, m.factorization p + (prodPow R).factorization p =
      n.factorization p + q.factorization p := by
    intro p
    have h := congrArg (fun x => x.factorization p) hm_mul
    rw [Nat.factorization_mul hm_pos.ne' hRpos.ne', Nat.factorization_mul hn.ne' hq.ne_zero,
      Finsupp.add_apply, Finsupp.add_apply] at h
    exact h
  have hmq : m.factorization q = n.factorization q + 1 := by
    have hqR : (prodPow R).factorization q = 0 := by
      rw [prodPow_fac R hpr hnd q]
      have hnone : R.find? (fun x => x.1 == q) = none := by
        rw [List.find?_eq_none]
        intro x hx; simp only [beq_iff_eq]; exact hne x hx
      rw [hnone]
    have h := hfac_eq q
    rw [hqR, hq.factorization_self] at h
    omega
  refine ⟨m, hm_pos, hm_lt, Or.inr ⟨q ^ (n.factorization q + 1), ?_, ?_⟩⟩
  · rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨(hq.pow_dvd_iff_le_factorization hm_pos.ne').mpr (by omega), hm_pos.ne'⟩, ?_⟩
    rintro ⟨hdvd, _⟩
    have := (hq.pow_dvd_iff_le_factorization hn.ne').mp hdvd
    omega
  · intro c hc
    rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors] at hc
    rcases hc with ⟨⟨hcn, _⟩, hncm⟩
    have hc0 : c ≠ 0 := by intro h; subst h; exact hn.ne' (zero_dvd_iff.mp hcn)
    have hndvd_m : ¬ c ∣ m := fun h => hncm ⟨h, hm_pos.ne'⟩
    have hex : ∃ p, m.factorization p < c.factorization p := by
      by_contra hall
      push Not at hall
      exact hndvd_m ((Nat.factorization_le_iff_dvd hc0 hm_pos.ne').mp hall)
    rcases hex with ⟨p, hlt_p⟩
    have hcp_le : c.factorization p ≤ n.factorization p :=
      (Nat.factorization_le_iff_dvd hc0 hn.ne').mpr hcn p
    have hmp_lt : m.factorization p < n.factorization p := lt_of_lt_of_le hlt_p hcp_le
    have hRp_pos : 0 < (prodPow R).factorization p := by
      have h := hfac_eq p; omega
    rw [prodPow_fac R hpr hnd p] at hRp_pos
    cases hf : R.find? (fun x => x.1 == p) with
    | none => simp only [hf] at hRp_pos; omega
    | some x =>
      have hmem : x ∈ R := List.mem_of_find?_eq_some hf
      have hxp : x.1 = p := by simpa [beq_iff_eq] using List.find?_some hf
      subst hxp
      have hqp : x.1 ≠ q := hne x hmem
      have hqfac : q.factorization x.1 = 0 := by
        rw [Nat.factorization_eq_zero_of_not_dvd
          (fun h => hqp ((Nat.prime_dvd_prime_iff_eq (hpr x hmem) hq).mp h))]
      have hRp_eq : (prodPow R).factorization x.1 = x.2 := by
        rw [prodPow_fac R hpr hnd x.1, hf]
      have hmp_eq : m.factorization x.1 = n.factorization x.1 - x.2 := by
        have h := hfac_eq x.1
        rw [hRp_eq, hqfac, add_zero] at h
        have := (hle x hmem).2
        omega
      have hc_ge : n.factorization x.1 - x.2 + 1 ≤ c.factorization x.1 := by omega
      have hpow_dvd : x.1 ^ (n.factorization x.1 - x.2 + 1) ∣ c :=
        ((hpr x hmem).pow_dvd_iff_le_factorization hc0).mpr hc_ge
      have hpow_le : x.1 ^ (n.factorization x.1 - x.2 + 1) ≤ c :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hpow_dvd
      exact lt_of_lt_of_le (hpow x hmem) hpow_le

private def foldProd (f : ℕ × ℕ → ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  L.foldl (fun acc x => acc * f x) 1

private theorem foldProd_eq_prod (f : ℕ × ℕ → ℕ) (L : List (ℕ × ℕ)) :
    foldProd f L = (L.map f).prod := by
  have hgen : ∀ (L : List (ℕ × ℕ)) (init : ℕ),
      L.foldl (fun acc x => acc * f x) init = init * (L.map f).prod := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons a t ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]
  simpa [foldProd] using hgen L 1

private theorem list_prod_eq_finset_prod (L : List (ℕ × ℕ)) (hnd : (L.map Prod.fst).Nodup)
    (g : ℕ → ℕ) :
    (L.map (fun x => g x.1)).prod = ∏ p ∈ (L.map Prod.fst).toFinset, g p := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons, List.nodup_cons] at hnd ⊢
    rw [Finset.prod_insert (by simp [hnd.1]), ih hnd.2]

private theorem list_prod_pair_eq_finset_prod (L : List (ℕ × ℕ)) (hnd : (L.map Prod.fst).Nodup)
    (g : ℕ → ℕ → ℕ) (hfun : ∀ p, p ∈ (L.map Prod.fst).toFinset →
      ∃ x ∈ L, x.1 = p) :
    (L.map (fun x => g x.1 x.2)).prod =
      ∏ p ∈ (L.map Prod.fst).toFinset,
        g p (match L.find? (fun x => x.1 == p) with | some x => x.2 | none => 0) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons, List.nodup_cons] at hnd ⊢
    rw [Finset.prod_insert (by simp [hnd.1])]
    congr 1
    · simp
    · rw [ih hnd.2 (fun p hp => by
        rw [List.mem_toFinset, List.mem_map] at hp
        rcases hp with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩)]
      apply Finset.prod_congr rfl
      intro p hp
      have hne : a.1 ≠ p := by
        intro h; subst h
        rw [List.mem_toFinset] at hp
        exact hnd.1 hp
      simp [beq_false_of_ne hne]

private theorem div_trade_multi {n : ℕ} (hn : 0 < n)
    (U V : List (ℕ × ℕ))
    (hprU : ∀ x ∈ U, x.1.Prime)
    (hprV : ∀ x ∈ V, x.1.Prime)
    (hnd : (U.map Prod.fst ++ V.map Prod.fst).Nodup)
    (hleV : ∀ x ∈ V, x.2 ≤ n.factorization x.1)
    (hsz : prodPow U < prodPow V)
    (hdv : foldProd (fun x => n.factorization x.1 + 1) U *
           foldProd (fun x => n.factorization x.1 + 1) V ≤
           foldProd (fun x => n.factorization x.1 + x.2 + 1) U *
           foldProd (fun x => n.factorization x.1 - x.2 + 1) V) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧
      (n.divisors.card ≤ m.divisors.card ∨
        ∃ d ∈ m.divisors \ n.divisors, ∀ c ∈ n.divisors \ m.divisors, d < c) := by
  have hndU : (U.map Prod.fst).Nodup := (List.nodup_append.mp hnd).1
  have hndV : (V.map Prod.fst).Nodup := (List.nodup_append.mp hnd).2.1
  have hdisj : ∀ p, p ∈ U.map Prod.fst → p ∉ V.map Prod.fst := fun p hpU hpV => (List.nodup_append.mp hnd).2.2 p hpU p hpV rfl
  have hUpos : 0 < prodPow U := prodPow_pos U hprU
  have hVpos : 0 < prodPow V := prodPow_pos V hprV
  have hVdvd : prodPow V ∣ n := prodPow_dvd hn.ne' V hprV hndV hleV
  let m := (n / prodPow V) * prodPow U
  have hm_mul : m * prodPow V = n * prodPow U := by
    dsimp only [m]
    rw [mul_right_comm, Nat.div_mul_cancel hVdvd]
  have hm_pos : 0 < m := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hn hVdvd) hVpos) hUpos
  have hm_lt : m < n := by
    apply Nat.lt_of_mul_lt_mul_right (a := prodPow V)
    rw [hm_mul]
    exact Nat.mul_lt_mul_of_pos_left hsz hn
  have hfac_eq : ∀ p, m.factorization p + (prodPow V).factorization p =
      n.factorization p + (prodPow U).factorization p := by
    intro p
    have h := congrArg (fun x => x.factorization p) hm_mul
    rw [Nat.factorization_mul hm_pos.ne' hVpos.ne', Nat.factorization_mul hn.ne' hUpos.ne',
      Finsupp.add_apply, Finsupp.add_apply] at h
    exact h
  refine ⟨m, hm_pos, hm_lt, Or.inl ?_⟩
  let SU := (U.map Prod.fst).toFinset
  let SV := (V.map Prod.fst).toFinset
  let S := SU ∪ SV
  let P := n.primeFactors ∪ S
  have hSU_disj : Disjoint SU SV := by
    rw [Finset.disjoint_left]
    intro p hpU hpV
    exact hdisj p (List.mem_toFinset.mp hpU) (List.mem_toFinset.mp hpV)
  have hn_card : n.divisors.card = ∏ p ∈ P, (n.factorization p + 1) := by
    rw [Nat.card_divisors hn.ne']
    exact Finset.prod_subset Finset.subset_union_left (fun p _ hp => by
      have : n.factorization p = 0 := by
        by_contra h0
        exact hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h0),
          Nat.dvd_of_factorization_pos h0, hn.ne'⟩)
      simp [this])
  have hm_card : m.divisors.card = ∏ p ∈ P, (m.factorization p + 1) := by
    rw [Nat.card_divisors hm_pos.ne']
    have hsub : m.primeFactors ⊆ P := by
      intro p hp
      have hm_p : 0 < m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have h := hfac_eq p
      by_cases hU0 : (prodPow U).factorization p = 0
      · have hn_p : n.factorization p ≠ 0 := by omega
        exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hn_p)
      · rw [prodPow_fac U hprU hndU p] at hU0
        cases hf : U.find? (fun x => x.1 == p) with
        | none => rw [hf] at hU0; exact absurd rfl hU0
        | some x =>
          have hmem : x ∈ U := List.mem_of_find?_eq_some hf
          have hxp : x.1 = p := by simpa [beq_iff_eq] using List.find?_some hf
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hmem, hxp⟩)))
    exact Finset.prod_subset hsub (fun p _ hp => by
      have : m.factorization p = 0 := by
        by_contra h0
        exact hp (Finsupp.mem_support_iff.mpr h0)
      simp [this])
  rw [hn_card, hm_card]
  have hSsub : S ⊆ P := Finset.subset_union_right
  rw [← Finset.prod_sdiff hSsub, ← Finset.prod_sdiff hSsub]
  have h_outside : ∏ p ∈ P \ S, (n.factorization p + 1) = ∏ p ∈ P \ S, (m.factorization p + 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpS : p ∉ S := (Finset.mem_sdiff.mp hp).2
    have hpU : p ∉ U.map Prod.fst := fun h => hpS (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
    have hpV : p ∉ V.map Prod.fst := fun h => hpS (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    have hU0 : (prodPow U).factorization p = 0 := by
      rw [prodPow_fac U hprU hndU p]
      have hnone : U.find? (fun x => x.1 == p) = none := by
        rw [List.find?_eq_none]; intro x hx; simp only [beq_iff_eq]
        intro hxp; exact hpU (List.mem_map.mpr ⟨x, hx, hxp⟩)
      rw [hnone]
    have hV0 : (prodPow V).factorization p = 0 := by
      rw [prodPow_fac V hprV hndV p]
      have hnone : V.find? (fun x => x.1 == p) = none := by
        rw [List.find?_eq_none]; intro x hx; simp only [beq_iff_eq]
        intro hxp; exact hpV (List.mem_map.mpr ⟨x, hx, hxp⟩)
      rw [hnone]
    have h := hfac_eq p; omega
  rw [h_outside]
  apply Nat.mul_le_mul_left
  rw [Finset.prod_union hSU_disj, Finset.prod_union hSU_disj]
  have hU_old : ∏ p ∈ SU, (n.factorization p + 1) = foldProd (fun x => n.factorization x.1 + 1) U := by
    rw [foldProd_eq_prod, list_prod_eq_finset_prod U hndU (fun p => n.factorization p + 1)]
  have hV_old : ∏ p ∈ SV, (n.factorization p + 1) = foldProd (fun x => n.factorization x.1 + 1) V := by
    rw [foldProd_eq_prod, list_prod_eq_finset_prod V hndV (fun p => n.factorization p + 1)]
  have hU_new : ∏ p ∈ SU, (m.factorization p + 1) = foldProd (fun x => n.factorization x.1 + x.2 + 1) U := by
    rw [foldProd_eq_prod, list_prod_pair_eq_finset_prod U hndU (fun p a => n.factorization p + a + 1)
      (fun p hp => by rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)]
    apply Finset.prod_congr rfl
    intro p hp
    have hpV : p ∉ V.map Prod.fst := hdisj p (List.mem_toFinset.mp hp)
    have hV0 : (prodPow V).factorization p = 0 := by
      rw [prodPow_fac V hprV hndV p]
      have hnone : V.find? (fun x => x.1 == p) = none := by
        rw [List.find?_eq_none]; intro x hx; simp only [beq_iff_eq]
        intro hxp; exact hpV (List.mem_map.mpr ⟨x, hx, hxp⟩)
      rw [hnone]
    have h := hfac_eq p
    rw [hV0, add_zero, prodPow_fac U hprU hndU p] at h
    omega
  have hV_new : ∏ p ∈ SV, (m.factorization p + 1) = foldProd (fun x => n.factorization x.1 - x.2 + 1) V := by
    rw [foldProd_eq_prod, list_prod_pair_eq_finset_prod V hndV (fun p b => n.factorization p - b + 1)
      (fun p hp => by rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)]
    apply Finset.prod_congr rfl
    intro p hp
    have hpU : p ∉ U.map Prod.fst := fun h => hdisj p h (List.mem_toFinset.mp hp)
    have hU0 : (prodPow U).factorization p = 0 := by
      rw [prodPow_fac U hprU hndU p]
      have hnone : U.find? (fun x => x.1 == p) = none := by
        rw [List.find?_eq_none]; intro x hx; simp only [beq_iff_eq]
        intro hxp; exact hpU (List.mem_map.mpr ⟨x, hx, hxp⟩)
      rw [hnone]
    have h := hfac_eq p
    rw [hU0, add_zero, prodPow_fac V hprV hndV p] at h
    omega
  rw [hU_old, hV_old, hU_new, hV_new]
  exact hdv

-- Computable Nodup check for List ℕ
private def nodupB : List ℕ → Bool
  | [] => true
  | a :: t => !(t.contains a) && nodupB t

private theorem nodupB_sound : ∀ L : List ℕ, nodupB L = true → L.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodupB_sound t h.2⟩
    intro hmem
    have : t.contains a = true := List.contains_iff_mem.mpr hmem
    rw [this] at h
    cases h.1

-- Check a single Wit for (j, s)
private def checkWit (j s : ℕ) (w : Wit) : Bool :=
  match w with
  | Wit.swap q R =>
      decide (q ≤ 1021) && isPrimeB q &&
      R.all (fun x => decide (x.1 ≤ 1021) && isPrimeB x.1 && decide (x.1 ≠ q) &&
        decide (1 ≤ x.2) && decide (x.2 ≤ logB x.1 j + valB x.1 s)) &&
      nodupB (R.map Prod.fst) &&
      decide (q < prodPow R) &&
      R.all (fun x => decide (q ^ (logB q j + valB q s + 1) <
        x.1 ^ (logB x.1 j + valB x.1 s - x.2 + 1)))
  | Wit.trade U V =>
      U.all (fun x => decide (x.1 ≤ 1021) && isPrimeB x.1) &&
      V.all (fun x => decide (x.1 ≤ 1021) && isPrimeB x.1 &&
        decide (x.2 ≤ logB x.1 j + valB x.1 s)) &&
      nodupB (U.map Prod.fst ++ V.map Prod.fst) &&
      decide (prodPow U < prodPow V) &&
      decide (foldProd (fun x => logB x.1 j + valB x.1 s + 1) U *
              foldProd (fun x => logB x.1 j + valB x.1 s + 1) V ≤
              foldProd (fun x => logB x.1 j + valB x.1 s + x.2 + 1) U *
              foldProd (fun x => logB x.1 j + valB x.1 s - x.2 + 1) V)

private theorem n_fac_eq {j s p : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 1021) (hs0 : 0 < s) (hs : s ≤ 1021)
    (hp : p.Prime) : (Nat.lcmUpto j * s).factorization p = logB p j + valB p s := by
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero j) hs0.ne', Finsupp.add_apply,
    lcmUpto_factorization hp hj1, logB_eq hp.two_le hj, valB_eq hp hs0 hs]

private theorem checkWit_sound {j s : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 1021) (hs0 : 0 < s)
    (hs : s ≤ 1021) (w : Wit) (hw : checkWit j s w = true) :
    ∃ m : ℕ, 0 < m ∧ m < Nat.lcmUpto j * s ∧
      ((Nat.lcmUpto j * s).divisors.card ≤ m.divisors.card ∨
        ∃ d ∈ m.divisors \ (Nat.lcmUpto j * s).divisors,
          ∀ c ∈ (Nat.lcmUpto j * s).divisors \ m.divisors, d < c) := by
  have hn : 0 < Nat.lcmUpto j * s := Nat.mul_pos (Nat.lcmUpto_pos j) hs0
  cases w with
  | swap q R =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
    rcases hw with ⟨⟨⟨⟨⟨hqle, hqpB⟩, hR1⟩, hndB⟩, hsz⟩, hpow⟩
    have hq : q.Prime := isPrimeB_sound hqle hqpB
    have hpr : ∀ x ∈ R, x.1.Prime := fun x hx =>
      isPrimeB_sound (hR1 x hx).1.1.1.1 (hR1 x hx).1.1.1.2
    refine deep_swap_multi hn hq R hpr (nodupB_sound _ hndB)
      (fun x hx => (hR1 x hx).1.1.2) ?_ hsz ?_
    · intro x hx
      rw [n_fac_eq hj1 hj hs0 hs (hpr x hx)]
      exact ⟨(hR1 x hx).1.2, (hR1 x hx).2⟩
    · intro x hx
      rw [n_fac_eq hj1 hj hs0 hs hq, n_fac_eq hj1 hj hs0 hs (hpr x hx)]
      exact hpow x hx
  | trade U V =>
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
    rcases hw with ⟨⟨⟨⟨hU, hV⟩, hndB⟩, hsz⟩, hdv⟩
    have hprU : ∀ x ∈ U, x.1.Prime := fun x hx => isPrimeB_sound (hU x hx).1 (hU x hx).2
    have hprV : ∀ x ∈ V, x.1.Prime := fun x hx => isPrimeB_sound (hV x hx).1.1 (hV x hx).1.2
    have hcongr : ∀ (L : List (ℕ × ℕ)) (hL : ∀ x ∈ L, x.1.Prime) (g : ℕ → ℕ → ℕ),
        foldProd (fun x => g ((Nat.lcmUpto j * s).factorization x.1) x.2) L =
        foldProd (fun x => g (logB x.1 j + valB x.1 s) x.2) L := by
      intro L hL g
      rw [foldProd_eq_prod, foldProd_eq_prod]
      congr 1
      apply List.map_congr_left
      intro x hx
      rw [n_fac_eq hj1 hj hs0 hs (hL x hx)]
    refine div_trade_multi hn U V hprU hprV (nodupB_sound _ hndB) ?_ hsz ?_
    · intro x hx
      rw [n_fac_eq hj1 hj hs0 hs (hprV x hx)]
      exact (hV x hx).2
    · rw [hcongr U hprU (fun e _ => e + 1), hcongr V hprV (fun e _ => e + 1),
        hcongr U hprU (fun e a => e + a + 1), hcongr V hprV (fun e b => e - b + 1)]
      exact hdv

-- Uniform trade check (independent of s as long as no prime in U union [r] divides s)
private def tradePrimes (t : List (ℕ × ℕ) × ℕ) : List ℕ :=
  t.1.map Prod.fst ++ [t.2]

private def checkUniformTrade (j : ℕ) (t : List (ℕ × ℕ) × ℕ) : Bool :=
  let U := t.1
  let r := t.2
  U.all (fun x => decide (x.1 ≤ 1021) && isPrimeB x.1) &&
  decide (r ≤ 1021) && isPrimeB r && decide (r ≤ j) && decide (j < r * r) &&
  nodupB (U.map Prod.fst ++ [r]) &&
  decide (prodPow U < r) &&
  decide (foldProd (fun x => logB x.1 j + 1) U * 2 ≤
          foldProd (fun x => logB x.1 j + x.2 + 1) U)

private theorem checkUniformTrade_sound {j s : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 1021)
    (hs0 : 0 < s) (_hs : s ≤ 1021) (t : List (ℕ × ℕ) × ℕ)
    (ht : checkUniformTrade j t = true)
    (hcop : ∀ p ∈ tradePrimes t, ¬ p ∣ s) :
    ∃ m : ℕ, 0 < m ∧ m < Nat.lcmUpto j * s ∧
      ((Nat.lcmUpto j * s).divisors.card ≤ m.divisors.card ∨
        ∃ d ∈ m.divisors \ (Nat.lcmUpto j * s).divisors,
          ∀ c ∈ (Nat.lcmUpto j * s).divisors \ m.divisors, d < c) := by
  rcases t with ⟨U, r⟩
  simp only [checkUniformTrade, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨hU, hrle⟩, hrpB⟩, hrj⟩, hjrr⟩, hndB⟩, hsz⟩, hdv⟩
  have hn : 0 < Nat.lcmUpto j * s := Nat.mul_pos (Nat.lcmUpto_pos j) hs0
  have hprU : ∀ x ∈ U, x.1.Prime := fun x hx => isPrimeB_sound (hU x hx).1 (hU x hx).2
  have hr : r.Prime := isPrimeB_sound hrle hrpB
  have hlogr : Nat.log r j = 1 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow hr.one_lt (by omega)).mpr (by simpa [pow_two] using hjrr))
    · exact Nat.le_log_of_pow_le hr.one_lt (by simpa using hrj)
  have hrfac : (Nat.lcmUpto j * s).factorization r = 1 := by
    rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero j) hs0.ne', Finsupp.add_apply,
      lcmUpto_factorization hr hj1, hlogr]
    have hndvd : ¬ r ∣ s := hcop r (by simp [tradePrimes])
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
  have hUfac : ∀ x ∈ U, (Nat.lcmUpto j * s).factorization x.1 = logB x.1 j := by
    intro x hx
    have hpx := hprU x hx
    rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero j) hs0.ne', Finsupp.add_apply,
      lcmUpto_factorization hpx hj1, logB_eq hpx.two_le hj]
    have hndvd : ¬ x.1 ∣ s := hcop x.1 (by simp only [tradePrimes, List.mem_append, List.mem_map]; left; exact ⟨x, hx, rfl⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  refine div_trade_multi hn U [(r, 1)] hprU (fun x hx => by simp at hx; subst hx; exact hr)
    (by simpa using nodupB_sound _ hndB) ?_ ?_ ?_
  · intro x hx; simp at hx; subst hx; rw [hrfac]
  · simpa [prodPow] using hsz
  · have hU1 : foldProd (fun x => (Nat.lcmUpto j * s).factorization x.1 + 1) U =
        foldProd (fun x => logB x.1 j + 1) U := by
      rw [foldProd_eq_prod, foldProd_eq_prod]; congr 1
      exact List.map_congr_left (fun x hx => by rw [hUfac x hx])
    have hU2 : foldProd (fun x => (Nat.lcmUpto j * s).factorization x.1 + x.2 + 1) U =
        foldProd (fun x => logB x.1 j + x.2 + 1) U := by
      rw [foldProd_eq_prod, foldProd_eq_prod]; congr 1
      exact List.map_congr_left (fun x hx => by rw [hUfac x hx])
    simp only [foldProd, List.foldl_cons, List.foldl_nil, one_mul, hrfac] at hU1 hU2 ⊢
    rw [hU1, hU2]
    simpa [foldProd] using hdv

-- Hitting-product reduction
private def dedupMul (L : List ℕ) : List ℕ :=
  L.foldl (fun acc x => if acc.any (fun y => x % y == 0) then acc else x :: acc) []

private theorem dedupMul_dvd (L : List ℕ) {s : ℕ} (h : ∃ x ∈ L, x ∣ s) :
    ∃ y ∈ dedupMul L, y ∣ s := by
  have hgen : ∀ (L acc : List ℕ),
      ((∃ x ∈ acc, x ∣ s) ∨ (∃ x ∈ L, x ∣ s)) →
      ∃ y ∈ L.foldl (fun acc x => if acc.any (fun y => x % y == 0) then acc else x :: acc) acc, y ∣ s := by
    intro L
    induction L with
    | nil =>
      intro acc h
      rcases h with h1 | ⟨x, hx, _⟩
      · exact h1
      · cases hx
    | cons a t ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      split_ifs with hany
      · rcases h with h1 | ⟨x, hx, hxs⟩
        · exact Or.inl h1
        · rcases List.mem_cons.mp hx with rfl | hxt
          · simp only [List.any_eq_true, beq_iff_eq] at hany
            rcases hany with ⟨y, hy, hymod⟩
            exact Or.inl ⟨y, hy, dvd_trans (Nat.dvd_of_mod_eq_zero hymod) hxs⟩
          · exact Or.inr ⟨x, hxt, hxs⟩
      · rcases h with ⟨y, hy, hys⟩ | ⟨x, hx, hxs⟩
        · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hys⟩
        · rcases List.mem_cons.mp hx with rfl | hxt
          · exact Or.inl ⟨x, List.mem_cons_self, hxs⟩
          · exact Or.inr ⟨x, hxt, hxs⟩
  exact hgen L [] (Or.inr h)

private def stepHits (cur : List ℕ) (ps : List ℕ) (bound : ℕ) : List ℕ :=
  let raw := cur.flatMap (fun h => ps.filterMap (fun pr =>
    let nh := Nat.lcm h pr
    if nh ≤ bound then some nh else none))
  dedupMul raw

private theorem stepHits_sound (cur ps : List ℕ) (bound s : ℕ) (hs0 : 0 < s) (hs : s ≤ bound)
    (hcur : ∃ h ∈ cur, h ∣ s) (hps : ∃ pr ∈ ps, pr ∣ s) :
    ∃ y ∈ stepHits cur ps bound, y ∣ s := by
  apply dedupMul_dvd
  rcases hcur with ⟨h, hh, hhs⟩
  rcases hps with ⟨pr, hpr, hprs⟩
  have hlcm : Nat.lcm h pr ∣ s := Nat.lcm_dvd hhs hprs
  have hle : Nat.lcm h pr ≤ bound := (Nat.le_of_dvd hs0 hlcm).trans hs
  refine ⟨Nat.lcm h pr, ?_, hlcm⟩
  rw [List.mem_flatMap]
  refine ⟨h, hh, ?_⟩
  rw [List.mem_filterMap]
  exact ⟨pr, hpr, by simp [hle]⟩

private def hittingProducts (S : List (List ℕ)) (bound : ℕ) : List ℕ :=
  S.foldl (fun cur ps => stepHits cur ps bound) [1]

private theorem hittingProducts_sound (S : List (List ℕ)) (bound s : ℕ) (hs0 : 0 < s) (hs : s ≤ bound)
    (hall : ∀ ps ∈ S, ∃ pr ∈ ps, pr ∣ s) :
    ∃ y ∈ hittingProducts S bound, y ∣ s := by
  have hgen : ∀ (S : List (List ℕ)) (cur : List ℕ),
      (∃ h ∈ cur, h ∣ s) → (∀ ps ∈ S, ∃ pr ∈ ps, pr ∣ s) →
      ∃ y ∈ S.foldl (fun cur ps => stepHits cur ps bound) cur, y ∣ s := by
    intro S
    induction S with
    | nil => intro cur hcur _; exact hcur
    | cons ps rest ih =>
      intro cur hcur hall
      simp only [List.foldl_cons]
      exact ih (stepHits cur ps bound)
        (stepHits_sound cur ps bound s hs0 hs hcur (hall ps List.mem_cons_self))
        (fun ps' hps' => hall ps' (List.mem_cons_of_mem _ hps'))
  exact hgen S [1] ⟨1, List.mem_cons_self, one_dvd s⟩ hall

-- Exact lcmFast for j <= 66
private def jumpStepFactor (k : ℕ) : ℕ :=
  match [
    (2, 2), (3, 3), (4, 2), (5, 5), (7, 7), (8, 2), (9, 3), (11, 11), (13, 13), (16, 2),
    (17, 17), (19, 19), (23, 23), (25, 5), (27, 3), (29, 29), (31, 31), (32, 2), (37, 37),
    (41, 41), (43, 43), (47, 47), (49, 7), (53, 53), (59, 59), (61, 61), (64, 2)
  ].find? (fun x => x.1 == k) with
  | some x => x.2
  | none => 1

private def lcmFast : ℕ → ℕ
  | 0 => 1
  | k + 1 => lcmFast k * jumpStepFactor (k + 1)

private def myListed : List ℕ := [1, 2, 4, 6, 12, 24, 48, 60, 120, 240, 360, 840, 1680, 2520, 5040, 10080, 15120, 25200, 27720, 55440, 110880, 166320, 277200, 720720, 1441440, 2162160, 3603600, 7207200, 10810800, 36756720, 61261200, 122522400, 183783600, 698377680, 2327925600, 3491888400, 80313433200, 160626866400, 321253732800, 642507465600, 963761198400, 1124388064800, 2248776129600, 9316358251200, 18632716502400, 27949074753600, 32607253879200, 65214507758400, 288807105787200, 577614211574400, 866421317361600, 1010824870255200, 2021649740510400, 4043299481020800, 74801040398884800, 149602080797769600, 3066842656354276800, 6133685312708553600, 9200527969062830400, 131874234223233902400, 263748468446467804800, 395622702669701707200, 18594267025475980238400, 37188534050951960476800, 74377068101903920953600, 92971335127379901192000, 985496152350226952635200, 1970992304700453905270400, 3941984609400907810540800, 4927480761751134763176000, 290721364943316951027384000, 581442729886633902054768000, 17734003261542334012670424000, 35468006523084668025340848000]

-- Split a non-prime-power k >= 2 into coprime (a, b) with 1 < a, 1 < b, a * b = k
private def minPrimeDiv (k : ℕ) : ℕ :=
  match (List.range 32).find? (fun d => decide (2 ≤ d ∧ k % d = 0)) with
  | some d => d
  | none => k

private def splitCoprime (k : ℕ) : ℕ × ℕ :=
  let p := minPrimeDiv k
  let e := valB p k
  let a := p ^ e
  (a, k / a)

set_option maxRecDepth 16000 in
private def certEntries : List Entry := [
  ⟨1, 2, 1, [], [], [1]⟩,
  ⟨2, 3, 1, [], [], [1, 2]⟩,
  ⟨3, 2, 2, [], [], [1]⟩,
  ⟨4, 5, 1, [], [(3, Wit.swap 2 [(3, 1)])], [1, 2, 4]⟩,
  ⟨6, 7, 1, [], [(3, Wit.swap 2 [(3, 1)]), (5, Wit.swap 2 [(5, 1)])], [1, 2, 4, 6]⟩,
  ⟨7, 2, 3, [], [(1, Wit.trade [(2, 1), (3, 1)] [(7, 1)])], []⟩,
  ⟨8, 3, 2, [], [], [1, 2]⟩,
  ⟨10, 11, 1, [], [(3, Wit.swap 2 [(3, 1)]), (5, Wit.swap 2 [(5, 1)]), (7, Wit.swap 2 [(7, 1)]), (8, Wit.swap 3 [(2, 2)]), (9, Wit.swap 2 [(3, 1)])], [1, 2, 4, 6, 10]⟩,
  ⟨12, 13, 1, [], [(3, Wit.swap 2 [(3, 1)]), (5, Wit.swap 2 [(5, 1)]), (7, Wit.swap 2 [(7, 1)]), (8, Wit.swap 3 [(2, 2)]), (9, Wit.swap 2 [(3, 1)]), (11, Wit.swap 2 [(11, 1)]), (12, Wit.swap 5 [(2, 1), (3, 1)])], [1, 2, 4, 6, 10]⟩,
  ⟨15, 2, 4, [], [(1, Wit.trade [(2, 2), (3, 1)] [(13, 1)])], []⟩,
  ⟨16, 17, 1, [], [(4, Wit.swap 3 [(2, 2)]), (6, Wit.swap 5 [(2, 1), (3, 1)]), (7, Wit.swap 2 [(7, 1)]), (8, Wit.swap 3 [(2, 2)]), (9, Wit.swap 2 [(3, 1)]), (11, Wit.swap 2 [(11, 1)]), (12, Wit.swap 5 [(2, 1), (3, 1)]), (13, Wit.swap 2 [(13, 1)]), (14, Wit.swap 3 [(7, 1)]), (16, Wit.swap 3 [(2, 2)])], [1, 2, 3, 5, 10, 15]⟩,
  ⟨18, 19, 1, [], [(1, Wit.trade [(3, 1), (5, 1)] [(17, 1)]), (2, Wit.trade [(3, 1), (5, 1)] [(17, 1)]), (4, Wit.swap 3 [(2, 2)]), (6, Wit.swap 5 [(2, 1), (3, 1)]), (7, Wit.swap 2 [(7, 1)]), (8, Wit.swap 3 [(2, 2)]), (9, Wit.swap 2 [(3, 1)]), (11, Wit.swap 2 [(11, 1)]), (12, Wit.swap 5 [(2, 1), (3, 1)]), (13, Wit.swap 2 [(13, 1)]), (14, Wit.swap 3 [(7, 1)]), (16, Wit.swap 3 [(2, 2)]), (17, Wit.swap 2 [(17, 1)]), (18, Wit.swap 2 [(3, 1)])], [3, 5, 10, 15]⟩,
  ⟨22, 23, 1, [], [(1, Wit.trade [(3, 1), (5, 1)] [(19, 1)]), (2, Wit.trade [(3, 1), (5, 1)] [(19, 1)]), (4, Wit.swap 3 [(2, 2)]), (5, Wit.trade [(2, 1), (3, 2)] [(19, 1)]), (6, Wit.swap 5 [(2, 1), (3, 1)]), (7, Wit.swap 2 [(7, 1)]), (8, Wit.swap 3 [(2, 2)]), (9, Wit.swap 2 [(3, 1)]), (11, Wit.swap 2 [(11, 1)]), (12, Wit.swap 5 [(2, 1), (3, 1)]), (13, Wit.swap 2 [(13, 1)]), (14, Wit.swap 3 [(7, 1)]), (16, Wit.swap 3 [(2, 2)]), (17, Wit.swap 2 [(17, 1)]), (18, Wit.swap 2 [(3, 1)]), (19, Wit.swap 2 [(19, 1)]), (20, Wit.swap 3 [(2, 2)]), (21, Wit.swap 2 [(7, 1)]), (22, Wit.swap 2 [(11, 1)])], [3, 10, 15]⟩,
  ⟨24, 5, 2, [], [(1, Wit.trade [(3, 1), (7, 1)] [(23, 1)]), (2, Wit.trade [(3, 1), (7, 1)] [(23, 1)]), (3, Wit.trade [(2, 2), (5, 1)] [(23, 1)]), (4, Wit.swap 3 [(2, 2)])], []⟩,
  ⟨26, 3, 3, [], [(1, Wit.trade [(3, 1), (7, 1)] [(23, 1)]), (2, Wit.trade [(3, 1), (7, 1)] [(23, 1)])], []⟩,
  ⟨28, 29, 1, [], [(3, Wit.swap 2 [(3, 1)]), (5, Wit.swap 2 [(5, 1)]), (6, Wit.swap 2 [(3, 1)]), (7, Wit.swap 2 [(7, 1)]), (9, Wit.swap 2 [(3, 1)]), (10, Wit.swap 2 [(5, 1)]), (11, Wit.swap 2 [(11, 1)]), (13, Wit.swap 2 [(13, 1)]), (15, Wit.swap 2 [(3, 1)]), (16, Wit.swap 3 [(2, 2)]), (17, Wit.swap 2 [(17, 1)]), (18, Wit.swap 2 [(3, 1)]), (19, Wit.swap 2 [(19, 1)]), (20, Wit.swap 3 [(5, 1)]), (21, Wit.swap 2 [(3, 1)]), (22, Wit.swap 2 [(11, 1)]), (23, Wit.swap 2 [(23, 1)]), (24, Wit.swap 7 [(2, 2), (3, 1)]), (25, Wit.swap 2 [(5, 1)]), (26, Wit.swap 2 [(13, 1)]), (27, Wit.swap 2 [(3, 1)])], [1, 2, 4, 8, 12, 14, 28]⟩,
  ⟨30, 31, 1, [], [(1, Wit.trade [(2, 2), (7, 1)] [(29, 1)]), (2, Wit.trade [(2, 2), (7, 1)] [(29, 1)]), (3, Wit.swap 2 [(3, 1)]), (5, Wit.swap 2 [(5, 1)]), (6, Wit.swap 2 [(3, 1)]), (7, Wit.swap 2 [(7, 1)]), (9, Wit.swap 2 [(3, 1)]), (10, Wit.swap 2 [(5, 1)]), (11, Wit.swap 2 [(11, 1)]), (13, Wit.swap 2 [(13, 1)]), (15, Wit.swap 2 [(3, 1)]), (16, Wit.swap 3 [(2, 2)]), (17, Wit.swap 2 [(17, 1)]), (18, Wit.swap 2 [(3, 1)]), (19, Wit.swap 2 [(19, 1)]), (20, Wit.swap 3 [(5, 1)]), (21, Wit.swap 2 [(3, 1)]), (22, Wit.swap 2 [(11, 1)]), (23, Wit.swap 2 [(23, 1)]), (24, Wit.swap 7 [(2, 2), (3, 1)]), (25, Wit.swap 2 [(5, 1)]), (26, Wit.swap 2 [(13, 1)]), (27, Wit.swap 2 [(3, 1)]), (29, Wit.swap 2 [(29, 1)]), (30, Wit.swap 2 [(3, 1)])], [4, 8, 12, 14, 28]⟩,
  ⟨31, 2, 5, [], [(1, Wit.trade [(2, 1), (3, 1), (5, 1)] [(31, 1)])], []⟩,
  ⟨36, 37, 1, [], [(1, Wit.trade [(2, 2), (7, 1)] [(31, 1)]), (3, Wit.swap 2 [(3, 1)]), (5, Wit.swap 2 [(5, 1)]), (8, Wit.swap 3 [(2, 2)]), (9, Wit.swap 2 [(3, 1)]), (10, Wit.swap 3 [(5, 1)]), (11, Wit.swap 2 [(11, 1)]), (12, Wit.swap 7 [(2, 2), (3, 1)]), (13, Wit.swap 2 [(13, 1)]), (15, Wit.swap 2 [(3, 1)]), (16, Wit.swap 3 [(2, 2)]), (17, Wit.swap 2 [(17, 1)]), (18, Wit.swap 2 [(3, 1)]), (19, Wit.swap 2 [(19, 1)]), (20, Wit.swap 3 [(5, 1)]), (21, Wit.swap 2 [(3, 1)]), (22, Wit.swap 3 [(11, 1)]), (23, Wit.swap 2 [(23, 1)]), (24, Wit.swap 7 [(2, 3)]), (25, Wit.swap 2 [(5, 1)]), (26, Wit.swap 2 [(13, 1)]), (27, Wit.swap 2 [(3, 1)]), (29, Wit.swap 2 [(29, 1)]), (30, Wit.swap 7 [(2, 1), (5, 1)]), (31, Wit.swap 2 [(31, 1)]), (32, Wit.swap 3 [(2, 2)]), (33, Wit.swap 2 [(3, 1)]), (34, Wit.swap 2 [(17, 1)]), (35, Wit.swap 2 [(5, 1)]), (36, Wit.swap 5 [(2, 1), (3, 1)])], [2, 4, 6, 7, 14, 28]⟩,
  ⟨40, 41, 1, [], [(1, Wit.trade [(5, 1), (7, 1)] [(37, 1)]), (2, Wit.trade [(5, 1), (7, 1)] [(37, 1)]), (3, Wit.swap 2 [(3, 1)]), (4, Wit.trade [(5, 1), (7, 1)] [(37, 1)]), (5, Wit.swap 2 [(5, 1)]), (6, Wit.trade [(5, 1), (7, 1)] [(37, 1)]), (7, Wit.trade [(2, 2), (3, 2)] [(37, 1)]), (8, Wit.swap 3 [(2, 2)]), (9, Wit.swap 2 [(3, 1)]), (10, Wit.swap 3 [(5, 1)]), (11, Wit.swap 2 [(11, 1)]), (12, Wit.swap 7 [(2, 2), (3, 1)]), (13, Wit.swap 2 [(13, 1)]), (15, Wit.swap 2 [(3, 1)]), (16, Wit.swap 3 [(2, 2)]), (17, Wit.swap 2 [(17, 1)]), (18, Wit.swap 2 [(3, 1)]), (19, Wit.swap 2 [(19, 1)]), (20, Wit.swap 3 [(5, 1)]), (21, Wit.swap 2 [(3, 1)]), (22, Wit.swap 3 [(11, 1)]), (23, Wit.swap 2 [(23, 1)]), (24, Wit.swap 7 [(2, 3)]), (25, Wit.swap 2 [(5, 1)]), (26, Wit.swap 2 [(13, 1)]), (27, Wit.swap 2 [(3, 1)]), (29, Wit.swap 2 [(29, 1)]), (30, Wit.swap 7 [(2, 1), (5, 1)]), (31, Wit.swap 2 [(31, 1)]), (32, Wit.swap 3 [(2, 2)]), (33, Wit.swap 2 [(3, 1)]), (34, Wit.swap 2 [(17, 1)]), (35, Wit.swap 2 [(5, 1)]), (36, Wit.swap 5 [(2, 1), (3, 1)]), (37, Wit.swap 2 [(37, 1)]), (38, Wit.swap 2 [(19, 1)]), (39, Wit.swap 2 [(3, 1)]), (40, Wit.swap 3 [(2, 2)])], [14, 28]⟩,
  ⟨42, 43, 1, [], [(1, Wit.trade [(5, 1), (7, 1)] [(41, 1)]), (2, Wit.trade [(5, 1), (7, 1)] [(41, 1)]), (3, Wit.swap 2 [(3, 1)]), (4, Wit.trade [(5, 1), (7, 1)] [(41, 1)]), (5, Wit.swap 2 [(5, 1)]), (6, Wit.trade [(5, 1), (7, 1)] [(41, 1)]), (7, Wit.trade [(2, 2), (3, 2)] [(41, 1)]), (8, Wit.swap 3 [(2, 2)]), (9, Wit.swap 2 [(3, 1)]), (10, Wit.swap 3 [(5, 1)]), (11, Wit.swap 2 [(11, 1)]), (12, Wit.swap 7 [(2, 2), (3, 1)]), (13, Wit.swap 2 [(13, 1)]), (15, Wit.swap 2 [(3, 1)]), (16, Wit.swap 3 [(2, 2)]), (17, Wit.swap 2 [(17, 1)]), (18, Wit.swap 2 [(3, 1)]), (19, Wit.swap 2 [(19, 1)]), (20, Wit.swap 3 [(5, 1)]), (21, Wit.swap 2 [(3, 1)]), (22, Wit.swap 3 [(11, 1)]), (23, Wit.swap 2 [(23, 1)]), (24, Wit.swap 7 [(2, 3)]), (25, Wit.swap 2 [(5, 1)]), (26, Wit.swap 2 [(13, 1)]), (27, Wit.swap 2 [(3, 1)]), (29, Wit.swap 2 [(29, 1)]), (30, Wit.swap 7 [(2, 1), (5, 1)]), (31, Wit.swap 2 [(31, 1)]), (32, Wit.swap 3 [(2, 2)]), (33, Wit.swap 2 [(3, 1)]), (34, Wit.swap 2 [(17, 1)]), (35, Wit.swap 2 [(5, 1)]), (36, Wit.swap 5 [(2, 1), (3, 1)]), (37, Wit.swap 2 [(37, 1)]), (38, Wit.swap 2 [(19, 1)]), (39, Wit.swap 2 [(3, 1)]), (40, Wit.swap 3 [(2, 2)]), (41, Wit.swap 2 [(41, 1)])], [14, 28, 42]⟩,
  ⟨46, 47, 1, [], [(1, Wit.trade [(5, 1), (7, 1)] [(43, 1)]), (2, Wit.trade [(5, 1), (7, 1)] [(43, 1)]), (3, Wit.swap 2 [(3, 1)]), (4, Wit.trade [(5, 1), (7, 1)] [(43, 1)]), (5, Wit.swap 2 [(5, 1)]), (6, Wit.trade [(5, 1), (7, 1)] [(43, 1)]), (7, Wit.trade [(2, 2), (3, 2)] [(43, 1)]), (8, Wit.swap 3 [(2, 2)]), (9, Wit.swap 2 [(3, 1)]), (10, Wit.swap 3 [(5, 1)]), (11, Wit.swap 2 [(11, 1)]), (12, Wit.swap 7 [(2, 2), (3, 1)]), (13, Wit.swap 2 [(13, 1)]), (15, Wit.swap 2 [(3, 1)]), (16, Wit.swap 3 [(2, 2)]), (17, Wit.swap 2 [(17, 1)]), (18, Wit.swap 2 [(3, 1)]), (19, Wit.swap 2 [(19, 1)]), (20, Wit.swap 3 [(5, 1)]), (21, Wit.swap 2 [(3, 1)]), (22, Wit.swap 3 [(11, 1)]), (23, Wit.swap 2 [(23, 1)]), (24, Wit.swap 7 [(2, 3)]), (25, Wit.swap 2 [(5, 1)]), (26, Wit.swap 2 [(13, 1)]), (27, Wit.swap 2 [(3, 1)]), (29, Wit.swap 2 [(29, 1)]), (30, Wit.swap 7 [(2, 1), (5, 1)]), (31, Wit.swap 2 [(31, 1)]), (32, Wit.swap 3 [(2, 2)]), (33, Wit.swap 2 [(3, 1)]), (34, Wit.swap 2 [(17, 1)]), (35, Wit.swap 2 [(5, 1)]), (36, Wit.swap 5 [(2, 1), (3, 1)]), (37, Wit.swap 2 [(37, 1)]), (38, Wit.swap 2 [(19, 1)]), (39, Wit.swap 2 [(3, 1)]), (40, Wit.swap 3 [(2, 2)]), (41, Wit.swap 2 [(41, 1)]), (43, Wit.swap 2 [(43, 1)]), (44, Wit.swap 3 [(11, 1)]), (45, Wit.swap 2 [(3, 1)]), (46, Wit.swap 2 [(23, 1)])], [14, 28, 42]⟩,
  ⟨48, 7, 2, [], [(1, Wit.trade [(5, 1), (7, 1)] [(47, 1)]), (2, Wit.trade [(5, 1), (7, 1)] [(47, 1)]), (3, Wit.swap 2 [(3, 1)]), (4, Wit.trade [(5, 1), (7, 1)] [(47, 1)]), (5, Wit.swap 2 [(5, 1)]), (6, Wit.trade [(5, 1), (7, 1)] [(47, 1)])], []⟩,
  ⟨52, 53, 1, [], [(1, Wit.trade [(3, 2), (5, 1)] [(47, 1)]), (2, Wit.trade [(3, 2), (5, 1)] [(47, 1)]), (3, Wit.swap 2 [(3, 1)]), (4, Wit.trade [(3, 2), (5, 1)] [(47, 1)]), (5, Wit.swap 2 [(5, 1)]), (7, Wit.swap 2 [(7, 1)]), (8, Wit.swap 3 [(2, 2)]), (9, Wit.swap 2 [(3, 1)]), (10, Wit.swap 3 [(5, 1)]), (11, Wit.swap 2 [(11, 1)]), (13, Wit.swap 2 [(13, 1)]), (14, Wit.swap 2 [(7, 1)]), (15, Wit.swap 2 [(3, 1)]), (16, Wit.swap 3 [(2, 2)]), (17, Wit.swap 2 [(17, 1)]), (18, Wit.swap 2 [(3, 1)]), (19, Wit.swap 2 [(19, 1)]), (20, Wit.swap 3 [(5, 1)]), (21, Wit.swap 2 [(3, 1)]), (22, Wit.swap 3 [(11, 1)]), (23, Wit.swap 2 [(23, 1)]), (25, Wit.swap 2 [(5, 1)]), (26, Wit.swap 2 [(13, 1)]), (27, Wit.swap 2 [(3, 1)]), (28, Wit.swap 2 [(7, 1)]), (29, Wit.swap 2 [(29, 1)]), (31, Wit.swap 2 [(31, 1)]), (32, Wit.swap 3 [(2, 2)]), (33, Wit.swap 2 [(3, 1)]), (34, Wit.swap 2 [(17, 1)]), (35, Wit.swap 2 [(5, 1)]), (36, Wit.swap 5 [(2, 1), (3, 1)]), (37, Wit.swap 2 [(37, 1)]), (38, Wit.swap 2 [(19, 1)]), (39, Wit.swap 2 [(3, 1)]), (40, Wit.swap 3 [(2, 2)]), (41, Wit.swap 2 [(41, 1)]), (42, Wit.swap 2 [(7, 1)]), (43, Wit.swap 2 [(43, 1)]), (44, Wit.swap 3 [(11, 1)]), (45, Wit.swap 2 [(3, 1)]), (46, Wit.swap 2 [(23, 1)]), (47, Wit.swap 2 [(47, 1)]), (48, Wit.swap 3 [(2, 2)]), (49, Wit.swap 2 [(7, 1)]), (50, Wit.swap 2 [(5, 1)]), (51, Wit.swap 2 [(3, 1)]), (52, Wit.swap 3 [(13, 1)])], [6, 12, 24, 30]⟩,
  ⟨58, 59, 1, [], [(1, Wit.trade [(3, 2), (5, 1)] [(53, 1)]), (2, Wit.trade [(3, 2), (5, 1)] [(53, 1)]), (3, Wit.swap 2 [(3, 1)]), (4, Wit.trade [(3, 2), (5, 1)] [(53, 1)]), (5, Wit.swap 2 [(5, 1)]), (7, Wit.swap 2 [(7, 1)]), (8, Wit.swap 3 [(2, 2)]), (9, Wit.swap 2 [(3, 1)]), (10, Wit.swap 3 [(5, 1)]), (11, Wit.swap 2 [(11, 1)]), (13, Wit.swap 2 [(13, 1)]), (14, Wit.swap 2 [(7, 1)]), (15, Wit.swap 2 [(3, 1)]), (16, Wit.swap 3 [(2, 2)]), (17, Wit.swap 2 [(17, 1)]), (18, Wit.swap 2 [(3, 1)]), (19, Wit.swap 2 [(19, 1)]), (20, Wit.swap 3 [(5, 1)]), (21, Wit.swap 2 [(3, 1)]), (22, Wit.swap 3 [(11, 1)]), (23, Wit.swap 2 [(23, 1)]), (25, Wit.swap 2 [(5, 1)]), (26, Wit.swap 2 [(13, 1)]), (27, Wit.swap 2 [(3, 1)]), (28, Wit.swap 2 [(7, 1)]), (29, Wit.swap 2 [(29, 1)]), (31, Wit.swap 2 [(31, 1)]), (32, Wit.swap 3 [(2, 2)]), (33, Wit.swap 2 [(3, 1)]), (34, Wit.swap 2 [(17, 1)]), (35, Wit.swap 2 [(5, 1)]), (36, Wit.swap 5 [(2, 1), (3, 1)]), (37, Wit.swap 2 [(37, 1)]), (38, Wit.swap 2 [(19, 1)]), (39, Wit.swap 2 [(3, 1)]), (40, Wit.swap 3 [(2, 2)]), (41, Wit.swap 2 [(41, 1)]), (42, Wit.swap 2 [(7, 1)]), (43, Wit.swap 2 [(43, 1)]), (44, Wit.swap 3 [(11, 1)]), (45, Wit.swap 2 [(3, 1)]), (46, Wit.swap 2 [(23, 1)]), (47, Wit.swap 2 [(47, 1)]), (48, Wit.swap 3 [(2, 2)]), (49, Wit.swap 2 [(7, 1)]), (50, Wit.swap 2 [(5, 1)]), (51, Wit.swap 2 [(3, 1)]), (52, Wit.swap 3 [(13, 1)]), (53, Wit.swap 2 [(53, 1)]), (54, Wit.swap 2 [(3, 1)]), (55, Wit.swap 2 [(5, 1)]), (56, Wit.swap 3 [(2, 2)]), (57, Wit.swap 2 [(3, 1)]), (58, Wit.swap 2 [(29, 1)])], [6, 12, 24, 30]⟩,
  ⟨60, 61, 1, [], [(1, Wit.trade [(5, 1), (11, 1)] [(59, 1)]), (2, Wit.trade [(5, 1), (11, 1)] [(59, 1)]), (3, Wit.swap 2 [(3, 1)]), (4, Wit.trade [(5, 1), (11, 1)] [(59, 1)]), (5, Wit.swap 2 [(5, 1)]), (6, Wit.trade [(5, 1), (11, 1)] [(59, 1)]), (7, Wit.swap 2 [(7, 1)]), (8, Wit.swap 3 [(2, 2)]), (9, Wit.swap 2 [(3, 1)]), (10, Wit.swap 3 [(5, 1)]), (11, Wit.swap 2 [(11, 1)]), (12, Wit.trade [(5, 1), (11, 1)] [(59, 1)]), (13, Wit.swap 2 [(13, 1)]), (14, Wit.swap 2 [(7, 1)]), (15, Wit.swap 2 [(3, 1)]), (16, Wit.swap 3 [(2, 2)]), (17, Wit.swap 2 [(17, 1)]), (18, Wit.swap 2 [(3, 1)]), (19, Wit.swap 2 [(19, 1)]), (20, Wit.swap 3 [(5, 1)]), (21, Wit.swap 2 [(3, 1)]), (22, Wit.swap 3 [(11, 1)]), (23, Wit.swap 2 [(23, 1)]), (24, Wit.trade [(5, 1), (11, 1)] [(59, 1)]), (25, Wit.swap 2 [(5, 1)]), (26, Wit.swap 2 [(13, 1)]), (27, Wit.swap 2 [(3, 1)]), (28, Wit.swap 2 [(7, 1)]), (29, Wit.swap 2 [(29, 1)]), (31, Wit.swap 2 [(31, 1)]), (32, Wit.swap 3 [(2, 2)]), (33, Wit.swap 2 [(3, 1)]), (34, Wit.swap 2 [(17, 1)]), (35, Wit.swap 2 [(5, 1)]), (36, Wit.swap 5 [(2, 1), (3, 1)]), (37, Wit.swap 2 [(37, 1)]), (38, Wit.swap 2 [(19, 1)]), (39, Wit.swap 2 [(3, 1)]), (40, Wit.swap 3 [(2, 2)]), (41, Wit.swap 2 [(41, 1)]), (42, Wit.swap 2 [(7, 1)]), (43, Wit.swap 2 [(43, 1)]), (44, Wit.swap 3 [(11, 1)]), (45, Wit.swap 2 [(3, 1)]), (46, Wit.swap 2 [(23, 1)]), (47, Wit.swap 2 [(47, 1)]), (48, Wit.swap 3 [(2, 2)]), (49, Wit.swap 2 [(7, 1)]), (50, Wit.swap 2 [(5, 1)]), (51, Wit.swap 2 [(3, 1)]), (52, Wit.swap 3 [(13, 1)]), (53, Wit.swap 2 [(53, 1)]), (54, Wit.swap 2 [(3, 1)]), (55, Wit.swap 2 [(5, 1)]), (56, Wit.swap 3 [(2, 2)]), (57, Wit.swap 2 [(3, 1)]), (58, Wit.swap 2 [(29, 1)]), (59, Wit.swap 2 [(59, 1)])], [30, 60]⟩,
  ⟨63, 2, 6, [], [(1, Wit.trade [(5, 1), (11, 1)] [(61, 1)])], []⟩,
  ⟨66, 67, 1, [], [(1, Wit.trade [(5, 1), (11, 1)] [(61, 1)]), (2, Wit.trade [(5, 1), (11, 1)] [(61, 1)]), (3, Wit.trade [(5, 1), (11, 1)] [(61, 1)]), (4, Wit.swap 3 [(2, 2)]), (5, Wit.swap 3 [(5, 1)]), (6, Wit.trade [(5, 1), (11, 1)] [(61, 1)]), (7, Wit.swap 2 [(7, 1)]), (8, Wit.swap 3 [(2, 2)]), (9, Wit.swap 2 [(3, 1)]), (10, Wit.swap 3 [(5, 1)]), (11, Wit.swap 3 [(11, 1)]), (12, Wit.trade [(5, 1), (11, 1)] [(61, 1)]), (13, Wit.swap 2 [(13, 1)]), (14, Wit.swap 2 [(7, 1)]), (16, Wit.swap 3 [(2, 2)]), (17, Wit.swap 2 [(17, 1)]), (18, Wit.swap 5 [(2, 1), (3, 1)]), (19, Wit.swap 2 [(19, 1)]), (20, Wit.swap 3 [(2, 2)]), (21, Wit.swap 2 [(7, 1)]), (22, Wit.swap 3 [(11, 1)]), (23, Wit.swap 2 [(23, 1)]), (24, Wit.swap 3 [(2, 2)]), (25, Wit.swap 2 [(5, 1)]), (26, Wit.swap 3 [(13, 1)]), (27, Wit.swap 2 [(3, 1)]), (28, Wit.swap 3 [(2, 2)]), (29, Wit.swap 2 [(29, 1)]), (31, Wit.swap 2 [(31, 1)]), (32, Wit.swap 3 [(2, 2)]), (33, Wit.trade [(2, 2), (3, 1), (5, 1)] [(61, 1)]), (34, Wit.swap 2 [(17, 1)]), (35, Wit.swap 3 [(5, 1)]), (36, Wit.swap 5 [(2, 1), (3, 1)]), (37, Wit.swap 2 [(37, 1)]), (38, Wit.swap 2 [(19, 1)]), (39, Wit.swap 2 [(13, 1)]), (40, Wit.swap 3 [(2, 2)]), (41, Wit.swap 2 [(41, 1)]), (42, Wit.swap 2 [(7, 1)]), (43, Wit.swap 2 [(43, 1)]), (44, Wit.swap 3 [(2, 2)]), (45, Wit.swap 2 [(3, 1)]), (46, Wit.swap 2 [(23, 1)]), (47, Wit.swap 2 [(47, 1)]), (48, Wit.swap 3 [(2, 2)]), (49, Wit.swap 2 [(7, 1)]), (50, Wit.swap 2 [(5, 1)]), (51, Wit.swap 2 [(17, 1)]), (52, Wit.swap 3 [(2, 2)]), (53, Wit.swap 2 [(53, 1)]), (54, Wit.swap 2 [(3, 1)]), (55, Wit.swap 3 [(5, 1)]), (56, Wit.swap 3 [(2, 2)]), (57, Wit.swap 2 [(19, 1)]), (58, Wit.swap 2 [(29, 1)]), (59, Wit.swap 2 [(59, 1)]), (60, Wit.swap 11 [(2, 2), (5, 1)]), (61, Wit.swap 2 [(61, 1)]), (62, Wit.swap 2 [(31, 1)]), (63, Wit.swap 2 [(3, 1)]), (64, Wit.swap 3 [(2, 2)]), (65, Wit.swap 3 [(5, 1)]), (66, Wit.trade [(2, 2), (3, 1), (5, 1)] [(61, 1)])], [15, 30]⟩,
  ⟨70, 71, 1, [([(5, 1), (13, 1)], 67), ([(5, 1), (11, 1)], 59), ([(2, 1), (3, 1), (11, 1)], 67)], [(10, Wit.swap 3 [(5, 1)]), (15, Wit.trade [(2, 1), (3, 1), (11, 1)] [(67, 1)]), (20, Wit.swap 3 [(2, 2)]), (30, Wit.trade [(2, 1), (3, 1), (11, 1)] [(67, 1)]), (40, Wit.swap 3 [(2, 2)]), (45, Wit.swap 2 [(3, 1)]), (50, Wit.swap 2 [(5, 1)]), (55, Wit.swap 3 [(5, 1)]), (60, Wit.swap 11 [(2, 2), (5, 1)]), (70, Wit.swap 3 [(5, 1)])], []⟩,
  ⟨72, 73, 1, [([(5, 1), (13, 1)], 67), ([(2, 1), (3, 1), (11, 1)], 71), ([(5, 1), (11, 1)], 59)], [(10, Wit.swap 3 [(5, 1)]), (15, Wit.trade [(2, 1), (3, 1), (11, 1)] [(71, 1)]), (20, Wit.swap 3 [(2, 2)]), (30, Wit.trade [(2, 1), (3, 1), (11, 1)] [(71, 1)]), (40, Wit.swap 3 [(2, 2)]), (45, Wit.swap 2 [(3, 1)]), (50, Wit.swap 2 [(5, 1)]), (55, Wit.swap 3 [(5, 1)]), (60, Wit.swap 11 [(2, 2), (5, 1)]), (70, Wit.swap 3 [(5, 1)])], []⟩,
  ⟨78, 79, 1, [([(5, 1), (13, 1)], 67), ([(5, 1), (11, 1)], 59), ([(2, 1), (3, 1), (11, 1)], 67)], [(10, Wit.swap 3 [(5, 1)]), (15, Wit.trade [(2, 1), (3, 1), (11, 1)] [(73, 1)]), (20, Wit.swap 3 [(2, 2)]), (30, Wit.trade [(2, 1), (3, 1), (11, 1)] [(73, 1)]), (40, Wit.swap 3 [(2, 2)]), (45, Wit.swap 2 [(3, 1)]), (50, Wit.swap 2 [(5, 1)]), (55, Wit.swap 3 [(5, 1)]), (60, Wit.swap 11 [(2, 2), (5, 1)]), (70, Wit.swap 3 [(5, 1)]), (75, Wit.swap 2 [(5, 1)])], []⟩,
  ⟨80, 3, 4, [([(5, 1), (11, 1)], 61)], [], []⟩,
  ⟨82, 83, 1, [([(7, 1), (11, 1)], 79), ([(5, 1), (13, 1)], 67), ([(2, 1), (3, 1), (13, 1)], 79)], [(70, Wit.swap 2 [(7, 1)])], []⟩,
  ⟨88, 89, 1, [([(7, 1), (11, 1)], 79), ([(5, 1), (13, 1)], 67), ([(2, 1), (3, 1), (13, 1)], 79)], [(70, Wit.swap 2 [(7, 1)])], []⟩,
  ⟨96, 97, 1, [([(7, 1), (11, 1)], 79), ([(5, 1), (17, 1)], 89), ([(2, 1), (3, 1), (13, 1)], 79)], [(70, Wit.swap 2 [(7, 1)])], []⟩,
  ⟨100, 101, 1, [([(7, 1), (13, 1)], 97), ([(5, 1), (17, 1)], 89), ([(2, 1), (3, 1), (11, 1)], 73)], [(70, Wit.swap 2 [(7, 1)])], []⟩,
  ⟨102, 103, 1, [([(7, 1), (13, 1)], 97), ([(5, 1), (17, 1)], 89), ([(3, 2), (11, 1)], 101)], [], []⟩,
  ⟨106, 107, 1, [([(7, 1), (13, 1)], 97), ([(5, 1), (17, 1)], 89), ([(3, 2), (11, 1)], 101)], [(105, Wit.swap 2 [(3, 1)])], []⟩,
  ⟨108, 109, 1, [([(7, 1), (13, 1)], 97), ([(5, 1), (17, 1)], 89), ([(3, 2), (11, 1)], 101)], [(105, Wit.swap 2 [(3, 1)])], []⟩,
  ⟨112, 113, 1, [([(7, 1), (13, 1)], 97), ([(5, 1), (17, 1)], 101), ([(3, 2), (11, 1)], 101)], [(105, Wit.swap 2 [(3, 1)])], []⟩,
  ⟨120, 11, 2, [([(7, 1), (11, 1)], 101), ([(5, 1), (11, 1)], 101)], [], []⟩,
  ⟨124, 5, 3, [([(5, 1), (13, 1)], 101)], [], []⟩,
  ⟨126, 127, 1, [([(7, 1), (13, 1)], 101), ([(2, 1), (3, 1), (17, 1)], 103), ([(3, 1), (5, 1), (7, 1)], 107), ([(2, 1), (3, 1), (13, 1)], 101)], [(14, Wit.swap 2 [(7, 1)]), (21, Wit.swap 2 [(3, 1)]), (28, Wit.swap 3 [(7, 1)]), (39, Wit.swap 2 [(3, 1)]), (42, Wit.swap 2 [(7, 1)]), (56, Wit.swap 3 [(2, 2)]), (63, Wit.swap 2 [(3, 1)]), (70, Wit.swap 2 [(5, 1)]), (78, Wit.trade [(2, 4), (7, 1)] [(113, 1)]), (84, Wit.swap 13 [(2, 1), (7, 1)]), (98, Wit.swap 2 [(7, 1)]), (105, Wit.swap 2 [(3, 1)]), (112, Wit.swap 3 [(2, 2)]), (117, Wit.swap 2 [(3, 1)]), (126, Wit.swap 2 [(3, 1)])], []⟩,
  ⟨127, 2, 7, [([(7, 1), (13, 1)], 103)], [], []⟩,
  ⟨130, 131, 1, [([(7, 1), (17, 1)], 127), ([(3, 2), (13, 1)], 127), ([(7, 1), (13, 1)], 103), ([(2, 1), (3, 1), (17, 1)], 103)], [(21, Wit.swap 2 [(7, 1)]), (42, Wit.swap 13 [(2, 1), (7, 1)]), (63, Wit.swap 2 [(3, 1)]), (84, Wit.swap 13 [(2, 1), (7, 1)]), (105, Wit.swap 2 [(5, 1)]), (126, Wit.swap 2 [(3, 1)])], []⟩,
  ⟨136, 137, 1, [([(7, 1), (17, 1)], 127), ([(3, 2), (13, 1)], 131), ([(2, 1), (5, 1), (13, 1)], 131), ([(7, 1), (13, 1)], 107), ([(2, 1), (3, 1), (17, 1)], 107)], [(42, Wit.swap 13 [(2, 1), (7, 1)]), (84, Wit.swap 13 [(2, 1), (7, 1)]), (105, Wit.swap 2 [(5, 1)]), (126, Wit.swap 2 [(3, 1)])], []⟩,
  ⟨138, 139, 1, [([(7, 1), (19, 1)], 137), ([(3, 2), (13, 1)], 127), ([(2, 1), (5, 1), (13, 1)], 131), ([(7, 1), (13, 1)], 109), ([(2, 1), (3, 1), (17, 1)], 109)], [(42, Wit.swap 13 [(2, 1), (7, 1)]), (84, Wit.swap 13 [(2, 1), (7, 1)]), (105, Wit.swap 2 [(5, 1)]), (126, Wit.swap 2 [(3, 1)])], []⟩,
  ⟨148, 149, 1, [([(7, 1), (19, 1)], 137), ([(3, 2), (13, 1)], 127), ([(2, 1), (5, 1), (13, 1)], 131), ([(7, 1), (13, 1)], 113), ([(2, 1), (3, 1), (17, 1)], 113)], [(42, Wit.swap 13 [(2, 1), (7, 1)]), (84, Wit.swap 13 [(2, 1), (7, 1)]), (105, Wit.swap 2 [(5, 1)]), (126, Wit.swap 2 [(3, 1)])], []⟩,
  ⟨150, 151, 1, [([(11, 1), (13, 1)], 149), ([(7, 1), (17, 1)], 127), ([(2, 1), (3, 1), (17, 1)], 127)], [], []⟩,
  ⟨156, 157, 1, [([(11, 1), (13, 1)], 149), ([(7, 1), (17, 1)], 131), ([(3, 2), (13, 1)], 131), ([(2, 1), (3, 1), (17, 1)], 131)], [], []⟩,
  ⟨162, 163, 1, [([(11, 1), (13, 1)], 149), ([(7, 1), (17, 1)], 137), ([(3, 2), (17, 1)], 157)], [], []⟩,
  ⟨166, 167, 1, [([(11, 1), (13, 1)], 149), ([(7, 1), (17, 1)], 139), ([(3, 2), (17, 1)], 157)], [], []⟩,
  ⟨168, 13, 2, [([(7, 1), (13, 1)], 149), ([(11, 1), (13, 1)], 149)], [], []⟩,
  ⟨172, 173, 1, [([(7, 1), (23, 1)], 163), ([(3, 2), (17, 1)], 157), ([(7, 1), (17, 1)], 149), ([(2, 1), (3, 1), (19, 1)], 149)], [(21, Wit.swap 2 [(7, 1)]), (42, Wit.trade [(3, 2), (17, 1)] [(167, 1)]), (63, Wit.swap 2 [(3, 1)]), (84, Wit.trade [(3, 2), (17, 1)] [(167, 1)]), (105, Wit.swap 2 [(5, 1)]), (126, Wit.swap 2 [(3, 1)]), (147, Wit.swap 2 [(7, 1)]), (168, Wit.swap 17 [(2, 2), (7, 1)])], []⟩,
  ⟨178, 179, 1, [([(7, 1), (23, 1)], 163), ([(3, 2), (17, 1)], 157), ([(2, 1), (5, 1), (17, 1)], 173), ([(7, 1), (17, 1)], 151), ([(3, 2), (19, 1)], 173)], [(42, Wit.trade [(3, 2), (19, 1)] [(173, 1)]), (84, Wit.trade [(3, 2), (19, 1)] [(173, 1)]), (105, Wit.swap 2 [(5, 1)]), (126, Wit.swap 2 [(3, 1)]), (168, Wit.swap 17 [(2, 2), (7, 1)])], []⟩,
  ⟨180, 181, 1, [([(7, 1), (23, 1)], 163), ([(3, 2), (17, 1)], 157), ([(2, 1), (5, 1), (17, 1)], 173), ([(7, 1), (17, 1)], 157), ([(3, 2), (19, 1)], 173)], [(42, Wit.trade [(3, 2), (19, 1)] [(179, 1)]), (84, Wit.trade [(3, 2), (19, 1)] [(179, 1)]), (105, Wit.swap 2 [(5, 1)]), (126, Wit.swap 2 [(3, 1)]), (168, Wit.swap 17 [(2, 2), (7, 1)])], []⟩,
  ⟨190, 191, 1, [([(7, 1), (23, 1)], 163), ([(3, 2), (17, 1)], 167), ([(2, 1), (5, 1), (17, 1)], 173), ([(7, 1), (17, 1)], 163), ([(3, 2), (19, 1)], 173)], [(42, Wit.trade [(3, 2), (19, 1)] [(181, 1)]), (84, Wit.trade [(3, 2), (19, 1)] [(181, 1)]), (105, Wit.swap 2 [(5, 1)]), (126, Wit.swap 2 [(3, 1)]), (168, Wit.swap 17 [(2, 2), (7, 1)])], []⟩,
  ⟨192, 193, 1, [([(11, 1), (17, 1)], 191), ([(7, 1), (19, 1)], 167), ([(3, 2), (19, 1)], 173)], [], []⟩,
  ⟨196, 197, 1, [([(11, 1), (17, 1)], 191), ([(7, 1), (19, 1)], 173), ([(3, 2), (19, 1)], 173)], [], []⟩,
  ⟨198, 199, 1, [([(11, 1), (17, 1)], 191), ([(7, 1), (19, 1)], 179), ([(3, 2), (19, 1)], 179)], [], []⟩,
  ⟨210, 211, 1, [([(11, 1), (17, 1)], 191), ([(7, 1), (23, 1)], 181), ([(3, 2), (19, 1)], 181)], [], []⟩,
  ⟨222, 223, 1, [([(11, 1), (19, 1)], 211), ([(7, 1), (23, 1)], 191), ([(3, 2), (17, 1)], 191)], [], []⟩,
  ⟨226, 227, 1, [([(13, 1), (17, 1)], 223), ([(11, 1), (19, 1)], 211), ([(7, 1), (19, 1)], 193)], [], []⟩,
  ⟨228, 229, 1, [([(13, 1), (17, 1)], 223), ([(11, 1), (19, 1)], 211), ([(7, 1), (19, 1)], 197)], [], []⟩,
  ⟨232, 233, 1, [([(13, 1), (17, 1)], 223), ([(11, 1), (19, 1)], 211), ([(7, 1), (19, 1)], 199)], [], []⟩,
  ⟨238, 239, 1, [([(13, 1), (17, 1)], 223), ([(11, 1), (19, 1)], 211), ([(7, 1), (19, 1)], 211)], [], []⟩,
  ⟨240, 241, 1, [([(13, 1), (17, 1)], 223), ([(11, 1), (19, 1)], 227), ([(7, 1), (19, 1)], 223)], [], []⟩,
  ⟨242, 3, 5, [([(7, 1), (17, 1)], 227)], [], []⟩,
  ⟨250, 251, 1, [([(13, 1), (17, 1)], 227), ([(11, 1), (19, 1)], 229), ([(7, 1), (23, 1)], 227)], [], []⟩,
  ⟨255, 2, 8, [([(7, 1), (17, 1)], 229)], [], []⟩,
  ⟨256, 257, 1, [([(13, 1), (19, 1)], 251), ([(7, 1), (23, 1)], 229), ([(11, 1), (17, 1)], 229)], [], []⟩,
  ⟨262, 263, 1, [([(13, 1), (19, 1)], 251), ([(11, 1), (23, 1)], 257), ([(7, 1), (17, 1)], 233)], [], []⟩,
  ⟨268, 269, 1, [([(13, 1), (19, 1)], 251), ([(11, 1), (23, 1)], 257), ([(7, 1), (17, 1)], 239)], [], []⟩,
  ⟨270, 271, 1, [([(13, 1), (19, 1)], 251), ([(11, 1), (23, 1)], 257), ([(7, 1), (17, 1)], 241)], [], []⟩,
  ⟨276, 277, 1, [([(13, 1), (19, 1)], 251), ([(11, 1), (23, 1)], 257), ([(7, 1), (17, 1)], 251)], [], []⟩,
  ⟨280, 281, 1, [([(13, 1), (19, 1)], 257), ([(11, 1), (23, 1)], 263), ([(7, 1), (17, 1)], 257)], [], []⟩,
  ⟨282, 283, 1, [([(13, 1), (19, 1)], 263), ([(11, 1), (23, 1)], 269), ([(7, 1), (17, 1)], 263)], [], []⟩,
  ⟨288, 17, 2, [([(11, 1), (17, 1)], 269), ([(7, 1), (17, 1)], 269)], [], []⟩,
  ⟨292, 293, 1, [([(13, 1), (19, 1)], 269), ([(11, 1), (23, 1)], 271), ([(7, 1), (23, 1)], 269)], [], []⟩,
  ⟨306, 307, 1, [([(13, 1), (19, 1)], 271), ([(11, 1), (23, 1)], 277), ([(7, 1), (29, 1)], 271)], [], []⟩,
  ⟨310, 311, 1, [([(13, 1), (23, 1)], 307), ([(7, 1), (29, 1)], 277), ([(11, 1), (19, 1)], 277)], [], []⟩,
  ⟨312, 313, 1, [([(13, 1), (23, 1)], 307), ([(7, 1), (29, 1)], 281), ([(11, 1), (19, 1)], 281)], [], []⟩,
  ⟨316, 317, 1, [([(13, 1), (23, 1)], 307), ([(7, 1), (29, 1)], 283), ([(11, 1), (19, 1)], 283)], [], []⟩,
  ⟨330, 331, 1, [([(13, 1), (23, 1)], 307), ([(11, 1), (19, 1)], 293), ([(7, 1), (29, 1)], 293)], [], []⟩,
  ⟨336, 337, 1, [([(17, 1), (19, 1)], 331), ([(11, 1), (23, 1)], 307), ([(7, 1), (23, 1)], 307)], [], []⟩,
  ⟨342, 7, 3, [([(7, 1), (19, 1)], 311)], [], []⟩,
  ⟨346, 347, 1, [([(17, 1), (19, 1)], 331), ([(11, 1), (23, 1)], 311), ([(13, 1), (23, 1)], 311)], [], []⟩,
  ⟨348, 349, 1, [([(17, 1), (19, 1)], 331), ([(11, 1), (23, 1)], 313), ([(13, 1), (23, 1)], 313)], [], []⟩,
  ⟨352, 353, 1, [([(17, 1), (19, 1)], 331), ([(11, 1), (23, 1)], 317), ([(13, 1), (23, 1)], 317)], [], []⟩,
  ⟨358, 359, 1, [([(17, 1), (19, 1)], 331), ([(11, 1), (23, 1)], 337), ([(13, 1), (23, 1)], 331)], [], []⟩,
  ⟨360, 19, 2, [([(11, 1), (19, 1)], 337), ([(13, 1), (19, 1)], 337)], [], []⟩,
  ⟨366, 367, 1, [([(13, 1), (23, 1)], 337), ([(11, 1), (29, 1)], 347), ([(3, 2), (29, 1)], 337)], [], []⟩,
  ⟨372, 373, 1, [([(13, 1), (23, 1)], 347), ([(11, 1), (29, 1)], 349), ([(3, 2), (29, 1)], 347)], [], []⟩,
  ⟨378, 379, 1, [([(13, 1), (23, 1)], 349), ([(11, 1), (31, 1)], 353), ([(3, 2), (29, 1)], 349)], [], []⟩,
  ⟨382, 383, 1, [([(13, 1), (29, 1)], 379), ([(11, 1), (31, 1)], 353), ([(3, 2), (23, 1)], 353)], [], []⟩,
  ⟨388, 389, 1, [([(13, 1), (29, 1)], 379), ([(11, 1), (31, 1)], 359), ([(3, 2), (23, 1)], 359)], [], []⟩,
  ⟨396, 397, 1, [([(13, 1), (29, 1)], 379), ([(11, 1), (31, 1)], 367), ([(3, 2), (23, 1)], 367)], [], []⟩,
  ⟨400, 401, 1, [([(17, 1), (23, 1)], 397), ([(13, 1), (29, 1)], 379), ([(11, 1), (29, 1)], 373)], [], []⟩,
  ⟨408, 409, 1, [([(17, 1), (23, 1)], 397), ([(13, 1), (29, 1)], 379), ([(11, 1), (29, 1)], 379)], [], []⟩,
  ⟨418, 419, 1, [([(17, 1), (23, 1)], 397), ([(13, 1), (29, 1)], 383), ([(11, 1), (29, 1)], 383)], [], []⟩,
  ⟨420, 421, 1, [([(17, 1), (23, 1)], 397), ([(13, 1), (29, 1)], 389), ([(11, 1), (29, 1)], 389)], [], []⟩,
  ⟨430, 431, 1, [([(17, 1), (23, 1)], 397), ([(13, 1), (29, 1)], 401), ([(11, 1), (29, 1)], 397)], [], []⟩,
  ⟨432, 433, 1, [([(17, 1), (23, 1)], 401), ([(13, 1), (29, 1)], 409), ([(11, 1), (29, 1)], 401)], [], []⟩,
  ⟨438, 439, 1, [([(17, 1), (23, 1)], 409), ([(13, 1), (29, 1)], 419), ([(11, 1), (29, 1)], 409)], [], []⟩,
  ⟨442, 443, 1, [([(19, 1), (23, 1)], 439), ([(13, 1), (29, 1)], 419), ([(11, 1), (29, 1)], 419)], [], []⟩,
  ⟨448, 449, 1, [([(19, 1), (23, 1)], 439), ([(13, 1), (29, 1)], 421), ([(11, 1), (29, 1)], 421)], [], []⟩,
  ⟨456, 457, 1, [([(19, 1), (23, 1)], 439), ([(13, 1), (29, 1)], 431), ([(11, 1), (29, 1)], 431)], [], []⟩,
  ⟨460, 461, 1, [([(19, 1), (23, 1)], 439), ([(13, 1), (29, 1)], 433), ([(11, 1), (29, 1)], 433)], [], []⟩,
  ⟨462, 463, 1, [([(19, 1), (23, 1)], 439), ([(13, 1), (29, 1)], 443), ([(11, 1), (29, 1)], 439)], [], []⟩,
  ⟨466, 467, 1, [([(19, 1), (23, 1)], 443), ([(13, 1), (29, 1)], 449), ([(11, 1), (29, 1)], 443)], [], []⟩,
  ⟨478, 479, 1, [([(19, 1), (23, 1)], 449), ([(13, 1), (29, 1)], 457), ([(11, 1), (29, 1)], 449)], [], []⟩,
  ⟨486, 487, 1, [([(19, 1), (23, 1)], 457), ([(13, 1), (29, 1)], 461), ([(11, 1), (29, 1)], 457)], [], []⟩,
  ⟨490, 491, 1, [([(19, 1), (23, 1)], 461), ([(13, 1), (29, 1)], 463), ([(11, 1), (29, 1)], 461)], [], []⟩,
  ⟨498, 499, 1, [([(19, 1), (23, 1)], 463), ([(11, 1), (29, 1)], 467), ([(13, 1), (29, 1)], 463)], [], []⟩,
  ⟨502, 503, 1, [([(17, 1), (29, 1)], 499), ([(19, 1), (23, 1)], 467), ([(11, 1), (29, 1)], 467)], [], []⟩,
  ⟨508, 509, 1, [([(17, 1), (29, 1)], 499), ([(19, 1), (23, 1)], 479), ([(11, 1), (29, 1)], 479)], [], []⟩,
  ⟨511, 2, 9, [([(11, 1), (23, 1)], 487)], [], []⟩,
  ⟨520, 521, 1, [([(17, 1), (29, 1)], 499), ([(19, 1), (23, 1)], 487), ([(11, 1), (29, 1)], 487)], [], []⟩,
  ⟨522, 523, 1, [([(17, 1), (29, 1)], 499), ([(19, 1), (23, 1)], 491), ([(11, 1), (29, 1)], 491)], [], []⟩,
  ⟨528, 23, 2, [([(13, 1), (23, 1)], 499), ([(11, 1), (23, 1)], 499)], [], []⟩,
  ⟨540, 541, 1, [([(17, 1), (29, 1)], 499), ([(11, 1), (37, 1)], 503), ([(13, 1), (31, 1)], 499)], [], []⟩,
  ⟨546, 547, 1, [([(17, 1), (31, 1)], 541), ([(11, 1), (37, 1)], 503), ([(13, 1), (29, 1)], 503)], [], []⟩,
  ⟨556, 557, 1, [([(17, 1), (31, 1)], 541), ([(11, 1), (37, 1)], 509), ([(13, 1), (29, 1)], 509)], [], []⟩,
  ⟨562, 563, 1, [([(19, 1), (29, 1)], 557), ([(17, 1), (31, 1)], 541), ([(11, 1), (31, 1)], 521)], [], []⟩,
  ⟨568, 569, 1, [([(19, 1), (29, 1)], 557), ([(17, 1), (31, 1)], 541), ([(11, 1), (31, 1)], 523)], [], []⟩,
  ⟨570, 571, 1, [([(19, 1), (29, 1)], 557), ([(17, 1), (31, 1)], 541), ([(11, 1), (31, 1)], 541)], [], []⟩,
  ⟨576, 577, 1, [([(19, 1), (29, 1)], 557), ([(17, 1), (31, 1)], 547), ([(11, 1), (31, 1)], 547)], [], []⟩,
  ⟨586, 587, 1, [([(19, 1), (29, 1)], 557), ([(17, 1), (31, 1)], 563), ([(11, 1), (31, 1)], 557)], [], []⟩,
  ⟨592, 593, 1, [([(19, 1), (29, 1)], 563), ([(11, 1), (37, 1)], 569), ([(13, 1), (31, 1)], 563)], [], []⟩,
  ⟨598, 599, 1, [([(19, 1), (31, 1)], 593), ([(11, 1), (37, 1)], 569), ([(13, 1), (29, 1)], 569)], [], []⟩,
  ⟨600, 601, 1, [([(19, 1), (31, 1)], 593), ([(11, 1), (37, 1)], 571), ([(13, 1), (29, 1)], 571)], [], []⟩,
  ⟨606, 607, 1, [([(19, 1), (31, 1)], 593), ([(11, 1), (37, 1)], 577), ([(13, 1), (29, 1)], 577)], [], []⟩,
  ⟨612, 613, 1, [([(19, 1), (31, 1)], 593), ([(11, 1), (37, 1)], 587), ([(13, 1), (29, 1)], 587)], [], []⟩,
  ⟨616, 617, 1, [([(19, 1), (31, 1)], 593), ([(11, 1), (37, 1)], 599), ([(13, 1), (29, 1)], 593)], [], []⟩,
  ⟨618, 619, 1, [([(19, 1), (31, 1)], 599), ([(11, 1), (37, 1)], 601), ([(13, 1), (29, 1)], 599)], [], []⟩,
  ⟨624, 5, 4, [([(11, 1), (29, 1)], 601)], [], []⟩,
  ⟨630, 631, 1, [([(19, 1), (31, 1)], 601), ([(13, 1), (37, 1)], 607), ([(11, 1), (29, 1)], 601)], [], []⟩,
  ⟨640, 641, 1, [([(19, 1), (31, 1)], 607), ([(17, 1), (37, 1)], 631), ([(11, 1), (29, 1)], 607)], [], []⟩,
  ⟨642, 643, 1, [([(19, 1), (31, 1)], 613), ([(17, 1), (37, 1)], 631), ([(11, 1), (29, 1)], 613)], [], []⟩,
  ⟨646, 647, 1, [([(19, 1), (31, 1)], 617), ([(13, 1), (37, 1)], 619), ([(11, 1), (29, 1)], 617)], [], []⟩,
  ⟨652, 653, 1, [([(17, 1), (37, 1)], 631), ([(13, 1), (41, 1)], 619), ([(11, 1), (29, 1)], 619)], [], []⟩,
  ⟨658, 659, 1, [([(17, 1), (37, 1)], 631), ([(13, 1), (41, 1)], 641), ([(11, 1), (29, 1)], 631)], [], []⟩,
  ⟨660, 661, 1, [([(17, 1), (37, 1)], 641), ([(13, 1), (41, 1)], 643), ([(11, 1), (29, 1)], 641)], [], []⟩,
  ⟨672, 673, 1, [([(19, 1), (31, 1)], 643), ([(13, 1), (37, 1)], 647), ([(11, 1), (29, 1)], 643)], [], []⟩,
  ⟨676, 677, 1, [([(23, 1), (29, 1)], 673), ([(17, 1), (31, 1)], 647), ([(11, 1), (31, 1)], 647)], [], []⟩,
  ⟨682, 683, 1, [([(23, 1), (29, 1)], 673), ([(17, 1), (31, 1)], 653), ([(11, 1), (31, 1)], 653)], [], []⟩,
  ⟨690, 691, 1, [([(23, 1), (29, 1)], 673), ([(17, 1), (31, 1)], 659), ([(11, 1), (31, 1)], 659)], [], []⟩,
  ⟨700, 701, 1, [([(23, 1), (29, 1)], 673), ([(17, 1), (31, 1)], 661), ([(11, 1), (31, 1)], 661)], [], []⟩,
  ⟨708, 709, 1, [([(23, 1), (29, 1)], 673), ([(17, 1), (31, 1)], 677), ([(11, 1), (31, 1)], 673)], [], []⟩,
  ⟨718, 719, 1, [([(23, 1), (29, 1)], 677), ([(17, 1), (37, 1)], 683), ([(11, 1), (31, 1)], 677)], [], []⟩,
  ⟨726, 727, 1, [([(23, 1), (31, 1)], 719), ([(17, 1), (37, 1)], 683), ([(11, 1), (29, 1)], 683)], [], []⟩,
  ⟨728, 3, 6, [([(11, 1), (29, 1)], 691)], [], []⟩,
  ⟨732, 733, 1, [([(23, 1), (31, 1)], 719), ([(17, 1), (37, 1)], 691), ([(11, 1), (29, 1)], 691)], [], []⟩,
  ⟨738, 739, 1, [([(23, 1), (31, 1)], 719), ([(17, 1), (37, 1)], 701), ([(11, 1), (29, 1)], 701)], [], []⟩,
  ⟨742, 743, 1, [([(23, 1), (31, 1)], 719), ([(17, 1), (37, 1)], 709), ([(11, 1), (29, 1)], 709)], [], []⟩,
  ⟨750, 751, 1, [([(23, 1), (31, 1)], 719), ([(17, 1), (37, 1)], 727), ([(11, 1), (29, 1)], 719)], [], []⟩,
  ⟨756, 757, 1, [([(23, 1), (31, 1)], 727), ([(17, 1), (37, 1)], 733), ([(11, 1), (29, 1)], 727)], [], []⟩,
  ⟨760, 761, 1, [([(23, 1), (31, 1)], 733), ([(17, 1), (37, 1)], 739), ([(11, 1), (29, 1)], 733)], [], []⟩,
  ⟨768, 769, 1, [([(23, 1), (31, 1)], 739), ([(17, 1), (37, 1)], 743), ([(11, 1), (29, 1)], 739)], [], []⟩,
  ⟨772, 773, 1, [([(23, 1), (31, 1)], 743), ([(17, 1), (37, 1)], 751), ([(11, 1), (29, 1)], 743)], [], []⟩,
  ⟨786, 787, 1, [([(23, 1), (31, 1)], 751), ([(19, 1), (37, 1)], 757), ([(11, 1), (29, 1)], 751)], [], []⟩,
  ⟨796, 797, 1, [([(23, 1), (31, 1)], 757), ([(19, 1), (37, 1)], 761), ([(11, 1), (29, 1)], 757)], [], []⟩,
  ⟨808, 809, 1, [([(19, 1), (41, 1)], 787), ([(23, 1), (29, 1)], 761), ([(11, 1), (31, 1)], 761)], [], []⟩,
  ⟨810, 811, 1, [([(19, 1), (41, 1)], 787), ([(23, 1), (29, 1)], 769), ([(11, 1), (31, 1)], 769)], [], []⟩,
  ⟨820, 821, 1, [([(23, 1), (31, 1)], 773), ([(19, 1), (37, 1)], 787), ([(11, 1), (29, 1)], 773)], [], []⟩,
  ⟨822, 823, 1, [([(23, 1), (31, 1)], 787), ([(19, 1), (37, 1)], 797), ([(11, 1), (29, 1)], 787)], [], []⟩,
  ⟨826, 827, 1, [([(23, 1), (31, 1)], 797), ([(19, 1), (37, 1)], 809), ([(11, 1), (29, 1)], 797)], [], []⟩,
  ⟨828, 829, 1, [([(19, 1), (43, 1)], 821), ([(23, 1), (29, 1)], 809), ([(11, 1), (31, 1)], 809)], [], []⟩,
  ⟨838, 839, 1, [([(19, 1), (43, 1)], 821), ([(23, 1), (29, 1)], 811), ([(11, 1), (31, 1)], 811)], [], []⟩,
  ⟨840, 29, 2, [([(17, 1), (29, 1)], 821), ([(11, 1), (29, 1)], 821)], [], []⟩,
  ⟨852, 853, 1, [([(19, 1), (43, 1)], 821), ([(23, 1), (31, 1)], 823), ([(11, 1), (37, 1)], 821)], [], []⟩,
  ⟨856, 857, 1, [([(23, 1), (37, 1)], 853), ([(19, 1), (41, 1)], 823), ([(11, 1), (31, 1)], 823)], [], []⟩,
  ⟨858, 859, 1, [([(23, 1), (37, 1)], 853), ([(19, 1), (41, 1)], 827), ([(11, 1), (31, 1)], 827)], [], []⟩,
  ⟨862, 863, 1, [([(23, 1), (37, 1)], 853), ([(19, 1), (41, 1)], 829), ([(11, 1), (31, 1)], 829)], [], []⟩,
  ⟨876, 877, 1, [([(23, 1), (37, 1)], 853), ([(13, 1), (41, 1)], 839), ([(11, 1), (31, 1)], 839)], [], []⟩,
  ⟨880, 881, 1, [([(23, 1), (37, 1)], 853), ([(13, 1), (41, 1)], 857), ([(11, 1), (31, 1)], 853)], [], []⟩,
  ⟨882, 883, 1, [([(23, 1), (37, 1)], 857), ([(13, 1), (41, 1)], 859), ([(11, 1), (31, 1)], 857)], [], []⟩,
  ⟨886, 887, 1, [([(23, 1), (37, 1)], 859), ([(13, 1), (41, 1)], 863), ([(11, 1), (31, 1)], 859)], [], []⟩,
  ⟨906, 907, 1, [([(23, 1), (37, 1)], 863), ([(17, 1), (41, 1)], 877), ([(11, 1), (31, 1)], 863)], [], []⟩,
  ⟨910, 911, 1, [([(29, 1), (31, 1)], 907), ([(17, 1), (37, 1)], 877), ([(11, 1), (37, 1)], 877)], [], []⟩,
  ⟨918, 919, 1, [([(29, 1), (31, 1)], 907), ([(17, 1), (37, 1)], 881), ([(11, 1), (37, 1)], 881)], [], []⟩,
  ⟨928, 929, 1, [([(29, 1), (31, 1)], 907), ([(17, 1), (37, 1)], 883), ([(11, 1), (37, 1)], 883)], [], []⟩,
  ⟨936, 937, 1, [([(29, 1), (31, 1)], 907), ([(17, 1), (37, 1)], 887), ([(11, 1), (37, 1)], 887)], [], []⟩,
  ⟨940, 941, 1, [([(29, 1), (31, 1)], 907), ([(17, 1), (37, 1)], 911), ([(11, 1), (37, 1)], 907)], [], []⟩,
  ⟨946, 947, 1, [([(29, 1), (31, 1)], 911), ([(17, 1), (37, 1)], 919), ([(11, 1), (37, 1)], 911)], [], []⟩,
  ⟨952, 953, 1, [([(29, 1), (31, 1)], 919), ([(17, 1), (37, 1)], 929), ([(11, 1), (37, 1)], 919)], [], []⟩,
  ⟨960, 31, 2, [([(17, 1), (31, 1)], 929), ([(11, 1), (31, 1)], 929)], [], []⟩,
  ⟨966, 967, 1, [([(23, 1), (41, 1)], 947), ([(17, 1), (43, 1)], 929), ([(11, 1), (37, 1)], 929)], [], []⟩,
  ⟨970, 971, 1, [([(23, 1), (41, 1)], 947), ([(17, 1), (43, 1)], 937), ([(11, 1), (37, 1)], 937)], [], []⟩,
  ⟨976, 977, 1, [([(23, 1), (41, 1)], 947), ([(17, 1), (43, 1)], 941), ([(11, 1), (37, 1)], 941)], [], []⟩,
  ⟨982, 983, 1, [([(23, 1), (41, 1)], 947), ([(17, 1), (43, 1)], 953), ([(11, 1), (37, 1)], 947)], [], []⟩,
  ⟨990, 991, 1, [([(23, 1), (41, 1)], 953), ([(17, 1), (47, 1)], 967), ([(11, 1), (37, 1)], 953)], [], []⟩,
  ⟨996, 997, 1, [([(23, 1), (43, 1)], 991), ([(17, 1), (47, 1)], 967), ([(11, 1), (37, 1)], 967)], [], []⟩,
  ⟨1008, 1009, 1, [([(23, 1), (43, 1)], 991), ([(17, 1), (47, 1)], 971), ([(11, 1), (37, 1)], 971)], [], []⟩,
  ⟨1012, 1013, 1, [([(23, 1), (43, 1)], 991), ([(17, 1), (47, 1)], 977), ([(11, 1), (37, 1)], 977)], [], []⟩,
  ⟨1018, 1019, 1, [([(23, 1), (43, 1)], 991), ([(17, 1), (47, 1)], 983), ([(11, 1), (37, 1)], 983)], [], []⟩,
  ⟨1020, 1021, 1, [([(23, 1), (43, 1)], 991), ([(17, 1), (47, 1)], 997), ([(11, 1), (37, 1)], 991)], [], []⟩
]

private def findEntry (j : ℕ) : Option Entry :=
  certEntries.find? (fun e => e.j == j)

-- Check all 1020 values of j in [1, 1020] are either a valid prime power in certEntries or splitCoprime
private def checkAllJ : Bool :=
  (List.range 1021).all fun j =>
    if j == 0 then true
    else match findEntry j with
    | some en =>
        decide (en.j = j) && decide (en.p ≤ 1021) && isPrimeB en.p &&
        decide (1 ≤ en.e) && decide (en.p ^ en.e = j + 1)
    | none =>
        let ab := splitCoprime (j + 1)
        decide (1 < ab.1 ∧ 1 < ab.2 ∧ Nat.gcd ab.1 ab.2 = 1 ∧ ab.1 * ab.2 = j + 1)

private theorem checkAllJ_ok : checkAllJ = true := by decide +kernel

-- Check lcmFast agrees with Nat.lcmUpto for all k <= 66
private def checkLcmFast66 : Bool :=
  (List.range 66).all fun k =>
    if k == 0 then true
    else
      let f := jumpStepFactor (k + 1)
      if f == 1 then
        let ab := splitCoprime (k + 1)
        decide (1 < ab.1 ∧ 1 < ab.2 ∧ Nat.gcd ab.1 ab.2 = 1 ∧ ab.1 * ab.2 = k + 1)
      else
        decide (f ≤ 1021) && isPrimeB f &&
        (List.range 7).any (fun e => decide (1 ≤ e ∧ f ^ e = k + 1))

private theorem checkLcmFast66_ok : checkLcmFast66 = true := by decide +kernel

private theorem lcmFast_eq (k : ℕ) (hk : k ≤ 66) : Nat.lcmUpto k = lcmFast k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; rfl
    · have hk66 : k < 66 := by omega
      have hchk := List.all_eq_true.mp checkLcmFast66_ok k (List.mem_range.mpr hk66)
      have hne0 : (k == 0) = false := beq_false_of_ne hk0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hchk
      rw [lcmFast, ← ih (by omega)]
      split_ifs at hchk with hf1
      · simp only [beq_iff_eq] at hf1
        rw [hf1, mul_one]
        simp only [decide_eq_true_eq] at hchk
        exact lcmUpto_eq_of_coprime_mul hchk.1 hchk.2.1 (Nat.coprime_iff_gcd_eq_one.mpr hchk.2.2.1) hchk.2.2.2
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hchk
        rcases hchk with ⟨⟨hfle, hfpB⟩, ⟨e, _, he1, hpe⟩⟩
        exact lcmUpto_succ_eq_mul_of_primePow (isPrimeB_sound hfle hfpB) he1 hpe

-- Check every entry in certEntries covers all 1 <= s <= min(j, p-1)
private def checkPointList (j : ℕ) (pts : List (ℕ × Wit)) : Bool :=
  pts.all (fun sw => decide (0 < sw.1 ∧ sw.1 ≤ 1021) && checkWit j sw.1 sw.2)

private def checkMultsCovered (bound : ℕ) (pts : List (ℕ × Wit)) (ls : List ℕ) (m : ℕ) : Bool :=
  if m == 0 then false
  else (List.range (bound / m + 1)).all fun k =>
    if k == 0 then true
    else
      let s := k * m
      if s ≤ bound then
        pts.any (fun sw => sw.1 == s) || ls.contains s
      else true

private def checkEntry (en : Entry) : Bool :=
  let bound := min en.j (en.p - 1)
  en.trades.all (fun t => checkUniformTrade en.j t) &&
  checkPointList en.j en.points &&
  en.listedS.all (fun s => decide (en.j ≤ 66) && myListed.contains (lcmFast en.j * s)) &&
  (hittingProducts (en.trades.map tradePrimes) bound).all (checkMultsCovered bound en.points en.listedS)

set_option maxHeartbeats 2000000 in
private theorem checkEntries_ok : certEntries.all checkEntry = true := by decide +kernel

private theorem checkMultsCovered_sound {bound m s : ℕ} (pts : List (ℕ × Wit)) (ls : List ℕ)
    (hs0 : 0 < s) (hsb : s ≤ bound) (hms : m ∣ s)
    (hcov : checkMultsCovered bound pts ls m = true) :
    (∃ w, (s, w) ∈ pts) ∨ s ∈ ls := by
  unfold checkMultsCovered at hcov
  by_cases hm0 : m = 0
  · subst hm0; simp at hcov
  · have hm0f : (m == 0) = false := beq_false_of_ne hm0
    simp only [hm0f, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hcov
    rcases hms with ⟨k, rfl⟩
    have hk0 : k ≠ 0 := by intro h; subst h; simp at hs0
    have hk_le : k ≤ bound / m := by
      rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm0)]
      simpa [mul_comm] using hsb
    have hstep := hcov k (List.mem_range.mpr (Nat.lt_succ_of_le hk_le))
    have hk0f : (k == 0) = false := beq_false_of_ne hk0
    simp only [hk0f, Bool.false_eq_true, ↓reduceIte] at hstep
    have hmul : k * m ≤ bound := by simpa [mul_comm] using hsb
    simp only [hmul, ↓reduceIte, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hstep
    rcases hstep with ⟨⟨s', w⟩, hmem, hss⟩ | hls
    · left
      have heq : s' = m * k := by dsimp only at hss; rw [hss, mul_comm]
      subst heq
      exact ⟨w, hmem⟩
    · right
      rw [mul_comm]
      exact List.contains_iff_mem.mp hls

private theorem solution_aux : H1 := by
  intro j s hj hs hsj n hnext hnot
  have hj1 : 1 ≤ j := by omega
  have hjle : j ≤ 1021 := by omega
  have hsle : s ≤ 1021 := by omega
  have hchkJ := List.all_eq_true.mp checkAllJ_ok j (List.mem_range.mpr hj)
  have hj0f : (j == 0) = false := beq_false_of_ne (by omega)
  simp only [hj0f, Bool.false_eq_true, ↓reduceIte] at hchkJ
  cases hfind : findEntry j with
  | none =>
    rw [hfind] at hchkJ
    simp only [decide_eq_true_eq] at hchkJ
    have heq := lcmUpto_eq_of_coprime_mul hchkJ.1 hchkJ.2.1
      (Nat.coprime_iff_gcd_eq_one.mpr hchkJ.2.2.1) hchkJ.2.2.2
    rw [heq] at hnext
    have hle : Nat.lcmUpto j ≤ Nat.lcmUpto j * s := Nat.le_mul_of_pos_right _ hs
    dsimp only [n] at hnext
    omega
  | some en =>
    rw [hfind] at hchkJ
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkJ
    rcases hchkJ with ⟨⟨⟨⟨henj, hple⟩, hpB⟩, he1⟩, hpe⟩
    have hp : en.p.Prime := isPrimeB_sound hple hpB
    have hdvd := lcmUpto_succ_dvd_mul hp.two_le he1 hpe
    have hlt_p : s < en.p := by
      have hle_mul : Nat.lcmUpto (j + 1) ≤ Nat.lcmUpto j * en.p :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos j) hp.pos) hdvd
      have hlt_mul : Nat.lcmUpto j * s < Nat.lcmUpto j * en.p := lt_of_lt_of_le hnext hle_mul
      exact (Nat.mul_lt_mul_left (Nat.lcmUpto_pos j)).mp hlt_mul
    have hsb : s ≤ min en.j (en.p - 1) := by omega
    have hen_mem : en ∈ certEntries := List.mem_of_find?_eq_some hfind
    have hce := List.all_eq_true.mp checkEntries_ok en hen_mem
    simp only [checkEntry, Bool.and_eq_true, List.all_eq_true] at hce
    rcases hce with ⟨⟨⟨htrades, hpts⟩, hls⟩, hhits⟩
    by_cases hall : ∀ t ∈ en.trades, ∃ pr ∈ tradePrimes t, pr ∣ s
    · have hall' : ∀ ps ∈ en.trades.map tradePrimes, ∃ pr ∈ ps, pr ∣ s := by
        intro ps hps
        rcases List.mem_map.mp hps with ⟨t, ht, rfl⟩
        exact hall t ht
      obtain ⟨m, hm_mem, hms⟩ := hittingProducts_sound (en.trades.map tradePrimes)
        (min en.j (en.p - 1)) s hs hsb hall'
      have hcov := hhits m hm_mem
      rcases checkMultsCovered_sound en.points en.listedS hs hsb hms hcov with ⟨w, hw_mem⟩ | hsl
      · have hpw := List.all_eq_true.mp hpts (s, w) hw_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpw
        rw [henj] at hpw
        exact checkWit_sound hj1 hjle hs hsle w hpw.2
      · exfalso
        have hsl_ok := hls s hsl
        simp only [decide_eq_true_eq] at hsl_ok
        have hmem_my : lcmFast en.j * s ∈ myListed := List.contains_iff_mem.mp hsl_ok.2
        have hn_eq : n = lcmFast en.j * s := by
          dsimp only [n]
          rw [henj, lcmFast_eq j (by omega)]
        rw [hn_eq] at hnot
        apply hnot
        revert hmem_my
        generalize lcmFast en.j * s = x
        revert x
        decide
    · push Not at hall
      rcases hall with ⟨t, ht_mem, hcop⟩
      have htu := htrades t ht_mem
      rw [henj] at htu
      exact checkUniformTrade_sound hj1 hjle hs hsle t htu hcop


end OMA

theorem OMA.solution : OMA.R_oeis_a095849_R1.H1 := OMA.solution_aux
