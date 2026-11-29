import OMAStatements.S_oeis_a001177
import Mathlib

open OMA.S_oeis_a001177

private def fibStep (n : ℕ) : Equiv.Perm (ZMod n × ZMod n) where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.2 - p.1, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma fibStep_iter_val (n : ℕ) [NeZero n] (x y : ℕ) (k : ℕ) :
    (fibStep n)^[k] ((x : ZMod n), (y : ZMod n)) =
      ((fibLike x y k : ZMod n), (fibLike x y (k + 1) : ZMod n)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext
    · rfl
    · simp [fibStep, fibLike, add_comm]

private lemma fibStep_iter_zero (n : ℕ) (c : ZMod n) (k : ℕ) :
    (fibStep n)^[k] (0, c) = (c * (Nat.fib k : ZMod n), c * (Nat.fib (k + 1) : ZMod n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext
    · rfl
    · simp only [fibStep, Equiv.coe_fn_mk, Nat.fib_add_two, Nat.cast_add]
      ring

private lemma exists_fib_dvd (d : ℕ) (hd : 1 ≤ d) : ∃ k : ℕ, 1 ≤ k ∧ d ∣ Nat.fib k := by
  haveI : NeZero d := ⟨by omega⟩
  have hfin : ∃ i j : ℕ, i < j ∧ (fibStep d)^[i] (0, (1 : ZMod d)) = (fibStep d)^[j] (0, (1 : ZMod d)) := by
    by_contra h
    push_neg at h
    have hinj : Function.Injective (fun k : ℕ => (fibStep d)^[k] (0, (1 : ZMod d))) := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact (h i j hlt hij).elim
      · rfl
      · exact (h j i hgt hij.symm).elim
    haveI : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  obtain ⟨i, j, hij, heq⟩ := hfin
  have hdiff : (fibStep d)^[j - i] (0, (1 : ZMod d)) = (0, (1 : ZMod d)) := by
    have h1 : (fibStep d)^[i] ((fibStep d)^[j - i] (0, (1 : ZMod d))) = (fibStep d)^[i] (0, (1 : ZMod d)) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le, heq]
    exact (fibStep d).injective.iterate i h1
  have hfst := congrArg Prod.fst hdiff
  rw [fibStep_iter_zero, one_mul] at hfst
  exact ⟨j - i, by omega, (ZMod.natCast_eq_zero_iff _ _).mp hfst⟩

private lemma entryPoint_pos (d : ℕ) (hd : 1 ≤ d) : 1 ≤ entryPoint d := by
  unfold entryPoint
  rw [dif_pos (exists_fib_dvd d hd)]
  exact (Nat.find_spec (exists_fib_dvd d hd)).1

private lemma entryPoint_dvd (d : ℕ) (hd : 1 ≤ d) : d ∣ Nat.fib (entryPoint d) := by
  unfold entryPoint
  rw [dif_pos (exists_fib_dvd d hd)]
  exact (Nat.find_spec (exists_fib_dvd d hd)).2

private lemma entryPoint_min (d : ℕ) (hd : 1 ≤ d) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < entryPoint d) :
    ¬ d ∣ Nat.fib k := by
  unfold entryPoint at hk2
  rw [dif_pos (exists_fib_dvd d hd)] at hk2
  intro hdvd
  exact Nat.find_min (exists_fib_dvd d hd) hk2 ⟨hk1, hdvd⟩

private lemma mul_zmod_eq_zero_iff (n : ℕ) [NeZero n] (c : ZMod n) (m : ℕ) :
    c * (m : ZMod n) = 0 ↔ (n / Nat.gcd c.val n) ∣ m := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hg : 0 < Nat.gcd c.val n := Nat.gcd_pos_of_pos_right _ hn
  have h1 : c * (m : ZMod n) = ((c.val * m : ℕ) : ZMod n) := by simp
  rw [h1, ZMod.natCast_eq_zero_iff]
  have hdn : n = Nat.gcd c.val n * (n / Nat.gcd c.val n) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hdc : c.val = Nat.gcd c.val n * (c.val / Nat.gcd c.val n) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hcop : Nat.Coprime (n / Nat.gcd c.val n) (c.val / Nat.gcd c.val n) :=
    (Nat.coprime_div_gcd_div_gcd hg).symm
  constructor
  · intro hdvd
    have h2 : Nat.gcd c.val n * (n / Nat.gcd c.val n) ∣
        Nat.gcd c.val n * ((c.val / Nat.gcd c.val n) * m) := by
      rwa [← mul_assoc, ← hdn, ← hdc]
    exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg h2)
  · intro hdvd
    have h2 : Nat.gcd c.val n * (n / Nat.gcd c.val n) ∣
        Nat.gcd c.val n * ((c.val / Nat.gcd c.val n) * m) :=
      Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right hdvd _)
    rwa [← mul_assoc, ← hdn, ← hdc] at h2

theorem OMA.solution : type_of% @OMA.S_oeis_a001177.main := by
  classical
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  let ord (c : ZMod n) : ℕ := n / Nat.gcd c.val n
  have hord_pos (c : ZMod n) : 1 ≤ ord c :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ (by omega))
  -- Finite order of fibStep n
  have hfin_ord : ∃ M : ℕ, 1 ≤ M ∧ ∀ p, (fibStep n)^[M] p = p := by
    refine ⟨orderOf (fibStep n), Nat.one_le_iff_ne_zero.mpr (orderOf_pos _).ne', fun p => ?_⟩
    have h1 := Equiv.Perm.coe_pow (fibStep n) (orderOf (fibStep n))
    rw [pow_orderOf_eq_one] at h1
    exact (congrFun h1 p).symm
  obtain ⟨M, hM1, hM⟩ := hfin_ord
  have hM_mul (k : ℕ) (p : ZMod n × ZMod n) : (fibStep n)^[k * M] p = p := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hM, ih]
  -- Bijection between Σ c : ZMod n, Finset.range (entryPoint (ord c)) and the good pairs
  let S : Finset (Σ c : ZMod n, ℕ) := Finset.univ.sigma fun c => Finset.range (entryPoint (ord c))
  have hcard : a n = S.card := by
    unfold a
    symm
    refine Finset.card_bij
      (fun x _ => (((fibStep n)^[x.2] (0, x.1)).1.val, ((fibStep n)^[x.2] (0, x.1)).2.val))
      ?_ ?_ ?_
    · rintro ⟨c, k⟩ hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
        Finset.mem_range.mpr (ZMod.val_lt _)⟩, ?_⟩
      refine ⟨(k + 1) * M - k, ?_⟩
      have hle : k ≤ (k + 1) * M := by nlinarith
      have hst : (fibStep n)^[(k + 1) * M - k] ((fibStep n)^[k] (0, c)) = (0, c) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hM_mul]
      have hcast : (((fibStep n)^[k] (0, c)).1.val, ((fibStep n)^[k] (0, c)).2.val) =
          (((fibStep n)^[k] (0, c)).1.val, ((fibStep n)^[k] (0, c)).2.val) := rfl
      have h1 := fibStep_iter_val n ((fibStep n)^[k] (0, c)).1.val ((fibStep n)^[k] (0, c)).2.val ((k + 1) * M - k)
      simp only [ZMod.natCast_zmod_val, Prod.mk.eta] at h1
      rw [hst] at h1
      exact (ZMod.natCast_eq_zero_iff _ _).mp (congrArg Prod.fst h1).symm
    · rintro ⟨c1, k1⟩ hx1 ⟨c2, k2⟩ hx2 heq
      have hk1 : k1 < entryPoint (ord c1) := Finset.mem_range.mp (Finset.mem_sigma.mp hx1).2
      have hk2 : k2 < entryPoint (ord c2) := Finset.mem_range.mp (Finset.mem_sigma.mp hx2).2
      have hpeq : (fibStep n)^[k1] (0, c1) = (fibStep n)^[k2] (0, c2) := by
        ext
        · exact ZMod.val_injective n (congrArg Prod.fst heq)
        · exact ZMod.val_injective n (congrArg Prod.snd heq)
      have hsame : k1 = k2 := by
        rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
        · exfalso
          have h1 : (fibStep n)^[k1] ((fibStep n)^[k2 - k1] (0, c2)) = (fibStep n)^[k1] (0, c1) := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, hpeq]
          have h2 := (fibStep n).injective.iterate k1 h1
          have hfst := congrArg Prod.fst h2
          rw [fibStep_iter_zero] at hfst
          have hdvd := (mul_zmod_eq_zero_iff n c2 _).mp hfst
          exact entryPoint_min (ord c2) (hord_pos c2) (by omega) (by omega) hdvd
        · rfl
        · exfalso
          have h1 : (fibStep n)^[k2] ((fibStep n)^[k1 - k2] (0, c1)) = (fibStep n)^[k2] (0, c2) := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, hpeq]
          have h2 := (fibStep n).injective.iterate k2 h1
          have hfst := congrArg Prod.fst h2
          rw [fibStep_iter_zero] at hfst
          have hdvd := (mul_zmod_eq_zero_iff n c1 _).mp hfst
          exact entryPoint_min (ord c1) (hord_pos c1) (by omega) (by omega) hdvd
      subst hsame
      have h2 := (fibStep n).injective.iterate k1 hpeq
      have hc : c1 = c2 := congrArg Prod.snd h2
      subst hc; rfl
    · rintro ⟨x, y⟩ hp
      obtain ⟨hxy, ⟨m, hm⟩⟩ := Finset.mem_filter.mp hp
      obtain ⟨hxlt, hylt⟩ := Finset.mem_product.mp hxy
      have hxlt' : x < n := Finset.mem_range.mp hxlt
      have hylt' : y < n := Finset.mem_range.mp hylt
      have hex : ∃ k : ℕ, ∃ c : ZMod n, (fibStep n)^[k] (0, c) = ((x : ZMod n), (y : ZMod n)) := by
        let q := (fibStep n)^[m] ((x : ZMod n), (y : ZMod n))
        have hq1 : q.1 = 0 := by
          dsimp [q]; rw [fibStep_iter_val]
          exact (ZMod.natCast_eq_zero_iff _ _).mpr hm
        refine ⟨(m + 1) * M - m, q.2, ?_⟩
        have hle : m ≤ (m + 1) * M := by nlinarith
        have hqeq : (0, q.2) = q := Prod.ext hq1.symm rfl
        rw [hqeq]
        dsimp [q]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hM_mul]
      let k0 := Nat.find hex
      obtain ⟨c0, hc0⟩ := Nat.find_spec hex
      have hk0_lt : k0 < entryPoint (ord c0) := by
        by_contra hge
        push_neg at hge
        let e := entryPoint (ord c0)
        have he1 : 1 ≤ e := entryPoint_pos (ord c0) (hord_pos c0)
        have hedvd : ord c0 ∣ Nat.fib e := entryPoint_dvd (ord c0) (hord_pos c0)
        have hzero : ((fibStep n)^[e] (0, c0)).1 = 0 := by
          rw [fibStep_iter_zero]
          exact (mul_zmod_eq_zero_iff n c0 _).mpr hedvd
        have hsmaller : ∃ c : ZMod n, (fibStep n)^[k0 - e] (0, c) = ((x : ZMod n), (y : ZMod n)) := by
          refine ⟨((fibStep n)^[e] (0, c0)).2, ?_⟩
          have hpair : (0, ((fibStep n)^[e] (0, c0)).2) = (fibStep n)^[e] (0, c0) := Prod.ext hzero.symm rfl
          rw [hpair, ← Function.iterate_add_apply, Nat.sub_add_cancel hge, hc0]
        exact Nat.find_min hex (by omega : k0 - e < k0) hsmaller
      refine ⟨⟨c0, k0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hk0_lt⟩, ?_⟩
      rw [hc0]
      exact Prod.ext (ZMod.val_natCast_of_lt hxlt') (ZMod.val_natCast_of_lt hylt')
  -- Evaluate S.card by grouping c : ZMod n by ord c ∈ n.divisors
  rw [hcard, Finset.card_sigma]
  simp only [Finset.card_range]
  have hgroup : ∑ c : ZMod n, entryPoint (ord c) =
      ∑ d ∈ n.divisors, ∑ c ∈ Finset.univ.filter (fun c : ZMod n => ord c = d), entryPoint (ord c) :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := n.divisors) (g := ord)
      (fun c _ => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), by omega⟩)
      (fun c => entryPoint (ord c))).symm
  rw [hgroup]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hconst : ∑ c ∈ Finset.univ.filter (fun c : ZMod n => ord c = d), entryPoint (ord c) =
      (Finset.univ.filter (fun c : ZMod n => ord c = d)).card * entryPoint d := by
    have : ∑ c ∈ Finset.univ.filter (fun c : ZMod n => ord c = d), entryPoint (ord c) =
        ∑ _c ∈ Finset.univ.filter (fun c : ZMod n => ord c = d), entryPoint d :=
      Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
    rw [this, Finset.sum_const, smul_eq_mul]
  rw [hconst]
  congr 1
  -- Show |{c : ZMod n | n / gcd c.val n = d}| = Nat.totient d
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun c _ => c.val / (n / d)) ?_ ?_ ?_
  · intro c hc
    have hord : n / Nat.gcd c.val n = d := (Finset.mem_filter.mp hc).2
    have hgcd : Nat.gcd c.val n = n / d := by
      have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right c.val n)
      have h2 := Nat.mul_div_cancel' hdvd
      rw [hord] at h1
      have : Nat.gcd c.val n * d = (n / d) * d := by rw [h1, mul_comm, h2]
      exact Nat.eq_of_mul_eq_mul_right hdpos this
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have hlt : c.val < n := ZMod.val_lt c
      have hnd : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
      rw [Nat.div_lt_iff_lt_mul hnd, Nat.mul_div_cancel' hdvd]
      exact hlt
    · have hcop := Nat.coprime_div_gcd_div_gcd (m := c.val) (n := n) (Nat.gcd_pos_of_pos_right c.val (by omega))
      rw [hord, hgcd] at hcop
      exact hcop.symm
  · intro c1 hc1 c2 hc2 heq
    have h1 : Nat.gcd c1.val n = n / d := by
      have ho : n / Nat.gcd c1.val n = d := (Finset.mem_filter.mp hc1).2
      have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_right c1.val n)
      rw [ho] at hmul
      have hmul2 := Nat.mul_div_cancel' hdvd
      exact Nat.eq_of_mul_eq_mul_right hdpos (by rw [hmul, mul_comm, hmul2])
    have h2 : Nat.gcd c2.val n = n / d := by
      have ho : n / Nat.gcd c2.val n = d := (Finset.mem_filter.mp hc2).2
      have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_right c2.val n)
      rw [ho] at hmul
      have hmul2 := Nat.mul_div_cancel' hdvd
      exact Nat.eq_of_mul_eq_mul_right hdpos (by rw [hmul, mul_comm, hmul2])
    have hd1 : (n / d) ∣ c1.val := h1 ▸ Nat.gcd_dvd_left _ _
    have hd2 : (n / d) ∣ c2.val := h2 ▸ Nat.gcd_dvd_left _ _
    apply ZMod.val_injective n
    rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
  · intro r hr
    obtain ⟨hrlt, hcop⟩ := Finset.mem_filter.mp hr
    have hrlt' : r < d := Finset.mem_range.mp hrlt
    have hnd : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
    have hmul_lt : (n / d) * r < n := by
      calc (n / d) * r < (n / d) * d := Nat.mul_lt_mul_of_pos_left hrlt' hnd
        _ = n := Nat.div_mul_cancel hdvd
    refine ⟨((n / d * r : ℕ) : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp [ord]
      rw [ZMod.val_natCast_of_lt hmul_lt]
      have hgcd : Nat.gcd (n / d * r) n = n / d := by
        have hn_eq : n = n / d * d := (Nat.div_mul_cancel hdvd).symm
        conv_lhs => arg 2; rw [hn_eq]
        rw [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
      rw [hgcd, Nat.div_div_self hdvd (by omega)]
    · rw [ZMod.val_natCast_of_lt hmul_lt, Nat.mul_div_cancel_left _ hnd]
