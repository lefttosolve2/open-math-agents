import OMAStatements.S_mo_466442

namespace OMA.P_mo_466442

open OMA.S_mo_466442

/-! ### Part 1: Universal multiplicity obstruction -/

private lemma prime_ne_unit_mul_pow {R : Type} [CommRing R] [IsDomain R]
    (pi u t : R) (m : Nat) (hpi : Prime pi) (hu : IsUnit u) (hm : 2 <= m) :
    pi ≠ u * t ^ m := by
  intro heq
  have hdvd_pow : pi ∣ t ^ m := by
    obtain ⟨u_inv, hu_inv⟩ := hu.exists_left_inv
    refine ⟨u_inv, ?_⟩
    calc
      t ^ m = 1 * t ^ m := (one_mul _).symm
      _ = (u_inv * u) * t ^ m := by rw [hu_inv]
      _ = (u * t ^ m) * u_inv := by ring
      _ = pi * u_inv := by rw [← heq]
  have hdvd_t : pi ∣ t := hpi.dvd_of_dvd_pow hdvd_pow
  obtain ⟨c, rfl⟩ := hdvd_t
  have hpi2 : pi ^ 2 ∣ pi := by
    refine ⟨u * pi ^ (m - 2) * c ^ m, ?_⟩
    calc
      pi = u * (pi * c) ^ m := heq
      _ = u * (pi ^ m * c ^ m) := by rw [mul_pow]
      _ = u * (pi ^ (2 + (m - 2)) * c ^ m) := by
          have : 2 + (m - 2) = m := by omega
          rw [this]
      _ = u * (pi ^ 2 * pi ^ (m - 2) * c ^ m) := by rw [pow_add]
      _ = pi ^ 2 * (u * pi ^ (m - 2) * c ^ m) := by ring
  obtain ⟨d, hd⟩ := hpi2
  have h1 : pi * (pi * d) = pi * 1 := by
    calc
      pi * (pi * d) = pi ^ 2 * d := by ring
      _ = pi := hd.symm
      _ = pi * 1 := (mul_one pi).symm
  have hunit : pi * d = 1 := mul_left_cancel₀ hpi.ne_zero h1
  exact hpi.not_isUnit (isUnit_iff_exists_inv.mpr ⟨d, hunit⟩)

/-! ### Part 2: Binomial / Frobenius lifting expansion in any CommRing -/

private lemma add_pow_first_order {S : Type} [CommRing S] (x y : S) :
    ∀ n : Nat, 1 <= n -> ∃ r : S, (x + y) ^ n = x ^ n + (n : S) * x ^ (n - 1) * y + y ^ 2 * r := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ m =>
      obtain ⟨r, hr⟩ := ih (by omega)
      refine ⟨r * x + ((m + 1 : Nat) : S) * x ^ m + r * y, ?_⟩
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at hr
      have hsub2 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsub2, pow_succ, hr]
      push_cast
      ring

private lemma frob_lift_cong {R : Type} [CommRing R] (q : Nat) (a a' : R)
    (hq : 2 <= q) (hdvd : (q : R) ∣ (a - a')) :
    (q : R) ^ 2 ∣ (a ^ q - a' ^ q) := by
  obtain ⟨c, hc⟩ := hdvd
  have ha : a = a' + (q : R) * c := by
    calc
      a = a' + (a - a') := by ring
      _ = a' + (q : R) * c := by rw [hc]
  obtain ⟨r, hr⟩ := add_pow_first_order a' ((q : R) * c) q (by omega)
  refine ⟨a' ^ (q - 1) * c + c ^ 2 * r, ?_⟩
  rw [ha, hr]
  ring

/-! ### Part 3: Exact m^2 regularity criterion for frobPullback q f -/

private lemma var_pow_sub_const_mem_sq {R : Type} [CommRing R] (q : Nat) (a b : R)
    (hq : 2 <= q) (i : Fin 2) :
    (MvPolynomial.X i) ^ q - MvPolynomial.C ((if i = 0 then a else b) ^ q) ∈
      (pointIdeal2 q a b) ^ 2 := by
  let c : R := if i = 0 then a else b
  let u : MvPolynomial (Fin 2) R := MvPolynomial.X i - MvPolynomial.C c
  have hu_mem : u ∈ pointIdeal2 q a b := by
    fin_cases i
    · exact Ideal.subset_span (by simp [u, c])
    · exact Ideal.subset_span (by simp [u, c])
  have hq_mem : MvPolynomial.C (q : R) ∈ pointIdeal2 q a b :=
    Ideal.subset_span (by simp)
  obtain ⟨r, hr⟩ := add_pow_first_order (MvPolynomial.C c) u q (by omega)
  have hX : MvPolynomial.X i = MvPolynomial.C c + u := by simp [u]
  have hsub :
      (MvPolynomial.X i) ^ q - MvPolynomial.C (c ^ q) =
        MvPolynomial.C (q : R) * u * (MvPolynomial.C c) ^ (q - 1) + u * u * r := by
    rw [hX, hr, map_pow]
    have hqC : (q : MvPolynomial (Fin 2) R) = MvPolynomial.C (q : R) := by
      rw [map_natCast]
    rw [hqC]
    ring
  rw [hsub, pow_two]
  have h1 : MvPolynomial.C (q : R) * u ∈ pointIdeal2 q a b * pointIdeal2 q a b :=
    Ideal.mul_mem_mul hq_mem hu_mem
  have h2 : u * u ∈ pointIdeal2 q a b * pointIdeal2 q a b :=
    Ideal.mul_mem_mul hu_mem hu_mem
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_right _ _ h2)

private lemma frobPullback_sub_eval_mem_sq {R : Type} [CommRing R] (q : Nat) (a b : R)
    (f : MvPolynomial (Fin 2) R) (hq : 2 <= q) :
    frobPullback q f - MvPolynomial.C (eval2 a b (frobPullback q f)) ∈
      (pointIdeal2 q a b) ^ 2 := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    have h1 : frobPullback q (MvPolynomial.C r) = MvPolynomial.C r := by
      unfold frobPullback
      exact MvPolynomial.eval₂_C _ _ r
    have h2 : eval2 a b (MvPolynomial.C r) = r := by
      unfold eval2
      exact MvPolynomial.eval_C r
    rw [h1, h2, sub_self]
    exact Ideal.zero_mem _
  | add p s ihp ihs =>
    have hfb : frobPullback q (p + s) = frobPullback q p + frobPullback q s := by
      unfold frobPullback
      exact MvPolynomial.eval₂_add _ _
    have hev : eval2 a b (frobPullback q p + frobPullback q s) =
        eval2 a b (frobPullback q p) + eval2 a b (frobPullback q s) := by
      unfold eval2
      exact map_add _ _ _
    rw [hfb, hev, map_add]
    have hrew :
        frobPullback q p + frobPullback q s -
          (MvPolynomial.C (eval2 a b (frobPullback q p)) +
            MvPolynomial.C (eval2 a b (frobPullback q s))) =
        (frobPullback q p - MvPolynomial.C (eval2 a b (frobPullback q p))) +
          (frobPullback q s - MvPolynomial.C (eval2 a b (frobPullback q s))) := by ring
    rw [hrew]
    exact Ideal.add_mem _ ihp ihs
  | mul_X p i ihp =>
    have hfb : frobPullback q (p * MvPolynomial.X i) =
        frobPullback q p * (MvPolynomial.X i) ^ q := by
      unfold frobPullback
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    have hev : eval2 a b (frobPullback q p * (MvPolynomial.X i) ^ q) =
        eval2 a b (frobPullback q p) * (if i = 0 then a else b) ^ q := by
      unfold eval2
      rw [map_mul, map_pow, MvPolynomial.eval_X]
    rw [hfb, hev, map_mul]
    have hrew :
        frobPullback q p * (MvPolynomial.X i) ^ q -
          MvPolynomial.C (eval2 a b (frobPullback q p)) *
            MvPolynomial.C ((if i = 0 then a else b) ^ q) =
        (frobPullback q p - MvPolynomial.C (eval2 a b (frobPullback q p))) *
            (MvPolynomial.X i) ^ q +
          MvPolynomial.C (eval2 a b (frobPullback q p)) *
            ((MvPolynomial.X i) ^ q - MvPolynomial.C ((if i = 0 then a else b) ^ q)) := by ring
    rw [hrew]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right _ _ ihp)
      (Ideal.mul_mem_left _ _ (var_pow_sub_const_mem_sq q a b hq i))

private lemma eval2_mem_pointIdeal2 {R : Type} [CommRing R] (q : Nat) (a b : R)
    {g : MvPolynomial (Fin 2) R} (hg : g ∈ pointIdeal2 q a b) :
    (q : R) ∣ eval2 a b g := by
  unfold pointIdeal2 at hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · have : eval2 a b (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C a) = 0 := by
        simp [eval2]
      rw [this]; exact dvd_zero _
    · have : eval2 a b (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C b) = 0 := by
        simp [eval2]
      rw [this]; exact dvd_zero _
    · have : eval2 a b (MvPolynomial.C (q : R)) = (q : R) := by
        simp [eval2]
      rw [this]
  · have h0 : eval2 a b 0 = 0 := by
      unfold eval2
      exact map_zero _
    rw [h0]
    exact dvd_zero _
  · intro x y _ _ ihx ihy
    have : eval2 a b (x + y) = eval2 a b x + eval2 a b y := by
      unfold eval2; exact map_add _ _ _
    rw [this]
    exact dvd_add ihx ihy
  · intro r x _ ihx
    have : eval2 a b (r * x) = eval2 a b r * eval2 a b x := by
      unfold eval2; exact map_mul _ _ _
    change (q : R) ∣ eval2 a b (r * x)
    rw [this]
    exact dvd_mul_of_dvd_right ihx _

private lemma eval2_mem_pointIdeal2_sq {R : Type} [CommRing R] (q : Nat) (a b : R)
    {g : MvPolynomial (Fin 2) R} (hg : g ∈ (pointIdeal2 q a b) ^ 2) :
    (q : R) ^ 2 ∣ eval2 a b g := by
  rw [pow_two] at hg
  refine Submodule.mul_induction_on hg ?_ ?_
  · intro x hx y hy
    have h1 : eval2 a b (x * y) = eval2 a b x * eval2 a b y := by
      unfold eval2; exact map_mul _ _ _
    rw [h1, pow_two]
    exact mul_dvd_mul (eval2_mem_pointIdeal2 q a b hx) (eval2_mem_pointIdeal2 q a b hy)
  · intro x y ihx ihy
    have h1 : eval2 a b (x + y) = eval2 a b x + eval2 a b y := by
      unfold eval2; exact map_add _ _ _
    rw [h1]
    exact dvd_add ihx ihy

private lemma frobPullback_mem_sq_iff {R : Type} [CommRing R] (q : Nat) (a b : R)
    (f : MvPolynomial (Fin 2) R) (hq : 2 <= q) :
    frobPullback q f ∈ (pointIdeal2 q a b) ^ 2 <->
      (q : R) ^ 2 ∣ eval2 a b (frobPullback q f) := by
  constructor
  · intro hmem
    exact eval2_mem_pointIdeal2_sq q a b hmem
  · intro hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hC : MvPolynomial.C (eval2 a b (frobPullback q f)) ∈ (pointIdeal2 q a b) ^ 2 := by
      rw [hc, map_mul, map_pow, pow_two, pow_two]
      have hq_mem : MvPolynomial.C (q : R) ∈ pointIdeal2 q a b :=
        Ideal.subset_span (by simp)
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hq_mem hq_mem)
    have hdiff := frobPullback_sub_eval_mem_sq q a b f hq
    have hadd := Ideal.add_mem _ hdiff hC
    simpa using hadd

/-! ### Part 4: Freshman's dream mod prime q and the three explicit lines -/

private lemma succ_mul_choose_eq_self :
    ∀ (n k : Nat), (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ m => simp [Nat.choose]
  | succ m ih =>
    intro k
    cases k with
    | zero =>
      simp [Nat.choose]; omega
    | succ j =>
      have h1 := ih (j + 1)
      have h2 := ih j
      rw [Nat.choose_succ_succ (m + 1) (j + 1), Nat.choose_succ_succ m j]
      have hmul :
          (m + 1 + 1) * (Nat.choose m j + Nat.choose m (j + 1)) =
            (m + 1) * Nat.choose m j + (m + 1) * Nat.choose m (j + 1) +
              (Nat.choose m j + Nat.choose m (j + 1)) := by ring
      rw [hmul, h1, h2]
      have hstep : Nat.choose m j + Nat.choose m (j + 1) = Nat.choose (m + 1) (j + 1) :=
        (Nat.choose_succ_succ m j).symm
      rw [hstep]
      ring

private lemma nat_prime_dvd_choose {q k : Nat} (hq : Prime q) (hk1 : 1 <= k) (hk2 : k < q) :
    q ∣ Nat.choose q k := by
  have hmul : k * Nat.choose q k = q * Nat.choose (q - 1) (k - 1) := by
    have hq' : q = (q - 1) + 1 := by omega
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hq', hk']
    conv_rhs => rw [hq']
    exact (succ_mul_choose_eq_self (q - 1) (k - 1)).symm
  have hdvd : q ∣ k * Nat.choose q k := ⟨Nat.choose (q - 1) (k - 1), hmul⟩
  rcases hq.dvd_or_dvd hdvd with hqk | hqc
  · obtain ⟨t, ht⟩ := hqk
    have ht0 : t = 0 := by
      by_contra hne
      have hge : q * 1 <= q * t := Nat.mul_le_mul_left q (Nat.pos_of_ne_zero hne)
      omega
    rw [ht0, Nat.mul_zero] at ht
    omega
  · exact hqc

private lemma prime_ge_three_odd {q : Nat} (hq : Prime q) (hq3 : 3 <= q) :
    q % 2 = 1 := by
  by_contra h
  have hunit_or := hq.irreducible.isUnit_or_isUnit (show q = 2 * (q / 2) by omega)
  rcases hunit_or with h2u | hqu
  · have : 2 = 1 := Nat.isUnit_iff.mp h2u
    omega
  · have : q / 2 = 1 := Nat.isUnit_iff.mp hqu
    omega

private lemma freshman_sub_dvd {R : Type} [CommRing R] {q : Nat}
    (hq3 : 3 <= q) (hq : Prime q) (a b : R) :
    (q : R) ∣ ((b - a) ^ q - (b ^ q - a ^ q)) := by
  have hodd : q % 2 = 1 := prime_ge_three_odd hq hq3
  have hneg : (-a) ^ q = -(a ^ q) := by
    have hq_eq : q = 2 * (q / 2) + 1 := by omega
    rw [hq_eq, pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ]
    ring
  have hexp : (b - a) ^ q =
      Finset.sum (Finset.range (q + 1))
        (fun k => b ^ k * (-a) ^ (q - k) * (Nat.choose q k : R)) := by
    rw [sub_eq_add_neg]
    exact add_pow b (-a) q
  rw [hexp, Finset.sum_range_succ]
  have hsplit :
      Finset.sum (Finset.range q)
        (fun k => b ^ k * (-a) ^ (q - k) * (Nat.choose q k : R)) =
      b ^ 0 * (-a) ^ (q - 0) * (Nat.choose q 0 : R) +
        Finset.sum (Finset.range (q - 1))
          (fun j => b ^ (j + 1) * (-a) ^ (q - (j + 1)) * (Nat.choose q (j + 1) : R)) := by
    have hq' : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hq']
    rw [Finset.sum_range_succ' _ (q - 1), add_comm, ← hq']
  rw [hsplit]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one, Nat.sub_self, hneg]
  have hcancel :
      -(a ^ q) +
        Finset.sum (Finset.range (q - 1))
          (fun j => b ^ (j + 1) * (-a) ^ (q - (j + 1)) * (Nat.choose q (j + 1) : R)) +
        b ^ q - (b ^ q - a ^ q) =
      Finset.sum (Finset.range (q - 1))
        (fun j => b ^ (j + 1) * (-a) ^ (q - (j + 1)) * (Nat.choose q (j + 1) : R)) := by ring
  rw [hcancel]
  refine Finset.dvd_sum (fun j hj => ?_)
  have hjlt : j < q - 1 := Finset.mem_range.mp hj
  have hchoose : q ∣ Nat.choose q (j + 1) := nat_prime_dvd_choose hq (by omega) (by omega)
  obtain ⟨c, hc⟩ := hchoose
  refine ⟨b ^ (j + 1) * (-a) ^ (q - (j + 1)) * (c : R), ?_⟩
  rw [hc, Nat.cast_mul]
  ring

private lemma eval2_lineZero {R : Type} [CommRing R] (q : Nat) (a b : R) :
    eval2 a b (frobPullback q (lineZero q)) = b ^ q - (1 + (q : R)) * a ^ q := by
  unfold eval2 frobPullback lineZero
  simp [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

private lemma eval2_lineNoLift {R : Type} [CommRing R] (q : Nat) (a b : R) :
    eval2 a b (frobPullback q (lineNoLift q)) = b ^ q - (1 + (q : R)) * a ^ q - (q : R) ^ 2 := by
  unfold eval2 frobPullback lineNoLift
  simp [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

private lemma eval2_lineReg {R : Type} [CommRing R] (q : Nat) (a b : R) :
    eval2 a b (frobPullback q (lineReg q)) = b ^ q - a ^ q - (q : R) := by
  unfold eval2 frobPullback lineReg
  simp [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X]

private lemma prime_not_dvd_one_cancel {R : Type} [CommRing R] [IsDomain R] {p x : R}
    (hp : Prime p) (h : p ^ 2 ∣ p * x) : p ∣ x := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have h1 : p * x = p * (p * c) := by
    calc
      p * x = p ^ 2 * c := hc
      _ = p * (p * c) := by ring
  exact mul_left_cancel₀ hp.ne_zero h1

private lemma lineZero_sing_iff {R : Type} [CommRing R] [IsDomain R] (q : Nat)
    (hq3 : 3 <= q) (hqR : Prime (q : R)) (a b : R) (hba : (q : R) ∣ (b - a)) :
    frobPullback q (lineZero q) ∈ (pointIdeal2 q a b) ^ 2 <-> (q : R) ∣ a ∧ (q : R) ∣ b := by
  rw [frobPullback_mem_sq_iff q a b (lineZero q) (by omega), eval2_lineZero]
  have hlift : (q : R) ^ 2 ∣ (b ^ q - a ^ q) := frob_lift_cong q b a (by omega) hba
  have hrew : b ^ q - (1 + (q : R)) * a ^ q = (b ^ q - a ^ q) - (q : R) * a ^ q := by ring
  rw [hrew]
  constructor
  · intro hdvd
    have hqa : (q : R) ^ 2 ∣ (q : R) * a ^ q := by
      have : (q : R) * a ^ q = (b ^ q - a ^ q) - ((b ^ q - a ^ q) - (q : R) * a ^ q) := by ring
      rw [this]
      exact dvd_sub hlift hdvd
    have haq : (q : R) ∣ a ^ q := prime_not_dvd_one_cancel hqR hqa
    have ha : (q : R) ∣ a := hqR.dvd_of_dvd_pow haq
    have hb : (q : R) ∣ b := by
      have : b = (b - a) + a := by ring
      rw [this]
      exact dvd_add hba ha
    exact ⟨ha, hb⟩
  · rintro ⟨ha, _⟩
    have haq : (q : R) ∣ a ^ q := dvd_pow ha (by omega)
    have hqa : (q : R) ^ 2 ∣ (q : R) * a ^ q := by
      rw [pow_two]
      exact mul_dvd_mul_left (q : R) haq
    exact dvd_sub hlift hqa

private lemma lineNoLift_sing_iff {R : Type} [CommRing R] [IsDomain R] (q : Nat)
    (hq3 : 3 <= q) (hqR : Prime (q : R)) (a b : R) (hba : (q : R) ∣ (b - a)) :
    frobPullback q (lineNoLift q) ∈ (pointIdeal2 q a b) ^ 2 <-> (q : R) ∣ a ∧ (q : R) ∣ b := by
  rw [frobPullback_mem_sq_iff q a b (lineNoLift q) (by omega), eval2_lineNoLift]
  have hiff :
      (q : R) ^ 2 ∣ (b ^ q - (1 + (q : R)) * a ^ q - (q : R) ^ 2) <->
        (q : R) ^ 2 ∣ (b ^ q - (1 + (q : R)) * a ^ q) := by
    constructor
    · intro h
      have : b ^ q - (1 + (q : R)) * a ^ q =
          (b ^ q - (1 + (q : R)) * a ^ q - (q : R) ^ 2) + (q : R) ^ 2 := by ring
      rw [this]
      exact dvd_add h (dvd_refl _)
    · intro h
      exact dvd_sub h (dvd_refl _)
  rw [hiff, ← eval2_lineZero, ← frobPullback_mem_sq_iff q a b (lineZero q) (by omega)]
  exact lineZero_sing_iff q hq3 hqR a b hba

private lemma lineNoLift_no_points {R : Type} [CommRing R] [IsDomain R] (q : Nat)
    (hq3 : 3 <= q) (hq : Prime q) (hqR : Prime (q : R)) (a b : R) :
    eval2 a b (frobPullback q (lineNoLift q)) ≠ 0 := by
  intro hev
  rw [eval2_lineNoLift] at hev
  have heq : b ^ q - (1 + (q : R)) * a ^ q = (q : R) ^ 2 := sub_eq_zero.mp hev
  have hdvd_diff : (q : R) ∣ (b ^ q - a ^ q) := by
    refine ⟨a ^ q + (q : R), ?_⟩
    have : b ^ q - a ^ q = (b ^ q - (1 + (q : R)) * a ^ q) + (q : R) * a ^ q := by ring
    rw [this, heq]
    ring
  have hf := freshman_sub_dvd (R := R) hq3 hq a b
  have hba_pow : (q : R) ∣ (b - a) ^ q := by
    have : (b - a) ^ q = ((b - a) ^ q - (b ^ q - a ^ q)) + (b ^ q - a ^ q) := by ring
    rw [this]
    exact dvd_add hf hdvd_diff
  have hba : (q : R) ∣ (b - a) := hqR.dvd_of_dvd_pow hba_pow
  have hsing : frobPullback q (lineNoLift q) ∈ (pointIdeal2 q a b) ^ 2 := by
    rw [frobPullback_mem_sq_iff q a b (lineNoLift q) (by omega), eval2_lineNoLift, heq, sub_self]
    exact dvd_zero _
  have ⟨ha, hb⟩ := (lineNoLift_sing_iff q hq3 hqR a b hba).mp hsing
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  have hq3_dvd : (q : R) ^ 3 ∣ (q : R) ^ 2 := by
    refine ⟨(q : R) ^ (q - 3) * (v ^ q - (1 + (q : R)) * u ^ q), ?_⟩
    have hsplit : q = 3 + (q - 3) := by omega
    calc
      (q : R) ^ 2 = ((q : R) * v) ^ q - (1 + (q : R)) * ((q : R) * u) ^ q := heq.symm
      _ = (q : R) ^ q * v ^ q - (1 + (q : R)) * ((q : R) ^ q * u ^ q) := by rw [mul_pow, mul_pow]
      _ = (q : R) ^ q * (v ^ q - (1 + (q : R)) * u ^ q) := by ring
      _ = (q : R) ^ (3 + (q - 3)) * (v ^ q - (1 + (q : R)) * u ^ q) := by rw [← hsplit]
      _ = (q : R) ^ 3 * ((q : R) ^ (q - 3) * (v ^ q - (1 + (q : R)) * u ^ q)) := by
          rw [pow_add]; ring
  obtain ⟨w, hw⟩ := hq3_dvd
  have hq2_ne : (q : R) ^ 2 ≠ 0 := pow_ne_zero 2 hqR.ne_zero
  have h1 : (q : R) ^ 2 * ((q : R) * w) = (q : R) ^ 2 * 1 := by
    calc
      (q : R) ^ 2 * ((q : R) * w) = (q : R) ^ 3 * w := by ring
      _ = (q : R) ^ 2 := hw.symm
      _ = (q : R) ^ 2 * 1 := (mul_one _).symm
  have hunit : (q : R) * w = 1 := mul_left_cancel₀ hq2_ne h1
  exact hqR.not_isUnit (isUnit_iff_exists_inv.mpr ⟨w, hunit⟩)

private lemma lineReg_nonsing {R : Type} [CommRing R] [IsDomain R] (q : Nat)
    (hq3 : 3 <= q) (hqR : Prime (q : R)) (a b : R) (hba : (q : R) ∣ (b - a)) :
    frobPullback q (lineReg q) ∉ (pointIdeal2 q a b) ^ 2 := by
  intro hmem
  rw [frobPullback_mem_sq_iff q a b (lineReg q) (by omega), eval2_lineReg] at hmem
  have hlift : (q : R) ^ 2 ∣ (b ^ q - a ^ q) := frob_lift_cong q b a (by omega) hba
  have hq2 : (q : R) ^ 2 ∣ (q : R) := by
    have hrew : (q : R) = (b ^ q - a ^ q) - (b ^ q - a ^ q - (q : R)) := by ring
    conv_rhs => rw [hrew]
    exact dvd_sub hlift hmem
  have h1 : (q : R) ∣ 1 := by
    have hmul : (q : R) ^ 2 ∣ (q : R) * 1 := by simpa using hq2
    exact prime_not_dvd_one_cancel hqR hmul
  exact hqR.not_isUnit (isUnit_of_dvd_one h1)

private lemma prime_three_nat : Prime (3 : Nat) := by
  refine ⟨by omega, by intro h; have := Nat.isUnit_iff.mp h; omega, ?_⟩
  intro a b hab
  obtain ⟨c, hc⟩ := hab
  by_cases ha : a % 3 = 0
  · exact Or.inl ⟨a / 3, by omega⟩
  · by_cases hb : b % 3 = 0
    · exact Or.inr ⟨b / 3, by omega⟩
    · have ha1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hb1 : b % 3 = 1 ∨ b % 3 = 2 := by omega
      have hmod : (a * b) % 3 ≠ 0 := by
        rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2 <;>
          simp [Nat.mul_mod, h1, h2]
      have h0 : (a * b) % 3 = 0 := by rw [hc]; omega
      exact absurd h0 hmod

private lemma prime_three_int : Prime (3 : Int) := by
  refine ⟨by omega, by
    intro h
    obtain ⟨u, hu⟩ := h.exists_right_inv
    have h1 := congrArg Int.natAbs hu
    simp [Int.natAbs_mul] at h1, ?_⟩
  intro a b hab
  have hnat : (3 : Nat) ∣ (a * b).natAbs := by
    obtain ⟨c, hc⟩ := hab
    refine ⟨c.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hc
    rw [Int.natAbs_mul]
    simp [Int.natAbs_mul] at h1
    exact h1
  rw [Int.natAbs_mul] at hnat
  rcases prime_three_nat.dvd_or_dvd hnat with ha | hb
  · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hb)

private theorem main_proof :
    (∀ (R : Type) [CommRing R] [IsDomain R] (pi u t : R) (m : Nat),
      Prime pi -> IsUnit u -> 2 <= m -> pi ≠ u * t ^ m) ∧
    (∀ (R : Type) [CommRing R] (q : Nat) (a a' : R),
      2 <= q -> (q : R) ∣ (a - a') -> (q : R) ^ 2 ∣ (a ^ q - a' ^ q)) ∧
    (∀ (R : Type) [CommRing R] (q : Nat) (a b : R) (f : MvPolynomial (Fin 2) R),
      2 <= q ->
      (frobPullback q f - MvPolynomial.C (eval2 a b (frobPullback q f)) ∈
          (pointIdeal2 q a b) ^ 2) ∧
      (frobPullback q f ∈ (pointIdeal2 q a b) ^ 2 <->
          (q : R) ^ 2 ∣ eval2 a b (frobPullback q f)) ∧
      (eval2 a b (frobPullback q f) = 0 -> frobPullback q f ∈ (pointIdeal2 q a b) ^ 2)) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (q : Nat),
      3 <= q -> Prime q -> Prime (q : R) ->
      (∀ a b : R, (q : R) ∣ (b - a) ->
        (frobPullback q (lineZero q) ∈ (pointIdeal2 q a b) ^ 2 <->
          (q : R) ∣ a ∧ (q : R) ∣ b)) ∧
      eval2 (0 : R) (0 : R) (frobPullback q (lineZero q)) = 0 ∧
      (∀ a b : R, (q : R) ∣ (b - a) ->
        (frobPullback q (lineNoLift q) ∈ (pointIdeal2 q a b) ^ 2 <->
          (q : R) ∣ a ∧ (q : R) ∣ b)) ∧
      (∀ a b : R, eval2 a b (frobPullback q (lineNoLift q)) ≠ 0) ∧
      (∀ a b : R, (q : R) ∣ (b - a) ->
        frobPullback q (lineReg q) ∉ (pointIdeal2 q a b) ^ 2)) ∧
    (Prime (3 : Nat) ∧ Prime (3 : Int)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ pi u t m hpi hu hm
    exact prime_ne_unit_mul_pow pi u t m hpi hu hm
  · intro R _ q a a' hq hdvd
    exact frob_lift_cong q a a' hq hdvd
  · intro R _ q a b f hq
    refine ⟨frobPullback_sub_eval_mem_sq q a b f hq, frobPullback_mem_sq_iff q a b f hq, ?_⟩
    intro hev
    rw [frobPullback_mem_sq_iff q a b f hq, hev]
    exact dvd_zero _
  · intro R _ _ q hq3 hq hqR
    refine ⟨lineZero_sing_iff q hq3 hqR, ?_, lineNoLift_sing_iff q hq3 hqR,
      lineNoLift_no_points q hq3 hq hqR, lineReg_nonsing q hq3 hqR⟩
    rw [eval2_lineZero, zero_pow (by omega), mul_zero, sub_self]
  · exact ⟨prime_three_nat, prime_three_int⟩

end OMA.P_mo_466442

theorem OMA.solution : type_of% @OMA.S_mo_466442.main :=
  OMA.P_mo_466442.main_proof
