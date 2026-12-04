import OMAReductions.R_oeis_a046932_R2

/-!
Proof of `oeis-a046932.R2.H1`: equivalence between `a N ∣ (q ^ s - 1) / (q - 1)` and `a k ∣ s`
for `q = 2 ^ m` and `N = (q ^ k - 1) / (q - 1)` over `ZMod 2`.
-/

namespace OeisA046932R2H1

open Polynomial OMA.S_oeis_a046932

private lemma add_self_zmod2_poly (f : (ZMod 2)[X]) : f + f = 0 :=
  CharTwo.add_self_eq_zero f

private lemma sub_eq_add_zmod2_poly (f g : (ZMod 2)[X]) : f - g = f + g := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]

private lemma char2_add_eq {a b c : (ZMod 2)[X]} (h : a + b = c) : a = c + b := by
  calc a = a + (b + b) := by rw [add_self_zmod2_poly, add_zero]
    _ = (a + b) + b := by ring
    _ = c + b := by rw [h]

private lemma zmod2_pow_eq_self {c : ZMod 2} {q : ℕ} (hq : q ≠ 0) : c ^ q = c := by
  fin_cases c
  · exact zero_pow hq
  · exact one_pow q

private lemma add_pow_two_pow (u v : (ZMod 2)[X]) :
    ∀ m : ℕ, (u + v) ^ (2 ^ m) = u ^ (2 ^ m) + v ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_mul, add_pow_two_pow u v m]
    have hsq : ∀ x y : (ZMod 2)[X], (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
      intro x y
      have hring : (x + y) ^ 2 = x ^ 2 + y ^ 2 + (x * y + x * y) := by ring
      rw [hring, add_self_zmod2_poly, add_zero]
    rw [hsq, ← pow_mul, ← pow_mul]

private lemma trinom_monic_and_deg {n : ℕ} (hn : 2 ≤ n) :
    (X ^ n + X + 1 : (ZMod 2)[X]).Monic ∧
      (X ^ n + X + 1 : (ZMod 2)[X]).natDegree = n := by
  have hdeg_lt : (X + 1 : (ZMod 2)[X]).degree < (n : WithBot ℕ) := by
    have h1 : (X + 1 : (ZMod 2)[X]).degree ≤ 1 := by compute_degree!
    have h2 : (1 : WithBot ℕ) < (n : WithBot ℕ) := by
      rw [← Nat.cast_one]
      exact Nat.cast_lt.mpr (by omega)
    exact lt_of_le_of_lt h1 h2
  rw [add_assoc]
  refine ⟨Polynomial.monic_X_pow_add hdeg_lt, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt
    (by simpa [Polynomial.degree_X_pow] using hdeg_lt), Polynomial.natDegree_X_pow]

private lemma trinom_dvd_of_dvd_X_mul {n : ℕ} (hn : 1 ≤ n) (g : (ZMod 2)[X])
    (hdvd : (X ^ n + X + 1 : (ZMod 2)[X]) ∣ X * g) :
    (X ^ n + X + 1 : (ZMod 2)[X]) ∣ g := by
  have hbez : (X ^ (n - 1) + 1 : (ZMod 2)[X]) * X + (X ^ n + X + 1) = 1 := by
    have hxn : X ^ (n - 1) * X = (X : (ZMod 2)[X]) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    calc (X ^ (n - 1) + 1 : (ZMod 2)[X]) * X + (X ^ n + X + 1)
        = (X ^ (n - 1) * X + X) + (X ^ n + X) + 1 := by ring
      _ = (X ^ n + X) + (X ^ n + X) + 1 := by rw [hxn]
      _ = 1 := by rw [add_self_zmod2_poly, zero_add]
  have hg : g = (X ^ (n - 1) + 1) * (X * g) + (X ^ n + X + 1) * g := by
    calc g = 1 * g := (one_mul g).symm
      _ = ((X ^ (n - 1) + 1) * X + (X ^ n + X + 1)) * g := by rw [hbez]
      _ = (X ^ (n - 1) + 1) * (X * g) + (X ^ n + X + 1) * g := by ring
  rw [hg]
  exact dvd_add (dvd_mul_of_dvd_right hdvd _) (dvd_mul_right _ _)

private lemma trinom_dvd_of_dvd_X_pow_mul {n : ℕ} (hn : 1 ≤ n) :
    ∀ (i : ℕ) (g : (ZMod 2)[X]),
      (X ^ n + X + 1 : (ZMod 2)[X]) ∣ X ^ i * g →
      (X ^ n + X + 1 : (ZMod 2)[X]) ∣ g
  | 0, _, hdvd => by simpa using hdvd
  | i + 1, g, hdvd => by
    rw [pow_succ, mul_assoc] at hdvd
    exact trinom_dvd_of_dvd_X_mul hn g (trinom_dvd_of_dvd_X_pow_mul hn i (X * g) hdvd)

private lemma trinom_dvd_X_pow_mul_add_one {n d : ℕ}
    (hd : (X ^ n + X + 1 : (ZMod 2)[X]) ∣ X ^ d + 1) :
    ∀ c : ℕ, (X ^ n + X + 1 : (ZMod 2)[X]) ∣ X ^ (d * c) + 1
  | 0 => by
    rw [mul_zero, pow_zero, add_self_zmod2_poly]
    exact dvd_zero _
  | c + 1 => by
    have ih := trinom_dvd_X_pow_mul_add_one hd c
    have hsplit : (X ^ (d * (c + 1)) + 1 : (ZMod 2)[X]) =
        X ^ d * (X ^ (d * c) + 1) + (X ^ d + 1) := by
      rw [Nat.mul_succ, pow_add, mul_add, mul_one, add_assoc]
      have hcancel : (X ^ d + (X ^ d + 1) : (ZMod 2)[X]) = 1 := by
        rw [← add_assoc, add_self_zmod2_poly, zero_add]
      rw [hcancel]
      ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_right ih _) hd

private lemma period_spec {n : ℕ} (hn : 2 ≤ n) :
    0 < a n ∧ ∀ s : ℕ, (X ^ n + X + 1 : (ZMod 2)[X]) ∣ X ^ s + 1 ↔ a n ∣ s := by
  let T : (ZMod 2)[X] := X ^ n + X + 1
  change 0 < a n ∧ ∀ s : ℕ, T ∣ X ^ s + 1 ↔ a n ∣ s
  have hmon : T.Monic := (trinom_monic_and_deg hn).1
  have hdeg : T.natDegree = n := (trinom_monic_and_deg hn).2
  have hT_ne1 : T ≠ 1 := by
    intro h1
    rw [h1, Polynomial.natDegree_one] at hdeg
    omega
  have hne : {j : ℕ | 0 < j ∧ T ∣ X ^ j + 1}.Nonempty := by
    let φ : Fin (2 ^ n + 1) → (Fin n → ZMod 2) :=
      fun j d => (X ^ j.1 %ₘ T).coeff d.1
    have hcard : Fintype.card (Fin n → ZMod 2) < Fintype.card (Fin (2 ^ n + 1)) := by
      rw [Fintype.card_fun, ZMod.card 2, Fintype.card_fin, Fintype.card_fin]
      exact Nat.lt_succ_self _
    obtain ⟨j₁, j₂, hne12, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
    have hmod_eq : X ^ j₁.1 %ₘ T = X ^ j₂.1 %ₘ T := by
      ext d
      by_cases hd : d < n
      · exact congrFun heq ⟨d, hd⟩
      · have hlt1 : (X ^ j₁.1 %ₘ T).natDegree < d := by
          have hltT : (X ^ j₁.1 %ₘ T).natDegree < T.natDegree :=
            Polynomial.natDegree_modByMonic_lt (X ^ j₁.1) hmon hT_ne1
          omega
        have hlt2 : (X ^ j₂.1 %ₘ T).natDegree < d := by
          have hltT : (X ^ j₂.1 %ₘ T).natDegree < T.natDegree :=
            Polynomial.natDegree_modByMonic_lt (X ^ j₂.1) hmon hT_ne1
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt1,
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt2]
    have hord : ∀ u v : ℕ, u < v → X ^ u %ₘ T = X ^ v %ₘ T → ∃ j, 0 < j ∧ T ∣ X ^ j + 1 := by
      intro u v huv hm
      have hsub_mod : (X ^ v - X ^ u) %ₘ T = 0 := by
        rw [Polynomial.sub_modByMonic, hm, sub_self]
      have hdvd0 : T ∣ X ^ v - X ^ u := (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp hsub_mod
      rw [sub_eq_add_zmod2_poly] at hdvd0
      have hfac : (X ^ v + X ^ u : (ZMod 2)[X]) = X ^ u * (X ^ (v - u) + 1) := by
        rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le huv.le, add_comm]
      rw [hfac] at hdvd0
      exact ⟨v - u, by omega, trinom_dvd_of_dvd_X_pow_mul (by omega) u _ hdvd0⟩
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | hveq | hgt
    · exact hord j₁.1 j₂.1 hlt hmod_eq
    · exact (hne12 (Fin.ext hveq)).elim
    · exact hord j₂.1 j₁.1 hgt hmod_eq.symm
  have ha_mem := Nat.sInf_mem hne
  rcases ha_mem with ⟨ha_pos, ha_dvd⟩
  change 0 < a n at ha_pos
  change T ∣ X ^ a n + 1 at ha_dvd
  refine ⟨ha_pos, fun s => ⟨?_, ?_⟩⟩
  · intro hs
    let qd := s / a n
    let r := s % a n
    have hdiv_mod : a n * qd + r = s := Nat.div_add_mod s (a n)
    have hr_lt : r < a n := Nat.mod_lt s ha_pos
    have hqd_dvd : T ∣ X ^ (a n * qd) + 1 := trinom_dvd_X_pow_mul_add_one ha_dvd qd
    have hr_eq : (X ^ r + 1 : (ZMod 2)[X]) =
        X ^ r * (X ^ (a n * qd) + 1) + (X ^ s + 1) := by
      rw [mul_add, mul_one, ← pow_add, add_comm r (a n * qd), hdiv_mod]
      calc (X ^ r + 1 : (ZMod 2)[X])
          = (X ^ s + X ^ s) + X ^ r + 1 := by rw [add_self_zmod2_poly, zero_add]
        _ = X ^ s + X ^ r + (X ^ s + 1) := by ring
    have hr_dvd : T ∣ X ^ r + 1 := by
      rw [hr_eq]
      exact dvd_add (dvd_mul_of_dvd_right hqd_dvd _) hs
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hr_in : r ∈ {j : ℕ | 0 < j ∧ T ∣ X ^ j + 1} := ⟨Nat.pos_of_ne_zero hr_ne, hr_dvd⟩
      have hle : a n ≤ r := Nat.sInf_le hr_in
      omega
    exact Nat.dvd_iff_mod_eq_zero.mpr hr0
  · rintro ⟨c, rfl⟩
    exact trinom_dvd_X_pow_mul_add_one ha_dvd c

/- Ore q-linearized polynomial map over ZMod 2 -/
private noncomputable def oreMap (q : ℕ) (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  f.sum (fun i c => C c * X ^ (q ^ i))

private lemma oreMap_zero (q : ℕ) : oreMap q 0 = 0 :=
  Polynomial.sum_zero_index _

private lemma oreMap_add (q : ℕ) (f g : (ZMod 2)[X]) :
    oreMap q (f + g) = oreMap q f + oreMap q g :=
  Polynomial.sum_add_index f g _ (fun _ => by simp) (fun _ a b => by rw [C_add, add_mul])

private lemma oreMap_monomial (q i : ℕ) (c : ZMod 2) :
    oreMap q (Polynomial.monomial i c) = C c * X ^ (q ^ i) :=
  Polynomial.sum_monomial_index c _ (by simp)

private lemma oreMap_X_pow (q i : ℕ) : oreMap q (X ^ i) = X ^ (q ^ i) := by
  rw [Polynomial.X_pow_eq_monomial i, oreMap_monomial, map_one, one_mul]

private lemma oreMap_X (q : ℕ) : oreMap q X = X ^ q := by
  simpa using oreMap_X_pow q 1

private lemma oreMap_one (q : ℕ) : oreMap q 1 = X := by
  simpa using oreMap_X_pow q 0

private lemma oreMap_X_mul (m : ℕ) (f : (ZMod 2)[X]) :
    oreMap (2 ^ m) (X * f) = (oreMap (2 ^ m) f) ^ (2 ^ m) := by
  have hq_ne : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [mul_add, oreMap_add, ih₁, ih₂, oreMap_add, ← add_pow_two_pow]
  | monomial i c =>
    have hmul : (X : (ZMod 2)[X]) * Polynomial.monomial i c = Polynomial.monomial (i + 1) c := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ']
      ring
    rw [hmul, oreMap_monomial, oreMap_monomial, mul_pow, ← C_pow, zmod2_pow_eq_self hq_ne,
      pow_succ (2 ^ m) i, pow_mul X]

private lemma oreMap_X_pow_mul (m i : ℕ) (f : (ZMod 2)[X]) :
    oreMap (2 ^ m) (X ^ i * f) = (oreMap (2 ^ m) f) ^ ((2 ^ m) ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, oreMap_X_mul m, ih, ← pow_mul, mul_comm ((2 ^ m) ^ i), ← pow_succ']

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private lemma oreMap_dvd_mul (m : ℕ) (u f : (ZMod 2)[X]) :
    oreMap (2 ^ m) f ∣ oreMap (2 ^ m) (u * f) := by
  induction u using Polynomial.induction_on' with
  | add u₁ u₂ ih₁ ih₂ =>
    rw [add_mul, oreMap_add]
    exact dvd_add ih₁ ih₂
  | monomial i c =>
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [Polynomial.monomial_zero_right, zero_mul, oreMap_zero]
      exact dvd_zero _
    · rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, oreMap_X_pow_mul]
      have hpow_pos : 0 < (2 ^ m) ^ i := by positivity
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ (2 ^ m) ^ i), pow_succ']
      exact dvd_mul_right _ _

private lemma oreMap_natDegree {q : ℕ} (hq : 2 ≤ q) {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    oreMap q f ≠ 0 ∧ (oreMap q f).natDegree = q ^ f.natDegree := by
  have hq1 : 1 < q := hq
  set d := f.natDegree
  have hfd : f.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hle : (oreMap q f).natDegree ≤ q ^ d := by
    unfold oreMap Polynomial.sum
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i hi => ?_)
    have hid : i ≤ d := Polynomial.le_natDegree_of_mem_supp i hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right (by omega) hid)
  have hcoeff : (oreMap q f).coeff (q ^ d) = f.coeff d := by
    unfold oreMap Polynomial.sum
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
    · simp
    · intro i _ hid
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro heq
      exact hid (Nat.pow_right_injective hq1 heq.symm)
    · intro hnot
      exact (hnot (Polynomial.mem_support_iff.mpr hfd)).elim
  have htop_ne : (oreMap q f).coeff (q ^ d) ≠ 0 := hcoeff.symm ▸ hfd
  have hlf_ne : oreMap q f ≠ 0 := fun h0 => htop_ne (by simp [h0])
  exact ⟨hlf_ne, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle htop_ne⟩

private lemma dvd_iff_oreMap_dvd {m : ℕ} (hm : 1 ≤ m) {f : (ZMod 2)[X]}
    (hmon : f.Monic) (hf_deg : 1 ≤ f.natDegree) (g : (ZMod 2)[X]) :
    f ∣ g ↔ oreMap (2 ^ m) f ∣ oreMap (2 ^ m) g := by
  set q := 2 ^ m
  have hq2 : 2 ≤ q := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  constructor
  · rintro ⟨u, rfl⟩
    rw [mul_comm]
    exact oreMap_dvd_mul m u f
  · intro hLdvd
    have hdiv_eq : g %ₘ f + (g /ₘ f) * f = g := by
      rw [mul_comm]
      exact Polynomial.modByMonic_add_div g f
    have hL_eq : oreMap q (g %ₘ f) = oreMap q g + oreMap q ((g /ₘ f) * f) :=
      char2_add_eq (by rw [← oreMap_add, hdiv_eq])
    have hLr_dvd : oreMap q f ∣ oreMap q (g %ₘ f) := by
      rw [hL_eq]
      exact dvd_add hLdvd (oreMap_dvd_mul m (g /ₘ f) f)
    have hr0 : g %ₘ f = 0 := by
      by_contra hr_ne
      obtain ⟨hLr_ne, hLr_deg⟩ := oreMap_natDegree hq2 hr_ne
      obtain ⟨_, hLf_deg⟩ := oreMap_natDegree hq2 hmon.ne_zero
      have hdeg_le : (oreMap q f).natDegree ≤ (oreMap q (g %ₘ f)).natDegree :=
        Polynomial.natDegree_le_of_dvd hLr_dvd hLr_ne
      rw [hLf_deg, hLr_deg] at hdeg_le
      have hf_le_r : f.natDegree ≤ (g %ₘ f).natDegree :=
        (Nat.pow_le_pow_iff_right hq2).mp hdeg_le
      have hr_lt_f : (g %ₘ f).natDegree < f.natDegree :=
        Polynomial.natDegree_modByMonic_lt g hmon (by
          intro hf1
          rw [hf1, Polynomial.natDegree_one] at hf_deg
          omega)
      omega
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp hr0

private lemma expand_dvd_expand_iff_monic {p : ℕ} (hp : 0 < p) {P : (ZMod 2)[X]}
    (hmon : P.Monic) (hP_deg : 1 ≤ P.natDegree) (Q : (ZMod 2)[X]) :
    Polynomial.expand (ZMod 2) p P ∣ Polynomial.expand (ZMod 2) p Q ↔ P ∣ Q := by
  let E : (ZMod 2)[X] →ₐ[ZMod 2] (ZMod 2)[X] := Polynomial.expand (ZMod 2) p
  change E P ∣ E Q ↔ P ∣ Q
  constructor
  · intro hexp
    have hdiv_eq : Q %ₘ P + P * (Q /ₘ P) = Q := Polynomial.modByMonic_add_div Q P
    have hexp_eq : E (Q %ₘ P) = E Q + E P * E (Q /ₘ P) :=
      char2_add_eq (by rw [← map_mul, ← map_add, hdiv_eq])
    have hr_dvd : E P ∣ E (Q %ₘ P) := by
      rw [hexp_eq]
      exact dvd_add hexp (dvd_mul_right _ _)
    have hr0 : Q %ₘ P = 0 := by
      by_contra hr_ne
      have hexp_r_ne : E (Q %ₘ P) ≠ 0 :=
        fun h0 => hr_ne ((Polynomial.expand_eq_zero hp).mp h0)
      have hdeg_le := Polynomial.natDegree_le_of_dvd hr_dvd hexp_r_ne
      dsimp [E] at hdeg_le
      rw [Polynomial.natDegree_expand, Polynomial.natDegree_expand] at hdeg_le
      have hP_le_r : P.natDegree ≤ (Q %ₘ P).natDegree := Nat.le_of_mul_le_mul_right hdeg_le hp
      have hr_lt_P : (Q %ₘ P).natDegree < P.natDegree :=
        Polynomial.natDegree_modByMonic_lt Q hmon (by
          intro h1
          rw [h1, Polynomial.natDegree_one] at hP_deg
          omega)
      omega
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp hr0
  · rintro ⟨u, rfl⟩
    exact ⟨E u, E.map_mul P u⟩

private lemma repunit_mul_add_one {q : ℕ} (hq : 2 ≤ q) (t : ℕ) :
    (q - 1) * ((q ^ t - 1) / (q - 1)) + 1 = q ^ t := by
  rw [Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one q t)]
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by omega : 0 < q) t))

private lemma oreMap_trinom_eq_X_mul_expand {q k : ℕ} (hq : 2 ≤ q) :
    oreMap q (X ^ k + X + 1) =
      X * Polynomial.expand (ZMod 2) (q - 1) (X ^ ((q ^ k - 1) / (q - 1)) + X + 1) := by
  rw [oreMap_add, oreMap_add, oreMap_X_pow, oreMap_X, oreMap_one]
  rw [map_add, map_add, map_pow, Polynomial.expand_X, map_one, ← pow_mul,
    mul_add, mul_add, ← pow_succ', ← pow_succ', mul_one,
    repunit_mul_add_one hq k, Nat.sub_add_cancel (by omega : 1 ≤ q)]

private lemma oreMap_binom_eq_X_mul_expand {q s : ℕ} (hq : 2 ≤ q) :
    oreMap q (X ^ s + 1) =
      X * Polynomial.expand (ZMod 2) (q - 1) (X ^ ((q ^ s - 1) / (q - 1)) + 1) := by
  rw [oreMap_add, oreMap_X_pow, oreMap_one]
  rw [map_add, map_pow, Polynomial.expand_X, map_one, ← pow_mul,
    mul_add, ← pow_succ', mul_one, repunit_mul_add_one hq s]

end OeisA046932R2H1

open Polynomial OMA.S_oeis_a046932 OeisA046932R2H1 in
theorem OMA.solution : OMA.R_oeis_a046932_R2.H1 := by
  intro k m hk hm q N
  have hq2 : 2 ≤ q := by
    dsimp [q]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hq_sub_pos : 0 < q - 1 := by omega
  have hN2 : 2 ≤ N := by
    have h1 : (q - 1) * N + 1 = q ^ k := repunit_mul_add_one hq2 k
    have hq_sq : (q - 1) * (q + 1) + 1 = q ^ 2 := by
      zify [show 1 ≤ q by omega]
      ring
    have hqk : q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk
    have hle_mul : (q - 1) * (q + 1) ≤ (q - 1) * N := by omega
    have hq1_le_N : q + 1 ≤ N := Nat.le_of_mul_le_mul_left hle_mul hq_sub_pos
    omega
  obtain ⟨hak_pos, hak_iff⟩ := period_spec hk
  obtain ⟨_, haN_iff⟩ := period_spec hN2
  obtain ⟨hTk_mon, hTk_deg⟩ := trinom_monic_and_deg hk
  obtain ⟨hTN_mon, hTN_deg⟩ := trinom_monic_and_deg hN2
  refine ⟨hak_pos, fun s => ?_⟩
  rw [← haN_iff ((q ^ s - 1) / (q - 1)), ← hak_iff s]
  rw [dvd_iff_oreMap_dvd hm hTk_mon (by omega),
    oreMap_trinom_eq_X_mul_expand hq2, oreMap_binom_eq_X_mul_expand hq2,
    mul_dvd_mul_iff_left (Polynomial.X_ne_zero : (X : (ZMod 2)[X]) ≠ 0),
    expand_dvd_expand_iff_monic hq_sub_pos hTN_mon (by omega)]
