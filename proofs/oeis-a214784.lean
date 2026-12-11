import OMAStatements.S_oeis_a214784

namespace Proof_S_oeis_a214784

open QuadraticAlgebra

private abbrev FA (R : Type*) [One R] := QuadraticAlgebra R (1 : R) 1

private def rt (R : Type*) [One R] [Zero R] : FA R := omega

private def cm {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    FA R →+* FA S where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

@[simp] private lemma coeffMap_re {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : FA R) : (cm f x).re = f x.re := rfl

@[simp] private lemma coeffMap_im {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : FA R) : (cm f x).im = f x.im := rfl

@[simp] private lemma coeffMap_root {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) : cm f (rt R) = rt S := by ext <;> simp [rt]

private lemma rsq (R : Type*) [CommRing R] : rt R ^ 2 = rt R + 1 := by
  ext <;> simp [rt, pow_two]

private def ru (R : Type*) [CommRing R] : (FA R)ˣ where
  val := rt R
  inv := rt R - 1
  val_inv := by rw [mul_sub, mul_one, ← pow_two, rsq, add_sub_cancel_left]
  inv_val := by rw [mul_comm, mul_sub, mul_one, ← pow_two, rsq, add_sub_cancel_left]

@[simp] private lemma rootUnit_coe (R : Type*) [CommRing R] :
    ↑(ru R) = rt R := rfl

private lemma rpi (R : Type*) [CommRing R] (j : ℕ) :
    (rt R ^ j).im = (Nat.fib j : R) := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp [rt]
  | more j h₀ h₁ =>
    rw [pow_add, rsq, mul_add, ← pow_succ, mul_one, im_add, h₀, h₁, Nat.fib_add_two]
    push_cast
    ac_rfl

private lemma rpn (R : Type*) [CommRing R] (j : ℕ) :
    (rt R ^ j).norm = (-1 : R) ^ j := by
  rw [map_pow]
  congr 1
  simp [norm_def, rt]

private lemma ch {n j : ℕ} : n ∣ Nat.fib j + 3 ↔ (rt (ZMod n) ^ j).im = -3 := by
  rw [rpi, ← add_eq_zero_iff_eq_neg]
  change n ∣ Nat.fib j + 3 ↔ (Nat.fib j : ZMod n) + ((3 : ℕ) : ZMod n) = 0
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]

private lemma rl {p k : ℕ} {x y : FA ℤ}
    (h : cm (Int.castRingHom (ZMod p)) x = cm (Int.castRingHom (ZMod p)) y) :
    cm (Int.castRingHom (ZMod (p ^ (k + 1)))) (x ^ p ^ k) =
      cm (Int.castRingHom (ZMod (p ^ (k + 1)))) (y ^ p ^ k) := by
  have hp : (p : FA ℤ) ∣ x - y := by
    have h₁ := congrArg QuadraticAlgebra.re h
    have h₂ := congrArg QuadraticAlgebra.im h
    simp only [coeffMap_re, coeffMap_im, Int.coe_castRingHom] at h₁ h₂
    have dvd (a b : ℤ) (he : (a : ZMod p) = b) : (p : ℤ) ∣ a - b :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [Int.cast_sub, he, sub_self])
    replace h₁ := dvd _ _ h₁
    replace h₂ := dvd _ _ h₂
    obtain ⟨d₁, hd₁⟩ := h₁
    obtain ⟨d₂, hd₂⟩ := h₂
    refine ⟨⟨d₁, d₂⟩, ?_⟩
    ext <;> simp [hd₁, hd₂]
  obtain ⟨z, hz⟩ := dvd_sub_pow_of_dvd_sub hp k
  have he := congrArg (cm (Int.castRingHom (ZMod (p ^ (k + 1))))) hz
  simpa only [map_sub, map_mul, map_natCast, ← Nat.cast_pow, map_pow,
    show ((p ^ (k + 1) : ℕ) : FA (ZMod (p ^ (k + 1)))) = 0 from
      QuadraticAlgebra.ext (ZMod.natCast_self _) rfl, zero_mul, sub_eq_zero] using he

private lemma rp {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5) :
    rt (ZMod p) ^ (p - 1) = 1 ∨ rt (ZMod p) ^ (p + 1) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  let w := rt (ZMod p)
  let d : FA (ZMod p) := w + w - 1
  let f : ZMod p →+* FA (ZMod p) := algebraMap _ _
  let : CharP (FA (ZMod p)) p := charP_of_injective_ringHom (f := f) (fun _ _ h ↦ algebraMap_inj.mp h) p
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two h₂
  have hpos := hp.pos
  have hp' : 2 * ((p - 1) / 2) + 1 = p := by omega
  have hd : d ^ 2 = f 5 := by
    ext <;> simp [d, w, f, pow_two, rt] <;> ring
  have hn : (5 : ZMod p) ≠ 0 := by
    intro hc
    have h : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).1 hc
    exact h₅ ((Nat.dvd_prime (by decide : Nat.Prime 5)).1 h |>.resolve_left hp.ne_one)
  have hf : ((5 : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hn
  have hd' : d ^ p = d * f ((5 : ZMod p) ^ ((p - 1) / 2)) := by
    calc
      d ^ p = d ^ (2 * ((p - 1) / 2) + 1) := congrArg (d ^ ·) hp'.symm
      _ = _ := by rw [pow_add, pow_mul, hd, pow_one, map_pow, mul_comm]
  have hassoc : d ^ p = w ^ p + w ^ p - 1 := by
    dsimp [d]
    rw [sub_pow_char (p := p), add_pow_char (p := p), one_pow]
  have ht : IsUnit (2 : FA (ZMod p)) := by
    have h : (2 : ZMod p) ≠ 0 := by
      intro hc
      have hh := (ZMod.natCast_eq_zero_iff 2 p).1 hc
      exact h₂ ((Nat.dvd_prime Nat.prime_two).1 hh |>.resolve_left hp.ne_one)
    exact (isUnit_iff_ne_zero.2 h).map f
  rcases sq_eq_one_iff.mp hf with hs | hs
  · rw [hs, map_one, mul_one, hassoc] at hd'
    have hw : w ^ p = w := ht.mul_left_cancel (by
      rw [two_mul, two_mul]
      dsimp [d] at hd'
      linear_combination hd')
    left
    have he : w ^ (p - 1) * w = 1 * w := by
      rw [← pow_succ, show p - 1 + 1 = p by omega, hw, one_mul]
    exact (ru (ZMod p)).isUnit.mul_right_cancel he
  · rw [hs, map_neg, map_one, mul_neg, mul_one, hassoc] at hd'
    have hw : w ^ p = 1 - w := ht.mul_left_cancel (by
      rw [two_mul, two_mul]
      dsimp [d] at hd'
      linear_combination hd')
    right
    change w ^ (p + 1) = -1
    rw [pow_succ, hw, sub_mul, one_mul, ← pow_two, show w ^ 2 = w + 1 from rsq _]
    ring


private abbrev X (n : ℕ) := rt (ZMod n)

private def Hs (n j : ℕ) := n ∣ Nat.fib j + 3

private def Pd (n t : ℕ) := X n ^ t = 1

private lemma pdv {n t s : ℕ} (h : Pd n t) (ht : t ∣ s) : Pd n s :=
  orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_of_pow_eq_one h) ht)

private lemma pcm {m n t : ℕ} (hc : m.Coprime n)
    (hm : Pd m t) (hn : Pd n t) : Pd (m * n) t := by
  have hr (k : ℕ) : (X k ^ t).re = (↑((rt ℤ ^ t).re) : ZMod k) := by
    simp only [← coeffMap_root (Int.castRingHom (ZMod k)), ← map_pow, coeffMap_re,
      Int.coe_castRingHom]
  have hi (k : ℕ) : (X k ^ t).im = (↑((rt ℤ ^ t).im) : ZMod k) := by
    simp only [← coeffMap_root (Int.castRingHom (ZMod k)), ← map_pow, coeffMap_im,
      Int.coe_castRingHom]
  have combine (a b : ℤ) (ha : (a : ZMod m) = b) (hb : (a : ZMod n) = b) :
      (a : ZMod (m * n)) = b := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at ha hb ⊢
    push_cast
    exact (Nat.isCoprime_iff_coprime.mpr hc).mul_dvd ha hb
  have rm := congrArg QuadraticAlgebra.re hm
  have rn := congrArg QuadraticAlgebra.re hn
  have im := congrArg QuadraticAlgebra.im hm
  have inn := congrArg QuadraticAlgebra.im hn
  change (X (m * n)) ^ t = 1
  ext
  · rw [hr, re_one]
    exact_mod_cast combine _ 1 (by simpa [hr, re_one] using rm) (by simpa [hr, re_one] using rn)
  · rw [hi, im_one]
    exact_mod_cast combine _ 0 (by simpa [hi, im_one] using im) (by simpa [hi, im_one] using inn)

private lemma root_pow_cancel {R : Type*} [CommRing R] {a b : FA R} (j : ℕ)
    (h : a * rt R ^ j = b * rt R ^ j) : a = b :=
  ((ru R).isUnit.pow j).mul_right_cancel h

private lemma root_reflect {n t j : ℕ} (ht : Pd n t) (hj : j ≤ t) :
    (X n ^ (t - j)).im = -((-1 : ZMod n) ^ j * (X n ^ j).im) := by
  have h : X n ^ (t - j) = algebraMap _ _ ((-1 : ZMod n) ^ j) * star (X n ^ j) := by
    apply root_pow_cancel j
    rw [← pow_add, Nat.sub_add_cancel hj, ht, mul_assoc, mul_comm (star _) (_ ^ j),
      ← algebraMap_norm_eq_mul_star, rpn, ← map_mul, ← pow_add, ← two_mul, pow_mul,
      show (-1 : ZMod n) ^ 2 = 1 by ring, one_pow, map_one]
  rw [h]
  rw [← C_eq_algebraMap, im_mul, re_C, im_C, im_star]
  ring

private lemma hit_of_period {n t j : ℕ} (ht : Pd n t) : Hs n (j + t) ↔ Hs n j := by
  change X n ^ t = 1 at ht
  simp only [Hs, ch, pow_add, ht, mul_one]

private lemma li {n : ℕ} (hn : 5 ≤ n)
    (h : OMA.S_oeis_a214784.IsA214783 n (n - 4)) :
    Hs n (n - 5) ∧ ∀ j < n - 5, ¬ Hs n j := by
  refine ⟨by simpa [Hs, Nat.sub_sub] using h.1.2, ?_⟩
  intro j hj hh
  have hl : n - 4 ≤ j + 1 := h.2 (show 1 ≤ j + 1 ∧ n ∣ Nat.fib (j + 1 - 1) + 3 by
    simpa [Hs] using hh)
  omega

private lemma pgf {n t : ℕ} (hn : 4 < n) (ht : 0 < t) (h : Pd n t) : 4 ≤ t := by
  by_contra! hbad
  have hi := congrArg QuadraticAlgebra.im h
  change (X n ^ t).im = (1 : FA (ZMod n)).im at hi
  rw [rpi, im_one, ZMod.natCast_eq_zero_iff] at hi
  have hsmall : Nat.fib t ≤ 2 := by interval_cases t <;> norm_num [Nat.fib_add_two]
  have hpos := Nat.fib_pos.mpr ht
  exact (not_le_of_gt hn) ((Nat.le_of_dvd hpos hi).trans (hsmall.trans (by decide)))

private lemma lp {n : ℕ} (hn : 5 ≤ n) (hl : ∀ j < n - 5, ¬ Hs n j)
    {t : ℕ} (ht : 0 < t) (hp : Pd n t) : n - 1 ≤ t := by
  have ht₄ := pgf (by omega : 4 < n) ht hp
  by_contra! hs
  apply hl (t - 4) (by omega)
  rw [Hs, ch, root_reflect hp ht₄, rpi]
  norm_num [Nat.fib_add_two]

private lemma lpe {n : ℕ} (hn : 6 < n) (he : Even n)
    (hh : Hs n (n - 5)) (hl : ∀ j < n - 5, ¬ Hs n j)
    {t : ℕ} (ht : 0 < t) (hp : Pd n t) : 2 * (n - 5) ≤ t := by
  by_contra! hs
  by_cases hle : t ≤ n - 5
  · apply hl (n - 5 - t) (by omega)
    apply (hit_of_period hp).1
    rwa [Nat.sub_add_cancel hle]
  · apply hl (t - (n - 5)) (by omega)
    have ho : Odd (n - 5) := by
      obtain ⟨a, ha⟩ := he
      exact ⟨a - 3, by omega⟩
    change n ∣ Nat.fib (t - (n - 5)) + 3
    rw [ch, root_reflect (j := n - 5) hp (by omega), ho.neg_one_pow, neg_one_mul, neg_neg]
    exact ch.mp hh

private lemma root_prime_pow {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5) :
    X (p ^ (k + 1)) ^ (p ^ k * (p - 1)) = 1 ∨
      X (p ^ (k + 1)) ^ (p ^ k * (p + 1)) = -1 := by
  rcases rp hp h₂ h₅ with h | h
  · left
    have hl := rl (p := p) (k := k) (x := rt ℤ ^ (p - 1)) (y := 1) (by simpa using h)
    simpa [pow_mul, mul_comm (p ^ k)] using hl
  · right
    have hl := rl (p := p) (k := k) (x := rt ℤ ^ (p + 1)) (y := -1) (by simpa using h)
    simpa [pow_mul, mul_comm (p ^ k), ((hp.odd_of_ne_two h₂).pow).neg_one_pow] using hl

private lemma pe {n t : ℕ} (hn : 2 < n) (h : Pd n t) : Even t := by
  have hn' : (-1 : ZMod n) ≠ 1 := by
    intro he
    have hz : (2 : ZMod n) = 0 := by linear_combination -he
    have hd := (ZMod.natCast_eq_zero_iff 2 n).mp hz
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hh := congrArg QuadraticAlgebra.norm h
  change (X n ^ t).norm = (1 : FA (ZMod n)).norm at hh
  rw [rpn, QuadraticAlgebra.norm_one] at hh
  refine (Nat.even_or_odd t).resolve_right (fun ho ↦ hn' ?_)
  simpa only [ho.neg_one_pow] using hh


private lemma srp {n j : ℕ} (hj : Even j) (h : Hs n j) :
    ((X n ^ j).re - 5) * ((X n ^ j).re + 2) = 0 := by
  have hi := ch.mp h
  have hn := rpn (ZMod n) j
  rw [hj.neg_one_pow, norm_def, hi] at hn
  linear_combination hn

private lemma hrc {n j : ℕ} (h : Hs n j)
    (hs : (X n ^ j).re = 5 ∨ (X n ^ j).re = -2) (hj₄ : 4 ≤ j) :
    Pd n (j + 4) ∨ X n ^ (j - 4) = -1 := by
  have hi := ch.mp h
  have hx : X n ^ 4 = (⟨2, 3⟩ : FA (ZMod n)) := by
    ext <;> norm_num [rt, pow_succ, re_one, im_one]
  rcases hs with hs | hs
  · left
    change X n ^ (j + 4) = 1
    rw [pow_add, hx]
    ext <;> simp [hs, hi, re_one, im_one] <;> ring
  · right
    apply root_pow_cancel 4
    rw [← pow_add, Nat.sub_add_cancel hj₄, hx]
    ext <;> simp [hs, hi, re_one, im_one]

private lemma hit_choice {p k j : ℕ} (hp : p.Prime) (h₇ : p ≠ 7) (hj : Even j)
    (h : Hs (p ^ (k + 1)) j) (hj₄ : 4 ≤ j) :
    Pd (p ^ (k + 1)) (j + 4) ∨ X (p ^ (k + 1)) ^ (j - 4) = -1 := by
  let r := (rt ℤ ^ j).re
  have hr : (X (p ^ (k + 1)) ^ j).re = (r : ZMod (p ^ (k + 1))) := by
    simp only [r, ← coeffMap_root (Int.castRingHom (ZMod (p ^ (k + 1)))),
      ← map_pow, coeffMap_re, Int.coe_castRingHom]
  have hd := srp hj h
  rw [hr] at hd
  have hd' : (p : ℤ) ^ (k + 1) ∣ (r - 5) * (r + 2) := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((r - 5) * (r + 2)) (p ^ (k + 1))).mp
      (by push_cast; exact hd)
  apply hrc h _ hj₄
  rw [hr]
  have cop (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) : IsCoprime ((p : ℤ) ^ (k + 1)) a := by
    have hp' : Nat.Coprime p a.natAbs := hp.coprime_iff_not_dvd.mpr (by
      intro h; exact ha (Int.natCast_dvd.mpr h))
    exact ((Int.isCoprime_iff_nat_coprime).2 (by simpa using hp')).pow_left
  by_cases ha : (p : ℤ) ∣ r - 5
  · left
    have hb : ¬ (p : ℤ) ∣ r + 2 := by
      intro hb
      have hh : (p : ℤ) ∣ (7 : ℤ) := by simpa only [show r + 2 - (r - 5) = 7 by ring] using dvd_sub hb ha
      exact h₇ (((Nat.dvd_prime (by decide : Nat.Prime 7)).mp (by exact_mod_cast hh)).resolve_left hp.ne_one)
    have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd (r - 5) (p ^ (k + 1))).2
      (by exact_mod_cast (cop _ hb).dvd_of_dvd_mul_right hd')
    push_cast at hf
    exact sub_eq_zero.mp hf
  · right
    have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd (r + 2) (p ^ (k + 1))).2
      (by exact_mod_cast (cop _ ha).dvd_of_dvd_mul_left hd')
    push_cast at hf
    exact eq_neg_of_add_eq_zero_left hf


private lemma neg_one_ne_one_zmod (n : ℕ) (hn : 2 < n) : (-1 : FA (ZMod n)) ≠ 1 := by
  intro h
  have h' := congrArg QuadraticAlgebra.re h
  simp only [re_neg, re_one] at h'
  have hz : (2 : ZMod n) = 0 := by linear_combination -h'
  have hd := (ZMod.natCast_eq_zero_iff 2 n).mp hz
  exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) hd)

private lemma neg_period {n t : ℕ} (h : X n ^ t = -1) : Pd n (2 * t) := by
  change X n ^ (2 * t) = 1
  rw [mul_comm, pow_mul, h]
  ring

private structure Ck (p k : ℕ) where
  size : ℕ
  pos : 0 < size
  shape :
    (orderOf (X (p ^ (k + 1))) = 2 * size ∧
      2 * size ∣ p ^ k * (p - 1)) ∨
    (orderOf (X (p ^ (k + 1))) = 4 * size ∧
      4 * size ∣ 2 * (p ^ k * (p + 1)) ∧
      ¬ (4 * size ∣ p ^ k * (p + 1)))

private lemma gc {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5) :
    Nonempty (Ck p k) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpk : 2 < p ^ (k + 1) := by
    have := Nat.le_self_pow (by omega : k + 1 ≠ 0) p
    omega
  let t := orderOf (X (p ^ (k + 1)))
  have ht : Pd (p ^ (k + 1)) t := pow_orderOf_eq_one _
  obtain ⟨a, ha⟩ := pe hpk ht
  have ha' : t = 2 * a := by omega
  have ha₁ : 0 < p ^ k := pow_pos hp.pos _
  rcases root_prime_pow (k := k) hp h₂ h₅ with hs | hi
  · have hd : t ∣ p ^ k * (p - 1) := orderOf_dvd_of_pow_eq_one hs
    have hne : t ≠ 0 := by
      intro hz
      rw [hz, zero_dvd_iff] at hd
      exact (mul_ne_zero ha₁.ne' (by omega)) hd
    exact ⟨⟨a, by omega, Or.inl ⟨ha', ha' ▸ hd⟩⟩⟩
  · have hd : t ∣ 2 * (p ^ k * (p + 1)) := orderOf_dvd_of_pow_eq_one (neg_period hi)
    have hnd : ¬ t ∣ p ^ k * (p + 1) := by
      intro h
      exact neg_one_ne_one_zmod _ hpk (hi.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
    obtain ⟨b, hb⟩ := hd
    have hodd : Odd b := by
      refine (Nat.even_or_odd b).resolve_left ?_
      rintro ⟨c, rfl⟩
      exact hnd ⟨c, by nlinarith⟩
    have he : Even (p + 1) := by
      obtain ⟨c, hc⟩ := hp.odd_of_ne_two h₂
      exact ⟨c + 1, by omega⟩
    have hfour : 4 ∣ t := by
      apply ((Nat.coprime_two_left.mpr hodd).pow_left (n := 2)).dvd_of_dvd_mul_right
      change 4 ∣ t * b
      rw [← hb]
      obtain ⟨c, hc⟩ := he
      exact ⟨p ^ k * c, by rw [hc]; ring⟩
    obtain ⟨u, hu⟩ := hfour
    have hne : t ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hb
      exact (show 0 < 2 * (p ^ k * (p + 1)) by positivity).ne' hb
    exact ⟨⟨u, by omega, Or.inr ⟨hu, hu ▸ ⟨b, hb⟩, hu ▸ hnd⟩⟩⟩

private lemma Ck.period {p k : ℕ} (c : Ck p k) : Pd (p ^ (k + 1)) (4 * c.size) := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  rcases c.shape with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    exact ⟨2, by ring⟩
  · rw [h]

private lemma Ck.bound {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (c : Ck p k) :
    2 * c.size ≤ p ^ k * (p + 1) := by
  rcases c.shape with ⟨_, h⟩ | ⟨_, h, _⟩
  · exact (Nat.le_of_dvd (mul_pos (pow_pos hp.pos _) (by have := hp.two_le; omega)) h).trans
      (Nat.mul_le_mul_left _ (by omega))
  · have := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos hp.pos _) (by omega))) h
    omega

private lemma Ck.bound_three {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (c : Ck p k) :
    3 * c.size ≤ 2 * p ^ (k + 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h := Nat.mul_le_mul_left (p ^ k) (show 3 * (p + 1) ≤ 4 * p by omega)
  rw [pow_succ]
  nlinarith [c.bound hp h₂]

private lemma Ck.bound_seven {p k : ℕ} (hp : p.Prime) (h₇ : 7 ≤ p) (c : Ck p k) :
    7 * c.size ≤ 4 * p ^ (k + 1) := by
  have h := Nat.mul_le_mul_left (p ^ k) (show 7 * (p + 1) ≤ 8 * p by omega)
  rw [pow_succ]
  nlinarith [c.bound hp (by omega)]

private lemma period_cert {n t : ℕ} (ht : 0 < t)
    (hr : Nat.fastFib (t - 1) % n = 1 % n) (hi : Nat.fastFib t % n = 0 % n) :
    Pd n t := by
  change X n ^ t = 1
  have hre : (X n ^ t).re = (Nat.fib (t - 1) : ZMod n) := by
    calc
      (X n ^ t).re = (X n ^ (t - 1 + 1)).re := by rw [Nat.sub_add_cancel ht]
      _ = _ := by
        rw [pow_succ, re_mul]
        simp only [show (X n).re = 0 from rfl, show (X n).im = 1 from rfl,
          mul_zero, mul_one, one_mul, zero_add, rpi]
  ext
  · rw [hre, re_one]
    simpa using (ZMod.natCast_eq_natCast_iff' (Nat.fib (t - 1)) 1 n).2 (by simpa only [Nat.fastFib_eq] using hr)
  · rw [rpi, im_one]
    simpa using (ZMod.natCast_eq_natCast_iff' (Nat.fib t) 0 n).2 (by simpa only [Nat.fastFib_eq] using hi)

private lemma rem_hit {n j t : ℕ} (hp : Pd n t) : Hs n j ↔ Hs n (j % t) := by
  have hp' : Pd n (t * (j / t)) := pdv hp (dvd_mul_right _ _)
  have he := hit_of_period (j := j % t) hp'
  simpa only [Nat.mod_add_div] using he

private def rc (n : ℕ) (a : FA ℕ) : FA ℕ :=
  ⟨a.re % n, a.im % n⟩

@[simp] private lemma coeffMap_reduceCoeffs (n : ℕ) (a : FA ℕ) :
    cm (Nat.castRingHom (ZMod n)) (rc n a) =
      cm (Nat.castRingHom (ZMod n)) a := by
  ext <;> simp [rc, ZMod.natCast_mod]

private def fr (n j : ℕ) : FA ℕ :=
  Nat.binaryRec (rc n (1 : FA ℕ)) (fun b _ a =>
    rc n (if b then a * a * rt ℕ else a * a)) j

private lemma fibResidues_correct (n j : ℕ) :
    cm (Nat.castRingHom (ZMod n)) (fr n j) = X n ^ j := by
  induction j using Nat.binaryRec with
  | zero => simp [fr]
  | bit b j ih =>
    have he : fr n (Nat.bit b j) =
        rc n (if b then fr n j * fr n j * rt ℕ
          else fr n j * fr n j) := by
      rw [fr, Nat.binaryRec_eq]
      · rfl
      · left
        ext <;> simp [rc, re_one, im_one, Nat.mod_mul_mod]
    rw [he, coeffMap_reduceCoeffs]
    cases b <;> simp [Nat.bit, map_mul, ih, pow_add, two_mul]

private def fh (n j : ℕ) : Prop := n ∣ (fr n j).im + 3

private instance fastHitsDecidable (n j : ℕ) : Decidable (fh n j) :=
  inferInstanceAs (Decidable (n ∣ (fr n j).im + 3))

private lemma fastHits_iff {n j : ℕ} : fh n j ↔ Hs n j := by
  have h := congrArg QuadraticAlgebra.im (fibResidues_correct n j)
  rw [coeffMap_im, Nat.coe_castRingHom, rpi] at h
  change n ∣ (fr n j).im + 3 ↔ n ∣ Nat.fib j + 3
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_add, h]

private def ea (n : ℕ) : ℕ :=
  if n = 49 then 12 else if n = 148 then 67 else if n = 897 then 220 else 0

private def cs (n : ℕ) : Bool :=
  decide (n < 5) || !decide (fh n (n - 5)) ||
    decide n.Prime || (decide (ea n < n - 5) && decide (fh n (ea n)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma fb (b : ℕ) (hb : b < 5) :
    (List.range 50).all (fun i ↦ cs (50 * b + i)) = true := by
  interval_cases b <;> rfl

private lemma css {n : ℕ} (h : cs n = true) (h₅ : 5 ≤ n)
    (hh : Hs n (n - 5)) (hl : ∀ j < n - 5, ¬ Hs n j) : n.Prime := by
  have hc : n < 5 ∨ ¬ Hs n (n - 5) ∨ n.Prime ∨
      (ea n < n - 5 ∧ Hs n (ea n)) := by
    simpa [cs, fastHits_iff, or_assoc] using h
  rcases hc with h | h | h | ⟨hj, hf⟩
  · omega
  · exact (h hh).elim
  · exact h
  · exact (hl _ hj hf).elim

private lemma fc {n : ℕ} (hn : n < 250) (h₅ : 5 ≤ n)
    (hh : Hs n (n - 5)) (hl : ∀ j < n - 5, ¬ Hs n j) : n.Prime := by
  apply css _ h₅ hh hl
  have h := List.all_eq_true.mp (fb (n / 50) (by omega))
    (n % 50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa only [Nat.mod_add_div, Nat.add_comm (50 * (n / 50))] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma spp {a b : ℕ} (ha : a < 50) (hb : b = 9 ∨ b = 27 ∨ b = 49) :
    cs (a * b) = true := by
  have h : (List.range 50).all (fun i ↦ cs (i * b)) = true := by
    rcases hb with rfl | rfl | rfl <;> rfl
  exact List.all_eq_true.mp h a (List.mem_range.mpr ha)

set_option maxRecDepth 10000 in
private lemma ff {n : ℕ} (hn : 9 ≤ n) (hh : Hs n (n - 5)) :
    ¬ 5 ∣ n ∧ ¬ 81 ∣ n ∧ ¬ 343 ∣ n ∧ (Even n → ¬ 3 ∣ n ∧ ¬ 8 ∣ n) := by
  have no5 : ¬ 5 ∣ n := by
    intro hd
    have hf : 5 ∣ Nat.fib (n - 5) := by
      have h : 5 ∣ n - 5 := Nat.dvd_sub hd (dvd_refl 5)
      simpa [show Nat.fib 5 = 5 by decide] using Nat.fib_dvd _ _ h
    have h := Nat.dvd_sub (hd.trans hh) hf
    simp at h
  have no81 : ¬ 81 ∣ n := by
    intro hd
    have h := (rem_hit (n := 81) (t := 216) (period_cert (by decide) (by decide) (by decide))).1 (hd.trans hh)
    have hmod : (n - 5) % 216 % 27 = 22 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 216)]
      have hz := Nat.mod_eq_zero_of_dvd hd
      omega
    have test : ∀ i : Fin 8, ¬ fh 81 (27 * i.val + 22) := by decide
    let r := (n - 5) % 216
    have hr : r < 216 := Nat.mod_lt _ (by decide)
    have hrep : r = 27 * (r / 27) + 22 := by omega
    change Hs 81 r at h
    rw [hrep] at h
    exact test ⟨r / 27, by omega⟩ (fastHits_iff.mpr h)
  have no343 : ¬ 343 ∣ n := by
    intro hd
    have h := (rem_hit (n := 343) (t := 784) (period_cert (by decide) (by decide) (by decide))).1 (hd.trans hh)
    have hmod : (n - 5) % 784 % 49 = 44 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 49 ∣ 784)]
      have hz := Nat.mod_eq_zero_of_dvd hd
      omega
    have test : ∀ i : Fin 16, ¬ fh 343 (49 * i.val + 44) := by decide
    let r := (n - 5) % 784
    have hr : r < 784 := Nat.mod_lt _ (by decide)
    have hrep : r = 49 * (r / 49) + 44 := by omega
    change Hs 343 r at h
    rw [hrep] at h
    exact test ⟨r / 49, by omega⟩ (fastHits_iff.mpr h)
  refine ⟨no5, no81, no343, fun he ↦ ⟨?_, ?_⟩⟩
  · intro hd
    have h := (rem_hit (n := 3) (t := 8) (period_cert (by decide) (by decide) (by decide))).1 (hd.trans hh)
    have test : ∀ i : Fin 8, Odd i.val → ¬ 3 ∣ Nat.fastFib i.val + 3 := by decide
    obtain ⟨a, ha⟩ := he
    have ho : Odd ((n - 5) % 8) := by
      rw [Nat.odd_iff]
      omega
    rw [Hs, ← Nat.fastFib_eq] at h
    exact test ⟨(n - 5) % 8, Nat.mod_lt _ (by decide)⟩ ho h
  · intro hd
    have h := (rem_hit (n := 8) (t := 12) (period_cert (by decide) (by decide) (by decide))).1 (hd.trans hh)
    have hd' : 3 ∣ n := by
      by_contra hnd
      have hz := Nat.mod_eq_zero_of_dvd hd
      have hrem : (n - 5) % 12 = 3 ∨ (n - 5) % 12 = 11 := by
        rw [Nat.dvd_iff_mod_eq_zero] at hnd
        omega
      change 8 ∣ Nat.fib ((n - 5) % 12) + 3 at h
      rcases hrem with hj | hj <;> rw [hj] at h <;> exact (by decide : ¬ 8 ∣ Nat.fib _ + 3) h
    have h := (rem_hit (n := 3) (t := 8) (period_cert (by decide) (by decide) (by decide))).1 (hd'.trans hh)
    have hr : (n - 5) % 8 = 3 := by have := Nat.mod_eq_zero_of_dvd hd; omega
    rw [Hs, hr] at h
    exact (by decide : ¬ 3 ∣ Nat.fib 3 + 3) h

private lemma rpi2 {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5)
    (k : ℕ) : X p ^ (p ^ k) = X p ∨ X p ^ (p ^ k) = star (X p) := by
  have hs : star (X p) * X p = -1 := by
    ext <;> norm_num [rt, star, re_one, im_one]
  have h : X p ^ p = X p ∨ X p ^ p = star (X p) := by
    rcases rp hp h₂ h₅ with h | h
    · exact Or.inl (by
        calc
          X p ^ p = X p ^ (p - 1 + 1) := congrArg (X p ^ ·) (by have := hp.pos; omega)
          _ = _ := by rw [pow_succ, h, one_mul])
    · right
      apply root_pow_cancel 1
      rw [pow_one, ← pow_succ, h, hs]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ p k, pow_mul]
    rcases ih with he | he
    · rwa [he]
    · rw [he, ← star_pow]
      rcases h with hh | hh
      · right
        rw [hh]
      · left
        rw [hh, star_star]

set_option maxRecDepth 4000 in
private lemma tpp {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5)
    (hn : 5 ≤ 2 * p ^ (k + 1)) (hh : Hs (2 * p ^ (k + 1)) (2 * p ^ (k + 1) - 5)) :
    False := by
  let j := 2 * p ^ (k + 1) - 5
  have he : j + 5 = 2 * p ^ (k + 1) := by dsimp [j]; omega
  have hd : p ∣ 2 * p ^ (k + 1) := (dvd_pow_self _ (by omega : k + 1 ≠ 0)).trans (dvd_mul_left _ _)
  have hf : (X p ^ j).im = -3 := ch.mp (hd.trans hh)
  have c (a : ℕ) (ha : (X p ^ j).im = (a : ZMod p)) : p ∣ a + 3 := by
    apply (ZMod.natCast_eq_zero_iff (a + 3) p).mp
    rw [Nat.cast_add, ← ha, hf]
    simp
  have hx := rpi2 hp h₂ h₅ (k + 1)
  have hstar : star (X p) = -(X p - 1) := by
    ext <;> simp [rt, star, re_one, im_one]
  rcases hx with hx | hx
  · have h : X p ^ (j + 5) = X p ^ 2 := by rw [he, mul_comm 2, pow_mul, hx]
    have h' : X p ^ (j + 3) = 1 := by
      apply root_pow_cancel 2
      rw [← pow_add, show j + 3 + 2 = j + 5 by omega, h, one_mul]
    have h'' : X p ^ j = (X p - 1) ^ 3 := by
      apply root_pow_cancel 3
      rw [← pow_add, h', ← mul_pow]
      have hu := (ru (ZMod p)).inv_val
      change (X p - 1) * X p = 1 at hu
      rw [hu, one_pow]
    have hp5 : p ∣ 5 := c 2 (by rw [h'']; norm_num [Nat.cast_ofNat, rt, pow_succ, re_one, im_one])
    exact h₅ (((Nat.dvd_prime (by decide : Nat.Prime 5)).1 hp5).resolve_left hp.ne_one)
  · have h : X p ^ (j + 5) = (X p - 1) ^ 2 := by
      rw [he, mul_comm 2, pow_mul, hx, hstar]
      ring
    have hu := (ru (ZMod p)).inv_val
    change (X p - 1) * X p = 1 at hu
    have h' : X p ^ (j + 7) = 1 := by
      rw [show j + 7 = j + 5 + 2 by omega, pow_add, h, ← mul_pow, hu, one_pow]
    have h'' : X p ^ j = (X p - 1) ^ 7 := by
      apply root_pow_cancel 7
      rw [← pow_add, h', ← mul_pow, hu, one_pow]
    have hp16 : p ∣ 16 := c 13 (by rw [h'']; norm_num [Nat.cast_ofNat, rt, pow_succ, re_one, im_one])
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hp16 : p ∣ 2 ^ 4)
    exact h₂ (((Nat.dvd_prime Nat.prime_two).1 hp2).resolve_left hp.ne_one)


private lemma cc {a b u v : ℕ} (hc : a.Coprime b)
    (ha : Pd a (4 * u)) (hb : Pd b (4 * v)) : Pd (a * b) (4 * (u * v)) :=
  pcm hc
    (pdv ha ⟨v, by ring⟩)
    (pdv hb ⟨u, by ring⟩)

private structure PP where
  p : ℕ
  k : ℕ
  hp : p.Prime
  h₂ : p ≠ 2
  h₅ : p ≠ 5
  clock : Ck p k

private def PP.v (a : PP) := a.p ^ (a.k + 1)

private def PP.u (a : PP) := a.clock.size

private lemma PP.pos (a : PP) : 0 < a.u := a.clock.pos

private lemma PP.period (a : PP) : Pd a.v (4 * a.u) := a.clock.period

private lemma PP.bound (a : PP) : 3 * a.u ≤ 2 * a.v :=
  a.clock.bound_three a.hp a.h₂

private lemma PP.bound' (a : PP) (h : ¬ 3 ∣ a.v) : 7 * a.u ≤ 4 * a.v := by
  have h₃ : a.p ≠ 3 := by
    intro he
    apply h
    change 3 ∣ a.p ^ (a.k + 1)
    rw [he]
    exact dvd_pow_self _ (by omega)
  apply a.clock.bound_seven a.hp
  have hp := a.hp
  have he₂ := a.h₂
  have he₅ := a.h₅
  have h := hp.two_le
  by_contra! hl
  generalize hq : a.p = q at *
  interval_cases q <;> first | contradiction | (norm_num at hp)

private lemma PP.odd (a : PP) : Odd a.v :=
  (a.hp.odd_of_ne_two a.h₂).pow

private inductive Pt : ℕ → Type where
  | one : Pt 1
  | single (a : PP) : Pt a.v
  | double (a b : PP) (hc : a.v.Coprime b.v) : Pt (a.v * b.v)
  | many {n : ℕ} (u : ℕ) (hu : 0 < u) (hb : 9 * u ≤ 2 * n) (hp : Pd n (4 * u)) : Pt n

private lemma Pt.weak {n : ℕ} (s : Pt n) :
    ∃ u, 0 < u ∧ u ≤ n ∧ Pd n (4 * u) := by
  cases s with
  | one => exact ⟨1, by decide, by decide, period_cert (by decide) (by decide) (by decide)⟩
  | single a => exact ⟨a.u, a.pos, by have := a.bound; omega, a.period⟩
  | double a b hc =>
    exact ⟨a.u * b.u, Nat.mul_pos a.pos b.pos,
      Nat.mul_le_mul (by have := a.bound; omega) (by have := b.bound; omega),
      cc hc a.period b.period⟩
  | many u hu hb hp => exact ⟨u, hu, by omega, hp⟩

private lemma nct {a b : ℕ} (hc : a.Coprime b) :
    (¬ 3 ∣ a) ∨ ¬ 3 ∣ b := by
  by_contra! h
  have h' := Nat.dvd_gcd h.1 h.2
  rw [hc.gcd_eq_one] at h'
  norm_num at h'

private lemma tb (a b c : PP) (hab : a.v.Coprime b.v)
    (hac : a.v.Coprime c.v) (hbc : b.v.Coprime c.v) :
    9 * (a.u * (b.u * c.u)) ≤ 2 * (a.v * (b.v * c.v)) := by
  have calc_bound (a b c : PP) (ha : ¬ 3 ∣ a.v) (hb : ¬ 3 ∣ b.v) :
      9 * (a.u * (b.u * c.u)) ≤ 2 * (a.v * (b.v * c.v)) := by
    have h := Nat.mul_le_mul (a.bound' ha) (Nat.mul_le_mul (b.bound' hb) c.bound)
    nlinarith only [h, Nat.zero_le (a.v * (b.v * c.v))]
  by_cases ha : 3 ∣ a.v
  · have hb := (nct hab).resolve_left (by simpa using ha)
    have hc := (nct hac).resolve_left (by simpa using ha)
    simpa [mul_left_comm, mul_comm, mul_assoc] using calc_bound b c a hb hc
  · rcases nct hbc with hb | hc
    · exact calc_bound a b c ha hb
    · simpa [mul_left_comm, mul_comm, mul_assoc] using calc_bound a c b ha hc

private lemma pmm {a b u : ℕ} (hc : a.Coprime b)
    (hu : 0 < u) (hb : 9 * u ≤ 2 * a) (hp : Pd a (4 * u)) (s : Pt b) :
    Nonempty (Pt (a * b)) := by
  obtain ⟨v, hv, hvb, hper⟩ := s.weak
  have h := Nat.mul_le_mul hb hvb
  exact ⟨.many (u * v) (Nat.mul_pos hu hv) (by nlinarith only [h])
    (cc hc hp hper)⟩

private lemma gp (n : ℕ) : Odd n → ¬ 5 ∣ n → Nonempty (Pt n) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    intro ho h₅
    cases e with
    | zero => simpa using (show Nonempty (Pt 1) from ⟨.one⟩)
    | succ k =>
      have h₂ : p ≠ 2 := by
        intro he
        subst p
        have hd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self _ (by omega)
        exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
      have h₅' : p ≠ 5 := by
        intro he
        subst p
        exact h₅ (dvd_pow_self _ (by omega))
      obtain ⟨c⟩ := gc (k := k) hp h₂ h₅'
      exact ⟨.single ⟨p, k, hp, h₂, h₅', c⟩⟩
  | coprime a b ha hb hc ia ib =>
    intro ho h₅
    have hodd := Nat.odd_mul.mp ho
    obtain ⟨sa⟩ := ia hodd.1 (fun h ↦ h₅ (h.trans (dvd_mul_right _ _)))
    obtain ⟨sb⟩ := ib hodd.2 (fun h ↦ h₅ (h.trans (dvd_mul_left _ _)))
    cases sa with
    | one => omega
    | many u hu hl hp => exact pmm hc hu hl hp sb
    | single x =>
      cases sb with
      | one => omega
      | single y => exact ⟨.double x y hc⟩
      | many v hv hl hp => simpa only [mul_comm] using pmm hc.symm hv hl hp (.single x)
      | double y z hyz =>
        have H := tb x y z (Nat.coprime_mul_iff_right.mp hc).1 (Nat.coprime_mul_iff_right.mp hc).2 hyz
        exact ⟨.many (x.u * (y.u * z.u)) (by have := x.pos; have := y.pos; have := z.pos; positivity)
          H (cc hc x.period (cc hyz y.period z.period))⟩
    | double x y hxy =>
      cases sb with
      | one => omega
      | many v hv hl hp =>
        simpa only [mul_comm] using pmm hc.symm hv hl hp (.double x y hxy)
      | single z =>
        have H := tb z x y (Nat.coprime_mul_iff_right.mp hc.symm).1 (Nat.coprime_mul_iff_right.mp hc.symm).2 hxy
        simpa only [mul_comm] using
          (show Nonempty (Pt (z.v * (x.v * y.v))) from
            ⟨.many (z.u * (x.u * y.u)) (by have := x.pos; have := y.pos; have := z.pos; positivity)
              H (cc hc.symm z.period (cc hxy x.period y.period))⟩)
      | double z w hzw =>
        have hzx := (Nat.coprime_mul_iff_left.mp hc.symm).1
        have H := tb z x y (Nat.coprime_mul_iff_right.mp hzx).1 (Nat.coprime_mul_iff_right.mp hzx).2 hxy
        have hm := Nat.mul_le_mul H (show w.u ≤ w.v by have := w.bound; omega)
        have hper := cc hc (cc hxy x.period y.period) (cc hzw z.period w.period)
        exact ⟨.many ((x.u * y.u) * (z.u * w.u))
          (by have := x.pos; have := y.pos; have := z.pos; have := w.pos; positivity)
          (by nlinarith only [hm]) hper⟩


private lemma even_part {d m : ℕ} (hd : d = 2 ∨ d = 4) (hm : Odd m)
    (hn : 250 ≤ d * m) (h₃ : ¬ 3 ∣ d * m) (h₅ : ¬ 5 ∣ d * m)
    (hh : Hs (d * m) (d * m - 5)) (hl : ∀ j < d * m - 5, ¬ Hs (d * m) j) :
    False := by
  have hc : d.Coprime m := by
    rcases hd with rfl | rfl
    · exact Nat.coprime_two_left.mpr hm
    · exact (Nat.coprime_two_left.mpr hm).pow_left (n := 2)
  have he : Even (d * m) := by
    rcases hd with rfl | rfl
    · exact ⟨m, by omega⟩
    · exact ⟨2 * m, by omega⟩
  have common (u : ℕ) (hu : 0 < u) (hp : Pd m (4 * u)) : 2 * (d * m - 5) ≤ 12 * u := by
    have hd' : Pd d 6 := by rcases hd with rfl | rfl <;> exact period_cert (by decide) (by decide) (by decide)
    exact lpe (by omega) he hh hl (by omega)
      (pcm hc (pdv hd' ⟨2*u, by ring⟩) (pdv hp ⟨3, by ring⟩))
  have hn₃ : ¬ 3 ∣ m := fun h ↦ h₃ (h.trans (dvd_mul_left _ _))
  obtain ⟨s⟩ := gp m hm (fun h ↦ h₅ (h.trans (dvd_mul_left _ _)))
  cases s with
  | one => rcases hd with rfl | rfl <;> simp at hn
  | single a =>
    rcases hd with rfl | rfl
    · exact tpp a.hp a.h₂ a.h₅ (show 5 ≤ 2 * a.v by omega) hh
    · have h := common a.u a.pos a.period
      have h' := a.bound' hn₃
      omega
  | double a b hc' =>
    have h := common (a.u * b.u) (Nat.mul_pos a.pos b.pos) (cc hc' a.period b.period)
    have hb := Nat.mul_le_mul
      (a.bound' (fun h ↦ hn₃ (h.trans (dvd_mul_right _ _))))
      (b.bound' (fun h ↦ hn₃ (h.trans (dvd_mul_left _ _))))
    have H : 49 * (a.u * b.u) ≤ 16 * (a.v * b.v) := by nlinarith only [hb]
    rcases hd with rfl | rfl <;> omega
  | many u hu hb hp =>
    have h := common u hu hp
    rcases hd with rfl | rfl <;> omega

private lemma ec {n : ℕ} (hn : 250 ≤ n) (he : Even n)
    (h₃ : ¬ 3 ∣ n) (h₅ : ¬ 5 ∣ n) (h₈ : ¬ 8 ∣ n)
    (hh : Hs n (n - 5)) (hl : ∀ j < n - 5, ¬ Hs n j) : False := by
  rw [Nat.dvd_iff_mod_eq_zero] at h₈
  obtain ⟨x, hx⟩ := he
  by_cases h : 4 ∣ n
  · obtain ⟨m, hm⟩ := h
    have ho : Odd m := by rw [Nat.odd_iff]; omega
    rw [hm] at hn h₃ h₅ hh hl
    exact even_part (Or.inr rfl) ho hn h₃ h₅ hh hl
  · rw [Nat.dvd_iff_mod_eq_zero] at h
    have ho : Odd x := by rw [Nat.odd_iff]; omega
    have he : n = 2 * x := by omega
    rw [he] at hn h₃ h₅ hh hl
    exact even_part (Or.inl rfl) ho hn h₃ h₅ hh hl

private lemma odd_index (n : ℕ) (hn : 9 ≤ n) (ho : Odd n) : Even (n - 5) := by
  obtain ⟨a, ha⟩ := ho
  exact ⟨a - 2, by omega⟩

private lemma spc (a : PP) {n : ℕ}
    (hn : 9 ≤ n) (ho : Odd n) (hh : Hs n (n - 5)) (hd : a.v ∣ n)
    (h₈₁ : ¬ 81 ∣ n) (h₃₄₃ : ¬ 343 ∣ n) :
    a.k = 0 ∨ a.v ≤ 49 ∨ 5 * a.u ≤ a.v := by
  by_cases hk : a.k = 0
  · exact Or.inl hk
  right
  by_cases h₃ : a.p = 3
  · left
    have hk' : a.k + 1 ≤ 3 := by
      by_contra! hf
      apply h₈₁
      apply (show 81 ∣ a.v from ?_).trans hd
      dsimp [PP.v]
      rw [h₃]
      exact pow_dvd_pow 3 (show 4 ≤ a.k + 1 by omega)
    change a.p ^ (a.k + 1) ≤ 49
    rw [h₃]
    exact (Nat.pow_le_pow_right (by decide) hk').trans (by decide)
  by_cases h₇ : a.p = 7
  · left
    have hk' : a.k + 1 ≤ 2 := by
      by_contra! hf
      apply h₃₄₃
      apply (show 343 ∣ a.v from ?_).trans hd
      dsimp [PP.v]
      rw [h₇]
      exact pow_dvd_pow 7 (show 3 ≤ a.k + 1 by omega)
    change a.p ^ (a.k + 1) ≤ 49
    rw [h₇]
    exact Nat.pow_le_pow_right (by decide) hk'
  right
  have hd' : a.p ∣ n := (dvd_pow_self _ (by omega : a.k + 1 ≠ 0)).trans hd
  have hnd1 : ¬ a.p ∣ n - 1 := by
    intro h
    have h' : a.p ∣ 1 := by
      convert Nat.dvd_sub hd' h using 1 <;> omega
    exact a.hp.ne_one (Nat.dvd_one.mp h')
  have hnd2 : ¬ a.p ∣ 2 * (n - 9) := by
    intro h
    rcases a.hp.dvd_mul.mp h with h | h
    · exact a.h₂ (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left a.hp.ne_one)
    · have h' : a.p ∣ 9 := by convert Nat.dvd_sub hd' h using 1 <;> omega
      have h'' : a.p ∣ 3 := a.hp.dvd_of_dvd_pow (show a.p ∣ 3 ^ 2 from h')
      exact h₃ (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h'').resolve_left a.hp.ne_one)
  let t := orderOf (X a.v)
  have ht : t.Coprime (a.p ^ a.k) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, a.hp.coprime_iff_not_dvd]
    intro hp
    have h := hit_choice a.hp h₇ (odd_index n hn ho) (hd.trans hh) (by omega)
    rcases h with h | h
    · have he : t ∣ n - 1 := by
        have h' : orderOf (X (a.p ^ (a.k + 1))) ∣ n - 5 + 4 := orderOf_dvd_of_pow_eq_one h
        rwa [show n - 5 + 4 = n - 1 by omega] at h'
      exact hnd1 (Nat.dvd_trans hp he)
    · have he : t ∣ 2 * (n - 9) := by
        have h' : orderOf (X (a.p ^ (a.k + 1))) ∣ 2 * (n - 5 - 4) := orderOf_dvd_of_pow_eq_one (neg_period h)
        rwa [show n - 5 - 4 = n - 9 by omega] at h'
      exact hnd2 (Nat.dvd_trans hp he)
  have hp7 : 7 ≤ a.p := by
    have hp := a.hp
    have h₂ := a.h₂
    have h₅ := a.h₅
    have h := a.hp.two_le
    by_contra! he
    generalize he' : a.p = p at *
    interval_cases p <;> first | contradiction | (norm_num at hp)
  have hup : a.u ≤ a.p + 1 := by
    rcases a.clock.shape with ⟨ho', h⟩ | ⟨ho', h, _⟩
    · have h' : t ∣ a.p - 1 := ht.dvd_of_dvd_mul_left (by
        change orderOf (X (a.p ^ (a.k + 1))) ∣ _
        rwa [ho'])
      rw [show t = 2 * a.u from ho'] at h'
      have := Nat.le_of_dvd (by omega : 0 < a.p - 1) h'
      omega
    · have h' : t ∣ 2 * (a.p + 1) := ht.dvd_of_dvd_mul_left (by
        change orderOf (X (a.p ^ (a.k + 1))) ∣ _
        rw [ho', show a.p ^ a.k * (2 * (a.p + 1)) = 2 * (a.p ^ a.k * (a.p + 1)) by ring]
        exact h)
      rw [show t = 4 * a.u from ho'] at h'
      have := Nat.le_of_dvd (by omega : 0 < 2 * (a.p + 1)) h'
      omega
  change 5 * a.u ≤ a.p ^ (a.k + 1)
  have hm := Nat.pow_le_pow_right a.hp.pos (show 2 ≤ a.k + 1 by omega)
  nlinarith [Nat.mul_le_mul_right a.p hp7]

private lemma odd_short_clock {a b : PP} (hn : 250 ≤ a.v * b.v)
    (hc : a.v.Coprime b.v) (hl : ∀ j < a.v * b.v - 5, ¬ Hs (a.v * b.v) j)
    {t : ℕ} (ht : 0 < t) (ha : Pd a.v t) (hb : Pd b.v t)
    (hbnd : 9 * t ≤ 8 * (a.v * b.v)) : False := by
  have := lp (by omega) hl ht (pcm hc ha hb)
  omega


private lemma obs {a b : PP} (hn : 250 ≤ a.v * b.v)
    (hc : a.v.Coprime b.v) (hl : ∀ j < a.v * b.v - 5, ¬ Hs (a.v * b.v) j)
    (hk : b.k = 0) (hb : 2 * b.u ∣ b.p - 1 ∨ 2 * b.u ∣ b.p + 1) :
    2 * b.u = b.p - 1 ∨ 2 * b.u = b.p + 1 := by
  by_contra! hn'
  have hval : b.v = b.p := by simp [PP.v, hk]
  have h : 4 * b.u ≤ b.p + 1 := by
    rcases hb with hb | hb
    · obtain ⟨x, hx⟩ := hb
      have hp := b.hp.two_le
      have hu := b.pos
      have hx' : 2 ≤ x := by
        by_contra! hf
        interval_cases x <;> simp_all <;> omega
      have hh := Nat.mul_le_mul_left (2 * b.u) hx'
      omega
    · obtain ⟨x, hx⟩ := hb
      have hu := b.pos
      have hx' : 2 ≤ x := by
        by_contra! hf
        interval_cases x <;> simp_all <;> omega
      have hh := Nat.mul_le_mul_left (2 * b.u) hx'
      omega
  have hh := Nat.mul_le_mul a.bound h
  have hl' := lp (by omega) hl (show 0 < 4 * (a.u * b.u) by
    have := a.pos; have := b.pos; positivity) (cc hc a.period b.period)
  have hq := b.hp.two_le
  have hp7 : 3 ≤ b.p := by have := b.h₂; omega
  have hm := Nat.mul_le_mul_left a.v (show 3 * (b.p + 1) ≤ 4 * b.p by omega)
  rw [hval] at hl' hn
  have H : 9 * (4 * (a.u * b.u)) ≤ 8 * (a.v * b.p) := by nlinarith only [hh, hm]
  omega

private lemma op {a b : PP} (hn : 250 ≤ a.v * b.v)
    (hc : a.v.Coprime b.v) (hlt : a.v < b.v)
    (hh : Hs (a.v * b.v) (a.v * b.v - 5))
    (hl : ∀ j < a.v * b.v - 5, ¬ Hs (a.v * b.v) j)
    (h₈₁ : ¬ 81 ∣ a.v * b.v) (h₃₄₃ : ¬ 343 ∣ a.v * b.v) :
    False := by
  let n := a.v * b.v
  have ha : 3 ≤ a.v := by
    have hp := a.hp.two_le
    have h₂ := a.h₂
    change 3 ≤ a.p ^ (a.k + 1)
    exact (show 3 ≤ a.p by omega).trans (Nat.le_self_pow (by omega) _)
  have hn' : 9 ≤ n := by omega
  have ho : Odd n := a.odd.mul b.odd
  have hsmall (h : 5 * b.u ≤ b.v ∨ 5 * a.u ≤ a.v) : False := by
    apply odd_short_clock hn hc hl (t := 4 * (a.u * b.u)) (by have := a.pos; have := b.pos; positivity)
      (pdv a.period ⟨b.u, by ring⟩) (pdv b.period ⟨a.u, by ring⟩)
    rcases h with h | h
    · have H := Nat.mul_le_mul a.bound h
      nlinarith only [H, Nat.zero_le (a.v * b.v)]
    · have H := Nat.mul_le_mul h b.bound
      nlinarith only [H, Nat.zero_le (a.v * b.v)]
  have hk : b.k = 0 := by
    rcases spc b hn' ho hh (dvd_mul_left _ _) h₈₁ h₃₄₃ with h | h | h
    · exact h
    · by_contra hk
      have h2 : b.p ^ 2 ≤ b.v := Nat.pow_le_pow_right b.hp.pos (by omega)
      have hp7 : b.p ≤ 7 := by
        by_contra! hp7
        have : 64 ≤ b.p ^ 2 := by nlinarith
        omega
      have hp3 : 3 ≤ b.p := by have := b.hp.two_le; have := b.h₂; omega
      have hk4 : b.k ≤ 3 := by
        by_contra! he
        have hge := (Nat.pow_le_pow_left hp3 5).trans
          (Nat.pow_le_pow_right b.hp.pos (show 5 ≤ b.k + 1 by omega))
        change 3 ^ 5 ≤ b.v at hge
        omega
      have hval : b.v = 9 ∨ b.v = 27 ∨ b.v = 49 := by
        have h5 := b.h₅
        have hp := b.hp
        dsimp [PP.v] at *
        generalize hb : b.p = q at *
        generalize he : b.k = k at *
        interval_cases q <;> interval_cases k <;> norm_num at *
      have hp := css (spp (by omega) hval) (by omega) hh hl
      rcases (Nat.dvd_prime hp).mp (dvd_mul_right a.v b.v) with h' | h'
      · omega
      · have hb' : 1 < b.v := by omega
        have hmul := Nat.mul_lt_mul_of_pos_left hb' (by omega : 0 < a.v)
        omega
    · exact (hsmall (Or.inl h)).elim
  have hv : b.v = b.p := by simp [PP.v, hk]
  have hb₇ : b.p ≠ 7 := by
    intro he
    have hb' : b.v = 7 := hv.trans he
    rw [hb'] at hn
    omega
  have ht := hit_choice (k := 0) b.hp hb₇ (odd_index n hn' ho)
    (show Hs (b.p ^ (0 + 1)) (n - 5) from by simpa [← hv] using (show Hs b.v (n - 5) from (dvd_mul_left _ _).trans hh))
    (by omega)
  have ht' : Pd b.p (n - 1) ∨ X b.p ^ (n - 9) = -1 := by
    have hp1 : b.p ^ (0 + 1) = b.p := by simp
    rw [hp1, show n - 5 + 4 = n - 1 by omega, show n - 5 - 4 = n - 9 by omega] at ht
    exact ht
  have short (h : Pd a.v (2 * (a.u * b.u))) (h' : Pd b.v (2 * (a.u * b.u))) : False :=
    odd_short_clock hn hc hl (by have := a.pos; have := b.pos; positivity) h h'
      (by nlinarith only [Nat.mul_le_mul a.bound b.bound])
  have Hn : n = a.v * b.p := by dsimp [n]; rw [← hv]
  rcases b.clock.shape with ⟨hb, hd⟩ | ⟨hb, hd, hnd⟩
  · have hd' : 2 * b.u ∣ b.p - 1 := by simpa [hk, PP.u] using hd
    have hf := obs hn hc hl hk (Or.inl hd')
    have hf' : 2 * b.u = b.p - 1 := hf.resolve_right
      (fun h ↦ by have := Nat.le_of_dvd (by omega : 0 < b.p - 1) hd'; omega)
    have horder : orderOf (X b.p) = 2 * b.u := by
      rw [← hv]
      exact hb
    have hp : Pd b.v (2 * (a.u * b.u)) := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      change orderOf (X (b.p ^ (b.k + 1))) ∣ _
      rw [hb]
      exact ⟨a.u, by dsimp [PP.u]; ring⟩
    have hob : Odd b.u := by
      refine (Nat.even_or_odd _).resolve_left (fun h ↦ ?_)
      obtain ⟨c, hc'⟩ := h
      apply short _ hp
      exact pdv a.period ⟨c, by rw [hc']; ring⟩
    rcases ht' with ht' | ht'
    · have h1 : b.p - 1 ∣ n - 1 := by
        rw [← hf', ← horder]
        exact orderOf_dvd_of_pow_eq_one ht'
      have h2 : b.p - 1 ∣ n - a.v := by
        rw [Hn, show a.v * b.p - a.v = a.v * (b.p - 1) by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]]
        exact dvd_mul_left _ _
      have haN : a.v ≤ n := Nat.le_of_dvd (by omega) (dvd_mul_right _ _)
      have h3 := Nat.dvd_sub h1 h2
      rw [show n - 1 - (n - a.v) = a.v - 1 by omega] at h3
      have := Nat.le_of_dvd (by omega : 0 < a.v - 1) h3
      omega
    · have h : 2 * b.u ∣ 2 * (n - 9) := horder ▸ orderOf_dvd_of_pow_eq_one (neg_period ht')
      have h' : b.u ∣ n - 9 := (Nat.dvd_of_mul_dvd_mul_left (by decide) h)
      have he : 2 ∣ n - 9 := by
        obtain ⟨r, hr⟩ := ho
        exact ⟨r - 4, by omega⟩
      have h'' : 2 * b.u ∣ n - 9 := (Nat.coprime_two_left.mpr hob).mul_dvd_of_dvd_of_dvd he h'
      have hP := orderOf_dvd_iff_pow_eq_one.mp (horder.symm ▸ h'')
      exact neg_one_ne_one_zmod _ (by omega) (ht'.symm.trans hP)
  · have hd' : 2 * b.u ∣ b.p + 1 := by
      apply Nat.dvd_of_mul_dvd_mul_left (k := 2) (by decide)
      simpa [hk, PP.u, ← mul_assoc, show 2 * 2 = 4 by decide] using hd
    have hf := obs hn hc hl hk (Or.inr hd')
    have hf' : 2 * b.u = b.p + 1 := hf.resolve_left (fun hf' ↦ by
      rw [hf'] at hd'
      obtain ⟨w, hw⟩ := hd'
      have hp : 4 < b.p := by
        by_contra! hsmall
        have h := Nat.mul_le_mul (show a.v ≤ 4 by omega) (show b.v ≤ 4 by omega)
        omega
      have hw' : 2 ≤ w := by
        by_contra! hw'
        interval_cases w <;> simp_all <;> omega
      have h := Nat.mul_le_mul_left (b.p - 1) hw'
      omega)
    have horder : orderOf (X b.p) = 2 * (b.p + 1) := by
      have h : orderOf (X b.p) = 4 * b.u := by
        rw [← hv]
        exact hb
      omega
    have sign : X b.p ^ (b.p + 1) = -1 := (rp b.hp b.h₂ b.h₅).resolve_left (fun h ↦ by
      have hd := orderOf_dvd_of_pow_eq_one h
      rw [horder] at hd
      have := Nat.le_of_dvd (by omega : 0 < b.p - 1) hd
      omega)
    rcases ht' with ht' | ht'
    · have h1 : b.p + 1 ∣ n - 1 :=
        (dvd_mul_left _ _).trans (horder ▸ orderOf_dvd_of_pow_eq_one ht')
      have h2 : b.p + 1 ∣ n + a.v := ⟨a.v, by rw [Hn]; ring⟩
      have h3 := Nat.dvd_sub h2 h1
      rw [show n + a.v - (n - 1) = a.v + 1 by omega] at h3
      have := Nat.le_of_dvd (by omega : 0 < a.v + 1) h3
      omega
    · have h1 : X b.p ^ (n + a.v) = -1 := by
        rw [show n + a.v = (b.p + 1) * a.v by rw [Hn]; ring, pow_mul,
          sign, a.odd.neg_one_pow]
      have h2 : Pd b.p (a.v + 9) := by
        change X b.p ^ (a.v + 9) = 1
        apply root_pow_cancel (n - 9)
        rw [← pow_add, show a.v + 9 + (n - 9) = n + a.v by omega, h1, one_mul, ht']
      have h3 := orderOf_dvd_of_pow_eq_one h2
      rw [horder] at h3
      have := Nat.le_of_dvd (by omega : 0 < a.v + 9) h3
      have hb9 : 9 ≤ b.p := by
        by_contra! hm
        have hp := Nat.mul_le_mul (show a.v ≤ 8 by omega) (show b.v ≤ 8 by omega)
        omega
      omega

private lemma oc {n : ℕ} (hn : 250 ≤ n) (ho : Odd n)
    (h₅ : ¬ 5 ∣ n) (h₈₁ : ¬ 81 ∣ n) (h₃₄₃ : ¬ 343 ∣ n)
    (hh : Hs n (n - 5)) (hl : ∀ j < n - 5, ¬ Hs n j) : n.Prime := by
  obtain ⟨s⟩ := gp n ho h₅
  cases s with
  | one => omega
  | single a =>
    rcases spc a (by omega) ho hh (dvd_refl _) h₈₁ h₃₄₃ with h | h | h
    · simpa [PP.v, h] using a.hp
    · omega
    · have := lp (by omega) hl (show 0 < 4 * a.u by have := a.pos; omega) a.period
      omega
  | double a b hc =>
    have hne : a.v ≠ b.v := by
      intro he
      have h : a.v = 1 := by simpa [← he] using hc
      rw [← he, h] at hn
      omega
    rcases lt_or_gt_of_ne hne with he | he
    · exact (op hn hc he hh hl h₈₁ h₃₄₃).elim
    · rw [mul_comm] at hn hh hl h₈₁ h₃₄₃
      exact (op hn hc.symm he hh hl h₈₁ h₃₄₃).elim
  | many u hu hb hp =>
    have := lp (by omega) hl (show 0 < 4 * u by omega) hp
    omega

end Proof_S_oeis_a214784

open Proof_S_oeis_a214784 in
theorem OMA.solution : type_of% @OMA.S_oeis_a214784.main := by
  intro n _ h
  have h₅ : 5 ≤ n := by have := h.1.1; omega
  obtain ⟨hh, hl⟩ := li h₅ h
  by_cases hn : n < 250
  · exact fc hn h₅ hh hl
  have ⟨h₅', h₈₁, h₃₄₃, he⟩ := ff (by omega) hh
  rcases Nat.even_or_odd n with h' | h'
  · exact (ec (by omega) h' (he h').1 h₅' (he h').2 hh hl).elim
  · exact oc (by omega) h' h₅' h₈₁ h₃₄₃ hh hl
