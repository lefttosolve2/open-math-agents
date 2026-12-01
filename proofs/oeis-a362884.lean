import OMAStatements.S_oeis_a362884

namespace DyadicRecurrence
open OMA.S_oeis_a362884

def b (n : ℕ) : ℚ := a n / 4

theorem apos (n : ℕ) : 0 < a n := by
  induction n using Nat.strong_induction_on with | h n ih =>
  match n with
  | 0 | 1 | 2 | 3 => norm_num [a]
  | n + 4 =>
    rw [a]
    have := ih n (by omega); have := ih (n + 1) (by omega)
    have := ih (n + 2) (by omega); have := ih (n + 3) (by omega)
    positivity

theorem exchange (n : ℕ) : b n * b (n + 4) = b (n + 1) * b (n + 2) * b (n + 3) + 1 := by
  simp only [b, a.eq_5]; field_simp [(apos n).ne']; ring

private theorem polynomial_update {r s t u v w x y z : ℚ} (hv : v ≠ 0)
    (h0 : r * v = s * t * u + 1) (h1 : s * w = t * u * v + 1) (h2 : t * x = u * v * w + 1)
    (h3 : u * y = v * w * x + 1) (h4 : v * z = w * x * y + 1) :
    z = r * w * x * y - (t * u + u * w + w * x) -
      v * (t * u * (u * w) + t * u * (w * x) + u * w * (w * x)) - v ^ 2 * (t * u * (u * w) * (w * x)) := by
  have H : s * t * u * (w * x * y) = (t * u * v + 1) * (u * v * w + 1) * (v * w * x + 1) := by
    rw [← h1, ← h2, ← h3]; ring
  apply mul_left_cancel₀ hv
  linear_combination h4 - H - w * x * y * h0

theorem ring_of_eight (R : Subring ℚ) (h : ∀ i < 8, b i ∈ R) (n : ℕ) : b n ∈ R := by
  induction n using Nat.strong_induction_on with | h n ih =>
  by_cases hn : n < 8
  · exact h n hn
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 8 := ⟨n - 8, by omega⟩
    have hv : b (j + 4) ≠ 0 := (div_pos (apos _) (by norm_num : (0 : ℚ) < 4)).ne'
    rw [polynomial_update hv (exchange j) (exchange (j + 1)) (exchange (j + 2))
        (exchange (j + 3)) (exchange (j + 4))]
    have m (i : ℕ) (hi : i < 8) : b (j + i) ∈ R := ih _ (by omega)
    have m0 := ih j (by omega)
    have m2 := m 2 (by omega); have m3 := m 3 (by omega); have m4 := m 4 (by omega)
    have m5 := m 5 (by omega); have m6 := m 6 (by omega); have m7 := m 7 (by omega)
    exact R.sub_mem (R.sub_mem (R.sub_mem
      (R.mul_mem (R.mul_mem (R.mul_mem m0 m5) m6) m7)
      (R.add_mem (R.add_mem (R.mul_mem m2 m3) (R.mul_mem m3 m5)) (R.mul_mem m5 m6)))
      (R.mul_mem m4 (R.add_mem (R.add_mem (R.mul_mem (R.mul_mem m2 m3) (R.mul_mem m3 m5))
        (R.mul_mem (R.mul_mem m2 m3) (R.mul_mem m5 m6)))
        (R.mul_mem (R.mul_mem m3 m5) (R.mul_mem m5 m6)))))
      (R.mul_mem (R.pow_mem m4 2)
        (R.mul_mem (R.mul_mem (R.mul_mem m2 m3) (R.mul_mem m3 m5)) (R.mul_mem m5 m6)))

def dyadics : Subring ℚ where
  carrier := {x | ∃ (k : ℕ) (z : ℤ), x * 2 ^ k = z}
  mul_mem' := fun ⟨k, z, h⟩ ⟨l, w, g⟩ => ⟨k + l, z * w, by push_cast; rw [pow_add, ← h, ← g]; ring⟩
  one_mem' := ⟨0, 1, by norm_num⟩
  add_mem' := fun ⟨k, z, h⟩ ⟨l, w, g⟩ => ⟨k + l, z * 2 ^ l + w * 2 ^ k, by push_cast; rw [pow_add, ← h, ← g]; ring⟩
  zero_mem' := ⟨0, 0, by norm_num⟩
  neg_mem' := fun ⟨k, z, h⟩ => ⟨k, -z, by push_cast; linear_combination -h⟩

theorem every_term_dyadic (n : ℕ) : a n ∈ dyadics := by
  have half : (1 / 2 : ℚ) ∈ dyadics := ⟨1, 1, by norm_num⟩
  have h : ∀ i < 8, b i ∈ dyadics := fun i hi => by
    interval_cases i <;> norm_num [b, a] <;> exact half
  rw [show a n = 4 * b n by unfold b; ring]
  exact dyadics.mul_mem (by norm_num) (ring_of_eight dyadics h n)

lemma dyadic_conclusion {x : ℚ} (hx : x ∈ dyadics) (hn : x ≠ 0)
    (h0 : 0 ≤ padicValRat 2 x) (h6 : padicValRat 2 x < 6) :
    ∃ z : ℤ, x = z ∧ ¬ (64 : ℤ) ∣ z := by
  obtain ⟨k, z, h⟩ := hx
  have hv := congrArg (padicValRat 2) h
  have h2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  rw [padicValRat.mul hn (by positivity), padicValRat.pow, padicValRat.of_int, h2, mul_one] at hv
  obtain ⟨w, hw⟩ := (padicValInt_dvd_iff (p := 2) k z).mpr (Or.inr (by omega))
  have hw' : x = (w : ℚ) := by
    rw [hw] at h; push_cast at h
    exact mul_right_cancel₀ (pow_ne_zero k (by norm_num : (2 : ℚ) ≠ 0)) (by simpa [mul_comm] using h)
  refine ⟨w, hw', fun hd => ?_⟩
  obtain H | H := (padicValInt_dvd_iff (p := 2) 6 w).mp (by norm_num at *; exact hd)
  · exact hn (by simp [hw', H])
  · rw [hw', padicValRat.of_int] at h6; omega

def y (n : ℕ) : ℚ := b n * b (n + 1) * b (n + 2)

lemma y_step (n : ℕ) : y (n + 4) * y n = (y (n + 1) + 1) * (y (n + 2) + 1) * (y (n + 3) + 1) := by
  change _ = (b (n + 1) * b (n + 2) * b (n + 3) + 1) * (b (n + 2) * b (n + 3) * b (n + 4) + 1) *
    (b (n + 3) * b (n + 4) * b (n + 5) + 1)
  rw [← exchange n, ← exchange (n + 1), ← exchange (n + 2)]; unfold y; ring

def companionVal (i : ℕ) : ℤ :=
  ([0,0,0,0,3,2,1,0,2,3,4,0,0,0,0,3,2,1,0,2,3,4,
    0,0,0,0,4,3,2,0,1,2,3,0,0,0,0,4,3,2,0,1,2,3] : List ℤ).getD (i % 44) 0

def normalizedVal (i : ℕ) : ℤ :=
  ([-1,2,-1,-1,2,-1,2,1,-2,1,3,-1,2,-1,-1,2,-1,2,1,-2,1,3,
    -1,2,-1,-1,2,-1,3,1,-2,1,2,-1,2,-1,-1,2,-1,3,1,-2,1,2] : List ℤ).getD (i % 44) 0

lemma word_balance (n : ℕ) : companionVal n =
    normalizedVal n + normalizedVal (n + 1) + normalizedVal (n + 2) := by
  have hb : ∀ i : Fin 44, companionVal i = normalizedVal i +
      normalizedVal (i.val + 1) + normalizedVal (i.val + 2) := by decide +kernel
  simpa only [companionVal, normalizedVal, Nat.mod_mod, Nat.mod_add_mod] using
    hb ⟨n % 44, Nat.mod_lt _ (by decide)⟩

lemma normval_b (H : ∀ n, padicValRat 2 (y n) = companionVal n) (n : ℕ) :
    padicValRat 2 (b n) = normalizedVal n := by
  induction n using Nat.strong_induction_on with | h n ih =>
  match n with
  | 0 | 1 => decide +kernel
  | n + 2 =>
    have nonz (i : ℕ) : b i ≠ 0 := (div_pos (apos i) (by norm_num : (0 : ℚ) < 4)).ne'
    have h := H n
    rw [y, padicValRat.mul (mul_ne_zero (nonz _) (nonz _)) (nonz _),
      padicValRat.mul (nonz _) (nonz _), word_balance, ih n (by omega), ih (n + 1) (by omega)] at h
    omega

theorem result_from_companion (H : ∀ n, padicValRat 2 (y n) = companionVal n) :
    type_of% @OMA.S_oeis_a362884.main := fun n => by
  have h := normval_b H n
  have bounds : ∀ i : Fin 44, -2 ≤ normalizedVal i ∧ normalizedVal i ≤ 3 := by decide +kernel
  have hi := bounds ⟨n % 44, Nat.mod_lt _ (by decide)⟩
  simp only [normalizedVal, Nat.mod_mod] at hi
  change -2 ≤ normalizedVal n ∧ normalizedVal n ≤ 3 at hi
  have hv : padicValRat 2 (a n) = 2 + normalizedVal n := by
    have hb : b n ≠ 0 := (div_pos (apos n) (by norm_num : (0 : ℚ) < 4)).ne'
    rw [show a n = 4 * b n by unfold b; ring,
      padicValRat.mul (by norm_num : (4 : ℚ) ≠ 0) hb, h,
      show padicValRat 2 (4 : ℚ) = 2 by decide +kernel]
  exact dyadic_conclusion (every_term_dyadic n) (apos n).ne' (by omega) (by omega)

end DyadicRecurrence

namespace AffineCertificate

def Good (m : ℕ) (x : ℚ) : Prop := x = 0 ∨ (m : ℤ) ≤ padicValRat 2 x

private theorem down {i j : ℕ} {x : ℚ} (h : Good j x) (hij : i ≤ j) : Good i x :=
  h.elim Or.inl fun h => Or.inr (by omega)

private theorem gadd {m : ℕ} {x y : ℚ} (hx : Good m x) (hy : Good m y) : Good m (x + y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]; exact Or.inr hx
  by_cases h : x + y = 0
  · exact Or.inl h
  · exact Or.inr (le_trans (le_min hx hy) (padicValRat.min_le_padicValRat_add h))

private theorem gneg {m : ℕ} {x : ℚ} (h : Good m x) : Good m (-x) := by simpa [Good] using h

private theorem gmul {m n : ℕ} {x y : ℚ} (hx : Good m x) (hy : Good n y) : Good (m + n) (x * y) := by
  by_cases h : x * y = 0
  · exact Or.inl h
  obtain ⟨hn, hm⟩ := mul_ne_zero_iff.mp h
  rw [Good, padicValRat.mul hn hm]
  exact Or.inr (by have := hx.resolve_left hn; have := hy.resolve_left hm; omega)

private theorem val_equal {x : ℚ} {c : ℤ} {w : ℕ} (hn : x ≠ 0)
    (hc : c ≠ 0) (hval : padicValInt 2 c = w) (h : Good (w + 1) (x - c)) : padicValRat 2 x = w := by
  have hcq : (c : ℚ) ≠ 0 := mod_cast hc
  have hvc : padicValRat 2 (c : ℚ) = w := by simp [hval]
  rcases h with h | h
  · simpa [sub_eq_zero.mp h] using hvc
  by_cases he : x - c = 0
  · simpa [sub_eq_zero.mp he] using hvc
  have hs : (c : ℚ) + (x - c) ≠ 0 := by simpa only [add_sub_cancel] using hn
  simpa [hvc] using padicValRat.add_eq_of_lt hs hcq he (show padicValRat 2 (c : ℚ) < padicValRat 2 (x - c) by omega)

private theorem of_int_dvd {m : ℕ} {a : ℤ} (h : (2 : ℤ) ^ m ∣ a) : Good m (a : ℚ) := by
  rcases (padicValInt_dvd_iff (p := 2) m a).mp h with he | hv
  · exact Or.inl (by simp [he])
  · exact Or.inr (by simpa using hv)

def orderCap : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k + 1, a => if a % 2 = 0 then orderCap k (a / 2) + 1 else 0

private theorem cap_dvd (k : ℕ) (a : ℤ) : 2 ^ orderCap k a ∣ a := by
  induction k generalizing a with
  | zero => simp [orderCap]
  | succ k ih =>
    simp only [orderCap]; split_ifs with h
    · obtain ⟨t, ht⟩ := ih (a / 2)
      refine ⟨t, ?_⟩
      calc a = 2 * (a / 2) := by omega
        _ = 2 * (2 ^ orderCap k (a / 2) * t) := congrArg (2 * ·) ht
        _ = 2 ^ (orderCap k (a / 2) + 1) * t := by rw [pow_succ]; ring
    · simp

structure Jet where
  center : ℤ
  s0 : ℤ
  s1 : ℤ
  s2 : ℤ
  s3 : ℤ
  prec : ℕ

def Jet.slope (j : Jet) (i : Fin 4) : ℤ :=
  match i.1 with
  | 0 => j.s0
  | 1 => j.s1
  | 2 => j.s2
  | _ => j.s3

def Jet.linear (j : Jet) (u : Fin 4 → ℚ) : ℚ := ∑ i, (j.slope i : ℚ) * u i
def Jet.eval (j : Jet) (u : Fin 4 → ℚ) : ℚ := (j.center : ℚ) + j.linear u
def Jet.linOrd (j : Jet) : ℕ :=
  min (min (orderCap 35 j.s0) (orderCap 35 j.s1)) (min (orderCap 35 j.s2) (orderCap 35 j.s3))
def Jet.lo (j : Jet) : ℕ := min j.prec (min (orderCap 35 j.center) j.linOrd)
def Valid (u : Fin 4 → ℚ) (j : Jet) (x : ℚ) : Prop := Good j.prec (x - j.eval u)

private theorem lin_good {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i)) (j : Jet) : Good j.linOrd (j.linear u) := by
  have h (i : Fin 4) (hi : j.linOrd ≤ orderCap 35 (j.slope i)) : Good j.linOrd ((j.slope i : ℚ) * u i) := by
    simpa only [Nat.add_zero] using gmul (down (of_int_dvd (cap_dvd 35 _)) hi) (hu i)
  simpa only [Jet.linear, Fin.sum_univ_four] using gadd (gadd (gadd
    (h 0 (by change j.linOrd ≤ orderCap 35 j.s0; unfold Jet.linOrd; omega))
    (h 1 (by change j.linOrd ≤ orderCap 35 j.s1; unfold Jet.linOrd; omega)))
    (h 2 (by change j.linOrd ≤ orderCap 35 j.s2; unfold Jet.linOrd; omega)))
    (h 3 (by change j.linOrd ≤ orderCap 35 j.s3; unfold Jet.linOrd; omega))

private theorem eval_good {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i)) (j : Jet) : Good j.lo (j.eval u) :=
  gadd (down (of_int_dvd (cap_dvd 35 j.center)) (by simp only [Jet.lo]; omega))
    (down (lin_good hu j) (by simp only [Jet.lo]; omega))

private theorem low {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i)) {j : Jet} {x : ℚ} (h : Valid u j x) : Good j.lo x := by
  simpa using gadd (down h (show j.lo ≤ j.prec from min_le_left _ _)) (eval_good hu j)

def addOne (j : Jet) : Jet := { j with center := j.center + 1 }

private theorem addOne_valid {u : Fin 4 → ℚ} {j : Jet} {x : ℚ} (h : Valid u j x) : Valid u (addOne j) (x + 1) := by
  change Good j.prec ((x + 1) - ((j.center + 1 : ℤ) + j.linear u))
  change Good j.prec (x - ((j.center : ℚ) + j.linear u)) at h
  push_cast; convert h using 1; ring

def mulJet (a b : Jet) : Jet :=
  ⟨a.center * b.center,
   a.center * b.s0 + b.center * a.s0,
   a.center * b.s1 + b.center * a.s1,
   a.center * b.s2 + b.center * a.s2,
   a.center * b.s3 + b.center * a.s3,
   min (a.prec + b.lo) (min (a.lo + b.prec) (a.linOrd + b.linOrd))⟩

private theorem mul_valid {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i)) {a b : Jet} {x y : ℚ}
    (hx : Valid u a x) (hy : Valid u b y) : Valid u (mulJet a b) (x * y) := by
  let m := (mulJet a b).prec
  have hh : Good m _ := gadd (gadd
    (down (gmul hx (low hu hy)) (by simp only [m, mulJet]; omega))
    (down (gmul (eval_good hu a) hy) (by simp only [m, mulJet]; omega)))
    (down (gmul (lin_good hu a) (lin_good hu b)) (by simp only [m, mulJet]; omega))
  change Good m _
  convert hh using 1; simp [Jet.eval, Jet.linear, Jet.slope, mulJet, Fin.sum_univ_four]; ring

abbrev CoeffClose (m : ℕ) (a b : Jet) : Prop :=
  (2 : ℤ) ^ m ∣ a.center - b.center ∧ ∀ i, (2 : ℤ) ^ m ∣ a.slope i - b.slope i

private theorem coeff_close {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i)) {a b : Jet} {m : ℕ}
    (h : CoeffClose m a b) : Good m (a.eval u - b.eval u) := by
  have hh (i : Fin 4) : Good m (((a.slope i - b.slope i : ℤ) : ℚ) * u i) := by
    simpa only [Nat.add_zero] using gmul (of_int_dvd (h.2 i)) (hu i)
  have H := gadd (of_int_dvd h.1) (gadd (gadd (gadd (hh 0) (hh 1)) (hh 2)) (hh 3))
  convert H using 1; simp [Jet.eval, Jet.linear, Fin.sum_univ_four]; ring

abbrev ValOK (j : Jet) (w : ℕ) : Prop :=
  (2 : ℤ) ^ w ∣ j.center ∧ ¬ (2 : ℤ) ^ (w + 1) ∣ j.center ∧ w + 1 ≤ j.prec ∧ w + 1 ≤ j.linOrd

private theorem jet_val {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i)) {j : Jet} {x : ℚ}
    {w : ℕ} (ok : ValOK j w) (h : Valid u j x) (hn : x ≠ 0) : padicValRat 2 x = w := by
  obtain ⟨h1, h2, hp, hl⟩ := ok
  have hc : j.center ≠ 0 := fun e => h2 (by rw [e]; exact dvd_zero _)
  have ha := ((padicValInt_dvd_iff (p := 2) w _).mp h1).resolve_left hc
  have hb : ¬ w + 1 ≤ padicValInt 2 j.center := fun hh =>
    h2 ((padicValInt_dvd_iff (p := 2) (w + 1) _).mpr (Or.inr hh))
  apply val_equal hn hc (by omega)
  have H := gadd (down h hp) (down (lin_good hu j) hl)
  convert H using 1; simp only [Jet.eval]; ring

def exactJet (j : Jet) : Jet := { j with prec := 35 }
def leftJet (a z : Jet) : Jet := mulJet a (exactJet z)
def rightJet (b c d : Jet) : Jet := mulJet (mulJet (addOne b) (addOne c)) (addOne d)

abbrev StepOK (a b c d z : Jet) (w : ℕ) : Prop :=
  z.prec + w ≤ (leftJet a z).prec ∧ z.prec + w ≤ (rightJet b c d).prec ∧
    CoeffClose (z.prec + w) (rightJet b c d) (leftJet a z)

private theorem advance {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i))
    {a b c d z : Jet} {A B C D Z : ℚ} {w : ℕ}
    (ok : StepOK a b c d z w) (hv : ValOK a w)
    (ha : Valid u a A) (hb : Valid u b B) (hc : Valid u c C) (hd : Valid u d D)
    (hn : A ≠ 0) (hr : Z * A = (B + 1) * (C + 1) * (D + 1)) : Valid u z Z := by
  have HL : Valid u (leftJet a z) (A * z.eval u) := mul_valid hu ha (Or.inl (sub_self _))
  have HR : Valid u (rightJet b c d) ((B + 1) * (C + 1) * (D + 1)) :=
    mul_valid hu (mul_valid hu (addOne_valid hb) (addOne_valid hc)) (addOne_valid hd)
  have H := gadd (gadd (down HR ok.2.1) (coeff_close hu ok.2.2)) (gneg (down HL ok.1))
  have H' : Good (z.prec + w) (A * (Z - z.eval u)) := by rw [← hr] at H; convert H using 1; ring
  by_cases hz : Z - z.eval u = 0
  · exact Or.inl hz
  have hl := H'.resolve_left (mul_ne_zero hn hz)
  rw [padicValRat.mul hn hz, jet_val hu hv ha hn] at hl
  exact Or.inr (by omega)

def invOdd (a : ℤ) : ℤ :=
  let m : ℤ := 2 ^ 35
  let f (x : ℤ) := x * (2 - a * x) % m
  f (f (f (f (f (f 1)))))

def divJet (a r : Jet) : Jet :=
  let w := orderCap 35 a.center
  let d : ℤ := 2 ^ w
  let m : ℤ := 2 ^ 27
  let inv := invOdd (a.center / d)
  let zc := r.center / d * inv % m
  let zs (rs as_ : ℤ) := (rs - zc * as_) / d * inv % m
  let z0 : Jet := ⟨zc, zs r.s0 a.s0, zs r.s1 a.s1, zs r.s2 a.s2, zs r.s3 a.s3, 35⟩
  { z0 with prec := min (mulJet a z0).prec r.prec - w }

def zeroJet : Jet := ⟨0, 0, 0, 0, 0, 0⟩

def stepBall : ℕ → List Jet → List Jet
  | 0, rs => rs
  | k + 1, rs =>
    let n := rs.length
    let g (i : ℕ) := rs.getD i zeroJet
    stepBall k (rs ++ [divJet (g (n - 4)) (rightJet (g (n - 3)) (g (n - 2)) (g (n - 1)))])

def oneBall (c0 c1 c2 c3 : ℤ) : List Jet :=
  stepBall 11 [⟨c0, 64, 0, 0, 0, 27⟩, ⟨c1, 0, 128, 0, 0, 27⟩, ⟨c2, 0, 0, 128, 0, 27⟩, ⟨c3, 0, 0, 0, 64, 27⟩]

def genBallsAux : ℕ → ℤ → ℤ → ℤ → ℤ → List (List Jet)
  | 0, _, _, _, _ => []
  | k + 1, c0, c1, c2, c3 =>
    let b := oneBall c0 c1 c2 c3
    let g (i : ℕ) := (b.getD i zeroJet).center
    b :: genBallsAux k (g 11 % 64) (g 12 % 128) (g 13 % 128) (g 14 % 64)

def genBalls : List (List Jet) := genBallsAux 32 1 1 1 1

def jetAt (bs : List (List Jet)) (k i : ℕ) : Jet := (bs.getD (k % 32) []).getD i zeroJet
def jet (k i : ℕ) : Jet := jetAt genBalls k i
def valAt (bs : List (List Jet)) (k i : ℕ) : ℕ := orderCap 35 (jetAt bs k i).center
def width (i : Fin 4) : ℕ := if i = 0 ∨ i = 3 then 6 else 7

abbrev BallOKAt (bs : List (List Jet)) (k : ℕ) : Prop :=
  (∀ i j : Fin 4, (jetAt bs k i).slope j = if j = i then (2 : ℤ) ^ width i else 0) ∧
  (∀ i : Fin 11, ValOK (jetAt bs k i) (valAt bs k i) ∧
    (valAt bs k i : ℤ) = DyadicRecurrence.companionVal (11 * k + i) ∧
    StepOK (jetAt bs k i) (jetAt bs k (i + 1)) (jetAt bs k (i + 2)) (jetAt bs k (i + 3))
      (jetAt bs k (i + 4)) (valAt bs k i)) ∧
  (∀ i : Fin 4, width i ≤ (jetAt bs k (11 + i)).prec ∧ width i ≤ (jetAt bs k (11 + i)).linOrd ∧
    (2 : ℤ) ^ width i ∣ (jetAt bs k (11 + i)).center - (jetAt bs (k + 1) i).center)

def checkBalls (bs : List (List Jet)) : Bool :=
  (List.range 32).all fun k => decide (BallOKAt bs k)

theorem checkAll_ok : checkBalls genBalls = true := by decide +kernel

theorem checked (k : Fin 32) : BallOKAt genBalls k := by
  have hok := checkAll_ok; unfold checkBalls at hok
  exact of_decide_eq_true (List.all_eq_true.1 hok k.val (List.mem_range.2 k.isLt))

private theorem period {k j : ℕ} (h : k % 32 = j % 32) (n : ℕ) : jet k n = jet j n := by
  simp [jet, jetAt, h]

private theorem integral_difference {x : ℚ} {e : ℕ} (h : Good e x) : Good 0 (x / 2 ^ e) := by
  by_cases hz : x = 0
  · exact Or.inl (by simp [hz])
  have he := h.resolve_left hz
  have h2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  rw [Good, padicValRat.div hz (by positivity), padicValRat.pow, h2, mul_one]
  exact Or.inr (by omega)

private theorem run_window (k : Fin 32) (f : ℕ → ℚ)
    (seed : ∀ i : Fin 4, Good (width i) (f i - (jet k i).center))
    (pos : ∀ i, f i ≠ 0)
    (hrec : ∀ i, f (i + 4) * f i = (f (i + 1) + 1) * (f (i + 2) + 1) * (f (i + 3) + 1)) :
    (∀ i : Fin 11, padicValRat 2 (f i) = DyadicRecurrence.companionVal (11 * k.val + i)) ∧
    ∀ i : Fin 4, Good (width i) (f (11 + i) - (jet (k.val + 1) i).center) := by
  let u (i : Fin 4) := (f i - (jet k i).center) / 2 ^ width i
  have hu (i) : Good 0 (u i) := integral_difference (seed i)
  obtain ⟨hinit, hstep, hend⟩ := checked k
  have initial (i : Fin 4) : Valid u (jet k i) (f i) := by
    apply Or.inl
    have he : (jet k i).linear u = ((2 : ℤ) ^ width i : ℤ) * u i := by
      unfold Jet.linear
      rw [Finset.sum_eq_single i]
      · change ((jetAt genBalls k i).slope i : ℚ) * u i = _; rw [hinit, if_pos rfl]
      · intro j _ hj; change ((jetAt genBalls k i).slope j : ℚ) * u j = 0; simp [hinit i j, hj]
      · simp
    simp only [Jet.eval, he, u, Int.cast_pow, Int.cast_ofNat]
    field_simp; ring
  have run (n : ℕ) (hn : n < 15) : Valid u (jet k n) (f n) := by
    induction n using Nat.strong_induction_on with | h n ih =>
    by_cases hi : n < 4
    · exact initial ⟨n, hi⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
    let t : Fin 11 := ⟨j, by omega⟩
    exact advance hu (hstep t).2.2 (hstep t).1
      (ih j (by omega) (by omega)) (ih (j + 1) (by omega) (by omega))
      (ih (j + 2) (by omega) (by omega)) (ih (j + 3) (by omega) (by omega))
      (pos j) (hrec j)
  refine ⟨fun i => (jet_val hu (hstep i).1 (run i (by omega)) (pos i)).trans (hstep i).2.1, fun i => ?_⟩
  have h := gadd (gadd (down (run (11 + i) (by omega)) (hend i).1)
    (down (lin_good hu (jet k (11 + i))) (hend i).2.1)) (of_int_dvd (hend i).2.2)
  convert h using 1; simp only [Jet.eval, jet, Int.cast_sub]; ring

theorem whole_sequence (n : ℕ) : padicValRat 2 (DyadicRecurrence.y n) =
    DyadicRecurrence.companionVal n := by
  let f := DyadicRecurrence.y
  have hn (i) : f i ≠ 0 := by
    have bp (j : ℕ) : 0 < DyadicRecurrence.b j := div_pos (DyadicRecurrence.apos _) (by norm_num)
    exact (mul_pos (mul_pos (bp _) (bp _)) (bp _)).ne'
  let phase (k : ℕ) : Fin 32 := ⟨k % 32, Nat.mod_lt _ (by decide)⟩
  have recurs (k j : ℕ) : f (11 * k + (j + 4)) * f (11 * k + j) =
      (f (11 * k + (j + 1)) + 1) * (f (11 * k + (j + 2)) + 1) * (f (11 * k + (j + 3)) + 1) := by
    simpa only [Nat.add_assoc] using DyadicRecurrence.y_step (11 * k + j)
  have start (k : ℕ) : ∀ i : Fin 4, Good (width i) (f (11 * k + i) - (jet (phase k) i).center) := by
    induction k with
    | zero => intro i; apply Or.inl; fin_cases i <;> decide +kernel
    | succ k ih =>
      intro i
      have h := (run_window (phase k) (fun j => f (11 * k + j)) ih (fun _ => hn _) (recurs k)).2 i
      have he : jet ((phase k).val + 1) i = jet (phase (k + 1)) i := period (by dsimp [phase]; omega) _
      simpa only [he, Nat.mul_succ, Nat.add_assoc] using h
  let k := n / 11
  let i : Fin 11 := ⟨n % 11, Nat.mod_lt _ (by decide)⟩
  have h := (run_window (phase k) (fun j => f (11 * k + j)) (start k) (fun _ => hn _) (recurs k)).1 i
  rw [show 11 * k + i.val = n from Nat.div_add_mod n 11] at h
  simpa only [DyadicRecurrence.companionVal, show (11 * (phase k).val + i.val) % 44 = n % 44 by dsimp [phase, k, i]; omega] using h

end AffineCertificate

theorem OMA.solution : type_of% @OMA.S_oeis_a362884.main :=
  DyadicRecurrence.result_from_companion AffineCertificate.whole_sequence
