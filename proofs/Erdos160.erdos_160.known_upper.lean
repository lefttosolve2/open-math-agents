import FormalConjectures.ErdosProblems.«160»
import Mathlib.NumberTheory.Bertrand

section
open Filter Real
open scoped Classical

private def dg (p u k : ℕ) := u / (8 * p) ^ k % (8 * p)
private def bk (p u k : ℕ) (hp : 0 < p) : Fin 8 := ⟨dg p u k / p, (Nat.div_lt_iff_lt_mul hp).2 (Nat.mod_lt _ (by positivity))⟩
private def cr (p u k : ℕ) : ZMod p := dg p u k
private abbrev P (p : ℕ) := Fin 8 × Fin 8 × Fin 8 × ZMod p × ZMod p
private def cl (p : ℕ) (hp : 0 < p) (u : ℕ) : P p := (bk p u 0 hp, bk p u 1 hp, bk p u 2 hp, cr p u 1 - cr p u 0 ^ 2, cr p u 2 - cr p u 0 ^ 3)
private abbrev pk (b x y z : ℤ) := x + b * (y + b * z)

private lemma dpk (p u : ℕ) (hp : 0 < p) (hu : u < (8 * p) ^ 3) : (u : ℤ) = pk (8 * p) (dg p u 0) (dg p u 1) (dg p u 2) := by
  let b := 8 * p; have hb : 0 < b := by dsimp [b]; positivity
  have h2 : u / b / b < b := by rw [Nat.div_lt_iff_lt_mul hb, Nat.div_lt_iff_lt_mul hb]; simpa [b, pow_succ] using hu
  have h : u = u % b + b * (u / b % b + b * (u / b / b)) := by rw [Nat.mod_add_div (u / b) b, Nat.mod_add_div u b]
  change (u : ℤ) = pk (b : ℕ) (u / b ^ 0 % b : ℕ) (u / b ^ 1 % b : ℕ) (u / b ^ 2 % b : ℕ)
  rw [pow_two, ← Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt h2]; simp only [pow_zero, Nat.div_one, pow_one, pk]; exact_mod_cast h

private lemma cr0 {p u : ℕ} (hp : 0 < p) (hu : u < (8 * p) ^ 3) : cr p u 0 = u := by
  simpa [cr] using (congrArg (fun x : ℤ => (x : ZMod p)) (dpk p u hp hu)).symm

private lemma cdf {p u v : ℕ} [NeZero p] (hp : 0 < p) (hu : u < (8 * p) ^ 3) (hv : v < (8 * p) ^ 3) (h : cl p hp u = cl p hp v) :
    (u : ℤ) - v = pk (8 * p) (((cr p u 0).val : ℤ) - (cr p v 0).val) (((cr p u 1).val : ℤ) - (cr p v 1).val) (((cr p u 2).val : ℤ) - (cr p v 2).val) := by
  have dd k (hb : bk p u k hp = bk p v k hp) : (dg p u k : ℤ) - dg p v k = ((cr p u k).val : ℤ) - (cr p v k).val := by
    have hb' : dg p u k / p = dg p v k / p := congrArg Fin.val hb
    have ha := Nat.mod_add_div (dg p u k) p; have hc := Nat.mod_add_div (dg p v k) p; rw [hb'] at ha; simp [cr, ZMod.val_natCast]; omega
  obtain ⟨h0, h1, h2, _, _⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from by simpa [cl, Prod.mk.injEq] using h)
  rw [← dd 0 h0, ← dd 1 h1, ← dd 2 h2, dpk p u hp hu, dpk p v hp hv]; ring

private lemma ccr {p u v : ℕ} (hp : 0 < p) (h : cl p hp u = cl p hp v) :
    cr p v 1 - cr p u 1 = cr p v 0 ^ 2 - cr p u 0 ^ 2 ∧ cr p v 2 - cr p u 2 = cr p v 0 ^ 3 - cr p u 0 ^ 3 :=
  ⟨by have h1 := congrArg (fun a : P p => a.2.2.2.1) h; dsimp [cl] at h1; linear_combination -h1,
   by have h2 := congrArg (fun a : P p => a.2.2.2.2) h; dsimp [cl] at h2; linear_combination -h2⟩

private lemma sec {p : ℕ} [NeZero p] (hp : 0 < p) {u v w x s t : ℕ}
    (hu : u < (8 * p) ^ 3) (hv : v < (8 * p) ^ 3) (hw : w < (8 * p) ^ 3) (hx : x < (8 * p) ^ 3)
    (hs : s ≤ 3) (ht : t ≤ 3) (e1 : cl p hp v = cl p hp u) (e2 : cl p hp x = cl p hp w)
    (rel : (t : ℤ) * (v - u) = (s : ℤ) * (x - w)) :
    (t : ZMod p) * (cr p v 1 - cr p u 1) = (s : ZMod p) * (cr p x 1 - cr p w 1) ∧
    (t : ZMod p) * (cr p v 2 - cr p u 2) = (s : ZMod p) * (cr p x 2 - cr p w 2) := by
  let V (n k : ℕ) : ℤ := (cr p n k).val; let D k := (t : ℤ) * (V v k - V u k) - (s : ℤ) * (V x k - V w k)
  have bnd k : -(8 * (p : ℤ)) < D k ∧ D k < 8 * p := by
    have sm n : 0 ≤ V n k ∧ V n k < p := ⟨Int.natCast_nonneg _, by dsimp [V]; exact_mod_cast (cr p n k).val_lt⟩
    have := sm u; have := sm v; have := sm w; have := sm x; dsimp only [D]; interval_cases s <;> interval_cases t <;> omega
  rw [cdf hp hv hu e1, cdf hp hx hw e2] at rel
  have eqn : pk (8 * p) (D 0) (D 1) (D 2) = 0 := by dsimp [D, V]; linear_combination rel
  have lz {a b : ℤ} (ha : -(8 * (p : ℤ)) < a ∧ a < 8 * p) (h : a + (8 * p : ℤ) * b = 0) : a = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-b, by linarith⟩ (abs_lt.2 ha)
  have e0 : D 0 = 0 := lz (bnd 0) eqn
  have h' : D 1 + (8 * p : ℤ) * D 2 = 0 := by simpa [e0, (show (0 : ℤ) < 8 * p by positivity).ne', mul_eq_zero] using eqn
  have e1' : D 1 = 0 := lz (bnd 1) h'
  have e2' : D 2 = 0 := by simpa [e1', (show (0 : ℤ) < 8 * p by positivity).ne', mul_eq_zero] using h'
  exact ⟨by simpa [D, V, sub_eq_zero] using congrArg (fun z : ℤ => (z : ZMod p)) e1', by simpa [D, V, sub_eq_zero] using congrArg (fun z : ℤ => (z : ZMod p)) e2'⟩

private lemma up {p a d : ℕ} [Fact p.Prime] (hp : 3 < p) (hd : 0 < d) (hm : a + 3 * d < (8 * p) ^ 3)
    {i j k l : ℕ} (hij : i < j) (hjl : j ≤ 3) (hkl : k < l) (hl : l ≤ 3)
    (e1 : cl p (by omega) (a + j * d) = cl p (by omega) (a + i * d)) (e2 : cl p (by omega) (a + l * d) = cl p (by omega) (a + k * d)) : i = k ∧ j = l := by
  have hp0 : 0 < p := by omega
  let f (m : ℕ) : ZMod p := a + (m : ZMod p) * d
  have b m (hm' : m ≤ 3) : a + m * d < (8 * p) ^ 3 := (Nat.add_le_add_left (Nat.mul_le_mul_right d hm') _).trans_lt hm
  have hD : (d : ZMod p) ≠ 0 := fun h => by
    have h0 : cr p (a + j * d) 0 = cr p (a + i * d) 0 := by rw [cr0 hp0 (b j hjl), cr0 hp0 (b i (by omega))]; push_cast; simp [h]
    obtain ⟨h1, h2⟩ := ccr hp0 e1; rw [h0, sub_self, sub_eq_zero] at h1 h2
    have hh := cdf hp0 (b j hjl) (b i (by omega)) e1; rw [h0, h1, h2] at hh; simp at hh
    exact (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hd) a).ne' (by omega)
  have inj {v w : ℕ} (hv : v ≤ 3) (hw : w ≤ 3) (e : f v = f w) : v = w :=
    ((ZMod.natCast_eq_natCast_iff ..).1 (mul_right_cancel₀ hD (add_left_cancel e : (v : ZMod p) * d = w * d))).eq_of_lt_of_lt (by omega) (by omega)
  have h1 := ccr hp0 e1.symm; have h2 := ccr hp0 e2.symm
  have hsec := sec (s := j - i) (t := l - k) hp0 (b i (by omega)) (b j hjl) (b k (by omega)) (b l hl) (by omega) (by omega) e1 e2 (by zify [hij.le, hkl.le]; ring)
  rw [h1.1, h2.1, h1.2, h2.2] at hsec
  simp only [cr0 hp0 (b i (by omega)), cr0 hp0 (b j hjl), cr0 hp0 (b k (by omega)), cr0 hp0 (b l hl), Nat.cast_add, Nat.cast_mul] at hsec
  have hne : ((l - k : ℕ) : ZMod p) ≠ 0 := fun he => Nat.not_dvd_of_pos_of_lt (by omega : 0 < l - k) (by omega : l - k < p) ((ZMod.natCast_eq_zero_iff (l - k) p).1 he)
  have hji : f j ≠ f i := fun h => hij.ne' (inj hjl (by omega) h)
  have one : ((l - k : ℕ) : ZMod p) * (f j - f i) = ((j - i : ℕ) : ZMod p) * (f l - f k) := by simp only [f, Nat.cast_sub hkl.le, Nat.cast_sub hij.le]; ring
  have hnz := mul_ne_zero hne (sub_ne_zero.2 hji)
  have sum : f i + f j = f k + f l := mul_left_cancel₀ hnz (by linear_combination hsec.1 - (f l + f k) * one)
  have quad : f i ^ 2 + f i * f j + f j ^ 2 = f k ^ 2 + f k * f l + f l ^ 2 := mul_left_cancel₀ hnz (by linear_combination hsec.2 - (f l ^ 2 + f l * f k + f k ^ 2) * one)
  have prod : f i * f j = f k * f l := by linear_combination (f i + f j + f k + f l) * sum - quad
  rcases mul_eq_zero.1 (show (f i - f k) * (f i - f l) = 0 by linear_combination f i * sum - prod) with h | h
  · exact ⟨inj (by omega) (by omega) (sub_eq_zero.1 h), inj hjl hl (by linear_combination sum - h)⟩
  · have := inj (by omega) hl (sub_eq_zero.1 h); have := inj hjl (by omega) (show f j = f k by linear_combination sum - h); omega

private lemma fb {p n : ℕ} [Fact p.Prime] (hp : 3 < p) (hn : n < (8 * p) ^ 3) : Erdos160.erdos_160.h n ≤ 512 * p ^ 2 := by
  let e := Fintype.equivFin (P p); let c u := e (cl p (by omega) u)
  rw [← show Fintype.card (P p) = 512 * p ^ 2 by simp [P]; ring]
  refine Nat.sInf_le ⟨fun u => c u.val, fun A ⟨hsub, a, d, hcardA, hA⟩ => ?_⟩
  have mem j (hj : j ≤ 3) : a + j * d ∈ A := hA ▸ ⟨j, by exact_mod_cast (show j < 4 by omega), by simp⟩
  have hd : 0 < d := by_contra fun hd0 => by
    have hz : d = 0 := by omega
    have : A = {a} := Set.eq_singleton_iff_unique_mem.2 ⟨by simpa using mem 0 (by decide), fun b hb => let ⟨i, _, hi⟩ := hA ▸ hb; by simp [hz, ← hi]⟩
    rw [this] at hcardA; norm_num at hcardA
  have hm : a + 3 * d < (8 * p) ^ 3 := (Finset.mem_Icc.1 (hsub (mem 3 (by decide)))).2.trans_lt hn
  let g m := c (a + m * d)
  have oth i j k l (h : g i = g j) (hij : i < j) (hj : j ≤ 3) (hkl : k < l) (hl : l ≤ 3) (hne : ¬ (i = k ∧ j = l)) : g k ≠ g l :=
    fun H => hne (up hp hd hm hij hj hkl hl (e.injective h.symm) (e.injective H.symm))
  have ⟨i, j, k, hij, hik, hjk⟩ : ∃ i j k : Fin 4, g i ≠ g j ∧ g i ≠ g k ∧ g j ≠ g k := by
    by_cases h1 : g 0 = g 1
    · refine ⟨0, 2, 3, ?_, ?_, ?_⟩ <;> apply oth 0 1 _ _ h1 <;> decide
    by_cases h2 : g 0 = g 2
    · refine ⟨0, 1, 3, ?_, ?_, ?_⟩ <;> apply oth 0 2 _ _ h2 <;> decide
    by_cases h3 : g 1 = g 2
    · refine ⟨0, 1, 3, ?_, ?_, ?_⟩ <;> apply oth 1 2 _ _ h3 <;> decide
    exact ⟨0, 1, 2, h1, h2, h3⟩
  let T := (fun u : Finset.Icc 1 n => c u.val) '' {u | u.val ∈ A}
  have hin (m : Fin 4) : g m ∈ T := ⟨⟨_, hsub (mem m.val (by omega))⟩, mem m.val (by omega), rfl⟩
  exact (Set.ncard_eq_three.2 ⟨_, _, _, hij, hik, hjk, rfl⟩ : ({g i, g j, g k} : Set _).ncard = 3) ▸
    Set.ncard_le_ncard (Set.insert_subset (hin i) (Set.insert_subset (hin j) (Set.singleton_subset_iff.2 (hin k))))

theorem OMA.solution : type_of% @Erdos160.erdos_160.known_upper := Asymptotics.IsBigO.of_bound 8192 <| by
  filter_upwards [eventually_ge_atTop 64] with n hn
  let x := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hx : 1 ≤ x := one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  have hx3 : x ^ 3 = n := by rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have hx2 : x ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have h4 : 3 < ⌈x⌉₊ := by
    by_contra! bad
    have := pow_le_pow_left₀ (by linarith) ((Nat.le_ceil x).trans (by exact_mod_cast bad : (⌈x⌉₊ : ℝ) ≤ 3)) 3
    rw [hx3] at this
    have : (64 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈x⌉₊ (by omega); let : Fact p.Prime := ⟨hp⟩
  have hxp : x < p := (Nat.le_ceil x).trans_lt (by exact_mod_cast hl)
  have hnp : n < (8 * p) ^ 3 := by have H := pow_lt_pow_left₀ (show x < 8 * (p : ℝ) by linarith) (by linarith) (by decide : 3 ≠ 0); rw [hx3] at H; exact_mod_cast H
  have hpb : (p : ℝ) ≤ 4 * x := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    have : (p : ℝ) ≤ 2 * ⌈x⌉₊ := by exact_mod_cast hu
    linarith
  have hr : (Erdos160.erdos_160.h n : ℝ) ≤ 512 * (p : ℝ) ^ 2 := by exact_mod_cast fb (p := p) (n := n) (by omega) hnp
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), ← hx2]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 4 * x - p) (by positivity : (0 : ℝ) ≤ 4 * x + p)]

end
