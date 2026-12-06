import FormalConjectures.ErdosProblems.«686»

private structure T where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

private lemma T.ext3 {x y : T} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

private instance : Zero T := ⟨⟨0, 0, 0⟩⟩
private instance : One T := ⟨⟨1, 0, 0⟩⟩
private instance : Add T := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
private instance : Neg T := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
private instance : Sub T := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
private instance : Mul T := ⟨fun x y => ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
  x.a * y.b + x.b * y.a + 2 * (x.c * y.c), x.a * y.c + x.b * y.b + x.c * y.a⟩⟩

@[simp] private lemma z_a : (0 : T).a = 0 := rfl
@[simp] private lemma z_b : (0 : T).b = 0 := rfl
@[simp] private lemma z_c : (0 : T).c = 0 := rfl
@[simp] private lemma o_a : (1 : T).a = 1 := rfl
@[simp] private lemma o_b : (1 : T).b = 0 := rfl
@[simp] private lemma o_c : (1 : T).c = 0 := rfl
@[simp] private lemma add_a (x y : T) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma add_b (x y : T) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma add_c (x y : T) : (x + y).c = x.c + y.c := rfl
@[simp] private lemma n_a (x : T) : (-x).a = -x.a := rfl
@[simp] private lemma n_b (x : T) : (-x).b = -x.b := rfl
@[simp] private lemma n_c (x : T) : (-x).c = -x.c := rfl
@[simp] private lemma s_a (x y : T) : (x - y).a = x.a - y.a := rfl
@[simp] private lemma s_b (x y : T) : (x - y).b = x.b - y.b := rfl
@[simp] private lemma s_c (x y : T) : (x - y).c = x.c - y.c := rfl
@[simp] private lemma mul_a (x y : T) : (x * y).a = x.a * y.a + 2 * (x.b * y.c + x.c * y.b) := rfl
@[simp] private lemma mul_b (x y : T) : (x * y).b = x.a * y.b + x.b * y.a + 2 * (x.c * y.c) := rfl
@[simp] private lemma mul_c (x y : T) : (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a := rfl

private instance : CommRing T where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by apply T.ext3 <;> simp <;> ring
  zero_add _ := by apply T.ext3 <;> simp
  add_zero _ := by apply T.ext3 <;> simp
  sub_eq_add_neg _ _ := by apply T.ext3 <;> simp <;> ring
  neg_add_cancel _ := by apply T.ext3 <;> simp
  add_comm _ _ := by apply T.ext3 <;> simp <;> ring
  left_distrib _ _ _ := by apply T.ext3 <;> simp <;> ring
  right_distrib _ _ _ := by apply T.ext3 <;> simp <;> ring
  zero_mul _ := by apply T.ext3 <;> simp
  mul_zero _ := by apply T.ext3 <;> simp
  mul_assoc _ _ _ := by apply T.ext3 <;> simp <;> ring
  one_mul _ := by apply T.ext3 <;> simp
  mul_one _ := by apply T.ext3 <;> simp
  mul_comm _ _ := by apply T.ext3 <;> simp <;> ring

private lemma nc_eq (n : ℕ) : (n : T) = ⟨n, 0, 0⟩ := by
  induction n with | zero => rfl | succ n ih => rw [Nat.cast_succ, ih]; exact T.ext3 (by simp) (by simp) (by simp)
private lemma ncm_a (n : ℕ) (x : T) : ((n : T) * x).a = n * x.a := by rw [nc_eq, mul_a]; ring
private lemma ncm_b (n : ℕ) (x : T) : ((n : T) * x).b = n * x.b := by rw [nc_eq, mul_b]; ring
private lemma ncm_c (n : ℕ) (x : T) : ((n : T) * x).c = n * x.c := by rw [nc_eq, mul_c]; ring

private def ε : T := ⟨1, 1, 1⟩
private def εi : T := ⟨-1, 1, 0⟩
private def tp (x : T) : ℕ → T | 0 => ⟨1, 0, 0⟩ | n + 1 => tp x n * x
private lemma tp_eq (x : T) (n : ℕ) : tp x n = x ^ n := by induction n with | zero => rfl | succ n ih => rw [tp, ih, pow_succ]
private def Ec : ℤ → T | Int.ofNat n => tp ε n | Int.negSucc n => tp εi (n + 1)
private def Nm (x : T) : ℤ := x.a * x.a * x.a + 2 * (x.b * x.b * x.b) + 4 * (x.c * x.c * x.c) - 6 * (x.a * x.b * x.c)

private def params : ℕ → ℕ × ℕ
  | 1 | 4 | 5 | 20 => (3, 3) | 3 | 15 => (5, 8) | 60 => (11, 40)
  | 2 | 6 | 10 | 30 => (2, 4) | 12 => (9, 9) | _ => (3, 3)

private def gam (m : ℤ) (e : T) : T := ⟨(e.a - 1) / m, e.b / m, e.c / m⟩
private def lift (m : ℤ) (g : T) : T := ⟨1 + m * g.a, m * g.b, m * g.c⟩

private def finalOK (β : T) : Bool :=
  decide (|β.a + 4 * β.c| ≤ 60) && (decide (β.a < 1) || decide (-β.c < 1) ||
    (List.range 61).all fun g => !(decide ((g : ℤ) * g * Nm β = β.a + 4 * β.c) && decide (3 ≤ (g : ℤ) * (β.a + β.c))))

private def classOK (h : T) : Bool :=
  let N := Nm h; let m := (params N.natAbs).1; let K := (params N.natAbs).2
  let g1 := gam m (tp ε K); let g2 := gam m (tp εi K)
  decide (0 < K) && decide (2 ≤ m) && decide (tp ε K = lift m g1) && decide (tp εi K = lift m g2) &&
  (List.range K).all fun r =>
    let v := h * tp ε r
    decide (v.b % m ≠ 0) ||
    (List.range m).all (fun g => decide (((g : ℤ) * g * N - (v.a + 4 * v.c)) % m ≠ 0)) ||
    decide (Int.gcd (Int.gcd v.a v.c) m ≠ 1) ||
    (decide (m = 3 ∨ m = 5 ∨ m = 11) && [(r : ℤ) + K, r, r - K, r - 2 * K].any fun r0 =>
      let β := h * Ec r0
      decide (β.b = 0) && decide ((β * g1).b % m ≠ 0) && decide ((β * g2).b % m ≠ 0) && finalOK β)

private def boxOK : Bool :=
  (List.range 13).all fun i => (List.range 11).all fun j => (List.range 9).all fun k =>
    let h : T := ⟨(i : ℤ) - 6, (j : ℤ) - 5, (k : ℤ) - 4⟩
    decide (Nm h = 0) || decide (60 % Nm h ≠ 0) || classOK h

private lemma boxOK_true : boxOK = true := by decide +kernel

private lemma skolem (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (γ β : T) (hβ : β.b = 0)
    (hl : (β * γ).b % p ≠ 0) (t : ℕ) (h : (β * (1 + (p : T) * γ) ^ t).b = 0) : t = 0 := by
  by_contra ht
  obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht p hp.ne_one
  have powA (j : ℕ) (δ : T) : ∃ δ', (1 + (p : T) ^ (j + 1) * δ) ^ p = 1 + (p : T) ^ (j + 2) * (δ + p * δ') := by
    obtain ⟨p', hp'⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
    set x := (p : T) ^ (j + 1) * δ with hx
    have e1 : (1 + x) ^ p = ∑ i ∈ Finset.range (p + 1), x ^ i * (p.choose i : T) := by rw [add_comm, add_pow]; simp only [one_pow, mul_one]
    rw [show p + 1 = p' + 1 + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ'] at e1
    have hdvd : (p : T) ^ (j + 3) ∣ ∑ i ∈ Finset.range (p' + 1), x ^ (i + 1 + 1) * (p.choose (i + 1 + 1) : T) :=
      Finset.dvd_sum fun i hi => by
        rw [Finset.mem_range] at hi; rw [hx, mul_pow, ← pow_mul]
        rcases Nat.lt_or_ge i p' with h | h
        · obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := i + 1 + 1) (by omega) (by omega)
          rw [hc]
          exact (pow_dvd_pow (p : T) (show j + 3 ≤ (j + 1) * (i + 1 + 1) + 1 by nlinarith)).trans ⟨δ ^ (i + 1 + 1) * c, by push_cast; ring⟩
        · rw [show i + 1 + 1 = p by omega, Nat.choose_self]
          exact (pow_dvd_pow (p : T) (show j + 3 ≤ (j + 1) * p by nlinarith)).trans ⟨δ ^ p, by push_cast; ring⟩
    obtain ⟨S, hS⟩ := hdvd
    exact ⟨S, by rw [e1, hS]; simp only [zero_add, pow_one, pow_zero, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, mul_one, hx]; ring⟩
  have skPow : ∀ k, ∃ ρ, (1 + (p : T) * γ) ^ (p ^ k) = 1 + (p : T) ^ (k + 1) * (γ + p * ρ) := fun k => by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih => obtain ⟨ρ, hρ⟩ := ih; obtain ⟨δ', hδ'⟩ := powA k (γ + p * ρ); exact ⟨ρ + δ', by rw [pow_succ, pow_mul, hρ, hδ']; ring⟩
  have powB (δ : T) : ∀ k : ℕ, ∃ σ, (1 + (p : T) ^ (v + 1) * δ) ^ k = 1 + (p : T) ^ (v + 1) * (k * δ + p * σ) := fun k => by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih => obtain ⟨σ, hσ⟩ := ih; exact ⟨σ + (p : T) ^ v * (k * δ + p * σ) * δ, by rw [pow_succ, hσ]; push_cast; ring⟩
  obtain ⟨ρ, hρ⟩ := skPow v; obtain ⟨σ, hσ⟩ := powB (γ + p * ρ) u
  rw [pow_mul, hρ, hσ] at h
  rw [show β * (1 + (p : T) ^ (v + 1) * (u * (γ + p * ρ) + p * σ)) =
      β + ((p ^ (v + 1) : ℕ) : T) * ((u : T) * (β * γ) + (p : T) * (β * ((u : T) * ρ + σ))) by push_cast; ring] at h
  generalize β * γ = w1 at h hl; generalize β * ((u : T) * ρ + σ) = w2 at h
  rw [add_b, ncm_b, add_b, ncm_b, ncm_b, hβ, zero_add] at h
  have h2 : (u : ℤ) * w1.b + p * w2.b = 0 := (mul_eq_zero.mp h).resolve_left (by positivity)
  have h3 : (p : ℤ) ∣ (u : ℤ) * w1.b := ⟨-w2.b, by linarith⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h3 with h4 | h4
  · exact hu (Int.natCast_dvd_natCast.mp h4)
  · exact hl (Int.emod_eq_zero_of_dvd h4)

private def εU : Tˣ := ⟨ε, εi, by decide, by decide⟩
private def E (n : ℤ) : T := ((εU ^ n : Tˣ) : T)
private lemma E_add (m n : ℤ) : E (m + n) = E m * E n := by simp [E, zpow_add]
private lemma E_nat (k : ℕ) : E k = ε ^ k := by simp [E, εU]
private lemma E_negSucc (k : ℕ) : E (Int.negSucc k) = εi ^ (k + 1) := by rw [E, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]; rfl
private lemma Nm_mul (x y : T) : Nm (x * y) = Nm x * Nm y := by simp only [Nm, mul_a, mul_b, mul_c]; ring
private lemma Nm_E (n : ℤ) : Nm (E n) = 1 := by
  let H : T →* ℤ := ⟨⟨Nm, by decide⟩, Nm_mul⟩
  cases n with
  | ofNat k =>
    have := E_nat k; simp only [Int.ofNat_eq_natCast] at *; rw [this]
    change H (ε ^ k) = 1; rw [map_pow]; simp [H, Nm, ε]
  | negSucc k =>
    rw [E_negSucc]; change H (εi ^ (k + 1)) = 1; rw [map_pow]; simp [H, Nm, εi]

private lemma E_mul (K : ℕ) (q : ℤ) :
    (E (K * q) = (tp ε K) ^ q.toNat ∧ 0 ≤ q) ∨ (E (K * q) = (tp εi K) ^ (-q).toNat ∧ q < 0) := by
  rcases le_or_gt 0 q with hq | hq
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    exact Or.inl ⟨by rw [show ((K : ℤ) * (k : ℤ)) = ((K * k : ℕ) : ℤ) by push_cast; ring, E_nat, tp_eq, Int.toNat_natCast, pow_mul], hq⟩
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hq.le
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by rintro rfl; simp at hk; omega)
    subst hk; refine Or.inr ⟨?_, hq⟩
    rw [show ((K : ℤ) * -((k' + 1 : ℕ) : ℤ)) = -((K * (k' + 1) : ℕ) : ℤ) by push_cast; ring, tp_eq, neg_neg, Int.toNat_natCast, ← pow_mul]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [E]
    · obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
      rw [show ((K' + 1) * (k' + 1) : ℕ) = (K' * (k' + 1) + k') + 1 by ring,
        show -(((K' * (k' + 1) + k') + 1 : ℕ) : ℤ) = Int.negSucc (K' * (k' + 1) + k') from rfl, E_negSucc]

private lemma classOK_sound (h : T) (hc : classOK h = true) (n a b g : ℤ)
    (hη : E n * h = ⟨a, 0, -b⟩) (hg : 1 ≤ g) (hN : g ^ 2 * Nm h = a - 4 * b) (hN0 : Nm h ≠ 0)
    (hab : IsCoprime a b) (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 3 ≤ g * (a - b)) : False := by
  unfold classOK at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
  generalize (params (Nm h).natAbs).1 = m at hc; generalize (params (Nm h).natAbs).2 = K at hc
  obtain ⟨⟨⟨⟨hK0, hm2⟩, h1⟩, h2⟩, hr⟩ := hc
  have lEq (x : T) : lift m x = 1 + (m : T) * x :=
    T.ext3 (by rw [add_a, ncm_a]; rfl) (by rw [add_b, ncm_b]; change m * x.b = 0 + m * x.b; ring) (by rw [add_c, ncm_c]; change m * x.c = 0 + m * x.c; ring)
  rw [lEq] at h1 h2
  generalize gam m (tp ε K) = g1 at h1 hr; generalize gam m (tp εi K) = g2 at h2 hr
  have hr0 : 0 ≤ n % K := Int.emod_nonneg n (by exact_mod_cast hK0.ne')
  have hrK : n % K < K := Int.emod_lt_of_pos n (by exact_mod_cast hK0)
  set r := (n % K).toNat with hrdef; set q := n / K
  have hn : n = (r : ℤ) + K * q := by rw [hrdef, Int.toNat_of_nonneg hr0]; exact (Int.emod_add_mul_ediv n K).symm
  specialize hr r (by omega)
  have hE : E n * h = h * tp ε r * E (K * q) := by rw [hn, E_add, E_nat, tp_eq]; ring
  have cPow (γ : T) : ∀ t : ℕ, ∃ ρ, (1 + (m : T) * γ) ^ t = 1 + (m : T) * ρ := fun t => by
    induction t with | zero => exact ⟨0, by simp⟩ | succ t ih => obtain ⟨ρ, hρ⟩ := ih; exact ⟨ρ + γ + m * ρ * γ, by rw [pow_succ, hρ]; ring⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, E (K * q) = 1 + (m : T) * ρ := by
    rcases E_mul K q with ⟨he, _⟩ | ⟨he, _⟩ <;> [rw [he, h1]; rw [he, h2]] <;> exact cPow _ _
  have hcomp : (⟨a, 0, -b⟩ : T) = h * tp ε r + (m : T) * (h * tp ε r * ρ) := by rw [← hη, hE, hρ]; ring
  generalize h * tp ε r * ρ = w at hcomp
  have hca := congrArg T.a hcomp; have hcb := congrArg T.b hcomp; have hcc := congrArg T.c hcomp
  simp only [add_a, add_b, add_c, ncm_a, ncm_b, ncm_c] at hca hcb hcc
  generalize h * tp ε r = v at hca hcb hcc hr
  rcases hr with ((k1 | k2) | k3) | ⟨hm, r0, hr0mem, ⟨⟨hβb, hl1⟩, hl2⟩, hfin⟩
  · exact k1 (by rw [show v.b = (m : ℤ) * (-w.b) by linarith]; exact Int.mul_emod_right _ _)
  · have hgm : 0 ≤ g % m := Int.emod_nonneg g (by exact_mod_cast (by omega : m ≠ 0))
    have hgm' : g % m < m := Int.emod_lt_of_pos g (by exact_mod_cast (by omega : 0 < m))
    apply k2 (g % m).toNat (by omega)
    rw [Int.toNat_of_nonneg hgm,
      show g % ↑m * (g % ↑m) * Nm h - (v.a + 4 * v.c) = (m : ℤ) * (-2 * g * (g / m) * Nm h + m * (g / m) ^ 2 * Nm h + w.a + 4 * w.c) by
        rw [Int.emod_def]; linear_combination hN + hca + 4 * hcc]
    exact Int.mul_emod_right _ _
  · apply k3
    set d : ℕ := Int.gcd (Int.gcd v.a v.c) m
    have hd3 : (d : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_right _ _
    have hda : (d : ℤ) ∣ a := by rw [hca]; exact dvd_add ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)) (dvd_mul_of_dvd_left hd3 _)
    have hdb : (d : ℤ) ∣ b := by
      rw [show b = -(v.c + m * w.c) by linarith]
      exact (dvd_add ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _)) (dvd_mul_of_dvd_left hd3 _)).neg_right
    rcases Int.isUnit_iff.mp (hab.isUnit_of_dvd' hda hdb) with h' | h'
    · exact_mod_cast h'
    · omega
  · have hp : m.Prime ∧ 3 ≤ m := by rcases hm with rfl | rfl | rfl <;> norm_num
    obtain ⟨j0, hj0⟩ : ∃ j0 : ℤ, r0 = r + K * j0 := by
      rcases hr0mem with h' | h' | h' | h'
      · exact ⟨1, by rw [h']; ring⟩
      · exact ⟨0, by rw [h']; ring⟩
      · exact ⟨-1, by rw [h']; ring⟩
      · exact ⟨-2, by rw [h']; ring⟩
    have hEc : E r0 = Ec r0 := by cases r0 with | ofNat k => rw [Ec, tp_eq]; exact E_nat k | negSucc k => rw [Ec, tp_eq]; exact E_negSucc k
    rw [← hEc] at hβb hl1 hl2 hfin
    have hE2 : E n * h = h * E r0 * E (K * (q - j0)) := by rw [show n = r0 + K * (q - j0) by rw [hn, hj0]; ring, E_add]; ring
    have hb0 : (E n * h).b = 0 := by rw [hη]
    have ht : q - j0 = 0 := by
      rcases E_mul K (q - j0) with ⟨he, hq0⟩ | ⟨he, hq0⟩
      · rw [hE2, he, h1] at hb0; have := skolem m hp.1 hp.2 g1 _ hβb hl1 _ hb0; omega
      · rw [hE2, he, h2] at hb0; have := skolem m hp.1 hp.2 g2 _ hβb hl2 _ hb0; omega
    rw [ht, mul_zero, show E 0 = 1 by simp [E], mul_one] at hE2; rw [hE2] at hη
    have hNb : Nm (h * E r0) = Nm h := by rw [Nm_mul, Nm_E, mul_one]
    unfold finalOK at hfin
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hfin
    obtain ⟨h60, (h1' | h2') | h3'⟩ := hfin
    · have : (h * E r0).a = a := by rw [hη]
      omega
    · have : (h * E r0).c = -b := by rw [hη]
      omega
    · rw [show (h * E r0).a = a by rw [hη], show (h * E r0).c = -b by rw [hη]] at h60 h3'
      rw [hNb] at h3'
      have habs : |g ^ 2 * Nm h| ≤ 60 := by rw [hN]; convert h60 using 2; ring
      have hN1 : 1 ≤ |Nm h| := Int.one_le_abs hN0
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ g ^ 2)] at habs
      have hg60 : g < 61 := by nlinarith
      have h3g := h3' g.toNat (by omega); rw [Int.toNat_of_nonneg (by omega)] at h3g
      rcases h3g with h' | h'
      · exact h' (by rw [← sq, hN]; ring)
      · exact h' (by linarith)

noncomputable def α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
private lemma α3 : α ^ 3 = 2 := by rw [α, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
private noncomputable def ev (x : T) : ℝ := x.a + x.b * α + x.c * α ^ 2
private lemma ev_mul (x y : T) : ev (x * y) = ev x * ev y := by
  simp only [ev, mul_a, mul_b, mul_c]; push_cast
  linear_combination (-(x.b * y.c + x.c * y.b : ℝ) - x.c * y.c * α) * α3

private lemma box_exists (η : T) (hN0 : Nm η ≠ 0) (hN : |Nm η| ≤ 60) :
    ∃ n : ℤ, ∃ h : T, E n * h = η ∧ Nm h = Nm η ∧ -6 ≤ h.a ∧ h.a ≤ 6 ∧ -5 ≤ h.b ∧ h.b ≤ 5 ∧ -4 ≤ h.c ∧ h.c ≤ 4 := by
  have αpos : 0 < α := by unfold α; positivity
  have αlo : 1.25 < α := by by_contra hc; push Not at hc; have := pow_le_pow_left₀ αpos.le hc 3; rw [α3] at this; norm_num at this
  have αhi : α < 1.26 := by by_contra hc; push Not at hc; have := pow_le_pow_left₀ (by norm_num) hc 3; rw [α3] at this; norm_num at this
  let adj (x : T) : T := ⟨x.a ^ 2 - 2 * x.b * x.c, 2 * x.c ^ 2 - x.a * x.b, x.b ^ 2 - x.a * x.c⟩
  have ev_adj (x : T) : ev x * ev (adj x) = Nm x := by rw [← ev_mul]; simp only [ev, adj, Nm, mul_a, mul_b, mul_c]; push_cast; ring
  have hev : ev η ≠ 0 := fun h0 => hN0 (by have := ev_adj η; rw [h0, zero_mul] at this; exact_mod_cast this.symm)
  let er := ev ε
  have er_eq : er = 1 + α + α ^ 2 := by simp [er, ev, ε]
  have er_gt : 1 < er := by rw [er_eq]; nlinarith
  have er_lt : er < 3.85 := by rw [er_eq]; nlinarith
  have ev_E (n : ℤ) : ev (E n) = er ^ n := by
    have ev1 : ev 1 = 1 := by change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * α + ((0 : ℤ) : ℝ) * α ^ 2 = 1; norm_num
    let H : T →* ℝ := ⟨⟨ev, ev1⟩, ev_mul⟩
    cases n with
    | ofNat k =>
      have := E_nat k; simp only [Int.ofNat_eq_natCast] at *; rw [this, zpow_natCast]
      change H (ε ^ k) = _; rw [map_pow]; rfl
    | negSucc k =>
      rw [E_negSucc, zpow_negSucc]; change H (εi ^ (k + 1)) = _; rw [map_pow]
      have hεi : ev εi = er⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← ev_mul, show ε * εi = 1 by decide, ev1])
      change ev εi ^ (k + 1) = _; rw [hεi, inv_pow]
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (abs_pos.mpr hev) er_gt
  refine ⟨n, E (-n) * η, by rw [← mul_assoc, ← E_add, add_neg_cancel, show E 0 = 1 by simp [E], one_mul], by rw [Nm_mul, Nm_E, one_mul], ?_⟩
  set h := E (-n) * η with hh
  have hevh : ev h = er ^ (-n) * ev η := by rw [hh, ev_mul, ev_E]
  have erpos : 0 < er := lt_trans one_pos er_gt
  have hpn : 0 < er ^ (-n) := zpow_pos erpos _
  have hinv : er ^ (-n) * er ^ n = 1 := by rw [← zpow_add₀ erpos.ne', neg_add_cancel, zpow_zero]
  have hu1 : 1 ≤ |ev h| := by rw [hevh, abs_mul, abs_of_pos hpn]; calc (1 : ℝ) = er ^ (-n) * er ^ n := hinv.symm
    _ ≤ er ^ (-n) * |ev η| := by gcongr
  have hu2 : |ev h| < er := by rw [hevh, abs_mul, abs_of_pos hpn]; calc er ^ (-n) * |ev η| < er ^ (-n) * er ^ (n + 1) := by gcongr
    _ = er := by rw [zpow_add_one₀ erpos.ne', ← mul_assoc, hinv, one_mul]
  have hNh : Nm h = Nm η := by rw [hh, Nm_mul, Nm_E, one_mul]
  have hw : |ev (adj h)| ≤ 60 := by
    have e2 : |ev h| * |ev (adj h)| = |(Nm h : ℝ)| := by rw [← abs_mul, ev_adj]
    have e3 : |(Nm h : ℝ)| ≤ 60 := by rw [hNh]; exact_mod_cast hN
    nlinarith [abs_nonneg (ev (adj h))]
  have hQ : 3 * ((h.a : ℝ) ^ 2 + α ^ 2 * h.b ^ 2 + 2 * α * h.c ^ 2) = ev h ^ 2 + 2 * ev (adj h) := by
    simp only [ev, adj]; push_cast; linear_combination (-(2 * h.b * h.c : ℝ) - h.c ^ 2 * α) * α3
  have hsq : ev h ^ 2 < er ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hu2 (abs_nonneg _) (by norm_num)
  have hw' : ev (adj h) ≤ 60 := (abs_le.mp hw).2
  have her2 : er ^ 2 < 3.85 ^ 2 := pow_lt_pow_left₀ er_lt (by linarith) (by norm_num)
  have hQb : (h.a : ℝ) ^ 2 + α ^ 2 * h.b ^ 2 + 2 * α * h.c ^ 2 < 45 := by nlinarith
  have ta : (0 : ℝ) ≤ h.a ^ 2 := sq_nonneg _
  have tb : (0 : ℝ) ≤ α ^ 2 * h.b ^ 2 := by positivity
  have tc : (0 : ℝ) ≤ 2 * α * h.c ^ 2 := by positivity
  have hα2 : (1.5625 : ℝ) < α ^ 2 := by nlinarith
  have ia : h.a ^ 2 < 45 := by exact_mod_cast (by push_cast; linarith : ((h.a ^ 2 : ℤ) : ℝ) < 45)
  have ib : h.b ^ 2 < 29 := by exact_mod_cast (by push_cast; by_contra hc; push Not at hc; nlinarith : ((h.b ^ 2 : ℤ) : ℝ) < 29)
  have ic : h.c ^ 2 < 18 := by exact_mod_cast (by push_cast; by_contra hc; push Not at hc; nlinarith : ((h.c ^ 2 : ℤ) : ℝ) < 18)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem OMA.solution : type_of% @Erdos686.erdos_686.variants.four_three := by
  rintro ⟨n, m, hm, h⟩
  simp only [Finset.prod_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton] at h
  rw [eq_div_iff (by positivity)] at h; push_cast at h
  have h' : ((m : ℤ) + 1) * ((m : ℤ) + 2) * ((m : ℤ) + 3) = 4 * (((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3)) := by
    exact_mod_cast (by linear_combination -h : ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3) = 4 * (((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3)))
  have hm' : (n : ℤ) + 3 ≤ m := by exact_mod_cast hm
  set X : ℤ := m + 2; set Y : ℤ := n + 2
  have hXY : X ^ 3 - X = 4 * (Y ^ 3 - Y) := by linear_combination h'
  have hY : 2 ≤ Y := by have := Int.natCast_nonneg n; linarith
  have hX : Y + 3 ≤ X := by linarith
  have hgpos : 0 < Int.gcd X Y := Int.gcd_pos_of_ne_zero_left _ (by omega)
  obtain ⟨a, b, hab1, hXa, hYb⟩ := Int.exists_gcd_one hgpos
  set g : ℤ := (Int.gcd X Y : ℤ)
  have hg : 1 ≤ g := by dsimp [g]; exact_mod_cast (show 1 ≤ Int.gcd X Y by omega)
  have ha : 1 ≤ a := by by_contra hc; push Not at hc; nlinarith
  have hb : 1 ≤ b := by by_contra hc; push Not at hc; nlinarith
  have hab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hab1
  set N : ℤ := a ^ 3 - 4 * b ^ 3
  have hN : g ^ 2 * N = a - 4 * b := by
    have e : g * (g ^ 2 * N - (a - 4 * b)) = 0 := by rw [hXa, hYb] at hXY; linear_combination hXY
    rcases mul_eq_zero.mp e with e | e <;> omega
  have hN0 : N ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hN; have h4 : a ^ 3 - 4 * b ^ 3 = 0 := h0
    rw [show a = 4 * b by linarith] at h4
    have : 0 < b ^ 3 := by positivity
    nlinarith
  have hdiv : N ∣ 60 := by
    have hcop : IsCoprime N (b ^ 3) := by
      have h2 := (hab.pow_left (m := 3)).add_mul_left_left (-4 * b ^ 2)
      rw [show a ^ 3 + b * (-4 * b ^ 2) = N by ring] at h2; exact h2.pow_right
    exact hcop.dvd_of_dvd_mul_right ⟨1 - 48 * b ^ 2 * g ^ 2 - 12 * b * g ^ 4 * N - g ^ 6 * N ^ 2, by
      linear_combination (a ^ 2 + a * (4 * b + g ^ 2 * N) + (4 * b + g ^ 2 * N) ^ 2) * hN⟩
  have hNη : Nm ⟨a, 0, -b⟩ = N := by simp [Nm, N]; ring
  have habs : |N| ≤ 60 := Int.le_of_dvd (by norm_num) ((abs_dvd N 60).mpr hdiv)
  obtain ⟨k, h0, hE, hNm, b1, b2, b3, b4, b5, b6⟩ := box_exists ⟨a, 0, -b⟩ (hNη ▸ hN0) (hNη ▸ habs)
  rw [hNη] at hNm
  have hcls : classOK h0 = true := by
    have H := boxOK_true; unfold boxOK at H; simp only [List.all_eq_true, List.mem_range] at H
    have H2 := H (h0.a + 6).toNat (by omega) (h0.b + 5).toNat (by omega) (h0.c + 4).toNat (by omega)
    have he : (⟨((h0.a + 6).toNat : ℤ) - 6, ((h0.b + 5).toNat : ℤ) - 5, ((h0.c + 4).toNat : ℤ) - 4⟩ : T) = h0 :=
      T.ext3 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    rw [he] at H2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at H2
    rcases H2 with (h1 | h2) | h3
    · exact absurd h1 (hNm ▸ hN0)
    · exact absurd (Int.emod_eq_zero_of_dvd (hNm ▸ hdiv)) h2
    · exact h3
  exact classOK_sound h0 hcls k a b g hE hg (hNm ▸ hN) (hNm ▸ hN0) hab ha hb (by rw [hXa, hYb] at hX; linarith)
