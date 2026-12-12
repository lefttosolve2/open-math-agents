import OMAStatements.S_mo_406342
import Mathlib

namespace OMA.Sol406342
open OMA.S_mo_406342 Polynomial

theorem dvdI (m : ℕ) (k : ℤ) : m ∣ k.natAbs ↔ (m : ℤ) ∣ k := Int.natCast_dvd.symm

theorem gdvd (m : ℕ) (b : ℤ) : ((Nat.gcd m b.natAbs : ℕ) : ℤ) ∣ b :=
  Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)

theorem half (m : ℕ) (hm : 1 ≤ m) (b : ℤ) (hb : ¬ (m : ℤ) ∣ b) : 2 * Nat.gcd m b.natAbs ≤ m := by
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_left m b.natAbs
  have t0 : t ≠ 0 := by rintro rfl; omega
  have t1 : t ≠ 1 := by
    rintro rfl
    apply hb
    rw [← dvdI, ht, mul_one]
    exact Nat.gcd_dvd_right _ _
  have : 2 ≤ t := by omega
  calc 2 * Nat.gcd m b.natAbs ≤ t * Nat.gcd m b.natAbs := Nat.mul_le_mul_right _ this
    _ = m := by rw [mul_comm]; exact ht.symm

theorem gpos (m : ℕ) (hm : 1 ≤ m) (b : ℤ) : 1 ≤ Nat.gcd m b.natAbs := Nat.gcd_pos_of_pos_left _ hm

theorem lenBound (m : ℕ) (hm : 1 ≤ m) (B : List ℤ) (hB : ∀ b ∈ B, ¬ (m : ℤ) ∣ b) :
    (B.length : ℤ) * m ≤ 2 * (B.map fun b => (m : ℤ) - Nat.gcd m b.natAbs).sum := by
  induction B with
  | nil => simp
  | cons a B ih =>
    have h1 := half m hm a (hB a (by simp))
    have h2 := ih (fun b hb => hB b (by simp [hb]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    have : (2 * Nat.gcd m a.natAbs : ℕ) ≤ m := h1
    have h3 : 2 * ((Nat.gcd m a.natAbs : ℕ) : ℤ) ≤ m := by exact_mod_cast this
    linarith

theorem core (m : ℕ) (hm : 1 ≤ m) (B : List ℤ) (hB : ∀ b ∈ B, ¬ (m : ℤ) ∣ b)
    (hs : (m : ℤ) ∣ B.sum) (hg : ∀ d : ℕ, d ∣ m → (∀ b ∈ B, (d : ℤ) ∣ b) → d = 1) :
    0 ≤ 2 - 2 * (m : ℤ) + (B.map fun b => (m : ℤ) - Nat.gcd m b.natAbs).sum ∧ B.length ≠ 1 ∧
    (2 - 2 * (m : ℤ) + (B.map fun b => (m : ℤ) - Nat.gcd m b.natAbs).sum = 0 ↔ B.length ≤ 2) := by
  have mdvd : ∀ d : ℕ, d ∣ m → (d : ℤ) ∣ B.sum := fun d hd =>
    (Int.natCast_dvd_natCast.mpr hd).trans hs
  have cop : ∀ x y z : ℤ, (∀ d : ℕ, d ∣ m → (d : ℤ) ∣ x → (d : ℤ) ∣ y → (d : ℤ) ∣ z → d = 1) →
      (m : ℤ) ∣ x + y + z → Nat.Coprime (Nat.gcd m x.natAbs) (Nat.gcd m y.natAbs) := by
    intro x y z hg' hs'
    apply hg' _ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    · exact (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans (gdvd m x)
    · exact (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans (gdvd m y)
    · have px : ((Nat.gcd (Nat.gcd m x.natAbs) (Nat.gcd m y.natAbs) : ℕ) : ℤ) ∣ x :=
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans (gdvd m x)
      have py : ((Nat.gcd (Nat.gcd m x.natAbs) (Nat.gcd m y.natAbs) : ℕ) : ℤ) ∣ y :=
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans (gdvd m y)
      have ps : ((Nat.gcd (Nat.gcd m x.natAbs) (Nat.gcd m y.natAbs) : ℕ) : ℤ) ∣ x + y + z :=
        (Int.natCast_dvd_natCast.mpr
          ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))).trans hs'
      have := dvd_sub (dvd_sub ps px) py
      rwa [show x + y + z - x - y = z by ring] at this
  rcases B with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, rest⟩⟩⟩⟩
  · have := hg m dvd_rfl (by simp)
    subst this; simp
  · exact absurd (by simpa using hs) (hB a (by simp))
  · have ga : Nat.gcd m a.natAbs = 1 := by
      apply hg _ (Nat.gcd_dvd_left _ _)
      have h1 := gdvd m a
      have h2 := mdvd _ (Nat.gcd_dvd_left m a.natAbs)
      simp only [List.sum_cons, List.sum_nil, add_zero] at h2
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h1
      · have := dvd_sub h2 h1; simpa using this
    have gb : Nat.gcd m b.natAbs = 1 := by
      apply hg _ (Nat.gcd_dvd_left _ _)
      have h1 := gdvd m b
      have h2 := mdvd _ (Nat.gcd_dvd_left m b.natAbs)
      simp only [List.sum_cons, List.sum_nil, add_zero] at h2
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · have := dvd_sub h2 h1; simpa using this
      · exact h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil, ga, gb]
    push_cast
    refine ⟨by linarith, by norm_num, ⟨fun _ => by norm_num, fun _ => by ring⟩⟩
  · have hg3 : ∀ d : ℕ, d ∣ m → (d : ℤ) ∣ a → (d : ℤ) ∣ b → (d : ℤ) ∣ c → d = 1 :=
      fun d hd h1 h2 h3 => hg d hd (by
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> assumption)
    have hs3 : (m : ℤ) ∣ a + b + c := by simpa [add_assoc] using hs
    have hab := cop a b c hg3 hs3
    have hac := cop a c b (fun d hd h1 h2 h3 => hg3 d hd h1 h3 h2)
      (by rw [show a + c + b = a + b + c by ring]; exact hs3)
    have hbc := cop b c a (fun d hd h1 h2 h3 => hg3 d hd h3 h1 h2)
      (by rw [show b + c + a = a + b + c by ring]; exact hs3)
    have d1 : Nat.gcd m a.natAbs * Nat.gcd m b.natAbs ∣ m :=
      hab.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have d2 : Nat.gcd m a.natAbs * Nat.gcd m b.natAbs * Nat.gcd m c.natAbs ∣ m :=
      (Nat.Coprime.mul hac hbc).mul_dvd_of_dvd_of_dvd d1 (Nat.gcd_dvd_left _ _)
    have le := Nat.le_of_dvd (by omega) d2
    have h1 := half m hm a (hB a (by simp))
    have h2 := half m hm b (hB b (by simp))
    have h3 := half m hm c (hB c (by simp))
    have p1 := gpos m hm a
    have p2 := gpos m hm b
    have p3 := gpos m hm c
    have key : Nat.gcd m a.natAbs + Nat.gcd m b.natAbs + Nat.gcd m c.natAbs ≤ m + 1 := by
      set x := Nat.gcd m a.natAbs
      set y := Nat.gcd m b.natAbs
      set z := Nat.gcd m c.natAbs
      by_cases hx : x = 1
      · omega
      by_cases hy : y = 1
      · omega
      by_cases hz : z = 1
      · omega
      have x2 : 2 ≤ x := by omega
      have y2 : 2 ≤ y := by omega
      have z2 : 2 ≤ z := by omega
      have e1 : x + y ≤ x * y := by nlinarith
      have e2 : (x + y) * z ≤ x * y * z := Nat.mul_le_mul_right _ e1
      have e3 : x + y + z ≤ (x + y) * z := by nlinarith
      omega
    have keyZ : ((Nat.gcd m a.natAbs : ℕ) : ℤ) + (Nat.gcd m b.natAbs : ℕ) + (Nat.gcd m c.natAbs : ℕ)
        ≤ m + 1 := by exact_mod_cast key
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil]
    refine ⟨by linarith, by norm_num, ⟨fun h => by linarith, fun h => by omega⟩⟩
  · have := lenBound m hm _ hB
    simp only [List.length_cons] at this ⊢
    push_cast at this
    refine ⟨by nlinarith, by omega, ⟨fun h => by nlinarith, fun h => by omega⟩⟩

theorem foldDvd (d : ℕ) (ks : List ℤ) : ∀ g, d ∣ g → (∀ k ∈ ks, (d : ℤ) ∣ k) →
    d ∣ ks.foldl (fun g k => Nat.gcd g k.natAbs) g := by
  induction ks with
  | nil => intro g hg _; simpa using hg
  | cons k ks ih =>
    intro g hg h
    rw [List.foldl_cons]
    exact ih _ (Nat.dvd_gcd hg (Int.natCast_dvd.mp (h k (by simp))))
      (fun k' hk' => h k' (by simp [hk']))

theorem sumFilter (m : ℕ) (L : List ℤ) : (L.map (ramContrib m)).sum =
    ((L.filter (fun k => decide (¬ (m ∣ k.natAbs)))).map (ramContrib m)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : m ∣ a.natAbs
    · simp [List.filter_cons, h, ramContrib, Nat.gcd_eq_left h, ih]
    · simp [List.filter_cons, h, ih]

theorem dvdFilter (m : ℕ) (L : List ℤ) :
    (m : ℤ) ∣ L.sum - (L.filter (fun k => decide (¬ (m ∣ k.natAbs)))).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : m ∣ a.natAbs
    · simp only [List.filter_cons, h, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.sum_cons]
      rw [show a + L.sum - (L.filter (fun k => decide (¬ (m ∣ k.natAbs)))).sum =
        a + (L.sum - (L.filter (fun k => decide (¬ (m ∣ k.natAbs)))).sum) by ring]
      exact dvd_add ((dvdI m a).mp h) ih
    · simp only [List.filter_cons, h, not_false_eq_true, decide_true, ↓reduceIte, List.sum_cons]
      rw [show a + L.sum - (a + (L.filter (fun k => decide (¬ (m ∣ k.natAbs)))).sum) =
        L.sum - (L.filter (fun k => decide (¬ (m ∣ k.natAbs)))).sum by ring]
      exact ih

theorem castRam (m : ℕ) (hm : 1 ≤ m) (B : List ℤ) : (((B.map (ramContrib m)).sum : ℕ) : ℤ) =
    (B.map fun b => (m : ℤ) - Nat.gcd m b.natAbs).sum := by
  induction B with
  | nil => simp
  | cons a B ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, ramContrib]
    rw [Nat.cast_sub (Nat.gcd_le_left a.natAbs (by omega : 0 < m))]

theorem part1 (m : ℕ) (ks : List ℤ) (hk : isIrreducibleKummer m ks) :
    0 ≤ twoGenus m ks ∧ branchCount m ks ≠ 1 ∧ (twoGenus m ks = 0 ↔ branchCount m ks ≤ 2) := by
  obtain ⟨hm, hfold⟩ := hk
  set L : List ℤ := (-ks.sum) :: ks with hL
  set B := L.filter (fun k => decide (¬ (m ∣ k.natAbs))) with hBdef
  have hT : totalRam m ks = (L.map (ramContrib m)).sum := by
    simp [totalRam, L, add_comm]
  have hBC : branchCount m ks = B.length := by
    by_cases h : m ∣ ks.sum.natAbs <;> simp [branchCount, B, L, List.filter_cons, h, Int.natAbs_neg]
  have hG : twoGenus m ks = 2 - 2 * (m : ℤ) + (B.map fun b => (m : ℤ) - Nat.gcd m b.natAbs).sum := by
    rw [twoGenus, hT, sumFilter, ← castRam m hm]
  have hB : ∀ b ∈ B, ¬ (m : ℤ) ∣ b := by
    intro b hb
    rw [hBdef, List.mem_filter] at hb
    rw [← dvdI]; simpa using hb.2
  have hs : (m : ℤ) ∣ B.sum := by
    have := dvdFilter m L
    rw [← hBdef, hL, List.sum_cons, neg_add_cancel, zero_sub] at this
    exact (dvd_neg).mp this
  have hg : ∀ d : ℕ, d ∣ m → (∀ b ∈ B, (d : ℤ) ∣ b) → d = 1 := by
    intro d hd hdB
    have := foldDvd d ks m hd (fun k hk => by
      by_cases hk' : m ∣ k.natAbs
      · exact (Int.natCast_dvd_natCast.mpr hd).trans ((dvdI m k).mp hk')
      · exact hdB k (by rw [hBdef, List.mem_filter]; exact ⟨List.mem_cons_of_mem _ hk, by simpa using hk'⟩))
    rw [hfold] at this
    exact Nat.dvd_one.mp this
  rw [hG, hBC]
  exact core m hm B hB hs hg

noncomputable def toP : List ℚ → ℚ[X]
  | [] => 0
  | c :: cs => C c + X * toP cs

theorem evalP (l : List ℚ) (z : ℚ) : evalPoly l z = (toP l).eval z := by
  induction l with
  | nil => simp [evalPoly, toP]
  | cons c cs ih => simp [evalPoly, toP, ih]

theorem addP (p q : List ℚ) : toP (polyAdd p q) = toP p + toP q := by
  induction p generalizing q with
  | nil => simp [polyAdd, toP]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, toP]
    | cons b q => simp [polyAdd, toP, ih]; ring

theorem scaleP (c : ℚ) (p : List ℚ) : toP (polyScale c p) = C c * toP p := by
  induction p with
  | nil => simp [polyScale, toP]
  | cons a p ih => simp [polyScale, toP, ih]; ring

theorem mulP (p q : List ℚ) : toP (polyMul p q) = toP p * toP q := by
  induction p with
  | nil => simp [polyMul, toP]
  | cons a p ih => simp [polyMul, toP, addP, scaleP, ih]; ring

theorem powP (p : List ℚ) (n : ℕ) : toP (polyPow p n) = toP p ^ n := by
  induction n with
  | zero => simp [polyPow, toP]
  | succ n ih => rw [polyPow, mulP, ih, pow_succ, mul_comm]

theorem auxP (cs : List ℚ) : ∀ k : ℕ,
    toP (derivPolyAux k cs) = (k : ℚ[X]) * toP cs + X * derivative (toP cs) := by
  induction cs with
  | nil => intro k; simp [derivPolyAux, toP]
  | cons c cs ih =>
    intro k
    simp only [derivPolyAux, toP, ih, derivative_add, derivative_C, derivative_mul, derivative_X,
      map_mul, map_natCast]
    push_cast; ring

theorem derivP (l : List ℚ) : toP (derivPoly l) = derivative (toP l) := by
  cases l with
  | nil => simp [derivPoly, toP]
  | cons c cs =>
    simp only [derivPoly, toP, auxP, derivative_add, derivative_C, derivative_mul, derivative_X]
    push_cast; ring

theorem polyPart (A B P Q₁ X' : List ℚ) (z₀ : ℚ) (d : ℕ) (hd : 1 ≤ d)
    (hP : evalPoly P z₀ ≠ 0) (hQ1 : evalPoly Q₁ z₀ ≠ 0)
    (hall : ∀ z : ℚ,
      evalPoly A z * (evalPoly (derivPoly P) z * evalPoly (polyMul (polyPow [-z₀, 1] d) Q₁) z -
        evalPoly P z * evalPoly (derivPoly (polyMul (polyPow [-z₀, 1] d) Q₁)) z) +
      evalPoly B z * evalPoly P z * evalPoly (polyMul (polyPow [-z₀, 1] d) Q₁) z *
        evalPoly X' z = 0) : evalPoly A z₀ = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hq : toP (polyMul (polyPow [-z₀, 1] (e + 1)) Q₁) = (X - C z₀) ^ (e + 1) * toP Q₁ := by
    rw [mulP, powP]; congr 2; simp [toP]; ring
  simp only [evalP, derivP, hq] at hall hP hQ1 ⊢
  set a := toP A
  set b := toP B
  set p := toP P
  set q1 := toP Q₁
  set x' := toP X'
  have hq' : derivative ((X - C z₀) ^ (e + 1) * q1) =
      C ((e + 1 : ℕ) : ℚ) * (X - C z₀) ^ e * q1 + (X - C z₀) ^ (e + 1) * derivative q1 := by
    rw [derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel]
  rw [hq'] at hall
  set G := a * (derivative p * (X - C z₀) * q1 - p * (C ((e + 1 : ℕ) : ℚ) * q1 +
    (X - C z₀) * derivative q1)) + b * p * (X - C z₀) * q1 * x'
  have hF : (X - C z₀) ^ e * G = 0 := by
    apply Polynomial.funext
    intro z
    have := hall z
    simp only [G, eval_mul, eval_add, eval_sub, eval_pow, eval_zero] at this ⊢
    linear_combination this
  have hG : G = 0 := by
    rcases mul_eq_zero.mp hF with h | h
    · exact absurd h (pow_ne_zero _ (X_sub_C_ne_zero z₀))
    · exact h
  have hG0 := congrArg (eval z₀) hG
  simp only [G, eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_zero, sub_self] at hG0
  have : eval z₀ a * (eval z₀ p * (((e + 1 : ℕ) : ℚ) * eval z₀ q1)) = 0 := by
    linear_combination -hG0
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h hP
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (by positivity)
      · exact absurd h hQ1

end OMA.Sol406342

/-- Riemann–Hurwitz bookkeeping for cyclic covers: after discarding unramified points the
branch exponents sum to `0 mod m` and have no common divisor with `m`, which rules out one branch
point, forces both gcds to be `1` for two, makes the three gcds pairwise coprime (so their product
divides `m`) for three, and uses `gcd ≤ m/2` for four or more; the examples are field identities
and kernel computations, and the order-of-vanishing claim follows by factoring `(X - z₀)^(d-1)`
out of the polynomial identity in `ℚ[X]`. -/
theorem OMA.solution : type_of% @OMA.S_mo_406342.main := by
  open OMA.S_mo_406342 OMA.Sol406342 in
  refine ⟨part1, ⟨fun x h1 h2 => ?_, ⟨by norm_num, by decide⟩, by decide, by decide, fun t ht => ?_,
    fun z hz h4 => ?_, fun z h4 => ?_⟩, ⟨fun x h1 h2 => ?_, ⟨by norm_num, by decide⟩, by decide,
    by decide, fun x hx => ?_⟩, ⟨fun x h1 h2 => ?_, ⟨by norm_num, by decide⟩, by decide, by decide,
    fun x y y' hy h1 h2 => ?_⟩, ⟨fun r₁ r₂ m d hr hm hd z hz => ⟨fun hz0 => ?_, ?_⟩,
    fun A B P Q₁ X' z₀ d hd hP hQ1 hall => polyPart A B P Q₁ X' z₀ d hd hP hQ1 hall⟩⟩
  · have a1 : 1 - 4 * x ≠ 0 := by intro h; apply h1; linarith
    have a2 : 1 - x ≠ 0 := by intro h; apply h2; linarith
    have a3 : x - 1 / 4 ≠ 0 := sub_ne_zero.mpr h1
    have a4 : x - 1 ≠ 0 := sub_ne_zero.mpr h2
    rw [div_sub_div _ _ a3 a4, div_eq_div_iff (mul_ne_zero a1 a2) (mul_ne_zero a3 a4)]; ring
  · have h : t ^ 3 - 4 ≠ 0 := sub_ne_zero.mpr ht
    unfold ex1X ex1Y ex1XDeriv ex1YDeriv
    constructor <;> field_simp <;> ring
  · have h : 1 - 4 * z ^ 3 ≠ 0 := by intro h; apply h4; linarith
    have k1 : (1 - z ^ 3) / (1 - 4 * z ^ 3) - 1 = 3 * z ^ 3 / (1 - 4 * z ^ 3) := by
      rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring
    have k2 : 4 * ((1 - z ^ 3) / (1 - 4 * z ^ 3)) - 1 = 3 / (1 - 4 * z ^ 3) := by
      rw [eq_div_iff h, sub_mul, mul_assoc, div_mul_cancel₀ _ h]; ring
    have k3 : 1 - 4 * ((1 - z ^ 3) / (1 - 4 * z ^ 3)) = -3 / (1 - 4 * z ^ 3) := by
      rw [eq_div_iff h, sub_mul, mul_assoc, div_mul_cancel₀ _ h]; ring
    have k4 : 1 - (1 - z ^ 3) / (1 - 4 * z ^ 3) = -3 * z ^ 3 / (1 - 4 * z ^ 3) := by
      rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring
    unfold ex1bX ex1bY ex1bXDeriv ex1bYDeriv
    rw [k1, k2, k3, k4]
    constructor
    · rw [div_pow, div_pow, div_pow, one_pow, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h) (pow_ne_zero 3 (pow_ne_zero 2 hz)))
          (pow_ne_zero 2 h)]
      ring
    · field_simp
      ring
  · have h : 1 - 4 * z ^ 3 ≠ 0 := by intro h; apply h4; linarith
    unfold ex1bXDeriv
    rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 h)]
    constructor <;> intro h' <;> linarith
  · have a1 : 1 - 4 * x ≠ 0 := by intro h; apply h1; linarith
    have a3 : x - 1 / 4 ≠ 0 := sub_ne_zero.mpr h1
    rw [div_sub_div _ _ a3 h2, div_eq_div_iff (mul_ne_zero a1 h2) (mul_ne_zero a3 h2)]; ring
  · unfold ex2Y ex2YDeriv
    constructor <;> field_simp <;> ring
  · have a2 : 1 - x ≠ 0 := by intro h; apply h1; linarith
    have a3 : x + 1 ≠ 0 := by intro h; apply h2; linarith
    have a4 : x - 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [div_add_div _ _ a4 a3, div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero a2) a3)
      (mul_ne_zero a4 a3)]; ring
  · linear_combination (2 * y') * h1 + (-y / 2) * h2
  · have hz1 : z ^ m - 1 ≠ 0 := sub_ne_zero.mpr hz
    have hr' : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
    have e1 : kummerX r₁ r₂ m z - r₁ = (r₂ - r₁) * z ^ m / (z ^ m - 1) := by
      unfold kummerX; field_simp; ring
    have e2 : kummerX r₁ r₂ m z - r₂ = (r₂ - r₁) / (z ^ m - 1) := by
      unfold kummerX; field_simp; ring
    rw [e1, e2]; field_simp
  · have hz1 : z ^ m - 1 ≠ 0 := sub_ne_zero.mpr hz
    unfold kummerXDeriv
    rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hz1), pow_eq_zero_iff (by omega),
      mul_eq_zero, mul_eq_zero, pow_eq_zero_iff (by omega)]
    have : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
    tauto
