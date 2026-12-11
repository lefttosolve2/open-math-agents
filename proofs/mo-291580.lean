import OMAStatements.S_mo_291580

/-
Crux. For every n : ℕ, put V = (Fin n → ZMod 2) and
M = (Fin n × Fin n → ZMod 2). For every real inner product space H
and every map f : M → H and t : M,
  |V|² * (∑ x : M, ‖f (x + t) - f x‖²)
    ≤ 4 * (∑ u : V, ∑ v : V, ∑ x : M, ‖f (x + outer u v) - f x‖²),
where (outer u v) (i,j) = u i * v j for every i j : Fin n.
-/

open scoped BigOperators RealInnerProductSpace
namespace Counterexample

abbrev Bits (ι : Type) := ι → ZMod 2
abbrev V (n : ℕ) := Bits (Fin n)
abbrev M (n : ℕ) := Bits (Fin n × Fin n)

lemma bit_eq_one {b : ZMod 2} (hb : b ≠ 0) : b = 1 := by
  fin_cases b
  · exact (hb rfl).elim
  · rfl

lemma bit_add_self (b : ZMod 2) : b + b = 0 := by
  fin_cases b <;> decide

lemma bits_add_self {ι : Type} (b : Bits ι) : b + b = 0 := by
  funext i
  exact bit_add_self (b i)

lemma bits_neg {ι : Type} (b : Bits ι) : -b = b := by
  rw [neg_eq_iff_add_eq_zero]
  exact bits_add_self b

def bitSign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

lemma bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  by_cases ha : a = 0
  · simp [ha, bitSign]
  by_cases hb : b = 0
  · simp [hb, bitSign]
  rw [bit_eq_one ha, bit_eq_one hb, bit_add_self]
  norm_num [bitSign, show (1 : ZMod 2) ≠ 0 by decide]

noncomputable def dot {ι : Type} [Fintype ι] (a x : Bits ι) : ZMod 2 :=
  ∑ i, a i * x i

noncomputable def ch {ι : Type} [Fintype ι] (a x : Bits ι) : ℝ := bitSign (dot a x)

-- Fourier expansion for functions on finite binary vector spaces.
section Fourier
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma dot_add_left (a b x : Bits ι) : dot (a+b) x = dot a x + dot b x := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right (a x y : Bits ι) : dot a (x+y) = dot a x + dot a y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma ch_add_left (a b x : Bits ι) : ch (a+b) x = ch a x * ch b x := by
  simp only [ch, dot_add_left, bitSign_add]

lemma ch_add_right (a x y : Bits ι) : ch a (x+y) = ch a x * ch a y := by
  simp only [ch, dot_add_right, bitSign_add]

lemma dot_single (i : ι) (x : Bits ι) :
    dot (Pi.single i 1) x = x i := by
  rw [dot, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

lemma sum_ch (x : Bits ι) :
    ∑ a : Bits ι, ch a x = if x = 0 then (Fintype.card (Bits ι) : ℝ) else 0 := by
  classical
  split_ifs with hx
  · simp [hx, ch, dot, bitSign]
  have hp : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  obtain ⟨i, hi⟩ := hp
  let e : Bits ι := Pi.single i 1
  have he : ch e x = -1 := by
    simp [e, ch, dot_single, bitSign, hi]
  have h := Equiv.sum_comp (Equiv.addRight e) (fun a => ch a x)
  change (∑ a, ch (a+e) x) = _ at h
  simp only [ch_add_left, he, mul_neg, mul_one, Finset.sum_neg_distrib] at h
  linarith

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def hat (g : Bits ι → H) (a : Bits ι) : H :=
  ∑ x, ch a x • g x

lemma parseval (g : Bits ι → H) :
    (∑ a, ‖hat g a‖ ^ 2) = (Fintype.card (Bits ι) : ℝ) * ∑ x, ‖g x‖ ^ 2 := by
  classical
  calc
    (∑ a, ‖hat g a‖ ^ 2) =
        ∑ a : Bits ι, ∑ x : Bits ι, ∑ y : Bits ι,
          ch a x * ch a y * ⟪g x, g y⟫ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← real_inner_self_eq_norm_sq]
      simp only [hat, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        mul_assoc, real_inner_comm, mul_left_comm]
    _ = ∑ x : Bits ι, ∑ y : Bits ι, (∑ a : Bits ι, ch a (x+y)) * ⟪g x, g y⟫ := by
      simp_rw [← ch_add_right, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [sum_ch, add_eq_zero_iff_eq_neg, bits_neg, ite_mul, zero_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single x]
      · simp [real_inner_self_eq_norm_sq]
      · intro y _ hy
        simp [Ne.symm hy]
      · simp

lemma hat_translate (g : Bits ι → H) (a z : Bits ι) :
    hat (fun x => g (x+z)) a = ch a z • hat g a := by
  classical
  have h := Equiv.sum_comp (Equiv.addRight z) (fun x => ch a x • g (x+z))
  change (∑ x, ch a (x+z) • g ((x+z)+z)) = _ at h
  unfold hat
  rw [← h]
  simp only [add_assoc, bits_add_self, add_zero, ch_add_right, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm, mul_smul]

noncomputable def energy (g : Bits ι → H) (z : Bits ι) : ℝ :=
  ∑ x, ‖g (x+z) - g x‖ ^ 2

lemma energy_fourier (g : Bits ι → H) (z : Bits ι) :
    (Fintype.card (Bits ι) : ℝ) * energy g z =
      ∑ a, (ch a z - 1)^2 * ‖hat g a‖ ^ 2 := by
  rw [energy, ← parseval (fun x => g (x+z) - g x)]
  apply Finset.sum_congr rfl
  intro a _
  have h : hat (fun x => g (x+z) - g x) a = (ch a z - 1) • hat g a := by
    rw [sub_smul, one_smul, ← hat_translate]
    simp only [hat, smul_sub, Finset.sum_sub_distrib]
  rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

end Fourier

def outer {n : ℕ} (u v : V n) : M n := fun p => u p.1 * v p.2

lemma outer_add_left {n : ℕ} (u w v : V n) :
    outer (u+w) v = outer u v + outer w v := by
  funext p
  exact add_mul _ _ _

lemma outer_add_right {n : ℕ} (u v w : V n) :
    outer u (v+w) = outer u v + outer u w := by
  funext p
  exact mul_add _ _ _

lemma outer_single {n : ℕ} (i j : Fin n) :
    outer (Pi.single i 1) (Pi.single j 1) = Pi.single (i,j) 1 := by
  funext ⟨k,l⟩
  by_cases hi : k = i <;> by_cases hj : l = j
  · subst k; subst l
    simp [outer]
  · subst k
    simp [outer, Pi.single_eq_of_ne hj, hj]
  · subst l
    simp [outer, Pi.single_eq_of_ne hi, hi]
  · simp [outer, Pi.single_eq_of_ne hi, hi]

noncomputable def weight {ι : Type} [Fintype ι] (a x : Bits ι) : ℝ :=
  (ch a x - 1)^2

lemma weight_le {ι : Type} [Fintype ι] (a x : Bits ι) : weight a x ≤ 4 := by
  unfold weight ch bitSign
  split_ifs <;> norm_num

lemma weight_zero {ι : Type} [Fintype ι] (x : Bits ι) : weight 0 x = 0 := by
  simp [weight, ch, dot, bitSign]

lemma weight_nonneg {ι : Type} [Fintype ι] (a x : Bits ι) : 0 ≤ weight a x :=
  sq_nonneg _

-- Toggling both coordinates of a nonzero entry gives four signs.
-- Their product is negative.
lemma bias_weight {n : ℕ} (a : M n) (ha : a ≠ 0) :
    (Fintype.card (V n) : ℝ)^2 ≤ ∑ u : V n, ∑ v : V n, weight a (outer u v) := by
  classical
  have hp : ∃ p, a p ≠ 0 := by
    by_contra! hn
    exact ha (funext hn)
  obtain ⟨⟨i,j⟩, hp⟩ := hp
  let e : V n := Pi.single i 1
  let f : V n := Pi.single j 1
  have hpivot : dot a (outer e f) = 1 := by
    rw [show outer e f = Pi.single (i,j) 1 from outer_single i j]
    rw [show dot a (Pi.single (i,j) 1) = dot (Pi.single (i,j) 1) a by
      simp only [dot, mul_comm]]
    exact (dot_single _ _).trans (bit_eq_one hp)
  let w := fun u v : V n => weight a (outer u v)
  have hfour (u v : V n) : 4 ≤ w u v + w (u+e) v + w u (v+f) + w (u+e) (v+f) := by
    have hb : dot a (outer u v) + dot a (outer (u+e) v) +
        dot a (outer u (v+f)) + dot a (outer (u+e) (v+f)) = 1 := by
      simp only [outer_add_left, outer_add_right, dot_add_right, hpivot]
      generalize dot a (outer u v) = b
      generalize dot a (outer e v) = c
      generalize dot a (outer u f) = d
      calc
        _ = (b+b)+(b+b)+(c+c)+(d+d)+1 := by abel
        _ = 1 := by simp [bit_add_self]
    have hz (b : ZMod 2) (h : (bitSign b - 1)^2 < 4) : b = 0 := by
      by_contra hn
      norm_num [bitSign, hn] at h
    change 4 ≤ (bitSign _ - 1)^2 + (bitSign _ - 1)^2 + (bitSign _ - 1)^2 +
      (bitSign _ - 1)^2
    by_contra! h
    let b₁ := dot a (outer u v)
    let b₂ := dot a (outer (u+e) v)
    let b₃ := dot a (outer u (v+f))
    let b₄ := dot a (outer (u+e) (v+f))
    change b₁ + b₂ + b₃ + b₄ = 1 at hb
    change (bitSign b₁ - 1)^2 + (bitSign b₂ - 1)^2 + (bitSign b₃ - 1)^2 +
      (bitSign b₄ - 1)^2 < 4 at h
    have h₁ := sq_nonneg (bitSign b₁ - 1)
    have h₂ := sq_nonneg (bitSign b₂ - 1)
    have h₃ := sq_nonneg (bitSign b₃ - 1)
    have h₄ := sq_nonneg (bitSign b₄ - 1)
    rw [hz b₁ (by linarith), hz b₂ (by linarith), hz b₃ (by linarith),
      hz b₄ (by linarith)] at hb
    exact zero_ne_one (by simpa only [zero_add] using hb)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (V n))) fun u _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (V n))) fun v _ => hfour u v
  have hv (u : V n) : (∑ v, w u (v+f)) = ∑ v, w u v :=
    Equiv.sum_comp (Equiv.addRight f) (w u)
  have hu : (∑ u, ∑ v, w (u+e) v) = ∑ u, ∑ v, w u v :=
    Equiv.sum_comp (Equiv.addRight e) (fun u => ∑ v, w u v)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_add_distrib, hv, hu] at hsum
  change (Fintype.card (V n) : ℝ)^2 ≤ ∑ u, ∑ v, w u v
  linarith [show (Fintype.card (V n) : ℝ) * ((Fintype.card (V n) : ℝ) * 4)
       = 4 * (Fintype.card (V n) : ℝ)^2 by ring]

lemma shift_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (g : M n → H) (t : M n) :
    (Fintype.card (V n) : ℝ)^2 * energy g t ≤
      4 * ∑ u : V n, ∑ v : V n, energy g (outer u v) := by
  classical
  let N : ℝ := Fintype.card (M n)
  let A : ℝ := (Fintype.card (V n) : ℝ)^2
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (M n))
  change A * energy g t ≤ 4 * ∑ u : V n, ∑ v : V n, energy g (outer u v)
  apply (mul_le_mul_iff_right₀ hN).mp
  calc
    N * (A * energy g t) = ∑ a : M n, (A * weight a t) * ‖hat g a‖^2 := by
      rw [mul_left_comm, energy_fourier, Finset.mul_sum]
      simp only [weight, ← mul_assoc]
    _ ≤ ∑ a : M n, (4 * ∑ u : V n, ∑ v : V n, weight a (outer u v)) * ‖hat g a‖^2 := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      by_cases ha : a = 0
      · subst a
        simp [weight_zero]
      · have h := bias_weight a ha
        calc
          A * weight a t ≤ A * 4 := mul_le_mul_of_nonneg_left (weight_le a t) (sq_nonneg _)
          _ ≤ _ := by rw [mul_comm A 4]; exact mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 4 * ∑ a : M n, ∑ u : V n, ∑ v : V n, weight a (outer u v) * ‖hat g a‖^2 := by
      rw [Finset.mul_sum]
      simp_rw [mul_assoc, Finset.sum_mul]
    _ = N * (4 * ∑ u : V n, ∑ v : V n, energy g (outer u v)) := by
      rw [mul_left_comm N 4]
      congr 1
      simp_rw [Finset.mul_sum]
      change _ = ∑ u : V n, ∑ v : V n, (Fintype.card (M n) : ℝ) * energy g (outer u v)
      simp_rw [energy_fourier, weight]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (V n)))
        (t := (Finset.univ : Finset (M n)))]
def mat {n : ℕ} (a : M n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => a (i,j)

lemma mat_injective {n : ℕ} : Function.Injective (@mat n) := by
  intro a b h
  funext p
  exact congrFun (congrFun h p.1) p.2

noncomputable def rk {n : ℕ} (a : M n) : ℕ := (mat a).rank

lemma rk_le {n : ℕ} (a : M n) : rk a ≤ n := by
  simpa [rk] using (Matrix.rank_le_card_width (mat a))

lemma rk_outer {n : ℕ} (u v : V n) : rk (outer u v) ≤ 1 :=
  Matrix.rank_vecMulVec_le u v

def diag (n : ℕ) : M n := fun p => (1 : Matrix (Fin n) (Fin n) (ZMod 2)) p.1 p.2

lemma rk_diag (n : ℕ) : rk (diag n) = n := by
  change (1 : Matrix (Fin n) (Fin n) (ZMod 2)).rank = n
  simp

lemma rk_zero {n : ℕ} : rk (0 : M n) = 0 := by
  change (0 : Matrix (Fin n) (Fin n) (ZMod 2)).rank = 0
  simp

lemma rk_eq_zero {n : ℕ} {a : M n} (h : rk a = 0) : a = 0 := by
  apply mat_injective
  change mat a = 0
  apply Matrix.toLin'.injective
  have hr : Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (mat a))) = 0 := h
  simpa [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] using hr

lemma rk_add {n : ℕ} (a b : M n) : rk (a+b) ≤ rk a + rk b := by
  have h := LinearMap.rank_add_le (Matrix.toLin' (mat a)) (Matrix.toLin' (mat b))
  rw [← map_add] at h
  change (Matrix.toLin' (mat (a+b))).rank ≤ _ at h
  simp only [LinearMap.rank, ← Module.finrank_eq_rank] at h
  exact_mod_cast h

-- The finite matrix blocks accumulate at the distinguished point.
def W := Option (Σ n : ℕ, M n)

noncomputable def radius (n : ℕ) : ℝ := ((n+1 : ℝ) * (Fintype.card (M n) : ℝ))⁻¹

lemma card_pos (n : ℕ) : 0 < (Fintype.card (M n) : ℝ) := by
  exact_mod_cast Fintype.card_pos

lemma radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  have := card_pos n
  positivity

noncomputable def step (n : ℕ) : ℝ := radius n / (n+1 : ℝ)

lemma step_pos (n : ℕ) : 0 < step n := by
  unfold step
  have := radius_pos n
  positivity

noncomputable def inside {n : ℕ} (a b : M n) : ℝ := step n * (rk (a+b) : ℝ)

lemma inside_nonneg {n : ℕ} (a b : M n) : 0 ≤ inside a b := by
  unfold inside
  have := step_pos n
  positivity

lemma inside_le {n : ℕ} (a b : M n) : inside a b ≤ radius n := by
  rw [inside, step, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h : (rk (a+b) : ℝ) ≤ n := by exact_mod_cast rk_le (a+b)
  have := radius_pos n
  nlinarith

lemma inside_triangle {n : ℕ} (a b c : M n) : inside a c ≤ inside a b + inside b c := by
  unfold inside
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (step_pos n).le
  have h := rk_add (a+b) (b+c)
  rw [add_assoc a b (b+c), ← add_assoc b b c, bits_add_self, zero_add] at h
  exact_mod_cast h

noncomputable def wd : W → W → ℝ
  | none, none => 0
  | some a, none => radius a.1
  | none, some b => radius b.1
  | some ⟨i,a⟩, some ⟨j,b⟩ =>
    if h : i = j then inside (h ▸ a) b else radius i + radius j

lemma wd_self (x : W) : wd x x = 0 := by
  rcases x with _ | ⟨i,a⟩
  · rfl
  · simp [wd, inside, bits_add_self, rk_zero]

lemma wd_comm (x y : W) : wd x y = wd y x := by
  rcases x with _ | ⟨i,a⟩ <;> rcases y with _ | ⟨j,b⟩
  · rfl
  · rfl
  · rfl
  · by_cases h : i = j
    · subst j
      simp [wd, inside, add_comm]
    · simp [wd, h, Ne.symm h, add_comm]

lemma wd_triangle (x y z : W) : wd x z ≤ wd x y + wd y z := by
  rcases x with _ | ⟨i,a⟩ <;> rcases y with _ | ⟨j,b⟩ <;> rcases z with _ | ⟨k,c⟩
  · simp [wd]
  · simp [wd]
  · simp [wd, (radius_pos j).le]
  · by_cases h : j = k
    · subst k
      simpa [wd] using le_add_of_nonneg_right (a := radius j) (inside_nonneg b c)
    · have := radius_pos j
      simp [wd, h]
      linarith
  · simp [wd]
  · by_cases h : i = k
    · subst k
      simp only [wd, dif_pos rfl, dif_pos trivial]
      have := inside_le a c
      have := radius_pos i
      linarith
    · simp [wd, h]
  · by_cases h : i = j
    · subst j
      simpa [wd] using le_add_of_nonneg_left (a := radius i) (inside_nonneg a b)
    · have := radius_pos j
      simp [wd, h]
      linarith
  · by_cases hij : i = j
    · subst j
      by_cases hik : i = k
      · subst k
        simpa [wd] using inside_triangle a b c
      · simpa [wd, hik] using
          le_add_of_nonneg_left (a := radius i + radius k) (inside_nonneg a b)
    · by_cases hjk : j = k
      · subst k
        simpa [wd, hij] using
          le_add_of_nonneg_right (a := radius i + radius j) (inside_nonneg b c)
      · by_cases hik : i = k
        · subst k
          have hi := radius_pos i
          have hj := radius_pos j
          have hh := inside_le a c
          simp [wd, hij, hjk]
          linarith
        · have hj := radius_pos j
          simp [wd, hij, hjk, hik]
          linarith

lemma wd_eq (x y : W) (h : wd x y = 0) : x = y := by
  rcases x with _ | ⟨i,a⟩ <;> rcases y with _ | ⟨j,b⟩
  · rfl
  · exact ((radius_pos j).ne' h).elim
  · exact ((radius_pos i).ne' h).elim
  · by_cases he : i = j
    · subst j
      simp only [wd, dif_pos rfl, inside, mul_eq_zero, (step_pos i).ne', false_or,
        Nat.cast_eq_zero] at h
      have hh := rk_eq_zero h
      rw [add_eq_zero_iff_eq_neg, bits_neg] at hh
      subst b
      rfl
    · simp [wd, he, (add_pos (radius_pos i) (radius_pos j)).ne'] at h

noncomputable instance : MetricSpace W where
  dist := wd
  dist_self := wd_self
  dist_comm := wd_comm
  dist_triangle := wd_triangle
  eq_of_dist_eq_zero := wd_eq _ _

def origin : W := none

def point {n : ℕ} (a : M n) : W := some ⟨n,a⟩

lemma dist_point {n : ℕ} (a b : M n) : dist (point a) (point b) = inside a b := by
  change wd (point a) (point b) = _
  simp [point, wd]

lemma dist_none {n : ℕ} (a : M n) : dist (point a) origin = radius n := rfl


-- Outside the ball of radius t the points fit in a square of side floor(1/t).
def Shell (t : ℝ) := Σ n : {n : ℕ // t ≤ radius n}, M n.val

lemma shell_product_le {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : t ≤ radius n) :
    (n+1 : ℝ) * (Fintype.card (M n) : ℝ) ≤ 1 / t := by
  apply (le_div_iff₀ ht).2
  have hp : 0 < (n+1 : ℝ) * (Fintype.card (M n) : ℝ) := by
    have := card_pos n
    positivity
  calc
    (n+1 : ℝ) * (Fintype.card (M n) : ℝ) * t =
        t * ((n+1 : ℝ) * (Fintype.card (M n) : ℝ)) := mul_comm _ _
    _ ≤ radius n * ((n+1 : ℝ) * (Fintype.card (M n) : ℝ)) :=
      mul_le_mul_of_nonneg_right hn hp.le
    _ = 1 := inv_mul_cancel₀ hp.ne'

lemma shell_index_le {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : t ≤ radius n) :
    n+1 ≤ ⌊1 / t⌋₊ := by
  apply Nat.le_floor
  have hc : (1 : ℝ) ≤ Fintype.card (M n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (M n))
  push_cast
  calc
    (n:ℝ)+1 ≤ ((n:ℝ)+1) * (Fintype.card (M n) : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (n:ℝ)+1)
    _ ≤ _ := shell_product_le ht hn

lemma shell_card_le {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : t ≤ radius n) :
    Fintype.card (M n) ≤ ⌊1 / t⌋₊ := by
  apply Nat.le_floor
  calc
    (Fintype.card (M n) : ℝ) ≤ ((n:ℝ)+1) * (Fintype.card (M n) : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (a := (1:ℝ)) (Nat.cast_nonneg n)) (by positivity : 0 ≤ (Fintype.card (M n):ℝ))
    _ ≤ _ := shell_product_le ht hn

noncomputable def shellEncode {t : ℝ} (ht : 0 < t) (p : Shell t) :
    Fin ⌊1 / t⌋₊ × Fin ⌊1 / t⌋₊ :=
  (⟨p.1.val, shell_index_le ht p.1.property⟩,
    Fin.castLE (shell_card_le ht p.1.property) ((Fintype.equivFin _) p.2))

lemma shellEncode_injective {t : ℝ} (ht : 0 < t) : Function.Injective (shellEncode ht) := by
  intro p q h
  rcases p with ⟨⟨n,hn⟩,a⟩
  rcases q with ⟨⟨m,hm⟩,b⟩
  have hnm : n = m := congrArg (fun p => p.1.val) h
  subst m
  have hab : a = b := (Fintype.equivFin (M n)).injective
    (Fin.ext (congrArg (fun p => p.2.val) h))
  subst b
  rfl

noncomputable def shellFintype {t : ℝ} (ht : 0 < t) : Fintype (Shell t) := by
  letI := Finite.of_injective _ (shellEncode_injective ht)
  exact Fintype.ofFinite _

def shellPoint {t : ℝ} (p : Shell t) : W := point p.2

lemma shell_covers {t : ℝ} (ht : 0 < t) (x : W)
    (h : x ∉ Metric.ball origin t) : ∃ p : Shell t, shellPoint p = x := by
  rcases x with _ | ⟨n,a⟩
  · exact (h (Metric.mem_ball_self ht)).elim
  · change ¬ dist (point a) origin < t at h
    rw [dist_none, not_lt] at h
    exact ⟨⟨⟨n,h⟩,a⟩,rfl⟩

lemma compactW : CompactSpace W where
  isCompact_univ := by
    classical
    rw [isCompact_iff_finite_subcover]
    intro ι U hU hcover
    have hmem : ∀ x : W, ∃ i, x ∈ U i := fun x =>
      Set.mem_iUnion.1 (hcover (Set.mem_univ x))
    choose pick hpick using hmem
    obtain ⟨t,ht,hball⟩ := Metric.isOpen_iff.mp (hU (pick origin)) origin (hpick origin)
    letI := shellFintype ht
    refine ⟨insert (pick origin) (Finset.univ.image fun p : Shell t => pick (shellPoint p)), ?_⟩
    intro x _
    by_cases hx : x ∈ Metric.ball origin t
    · exact Set.mem_iUnion.2 ⟨pick origin, Set.mem_iUnion.2
        ⟨Finset.mem_insert_self _ _, hball hx⟩⟩
    · obtain ⟨p,rfl⟩ := shell_covers ht x hx
      exact Set.mem_iUnion.2 ⟨pick (shellPoint p), Set.mem_iUnion.2
        ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p)), hpick _⟩⟩

lemma boxW : OMA.S_mo_291580.HasFiniteUpperBoxDimension W := by
  classical
  refine ⟨4, 1/4, by norm_num, by norm_num, ?_⟩
  intro ε hε hε'
  let t := ε/2
  have ht : 0 < t := by dsimp [t]; positivity
  letI := shellFintype ht
  let s : Set W := Metric.ball origin t
  let toSet := fun p : Shell t => ({shellPoint p} : Set W)
  let S := insert s (Finset.univ.image toSet)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ s
    · exact ⟨s, Finset.mem_insert_self _ _, hx⟩
    · obtain ⟨p,rfl⟩ := shell_covers ht x hx
      exact ⟨toSet p, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ p)), Set.mem_singleton _⟩
  · intro A hA x hx y hy
    rcases Finset.mem_insert.mp hA with rfl | hA
    · change dist x origin < t at hx
      change dist y origin < t at hy
      have h := dist_triangle x origin y
      rw [dist_comm origin y] at h
      dsimp [t] at hx hy
      linarith
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hA
      change x = shellPoint p at hx
      change y = shellPoint p at hy
      rw [hx, hy, dist_self]
      exact hε.le
  · let k := ⌊1 / t⌋₊
    have hcard : Fintype.card (Shell t) ≤ k*k := by
      simpa [k, Fintype.card_prod] using Fintype.card_le_of_injective _ (shellEncode_injective ht)
    have hScard : S.card ≤ k*k+1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans (by simpa only [Finset.card_univ] using hcard)) 1)
    have hk : (k:ℝ) ≤ 2 * (1/ε) := by
      calc
        (k:ℝ) ≤ 1/t := Nat.floor_le (by positivity)
        _ = 2*(1/ε) := by dsimp [t]; field_simp
    let q := 1/ε
    have hq : 4 < q := (lt_div_iff₀ hε).2 (by linarith)
    have hq2 : 16 ≤ q^2 := by
      nlinarith [mul_nonneg (show 0 ≤ q-4 by linarith) (show 0 ≤ q+4 by linarith)]
    have hksq : (k:ℝ)^2 ≤ (2*q)^2 :=
      (sq_le_sq₀ (by positivity) (by dsimp [q]; positivity)).2 hk
    calc
      (S.card : ℝ) ≤ (k:ℝ)^2+1 := by exact_mod_cast (by simpa [pow_two] using hScard)
      _ ≤ q^4 := by
        have h := mul_le_mul_of_nonneg_right (show 5 ≤ q^2 by linarith) (sq_nonneg q)
        nlinarith
      _ = (1 / ε) ^ (4 : ℝ) := by exact (Real.rpow_natCast q 4).symm

open Filter

abbrev H2 := lp (fun _ : ℕ ↦ ℝ) 2

lemma dist_shift {n : ℕ} (x z : M n) :
    dist (point (x+z)) (point x) = step n * (rk z : ℝ) := by
  rw [dist_point, inside, add_right_comm x z x, bits_add_self, zero_add]

-- The identity shifts have rank n. Each shift in the energy bound has rank at most one.
lemma no_embedding (f : W → H2) (c C α : ℝ) (hc : 0 < c) (hC : 0 < C) (hα : 0 < α)
    (hf : ∀ x y : W, c * dist x y ^ α ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ C * dist x y ^ α) : False := by
  have hrat (n : ℕ) : c * (n : ℝ)^α ≤ 2*C := by
    let g : M n → H2 := fun x => f (point x)
    let L := c * (step n * (n : ℝ))^α
    let U := C * (step n)^α
    let A := (Fintype.card (V n) : ℝ)^2
    let N : ℝ := Fintype.card (M n)
    have hs := step_pos n
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hN : 0 < N := card_pos n
    have hA : 0 < A := by
      have h : 0 < (Fintype.card (V n) : ℝ) := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (V n))
      dsimp [A]
      positivity
    have hlow : N * L^2 ≤ energy g (diag n) := by
      have hl (x : M n) : L^2 ≤ ‖g (x+diag n) - g x‖^2 := by
        apply (sq_le_sq₀ hL (norm_nonneg _)).2
        rw [← dist_eq_norm]
        simpa only [g, L, dist_shift, rk_diag] using (hf (point (x+diag n)) (point x)).1
      simpa [N, energy, nsmul_eq_mul] using
        Finset.sum_le_sum (s := (Finset.univ : Finset (M n))) (fun x _ => hl x)
    have hupp (u v : V n) : energy g (outer u v) ≤ N * U^2 := by
      have hu (x : M n) : ‖g (x+outer u v) - g x‖^2 ≤ U^2 := by
        apply (sq_le_sq₀ (norm_nonneg _) hU).2
        rw [← dist_eq_norm]
        have hd : dist (point (x+outer u v)) (point x) ≤ step n := by
          rw [dist_shift]
          have hr : (rk (outer u v) : ℝ) ≤ 1 := by exact_mod_cast rk_outer u v
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hr hs.le
        exact (hf (point (x+outer u v)) (point x)).2.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd hα.le) hC.le)
      simpa [N, energy, nsmul_eq_mul] using
        Finset.sum_le_sum (s := (Finset.univ : Finset (M n))) (fun x _ => hu x)
    have htotal : (∑ u : V n, ∑ v : V n, energy g (outer u v)) ≤ A * (N * U^2) := by
      simpa [A, nsmul_eq_mul, pow_two, mul_assoc] using
        Finset.sum_le_sum (s := (Finset.univ : Finset (V n))) (fun u _ =>
          Finset.sum_le_sum (s := (Finset.univ : Finset (V n))) (fun v _ => hupp u v))
    have hsq : L^2 ≤ (2*U)^2 := by
      apply (mul_le_mul_iff_right₀ (mul_pos hA hN)).mp
      calc
        (A*N) * L^2 = A * (N * L^2) := by ring
        _ ≤ A * energy g (diag n) := mul_le_mul_of_nonneg_left hlow hA.le
        _ ≤ 4 * ∑ u : V n, ∑ v : V n, energy g (outer u v) := shift_le g (diag n)
        _ ≤ 4 * (A * (N * U^2)) := mul_le_mul_of_nonneg_left htotal (by norm_num)
        _ = (A*N) * (2*U)^2 := by ring
    have hl : L ≤ 2*U := (sq_le_sq₀ hL (by positivity)).1 hsq
    dsimp [L,U] at hl
    rw [Real.mul_rpow hs.le (Nat.cast_nonneg n)] at hl
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hs α)).mp
    calc
      step n ^ α * (c * (n:ℝ)^α) = c * (step n ^ α * (n:ℝ)^α) := by ring
      _ ≤ 2 * (C * step n ^ α) := hl
      _ = step n ^ α * (2*C) := by ring
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop ((2*C+1)/c))
  have h := (div_le_iff₀ hc).mp (hn n le_rfl)
  linarith [hrat n]

universe u

noncomputable instance liftMetric : MetricSpace (ULift.{u} W) :=
  MetricSpace.induced ULift.down (fun ⟨_⟩ ⟨_⟩ h => congrArg ULift.up h) inferInstance

instance liftCompact : CompactSpace (ULift.{u} W) := by
  letI := compactW
  constructor
  have he : Isometry (ULift.up : W → ULift.{u} W) := Isometry.of_dist_eq fun _ _ => rfl
  have hi : IsCompact ((ULift.up : W → ULift.{u} W) '' Set.univ) :=
    isCompact_univ.image he.continuous
  have hs : Function.Surjective (ULift.up : W → ULift.{u} W) := fun x => ⟨x.down, rfl⟩
  simpa only [Set.image_univ, hs.range_eq] using hi

lemma boxLiftW : OMA.S_mo_291580.HasFiniteUpperBoxDimension (ULift.{u} W) := by
  classical
  obtain ⟨d,δ,hd,hδ,h⟩ := boxW
  refine ⟨d,δ,hd,hδ,?_⟩
  intro ε hε hδε
  obtain ⟨U,hc,hdiam,hcard⟩ := h ε hε hδε
  let liftSet := fun s : Set W => (ULift.down : ULift.{u} W → W) ⁻¹' s
  refine ⟨U.image liftSet, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨s,hs,hx⟩ := hc x.down
    exact ⟨liftSet s, Finset.mem_image_of_mem _ hs, hx⟩
  · intro s hs x hx y hy
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
    exact hdiam r hr x.down hx y.down hy
  · exact (by exact_mod_cast Finset.card_image_le : (↑(U.image liftSet).card : ℝ) ≤ U.card).trans hcard

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291580.main) := by
  intro h
  obtain ⟨f,c,C,α,hc,hC,hα,hf⟩ := h (ULift Counterexample.W) Counterexample.boxLiftW
  exact Counterexample.no_embedding (fun x => f (ULift.up x)) c C α hc hC hα
    (fun x y => hf (ULift.up x) (ULift.up y))
