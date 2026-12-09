import FormalConjectures.ErdosProblems.«466»

/-!
Sárközy's digit construction: expansions of m-digit words over `{0, ..., k - 2}` in bases `k` and
`k²` give planar points inside `closedBall 0 (16 * k² * k^(2m))` whose pairwise distances lie at
distance `> δ` from every integer.
-/

open Filter Metric

namespace OMA.Sarkozy466

private def value {k : ℕ} (b : ℕ) : {m : ℕ} → (Fin m → Fin (k - 1)) → ℕ
  | 0, _ => 0
  | m + 1, d => value b (fun i => d i.castSucc) + (d (Fin.last m)).val * b ^ m

private lemma value_bounds {k b : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) :
    ∀ {m : ℕ} (d : Fin m → Fin (k - 1)),
      ((b : ℝ) - 1) * (value b d : ℝ) ≤ ((k : ℝ) - 2) * ((b : ℝ) ^ m - 1)
  | 0, _ => by simp [value]
  | m + 1, d => by
    have hhi := value_bounds hk hb (fun i => d i.castSucc)
    have hD : ((d (Fin.last m)).val : ℝ) ≤ (k : ℝ) - 2 := by
      have := (d (Fin.last m)).isLt
      have hDn : ((d (Fin.last m)).val : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : _ ≤ k)
      linarith
    have hB : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hd := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ ((b : ℝ) - 1) * (b : ℝ) ^ m)
    push_cast [value]; rw [pow_succ]; linarith only [hhi, hd]

private lemma diff_bound {k b m : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) (d e : Fin m → Fin (k - 1)) :
    ((b : ℝ) - 1) * |(value b d : ℝ) - (value b e : ℝ)| ≤ ((k : ℝ) - 2) * (b : ℝ) ^ m := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases le_total (value b d : ℝ) (value b e : ℝ) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [value_bounds hk hb e, mul_nonneg (sub_nonneg.mpr hb') (Nat.cast_nonneg (value b d)), hk']
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [value_bounds hk hb d, mul_nonneg (sub_nonneg.mpr hb') (Nat.cast_nonneg (value b e)), hk']

private lemma spread {c p x y : ℝ} (hc : 1 ≤ c) (hp : 0 ≤ p) (hy : 1 ≤ |y|)
    (hx : c * |x| ≤ (c - 1) * p) :
    |y| * p ≤ c * |x + y * p| ∧ |x + y * p| ≤ 2 * |y| * p := by
  have hrev : |y| * p ≤ |x + y * p| + |x| := by
    have h := abs_add_le (x + y * p) (-x)
    rwa [show x + y * p + -x = y * p by ring, abs_neg, abs_mul, abs_of_nonneg hp] at h
  have hsc := mul_le_mul_of_nonneg_left hrev (by linarith : 0 ≤ c)
  have hex := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hc)) hp
  have hsm : |x| ≤ p := le_of_mul_le_mul_left (by linarith only [hx, hp] : c * |x| ≤ c * p) (by linarith)
  have hab := abs_add_le x (y * p)
  rw [abs_mul, abs_of_nonneg hp] at hab
  exact ⟨by linarith only [hsc, hx, hex], by linarith only [hab, hsm, mul_le_mul_of_nonneg_right hy hp]⟩

private lemma digit_separation {k : ℕ} (hk : 2 ≤ k) :
    ∀ {m : ℕ} (d e : Fin m → Fin (k - 1)), d ≠ e →
      ∃ i : ℕ, ∃ D : ℝ, 1 ≤ D ∧ D ≤ k ∧
        D * (k : ℝ) ^ i ≤ (k : ℝ) * |(value k d : ℝ) - (value k e : ℝ)| ∧
        |(value k d : ℝ) - (value k e : ℝ)| ≤ 2 * D * (k : ℝ) ^ i ∧
        D * ((k : ℝ) ^ 2) ^ i ≤ 2 * |(value (k ^ 2) d : ℝ) - (value (k ^ 2) e : ℝ)| ∧
        |(value (k ^ 2) d : ℝ) - (value (k ^ 2) e : ℝ)| ≤ 2 * D * ((k : ℝ) ^ 2) ^ i
  | 0, d, e, hne => (hne (Subsingleton.elim d e)).elim
  | m + 1, d, e, hne => by
    let d' : Fin m → Fin (k - 1) := fun i => d i.castSucc
    let e' : Fin m → Fin (k - 1) := fun i => e i.castSucc
    by_cases htop : d (Fin.last m) = e (Fin.last m)
    · obtain ⟨i, D, hD, hDk, hx1, hx2, hy1, hy2⟩ := digit_separation hk d' e' fun h =>
        hne (funext (Fin.lastCases htop (congrFun h)))
      have hdiff (b : ℕ) : (value b d : ℝ) - (value b e : ℝ) = (value b d' : ℝ) - (value b e' : ℝ) := by
        push_cast [value]; rw [htop]; ring
      rw [hdiff k, hdiff (k ^ 2)]; exact ⟨i, D, hD, hDk, hx1, hx2, hy1, hy2⟩
    · let y : ℝ := (d (Fin.last m)).val - (e (Fin.last m)).val
      have hnot : (d (Fin.last m)).val ≠ (e (Fin.last m)).val := fun h => htop (Fin.ext h)
      have hy : 1 ≤ |y| := by
        rcases lt_or_gt_of_ne hnot with h | h
        · have : ((d (Fin.last m)).val : ℝ) + 1 ≤ (e (Fin.last m)).val := by exact_mod_cast h
          rw [abs_of_nonpos (by dsimp [y]; linarith)]; dsimp [y]; linarith
        · have : ((e (Fin.last m)).val : ℝ) + 1 ≤ (d (Fin.last m)).val := by exact_mod_cast h
          rw [abs_of_nonneg (by dsimp [y]; linarith)]; dsimp [y]; linarith
      have hyk : |y| ≤ (k : ℝ) := by
        have hd : ((d (Fin.last m)).val : ℝ) < k := by exact_mod_cast (by have := (d (Fin.last m)).isLt; omega : _ < k)
        have he : ((e (Fin.last m)).val : ℝ) < k := by exact_mod_cast (by have := (e (Fin.last m)).isLt; omega : _ < k)
        dsimp [y]; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (d (Fin.last m)).val,
          Nat.cast_nonneg (α := ℝ) (e (Fin.last m)).val]
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have ht₁ := diff_bound hk hk d' e'
      have ht₂ := diff_bound hk (by nlinarith : 2 ≤ k ^ 2) d' e'; push_cast at ht₂
      set x := |(value k d' : ℝ) - (value k e' : ℝ)|
      set z := |(value (k ^ 2) d' : ℝ) - (value (k ^ 2) e' : ℝ)|
      set p := (k : ℝ) ^ m; set q := ((k : ℝ) ^ 2) ^ m
      have ht₁' : (k : ℝ) * x ≤ ((k : ℝ) - 1) * p := by
        have hp0 : 0 ≤ p := by positivity
        have h1 := mul_le_mul_of_nonneg_left ht₁ (by positivity : 0 ≤ (k : ℝ))
        exact le_of_mul_le_mul_left (by linarith only [h1, hp0] :
          ((k : ℝ) - 1) * ((k : ℝ) * x) ≤ ((k : ℝ) - 1) * (((k : ℝ) - 1) * p)) (by linarith)
      have ht₂' : 2 * z ≤ (2 - 1) * q := by
        have h1 := mul_le_mul_of_nonneg_left ht₂ (by norm_num : (0 : ℝ) ≤ 2)
        have h2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((k : ℝ) - 1)] :
          (2 : ℝ) * ((k : ℝ) - 2) ≤ (k : ℝ) ^ 2 - 1) (by positivity : 0 ≤ q)
        exact le_of_mul_le_mul_left (by linarith only [h1, h2] :
          ((k : ℝ) ^ 2 - 1) * (2 * z) ≤ ((k : ℝ) ^ 2 - 1) * ((2 - 1) * q)) (by nlinarith only [hk'])
      have hdiff (b : ℕ) : (value b d : ℝ) - (value b e : ℝ) = (value b d' : ℝ) - (value b e' : ℝ) + y * (b : ℝ) ^ m := by
        push_cast [value]; dsimp [d', e', y]; ring
      rw [hdiff k, hdiff (k ^ 2)]; push_cast
      have h₁ := spread (c := (k : ℝ)) (by linarith) (by positivity) hy ht₁'
      have h₂ := spread (c := 2) (by norm_num) (by positivity) hy ht₂'
      exact ⟨m, |y|, hy, hyk, h₁.1, h₁.2, h₂.1, h₂.2⟩

private noncomputable def point {k m : ℕ} (d : Fin m → Fin (k - 1)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(value k d : ℝ), ((8 * k ^ 2 * value (k ^ 2) d : ℕ) : ℝ)]

private lemma point_separated {k m : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2)
    (hsmall : 48 * δ * (k : ℝ) ^ 4 ≤ 1) {d e : Fin m → Fin (k - 1)} (hne : d ≠ e) :
    δ < distToNearestInt (dist (point d) (point e)) := by
  obtain ⟨i, D, hD, hDk, hx₁, hx₂, hy₁, hy₂⟩ := digit_separation hk d e hne
  let p : ℝ := (k : ℝ) ^ i
  let x : ℝ := |(value k d : ℝ) - (value k e : ℝ)|
  let a : ℤ := |(8 * (k : ℤ) ^ 2 * value (k ^ 2) d) - 8 * (k : ℤ) ^ 2 * value (k ^ 2) e|
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < p := by positivity
  have hpow : ((k : ℝ) ^ 2) ^ i = p ^ 2 := by dsimp [p]; rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hpow] at hy₁ hy₂
  have haEq : (a : ℝ) = 8 * (k : ℝ) ^ 2 * |(value (k ^ 2) d : ℝ) - (value (k ^ 2) e : ℝ)| := by
    dsimp [a]; push_cast; rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have haLo : 4 * (k : ℝ) ^ 2 * D * p ^ 2 ≤ (a : ℝ) := by
    rw [haEq]; linarith only [mul_le_mul_of_nonneg_left hy₁ (by positivity : 0 ≤ 4 * (k : ℝ) ^ 2)]
  have haHi : (a : ℝ) ≤ 16 * (k : ℝ) ^ 2 * D * p ^ 2 := by
    rw [haEq]; linarith only [mul_le_mul_of_nonneg_left hy₂ (by positivity : 0 ≤ 8 * (k : ℝ) ^ 2)]
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast (show 0 < a by exact_mod_cast (by positivity : 0 < 4 * (k : ℝ) ^ 2 * D * p ^ 2).trans_le haLo)
  have hupper : x ^ 2 ≤ (a : ℝ) := by
    have hD2 : D ≤ (k : ℝ) ^ 2 := hDk.trans (by nlinarith [sq_nonneg ((k : ℝ) - 1)])
    calc x ^ 2 ≤ (2 * D * p) ^ 2 := by gcongr
      _ = 4 * D * p ^ 2 * D := by ring
      _ ≤ 4 * D * p ^ 2 * (k : ℝ) ^ 2 := by gcongr
      _ ≤ (a : ℝ) := by linarith only [haLo]
  have hlower : (a : ℝ) ≤ 16 * (k : ℝ) ^ 4 * x ^ 2 := by
    have hDsq : D ≤ D ^ 2 := by nlinarith [sq_nonneg (D - 1)]
    have h1 := mul_le_mul_of_nonneg_left (show (D * p) ^ 2 ≤ ((k : ℝ) * x) ^ 2 by gcongr)
      (by positivity : 0 ≤ 16 * (k : ℝ) ^ 2)
    calc (a : ℝ) ≤ 16 * (k : ℝ) ^ 2 * p ^ 2 * D := by linarith only [haHi]
      _ ≤ 16 * (k : ℝ) ^ 2 * p ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left hDsq (by positivity)
      _ ≤ 16 * (k : ℝ) ^ 2 * ((k : ℝ) * x) ^ 2 := by linarith only [h1]
      _ = _ := by ring
  have hlo : 3 * δ * (a : ℝ) ≤ x ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ 3 * δ)
    have h2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg x)
    linarith only [h1, h2]
  have hdist : dist (point d) (point e) = Real.sqrt ((a : ℝ) ^ 2 + x ^ 2) := by
    rw [EuclideanSpace.dist_eq]
    simp only [point, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, add_comm]
    congr 2; push_cast [a]; rfl
  rw [hdist]
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ (a : ℝ) ^ 2 + x ^ 2)
  have hnn := Real.sqrt_nonneg ((a : ℝ) ^ 2 + x ^ 2)
  have hlt1 : (a : ℝ) + δ < Real.sqrt ((a : ℝ) ^ 2 + x ^ 2) := by
    by_contra! h; have h2 : (Real.sqrt ((a : ℝ) ^ 2 + x ^ 2)) ^ 2 ≤ ((a : ℝ) + δ) ^ 2 := by gcongr
    have : 0 < δ * ((a : ℝ) - δ) := mul_pos hδ (by linarith); nlinarith only [h2, hsq, this, hlo]
  have hlt2 : Real.sqrt ((a : ℝ) ^ 2 + x ^ 2) < (a : ℝ) + 1 - δ := by
    by_contra! h
    have h2 : ((a : ℝ) + 1 - δ) ^ 2 ≤ (Real.sqrt ((a : ℝ) ^ 2 + x ^ 2)) ^ 2 := by
      have : 0 ≤ (a : ℝ) + 1 - δ := by linarith
      gcongr
    have : 0 ≤ (a : ℝ) * (1 - 2 * δ) := mul_nonneg (by linarith) (by linarith)
    have : 0 < (1 - δ) ^ 2 := pow_pos (by linarith) 2
    nlinarith only [h2, hsq, ‹0 ≤ (a : ℝ) * (1 - 2 * δ)›, ‹0 < (1 - δ) ^ 2›, hupper]
  unfold distToNearestInt
  rcases show round (Real.sqrt ((a : ℝ) ^ 2 + x ^ 2)) ≤ a ∨ a + 1 ≤ round (Real.sqrt ((a : ℝ) ^ 2 + x ^ 2)) by omega with hza | haz
  · have : ((round (Real.sqrt ((a : ℝ) ^ 2 + x ^ 2)) : ℤ) : ℝ) ≤ a := by exact_mod_cast hza
    linarith [le_abs_self (Real.sqrt ((a : ℝ) ^ 2 + x ^ 2) - round (Real.sqrt ((a : ℝ) ^ 2 + x ^ 2)))]
  · have : (a : ℝ) + 1 ≤ ((round (Real.sqrt ((a : ℝ) ^ 2 + x ^ 2)) : ℤ) : ℝ) := by exact_mod_cast haz
    linarith [neg_le_abs (Real.sqrt ((a : ℝ) ^ 2 + x ^ 2) - round (Real.sqrt ((a : ℝ) ^ 2 + x ^ 2)))]

private lemma point_closedBall {k m : ℕ} (hk : 2 ≤ k) (d : Fin m → Fin (k - 1)) :
    point d ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (16 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ m) := by
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hk2' : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hk2
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have vlp {b : ℕ} (hkb : k ≤ b) : (value b d : ℝ) ≤ (b : ℝ) ^ m := by
    have hb : (2 : ℝ) ≤ b := by exact_mod_cast (hk.trans hkb)
    have hkb' : (k : ℝ) ≤ b := by exact_mod_cast hkb
    have h := value_bounds hk (hk.trans hkb) d
    have hp : (1 : ℝ) ≤ (b : ℝ) ^ m := one_le_pow₀ (by linarith)
    exact le_of_mul_le_mul_left (h.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))) (by linarith)
  let B : ℝ := 8 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ m
  have h₁ : (value k d : ℝ) ≤ B := (vlp le_rfl).trans (by gcongr) |>.trans <|
    le_mul_of_one_le_left (by positivity) (by nlinarith : (1 : ℝ) ≤ 8 * (k : ℝ) ^ 2)
  have h₂ : ((8 * k ^ 2 * value (k ^ 2) d : ℕ) : ℝ) ≤ B := by
    push_cast; exact mul_le_mul_of_nonneg_left (by simpa using vlp hk2) (by positivity)
  have hs₁ : (value k d : ℝ) ^ 2 ≤ B ^ 2 := by gcongr
  have hs₂ : ((8 * k ^ 2 * value (k ^ 2) d : ℕ) : ℝ) ^ 2 ≤ B ^ 2 := by gcongr
  rw [mem_closedBall, EuclideanSpace.dist_eq]
  simp only [point, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply,
    Real.dist_eq, sub_zero, sq_abs]
  rw [show 16 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ m = 2 * B by dsimp [B]; ring, Real.sqrt_le_iff]
  exact ⟨by dsimp [B]; positivity, by nlinarith only [hs₁, hs₂, sq_nonneg B]⟩

private lemma pow_le_N {k m : ℕ} (hk : 2 ≤ k) {δ X : ℝ}
    (hδ : 0 < δ) (hδhalf : δ < 1 / 2) (hsmall : 48 * δ * (k : ℝ) ^ 4 ≤ 1)
    (hX : 16 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ m ≤ X) :
    (k - 1) ^ m ≤ Erdos466.N X δ := by
  classical
  obtain ⟨t, _, htfin, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) X) (by positivity : 0 < δ / 3)
  apply le_csSup ⟨@Fintype.card _ htfin.fintype, by
    rintro n ⟨c, P, rfl, hPsub, hsep⟩
    have hch : ∀ x : P, ∃ y : t, dist (x.1 - c) y.1 < δ / 3 := fun x => by
      have hx' : x.1 - c ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) X := by
        rw [mem_closedBall]; simpa [dist_eq_norm] using hPsub x.2
      rcases Set.mem_iUnion.mp (hcover hx') with ⟨y, hy⟩
      rcases Set.mem_iUnion.mp hy with ⟨hyt, hyb⟩
      exact ⟨⟨y, hyt⟩, hyb⟩
    choose f hf using hch
    have hinj : Function.Injective f := fun x y hxy => Subtype.ext <| by_contra fun hne => by
      have hlt : dist x.1 y.1 < δ := calc dist x.1 y.1 = dist (x.1 - c) (y.1 - c) := (dist_sub_right _ _ _).symm
        _ ≤ dist (x.1 - c) (f x).1 + dist (f x).1 (y.1 - c) := dist_triangle _ _ _
        _ < δ / 3 + δ / 3 := add_lt_add (hf x) (by rw [dist_comm, hxy]; exact hf y)
        _ < δ := by linarith
      have hn : distToNearestInt (dist x.1 y.1) ≤ dist x.1 y.1 := by
        unfold distToNearestInt; simpa [abs_of_nonneg (dist_nonneg : 0 ≤ dist x.1 y.1)] using round_le (dist x.1 y.1) 0
      exact (not_le_of_gt hlt) ((hsep x.2 y.2 hne).trans hn)
    simpa [Fintype.card_coe] using @Fintype.card_le_of_injective _ _ _ htfin.fintype f hinj⟩
  have pinj : Function.Injective (@point k m) := fun d e h => by_contra fun hne => by
    have := point_separated hk hδ hδhalf hsmall hne
    rw [h, dist_self] at this
    have h0 : distToNearestInt 0 = 0 := by simp [distToNearestInt]
    linarith
  let P := (Finset.univ : Finset (Fin m → Fin (k - 1))).image point
  refine ⟨0, P, by simp [P, Finset.card_image_of_injective _ pinj], ?_, ?_⟩
  · intro x hx; obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    exact closedBall_subset_closedBall hX (point_closedBall hk d)
  · intro x hx y hy hxy
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy
    exact (point_separated hk hδ hδhalf hsmall fun h => hxy (congrArg point h)).le

theorem main : type_of% @Erdos466.erdos_466.variants.sarkozy := by
  refine ⟨(1 / 64 : ℝ) ^ 7, by norm_num, fun δ hδ hδ₀ => ?_⟩
  let e := δ ^ (1 / 7 : ℝ)
  have he : 0 < e := by positivity
  have he7 : e ^ 7 = δ := by dsimp [e]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  have he64 : e ≤ 1 / 64 := by
    by_contra! h
    have : (1 / 64 : ℝ) ^ 7 < e ^ 7 := by gcongr
    rw [he7] at this; linarith only [this, hδ₀]
  let k := ⌈4 / e⌉₊
  have hke : 4 ≤ (k : ℝ) * e := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hkeu : (k : ℝ) * e ≤ 5 := by
    have h := (lt_div_iff₀ he).mp (show (k : ℝ) < (4 + e) / e by
      rw [add_div, div_self he.ne']; exact Nat.ceil_lt_add_one (by positivity))
    linarith only [h, he64]
  have hk4 : (4 : ℝ) ≤ k := by linarith only [hke, mul_le_mul_of_nonneg_left he64 (by positivity : 0 ≤ (k : ℝ))]
  have hk : 2 ≤ k := by exact_mod_cast (by linarith : (2 : ℝ) ≤ k)
  have hsmall : 48 * δ * (k : ℝ) ^ 4 ≤ 1 := by
    rw [← he7]; calc 48 * e ^ 7 * (k : ℝ) ^ 4 = 48 * e ^ 3 * ((k : ℝ) * e) ^ 4 := by ring
      _ ≤ 48 * (1 / 64 : ℝ) ^ 3 * (5 : ℝ) ^ 4 := by gcongr
      _ ≤ 1 := by norm_num
  have hlog : (1 - e) * Real.log k ≤ Real.log ((k - 1 : ℕ) : ℝ) := by
    have hk0 : (0 : ℝ) < k := by linarith
    have hkm0 : 0 < (k : ℝ) - 1 := by linarith
    have h1log : 1 ≤ Real.log k := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    have hRec : 1 / ((k : ℝ) - 1) ≤ e := (div_le_iff₀ hkm0).2 (by linarith only [hke, he64])
    have hRat := Real.log_le_sub_one_of_pos (div_pos hk0 hkm0)
    rw [Real.log_div hk0.ne' hkm0.ne', show (k : ℝ) / ((k : ℝ) - 1) - 1 = 1 / ((k : ℝ) - 1) by field_simp; ring] at hRat
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    linarith only [hRat, hRec, mul_le_mul_of_nonneg_left h1log he.le]
  let L := Real.log (k : ℝ); let B := 16 * (k : ℝ) ^ 2; let β := (1 - e) / 2
  have hβ : 0 < β := by dsimp [β]; linarith
  have hB : 0 < B := by positivity
  have hL : 0 < L := Real.log_pos (by linarith)
  have hL2 : Real.log ((k : ℝ) ^ 2) = 2 * L := by rw [Real.log_pow]; norm_num [L]
  filter_upwards [eventually_ge_atTop B,
    (Real.tendsto_log_atTop.eventually_ge_atTop (2 * (β * (Real.log B + 2 * L) + 1) / e))] with X hX hLX
  have hX0 : 0 < X := hB.trans_le hX
  let m := ⌊(Real.log X - Real.log B) / (2 * L)⌋₊
  have hm1 : (m : ℝ) * (2 * L) ≤ Real.log X - Real.log B := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp <|
    Nat.floor_le (div_nonneg (sub_nonneg.mpr (Real.log_le_log hB hX)) (by positivity))
  have hm2 : Real.log X - Real.log B < ((m : ℝ) + 1) * (2 * L) :=
    (div_lt_iff₀ (by positivity : 0 < 2 * L)).mp (Nat.lt_floor_add_one _)
  have hrad : B * ((k : ℝ) ^ 2) ^ m ≤ X := (Real.log_le_log_iff (by positivity) hX0).mp <| by
    rw [Real.log_mul hB.ne' (pow_ne_zero _ (by positivity)), Real.log_pow, hL2]; linarith only [hm1]
  have hN := pow_le_N hk hδ (hδ₀.trans (by norm_num)) hsmall hrad
  have hls : (1 / 2 - e) * Real.log X < (m : ℝ) * Real.log ((k - 1 : ℕ) : ℝ) := by
    have hLX' := (div_le_iff₀ he).mp hLX
    calc (1 / 2 - e) * Real.log X < β * (Real.log X - Real.log B - 2 * L) := by dsimp [β] at hLX' ⊢; linarith only [hLX']
      _ < β * ((m : ℝ) * (2 * L)) := mul_lt_mul_of_pos_left (by linarith only [hm2]) hβ
      _ = (m : ℝ) * ((1 - e) * L) := by dsimp [β]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hst : X ^ (1 / 2 - e) < (((k - 1 : ℕ) : ℝ) ^ m) := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hX0 _)
    (pow_pos (by exact_mod_cast (by omega : 0 < k - 1) : (0 : ℝ) < ((k - 1 : ℕ) : ℝ)) _)).mp <| by
    rw [Real.log_rpow hX0, Real.log_pow]; exact hls
  exact hst.trans_le (by exact_mod_cast hN)

end OMA.Sarkozy466

theorem OMA.solution : type_of% @Erdos466.erdos_466.variants.sarkozy :=
  OMA.Sarkozy466.main
