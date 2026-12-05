import OMAReductions.R_Erdos103_erdos_103_R2

/-! Elementary coordinate estimates for separated points on one circle. -/

namespace Erdos103Support

theorem circle_antitone {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (heq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a - c) * (b - d) ≤ 0 := by
  rcases le_total a c with hac | hca
  · have hdb : d ≤ b := by
      have hac2 : a ^ 2 ≤ c ^ 2 := (sq_le_sq₀ ha hc).mpr hac
      exact (sq_le_sq₀ hd hb).mp (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hac) (sub_nonneg.mpr hdb)
  · have hbd : b ≤ d := by
      have hca2 : c ^ 2 ≤ a ^ 2 := (sq_le_sq₀ hc ha).mpr hca
      exact (sq_le_sq₀ hb hd).mp (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hca) (sub_nonpos.mpr hbd)

theorem circle_projection_sq {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (heq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a - c) ^ 2 + (b - d) ^ 2 ≤ ((a - b) - (c - d)) ^ 2 := by
  nlinarith [circle_antitone ha hb hc hd heq]

theorem norm_sq_coordinates (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simpa [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq x

theorem dist_sq_coordinates (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  simpa [dist_eq_norm, PiLp.sub_apply] using norm_sq_coordinates (x - y)

def signCoordinate (b : Bool) (x : ℝ) : ℝ := if b then x else -x

def quadrantProjection (a b : Bool) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  signCoordinate a (x 0) - signCoordinate b (x 1)

theorem signCoordinate_sq (b : Bool) (x : ℝ) :
    signCoordinate b x ^ 2 = x ^ 2 := by
  cases b <;> simp [signCoordinate]

theorem signCoordinate_sub (b : Bool) (x y : ℝ) :
    signCoordinate b x - signCoordinate b y = signCoordinate b (x - y) := by
  cases b <;> simp [signCoordinate] <;> ring

theorem circle_projection (a b : Bool) (c x y : EuclideanSpace ℝ (Fin 2))
    (hx0 : 0 ≤ signCoordinate a (x 0 - c 0))
    (hx1 : 0 ≤ signCoordinate b (x 1 - c 1))
    (hy0 : 0 ≤ signCoordinate a (y 0 - c 0))
    (hy1 : 0 ≤ signCoordinate b (y 1 - c 1))
    (heq : dist x c ^ 2 = dist y c ^ 2) :
    dist x y ≤ |quadrantProjection a b x - quadrantProjection a b y| := by
  have hrad :
      signCoordinate a (x 0 - c 0) ^ 2 + signCoordinate b (x 1 - c 1) ^ 2 =
      signCoordinate a (y 0 - c 0) ^ 2 + signCoordinate b (y 1 - c 1) ^ 2 := by
    simpa only [signCoordinate_sq, dist_sq_coordinates] using heq
  have hp := circle_projection_sq hx0 hx1 hy0 hy1 hrad
  have hdx :
      (signCoordinate a (x 0 - c 0) - signCoordinate a (y 0 - c 0)) ^ 2 =
      (x 0 - y 0) ^ 2 := by
    rw [signCoordinate_sub, signCoordinate_sq]
    ring
  have hdy :
      (signCoordinate b (x 1 - c 1) - signCoordinate b (y 1 - c 1)) ^ 2 =
      (x 1 - y 1) ^ 2 := by
    rw [signCoordinate_sub, signCoordinate_sq]
    ring
  have hpj :
      (signCoordinate a (x 0 - c 0) - signCoordinate b (x 1 - c 1)) -
        (signCoordinate a (y 0 - c 0) - signCoordinate b (y 1 - c 1)) =
      quadrantProjection a b x - quadrantProjection a b y := by
    simp only [← signCoordinate_sub, quadrantProjection]
    ring
  rw [hdx, hdy, hpj, ← dist_sq_coordinates] at hp
  exact (sq_le_sq₀ dist_nonneg (abs_nonneg _)).mp (by simpa using hp)

noncomputable def quadrant (c x : EuclideanSpace ℝ (Fin 2)) : Bool × Bool := by
  classical
  exact (decide (c 0 ≤ x 0), decide (c 1 ≤ x 1))

theorem signCoordinate_nonneg (c x : ℝ) :
    0 ≤ signCoordinate (decide (c ≤ x)) (x - c) := by
  by_cases h : c ≤ x
  · simp [signCoordinate, h, sub_nonneg.mpr h]
  · simp [signCoordinate, h]
    linarith

theorem circle_projection_same_quadrant (c x y : EuclideanSpace ℝ (Fin 2))
    (hq : quadrant c x = quadrant c y)
    (heq : dist x c ^ 2 = dist y c ^ 2) :
    dist x y ≤
      |quadrantProjection (quadrant c x).1 (quadrant c x).2 x -
        quadrantProjection (quadrant c x).1 (quadrant c x).2 y| := by
  apply circle_projection (quadrant c x).1 (quadrant c x).2 c x y
  · exact signCoordinate_nonneg _ _
  · exact signCoordinate_nonneg _ _
  · rw [hq]
    exact signCoordinate_nonneg _ _
  · rw [hq]
    exact signCoordinate_nonneg _ _
  · exact heq

theorem coordinate_dist_le (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i - y i| ≤ dist x y := by
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [sq_abs, dist_sq_coordinates]
  fin_cases i
  · change (x 0 - y 0) ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
    exact le_add_of_nonneg_right (sq_nonneg _)
  · change (x 1 - y 1) ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem abs_signCoordinate (b : Bool) (x : ℝ) : |signCoordinate b x| = |x| := by
  cases b <;> simp [signCoordinate]

theorem quadrantProjection_dist_le (a b : Bool) (x y : EuclideanSpace ℝ (Fin 2)) :
    |quadrantProjection a b x - quadrantProjection a b y| ≤ 2 * dist x y := by
  have he : quadrantProjection a b x - quadrantProjection a b y =
      signCoordinate a (x 0 - y 0) - signCoordinate b (x 1 - y 1) := by
    simp only [← signCoordinate_sub, quadrantProjection]
    ring
  rw [he]
  calc
    |signCoordinate a (x 0 - y 0) - signCoordinate b (x 1 - y 1)| ≤
        |signCoordinate a (x 0 - y 0)| + |signCoordinate b (x 1 - y 1)| := abs_sub _ _
    _ = |x 0 - y 0| + |x 1 - y 1| := by rw [abs_signCoordinate, abs_signCoordinate]
    _ ≤ dist x y + dist x y := add_le_add (coordinate_dist_le x y 0) (coordinate_dist_le x y 1)
    _ = 2 * dist x y := by ring

end Erdos103Support

/- Coordinate formula for the second moment. -/

namespace Erdos103Moments

open Finset

noncomputable def moment (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ∑ z ∈ B, dist x z ^ 2

noncomputable def center (B : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[(∑ z ∈ B, z 0) / (B.card : ℝ), (∑ z ∈ B, z 1) / (B.card : ℝ)]

theorem dist_sq_coordinates (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  simpa [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    using EuclideanSpace.dist_sq_eq x y

theorem moment_expand (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    moment B x = (B.card : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) -
      2 * x 0 * (∑ z ∈ B, z 0) - 2 * x 1 * (∑ z ∈ B, z 1) +
      ∑ z ∈ B, ((z 0) ^ 2 + (z 1) ^ 2) := by
  unfold moment
  calc
    (∑ z ∈ B, dist x z ^ 2) = ∑ z ∈ B,
      ((x 0) ^ 2 + (x 1) ^ 2 - 2 * x 0 * z 0 - 2 * x 1 * z 1 +
        ((z 0) ^ 2 + (z 1) ^ 2)) := by
      apply sum_congr rfl
      intro z hz
      rw [dist_sq_coordinates]
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
        ← mul_sum]
      ring

theorem moment_circle (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (hB : B.Nonempty) (x y : EuclideanSpace ℝ (Fin 2))
    (hxy : moment B x = moment B y) :
    dist x (center B) ^ 2 = dist y (center B) ^ 2 := by
  have hn : (B.card : ℝ) ≠ 0 := by exact_mod_cast (card_ne_zero.mpr hB)
  have hc0 : (B.card : ℝ) * center B 0 = ∑ z ∈ B, z 0 := by
    change (B.card : ℝ) * ((∑ z ∈ B, z 0) / (B.card : ℝ)) = _
    field_simp [hn]
  have hc1 : (B.card : ℝ) * center B 1 = ∑ z ∈ B, z 1 := by
    change (B.card : ℝ) * ((∑ z ∈ B, z 1) / (B.card : ℝ)) = _
    field_simp [hn]
  rw [moment_expand, moment_expand] at hxy
  rw [← hc0, ← hc1] at hxy
  rw [dist_sq_coordinates, dist_sq_coordinates]
  apply (mul_left_cancel₀ hn)
  linear_combination hxy

end Erdos103Moments


namespace Erdos103Packing

open Finset Erdos103Support Erdos103Moments

theorem floor_eq_abs_sub_lt_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : Nat.floor a = Nat.floor b) : |a - b| < 1 := by
  have ha₁ := Nat.floor_le ha
  have hb₁ := Nat.floor_le hb
  have ha₂ := Nat.lt_floor_add_one a
  have hb₂ := Nat.lt_floor_add_one b
  rw [hab] at ha₁ ha₂
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem moment_card_bound (B : Finset (EuclideanSpace ℝ (Fin 2))) (hB : B.Nonempty)
    (hsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 ≤ dist x y)
    (R : ℕ) (hdiam : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * (R : ℝ)) :
    B.card ≤ (B.image (moment B)).card * (4 * (8 * R + 1)) := by
  classical
  obtain ⟨base, hbase⟩ := hB
  let q := fun x => quadrant (center B) x
  let bin := fun x => 4 * (R : ℝ) +
    (quadrantProjection (q x).1 (q x).2 x - quadrantProjection (q x).1 (q x).2 base)
  have hbound (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ B) :
      0 ≤ bin x ∧ bin x ≤ 8 * (R : ℝ) := by
    have hdx : dist x base ≤ 2 * (R : ℝ) :=
      (Metric.dist_le_diam_of_mem B.finite_toSet.isBounded hx hbase).trans hdiam
    have hp := quadrantProjection_dist_le (q x).1 (q x).2 x base
    have ha : |quadrantProjection (q x).1 (q x).2 x -
        quadrantProjection (q x).1 (q x).2 base| ≤ 4 * (R : ℝ) := by linarith
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    constructor <;> dsimp only [bin] <;> linarith
  let key := fun x => (moment B x, (q x, Nat.floor (bin x)))
  let T := (B.image (moment B)).product
    ((univ : Finset (Bool × Bool)).product (range (8 * R + 1)))
  have hmaps : Set.MapsTo key (B : Set (EuclideanSpace ℝ (Fin 2))) T := by
    intro x hx
    have hfloor : Nat.floor (bin x) ≤ 8 * R :=
      Nat.floor_le_of_le (by exact_mod_cast (hbound x hx).2)
    change (moment B x, (q x, Nat.floor (bin x))) ∈ T
    exact mem_product.mpr ⟨mem_image_of_mem (moment B) hx,
      mem_product.mpr ⟨mem_univ _, mem_range.mpr (by
        change Nat.floor (bin x) < 8 * R + 1
        omega)⟩⟩
  have hinj : Set.InjOn key (B : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx y hy hkey
    have hm : moment B x = moment B y := congrArg Prod.fst hkey
    have hq : q x = q y := congrArg (fun t : ℝ × ((Bool × Bool) × ℕ) => t.2.1) hkey
    have hf : Nat.floor (bin x) = Nat.floor (bin y) :=
      congrArg (fun t : ℝ × ((Bool × Bool) × ℕ) => t.2.2) hkey
    have hclose := floor_eq_abs_sub_lt_one (hbound x hx).1 (hbound y hy).1 hf
    have hcancel : bin x - bin y = quadrantProjection (q x).1 (q x).2 x -
        quadrantProjection (q x).1 (q x).2 y := by
      dsimp only [bin]
      rw [← hq]
      ring
    rw [hcancel] at hclose
    have hp := circle_projection_same_quadrant (center B) x y hq
      (moment_circle B ⟨base, hbase⟩ x y hm)
    by_contra hne
    have hs : 1 ≤ dist x y := hsep x hx y hy hne
    exact (not_lt_of_ge hs) (hp.trans_lt hclose)
  have hc := card_le_card_of_injOn key hmaps hinj
  simpa [T] using hc

end Erdos103Packing


open EuclideanGeometry Filter Finset Erdos103
open Erdos103Moments Erdos103Packing

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R2.H2 := by
  classical
  intro m
  refine eventually_atTop.2 ⟨(100 * (m + 1)) ^ 2, ?_⟩
  intro n hn B hB hdiam
  let r := Nat.sqrt n
  have hr : 100 * (m + 1) ≤ r := Nat.le_sqrt'.mpr hn
  have hnonempty : B.Nonempty := card_pos.mp (by rw [hB.1]; omega)
  have hroot : Real.sqrt (2 * (n : ℝ)) ≤ 2 * ((r + 1 : ℕ) : ℝ) := by
    have hsmall : (n : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (Nat.lt_succ_sqrt' n)
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith only [hsmall, sq_nonneg (((r + 1 : ℕ) : ℝ))]
  have hsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hne
    have he := hB.2 hx hy hne
    change (1 : ENNReal) ≤ edist x y at he
    rwa [edist_dist, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg] at he
  have hcount := moment_card_bound B hnonempty hsep (r + 1) (hdiam.trans hroot)
  have hm : m ≤ (B.image (moment B)).card := by
    by_contra hnot
    have hlt : (B.image (moment B)).card < m := Nat.lt_of_not_ge hnot
    have hupper : n + 1 ≤ m * (4 * (8 * (r + 1) + 1)) := by
      rw [← hB.1]
      exact hcount.trans (Nat.mul_le_mul_right _ hlt.le)
    have hsquare : r ^ 2 ≤ n := Nat.sqrt_le' n
    have hmul : 100 * (m + 1) * r ≤ r ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right r hr
    have hmr : m ≤ r := by omega
    have hlinear : 36 * m ≤ 36 * r := Nat.mul_le_mul_left 36 hmr
    nlinarith only [hsquare, hmul, hupper, hlinear,
      Nat.zero_le (m * r), Nat.zero_le r]
  obtain ⟨S, hSB, hinj, himage⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn (B : Set ℝ²)
      (B.image (moment B)) (f := moment B) (by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact ⟨x, hx, rfl⟩)
  refine ⟨S, hSB, ?_, ?_⟩
  · rw [← himage, card_image_of_injOn hinj] at hm
    exact hm
  · exact hinj
