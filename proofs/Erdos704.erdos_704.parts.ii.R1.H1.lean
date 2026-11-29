import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1
import Mathlib

/-! Cube colouring of the unit-distance graph and the log/rpow bridge. -/

namespace UDCube

open Filter
open scoped Topology

/-- Two integers congruent mod `q` and distinct differ by at least `q`. -/
lemma int_floor_far {a b : ℝ} {q : ℕ} (hq : (q : ℤ) ∣ ⌊b⌋ - ⌊a⌋) (hne : ⌊a⌋ ≠ ⌊b⌋) :
    (q : ℝ) - 1 < |a - b| := by
  obtain ⟨c, hc⟩ := hq
  have hc0 : c ≠ 0 := by
    rintro rfl; apply hne; linarith
  have hab : (q : ℤ) ≤ |⌊b⌋ - ⌊a⌋| := by
    rw [hc, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)]
    have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
    nlinarith [abs_nonneg c]
  have h1 : ((q : ℤ) : ℝ) ≤ |((⌊b⌋ - ⌊a⌋ : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast hab
  push_cast at h1
  have ha1 := Int.floor_le a
  have ha2 := Int.lt_floor_add_one a
  have hb1 := Int.floor_le b
  have hb2 := Int.lt_floor_add_one b
  rw [abs_sub_comm]
  rcases le_or_gt 0 ((⌊b⌋ : ℝ) - ⌊a⌋) with h | h
  · rw [abs_of_nonneg h] at h1
    have : (q : ℝ) - 1 < b - a := by linarith
    exact lt_of_lt_of_le this (le_abs_self _)
  · rw [abs_of_neg h] at h1
    have : (q : ℝ) - 1 < a - b := by linarith
    calc (q : ℝ) - 1 < a - b := this
      _ = -(b - a) := by ring
      _ ≤ |b - a| := neg_le_abs _

/-- Equal floors means the numbers are within `1`. -/
lemma floor_eq_close {a b : ℝ} (h : ⌊a⌋ = ⌊b⌋) : |a - b| < 1 := by
  have ha1 := Int.floor_le a
  have ha2 := Int.lt_floor_add_one a
  have hb1 := Int.floor_le b
  have hb2 := Int.lt_floor_add_one b
  rw [h] at ha1 ha2
  rw [abs_lt]; constructor <;> linarith

/-- The cube colouring with side `1/n` and `2n+3` colours per coordinate. -/
noncomputable def col (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Fin n → ZMod (2 * n + 3) :=
  fun i => ((⌊(n : ℝ) * x i⌋ : ℤ) : ZMod (2 * n + 3))

lemma coord_le_dist {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i - y i| ≤ dist x y := by
  rw [EuclideanSpace.dist_eq]
  apply Real.le_sqrt_of_sq_le
  calc |x i - y i| ^ 2 = dist (x i) (y i) ^ 2 := by rw [Real.dist_eq]
    _ ≤ ∑ j, dist (x j) (y j) ^ 2 :=
        Finset.single_le_sum (f := fun j => dist (x j) (y j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- The colouring is proper. -/
lemma col_proper (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) (hxy : dist x y = 1) :
    col n x ≠ col n y := by
  intro hc
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : x = y := Subsingleton.elim x y
    subst this; simp at hxy
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hall : ∀ i, ⌊(n : ℝ) * x i⌋ = ⌊(n : ℝ) * y i⌋
  · -- all coordinates within `1/n`: distance `< 1`
    have hci : ∀ i, |x i - y i| < 1 / n := by
      intro i
      have h := floor_eq_close (hall i)
      rw [← mul_sub, abs_mul, abs_of_pos hnR] at h
      rw [lt_div_iff₀ hnR]; linarith
    have hsum : ∑ i, dist (x i) (y i) ^ 2 < 1 := by
      calc ∑ i, dist (x i) (y i) ^ 2 < ∑ _i : Fin n, (1 / (n : ℝ)) ^ 2 := by
            apply Finset.sum_lt_sum_of_nonempty
            · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            · intro i _
              rw [Real.dist_eq]
              have := hci i
              have h0 := abs_nonneg (x i - y i)
              nlinarith
        _ = 1 / n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
        _ ≤ 1 := by
            rw [div_le_one hnR]; exact_mod_cast hn
    have : dist x y < 1 := by
      rw [EuclideanSpace.dist_eq]
      calc Real.sqrt _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hsum
        _ = 1 := Real.sqrt_one
    linarith
  · push_neg at hall
    obtain ⟨i, hi⟩ := hall
    have hcong : ((2 * n + 3 : ℕ) : ℤ) ∣ ⌊(n : ℝ) * y i⌋ - ⌊(n : ℝ) * x i⌋ :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun hc i)
    have hfar := int_floor_far hcong hi
    rw [← mul_sub, abs_mul, abs_of_pos hnR] at hfar
    push_cast at hfar
    have hd := coord_le_dist x y i
    rw [hxy] at hd
    have : (n : ℝ) * |x i - y i| ≤ n := by
      calc (n : ℝ) * |x i - y i| ≤ n * 1 := by gcongr
        _ = n := mul_one _
    linarith

/-- `G_n` is colourable with finitely many colours. -/
lemma colorable (n : ℕ) : (Erdos704.unitDistanceGraph n).Colorable ((2 * n + 3) ^ n) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  let C : (Erdos704.unitDistanceGraph n).Coloring (Fin n → ZMod (2 * n + 3)) :=
    SimpleGraph.Coloring.mk (col n) (fun {x y} h => col_proper n x y h)
  have := C.colorable
  simpa [Fintype.card_fun, ZMod.card] using this

/-- `χ(G_n)` is a positive natural number. -/
lemma toNat_pos (n : ℕ) : 0 < (Erdos704.unitDistanceGraph n).chromaticNumber.toNat := by
  have hc := colorable n
  have hlt : (Erdos704.unitDistanceGraph n).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.coe_ne_top _) hc.chromaticNumber_le
  have hpos : 0 < (Erdos704.unitDistanceGraph n).chromaticNumber :=
    hc.chromaticNumber_pos
  exact ENat.toNat_pos hpos.ne' hlt

theorem bridge : OMA.R_Erdos704_erdos_704_parts_ii_R1.H1 := by
  rintro ⟨α, hα⟩
  refine ⟨Real.exp α, ?_⟩
  have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log
      ((Erdos704.unitDistanceGraph n).chromaticNumber.toNat : ℝ) / (n : ℝ))) atTop
      (𝓝 (Real.exp α)) := (Real.continuous_exp.tendsto α).comp hα
  refine hexp.congr' (Eventually.of_forall fun n => ?_)
  have hp : (0 : ℝ) < ((Erdos704.unitDistanceGraph n).chromaticNumber.toNat : ℝ) := by
    exact_mod_cast toNat_pos n
  show _ = ((Erdos704.unitDistanceGraph n).chromaticNumber.toNat : ℝ) ^ (1 / (n : ℝ))
  rw [Real.rpow_def_of_pos hp]
  congr 1
  ring

end UDCube

theorem OMA.solution : OMA.R_Erdos704_erdos_704_parts_ii_R1.H1 := UDCube.bridge
