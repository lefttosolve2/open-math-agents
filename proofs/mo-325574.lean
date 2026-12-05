import OMAStatements.S_mo_325574
import Mathlib
open Filter
open scoped Topology
noncomputable section

private theorem real_control (f : ℕ → ℤ → ℝ)
    (h : ∀ x y : ℤ, Tendsto (fun n => f n (x+y) - (f n x + f n y)) atTop (𝓝 0)) :
    ∀ x : ℤ, Tendsto (fun n => f n x - (x : ℝ) * f n 1) atTop (𝓝 0) := by
  let e (x : ℤ) (n : ℕ) := f n x - (x : ℝ) * f n 1
  change ∀ x, Tendsto (e x) atTop (𝓝 0)
  have step (x y : ℤ) (n : ℕ) : e (x+y) n =
      (f n (x+y) - (f n x + f n y)) + (e x n + e y n) := by
    simp only [e, Int.cast_add]; ring
  have one : Tendsto (e 1) atTop (𝓝 0) := by simpa [e] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  intro x
  induction x using Int.induction_on with
  | zero =>
    have hh := (h 0 0).neg
    simp only [neg_zero] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro n
    simp [e]
  | succ k ih =>
    have hh := (h (k : ℤ) 1).add (ih.add one)
    simp only [add_zero] at hh
    exact hh.congr' (Eventually.of_forall fun n => (step (k : ℤ) 1 n).symm)
  | pred k ih =>
    let z : ℤ := -(k : ℤ) - 1
    have hz : z + 1 = -(k : ℤ) := by dsimp [z]; omega
    have hh := (ih.sub (h z 1)).sub one
    simp only [sub_zero] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro n
    have hp := step z 1 n
    rw [hz] at hp
    change e (-(k : ℤ)) n - (f n (z + 1) - (f n z + f n 1)) - e 1 n = e z n
    rw [hz]
    linarith

private def scale (n : ℕ) : ℝ := (n : ℝ) + 1
private theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
private def emb (n : ℕ) (x : ℤ) : ℝ := (x : ℝ) / scale n
private theorem emb_add (n : ℕ) (x y : ℤ) : emb n (x+y) = emb n x + emb n y := by
  simp [emb, add_div]
private def met (n : ℕ) : MetricSpace ℤ :=
  MetricSpace.induced (emb n) (by
    intro x y h
    have he := (div_left_inj' (ne_of_gt (scale_pos n))).mp h
    exact_mod_cast he) inferInstance

private theorem hd (n : ℕ) (x y : ℤ) : @dist ℤ (met n).toDist x y = |emb n x - emb n y| := rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325574.main) := by
  intro h
  letI : ∀ n : ℕ, MetricSpace ((fun _ : ℕ => ℤ) n) := met
  have hleft (n : ℕ) (a x y : (fun _ : ℕ => ℤ) n) :
      @dist ℤ (met n).toDist (a+x) (a+y) = @dist ℤ (met n).toDist x y := by
    simp only [hd, emb_add]; congr 1 <;> ring
  have hright (n : ℕ) (a x y : (fun _ : ℕ => ℤ) n) :
      @dist ℤ (met n).toDist (x+a) (y+a) = @dist ℤ (met n).toDist x y := by
    simp only [hd, emb_add]; congr 1 <;> ring
  let φ : ℕ → ℤ → ℤ := fun _ x => x / 2
  obtain ⟨ψ, hψ⟩ := @h ℤ (fun _ => ℤ) inferInstance (fun _ => inferInstance) met hleft hright (by
    intro f hf
    let F (n : ℕ) (x : ℤ) := emb n (f n x)
    have habs (x y : ℤ) : Tendsto (fun n => |F n (x+y) - (F n x + F n y)|) atTop (𝓝 0) := by
      simpa only [hd, emb_add, F] using hf x y
    have herr (x y : ℤ) : Tendsto (fun n => F n (x+y) - (F n x + F n y)) atTop (𝓝 0) := by
      have hh := habs x y
      rw [Metric.tendsto_nhds] at hh ⊢
      intro ε hε
      filter_upwards [hh ε hε] with n hn
      simpa [Real.dist_eq] using hn
    refine ⟨fun n => ⟨⟨fun x => x * f n 1, by simp⟩, fun x y => add_mul x y _⟩, ?_⟩
    intro x
    have hc := (real_control F herr x).neg.abs
    simpa [hd, F, emb, Int.cast_mul, mul_div_assoc, neg_sub] using hc) φ (by
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1/ε)
      filter_upwards [eventually_ge_atTop N] with n hn x y
      have hint : 0 ≤ (x+y)/2 - (x/2+y/2) ∧ (x+y)/2 - (x/2+y/2) ≤ 1 := by omega
      have hb : |(( (x+y)/2 - (x/2+y/2) : ℤ) : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (by exact_mod_cast hint.1)]
        exact_mod_cast hint.2
      rw [hd]
      change |emb n ((x+y)/2) - emb n (x/2+y/2)| < ε
      simp only [emb, ← sub_div, abs_div, abs_of_pos (scale_pos n), ← Int.cast_sub]
      apply lt_of_le_of_lt (div_le_div_of_nonneg_right hb (scale_pos n).le)
      apply (div_lt_iff₀ (scale_pos n)).2
      have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hbound := (div_lt_iff₀ hε).mp hN
      unfold scale
      nlinarith)
  obtain ⟨n, hn⟩ := (hψ 1 zero_lt_one).exists
  let k : ℤ := (n : ℤ) + 1
  have he : ψ n (2*k) = (2*k) * ψ n 1 := by
    simpa [zsmul_eq_mul] using (ψ n).map_zsmul (2*k) (1 : ℤ)
  have hf : φ n (2*k) = k := by dsimp [φ]; omega
  have hb := hn (2*k)
  rw [hd, he, hf] at hb
  have ha : (1 : ℝ) ≤ |2 * (ψ n 1 : ℝ) - 1| := by
    rw [le_abs]
    by_cases hh : ψ n 1 ≤ 0
    · right
      have hr : (ψ n 1 : ℝ) ≤ 0 := by exact_mod_cast hh
      linarith
    · left
      have hr : (1 : ℝ) ≤ (ψ n 1 : ℝ) := by exact_mod_cast (show 1 ≤ ψ n 1 by omega)
      linarith
  have heq : emb n (2*k * ψ n 1) - emb n k = 2 * (ψ n 1 : ℝ) - 1 := by
    have hs : (k : ℝ) = scale n := by simp [k, scale]
    simp only [emb, Int.cast_mul, Int.cast_ofNat, hs]
    field_simp [ne_of_gt (scale_pos n)]
  rw [heq] at hb
  exact (not_lt_of_ge ha) hb
