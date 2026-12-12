import OMAStatements.S_mo_136580
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Finset OMA.S_mo_136580
open scoped Topology Classical

variable {N : ℕ}

private theorem factor (f : Fin N → ℝ) (i j : Fin N) (h : i ≠ j) :
    (∏ k, f k) = f i * (f j * ∏ k ∈ (univ.erase i).erase j, f k) := by
  rw [mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm, mem_univ j⟩),
    mul_prod_erase _ _ (mem_univ i)]

private theorem harmonic (z : ℝ) (x : Config N) (i j : Fin N)
    (h : ¬ Function.Injective x → i ≠ j ∧ x i = x j) :
    average (observable z) x i j = observable z x := by
  unfold average
  split
  · rfl
  next hx =>
    have hij := (h hx).1
    let r := ∏ k ∈ (univ.erase i).erase j, (z - (x k : ℝ))
    have step (a b : ℤ) : observable z (fire x i j a b) =
        (z - ((x i : ℝ) + a)) * ((z - ((x j : ℝ) + b)) * r) := by
      unfold observable
      rw [factor _ i j hij]
      have hrest : (∏ k ∈ (univ.erase i).erase j, (z - (fire x i j a b k : ℝ))) = r := by
        apply prod_congr rfl
        intro k hk
        obtain ⟨hkj,hki⟩ := mem_erase.mp hk
        simp [fire, hkj, (mem_erase.mp hki).1]
      rw [hrest]
      simp [fire, hij.symm]
    rw [step, step, step, step, observable, factor _ i j hij]
    change _ = _ * (_ * r)
    simp only [Int.cast_one, Int.cast_neg]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_136580.main := by
  intro N Ω _ P _ X Z p q T hX h0 hp he hs hinj hT z hI
  have invariant (n : ℕ) : (∫ ω, observable z (X n ω) ∂P) = z^N := by
    induction n with
    | zero => simp [h0, observable]
    | succ n ih =>
      rw [he n (observable z)]
      simpa only [show (fun ω => average (observable z) (X n ω) (p n ω) (q n ω)) =
        (fun ω => observable z (X n ω)) from funext fun ω =>
          harmonic _ _ _ _ (hp n ω)] using ih
  have speed (ω : Ω) (n : ℕ) (i : Fin N) : |(X n ω i : ℝ)| ≤ n := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have h := abs_add_le ((X (n+1) ω i : ℝ) - (X n ω i : ℝ)) (X n ω i : ℝ)
      rw [sub_add_cancel] at h
      rw [Nat.cast_succ]
      linarith [hs ω n i]
  have dom (n : ℕ) (ω : Ω) : ‖observable z (X n ω)‖ ≤ (|z| + (T ω : ℝ))^N := by
    rw [Real.norm_eq_abs, observable, Finset.abs_prod]
    have bound (i : Fin N) : |z - (X n ω i : ℝ)| ≤ |z| + (T ω : ℝ) := by
      have h : |(X n ω i : ℝ)| ≤ T ω := by
        rcases le_total n (T ω) with hn | hn
        · exact (speed ω n i).trans (Nat.cast_le.mpr hn)
        · rw [hT ω n hn, ← hT ω (T ω) le_rfl]
          exact speed ω _ _
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (add_le_add_right (by simpa using h) _)
    calc
      _ ≤ ∏ _i : Fin N, (|z| + (T ω : ℝ)) :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => bound i)
      _ = _ := by simp
  have lim : Tendsto (fun n => ∫ ω, observable z (X n ω) ∂P) atTop
      (𝓝 (∫ ω, observable z (Z ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence _ _ hI
    · exact fun n => ae_of_all _ (dom n)
    · apply ae_of_all
      intro ω
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (T ω)] with n hn
      rw [hT ω n hn]
    · intro n
      exact ((measurable_of_countable (observable z)).comp (hX n)).aestronglyMeasurable
  have eq : (∫ ω, observable z (Z ω) ∂P) = z^N :=
    tendsto_nhds_unique lim (by simp_rw [invariant]; exact tendsto_const_nhds)
  rw [← eq]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => Finset.prod_image (hinj ω).injOn
