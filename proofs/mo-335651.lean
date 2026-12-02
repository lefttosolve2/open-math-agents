import OMAStatements.S_mo_335651
import Mathlib

open Set

namespace OMA.Aux335651

lemma injOn_of_deriv_ne_zero (g : ℝ → ℝ) (M : ℝ) (hg : Continuous g)
    (hd : ∀ t : ℝ, |t| < M → deriv g t ≠ 0) : Set.InjOn g (Set.Icc (-M) M) := by
  have hne : ∀ x ∈ Set.Ioo (-M) M, deriv g x ≠ 0 :=
    fun x hx => hd x (abs_lt.mpr ⟨hx.1, hx.2⟩)
  have hdiff : ∀ x ∈ Set.Ioo (-M) M,
      HasDerivWithinAt g (deriv g x) (Set.Ioo (-M) M) x := by
    intro x hx
    exact (differentiableAt_of_deriv_ne_zero (hne x hx)).hasDerivAt.hasDerivWithinAt
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo (-M) M) hdiff hne
    with h | h
  · have hanti : StrictAntiOn g (Set.Icc (-M) M) :=
      strictAntiOn_of_deriv_neg (convex_Icc (-M) M) hg.continuousOn (by
        intro x hx
        rw [interior_Icc] at hx
        exact h x hx)
    exact hanti.injOn
  · have hmono : StrictMonoOn g (Set.Icc (-M) M) :=
      strictMonoOn_of_deriv_pos (convex_Icc (-M) M) hg.continuousOn (by
        intro x hx
        rw [interior_Icc] at hx
        exact h x hx)
    exact hmono.injOn

end OMA.Aux335651

open OMA.S_mo_335651 in
theorem OMA.solution : type_of% @OMA.S_mo_335651.main := by
  intro n M F hF hd q hq
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpt : ∀ (k : ℕ) (u : Grid k M q) (i : Fin k), |point u i| ≤ M := by
    intro k u i
    have h1 : ((u i : ℕ) : ℝ) ≤ 2 * M * q := by
      have := Nat.lt_succ_iff.mp (u i).isLt
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ ((u i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ ((u i : ℕ) : ℝ) / q := div_nonneg h0 hqR.le
    have h3 : ((u i : ℕ) : ℝ) / q ≤ 2 * M := by
      rw [div_le_iff₀ hqR]
      linarith
    rw [abs_le]
    unfold point
    constructor <;> linarith
  have hcons : ∀ u : Grid (n + 1) M q,
      point u = Fin.cons (point u 0) (point (Fin.tail u : Grid n M q)) := by
    intro u
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [point, Fin.tail]
  have hinj : Set.InjOn (fun v : Grid (n + 1) M q => (Fin.tail v : Grid n M q))
      (zeros F M q : Set (Grid (n + 1) M q)) := by
    intro v hv w hw htail
    have hv0 : F (point v) = 0 := by simpa [zeros] using hv
    have hw0 : F (point w) = 0 := by simpa [zeros] using hw
    have htail' : (Fin.tail v : Grid n M q) = Fin.tail w := htail
    have hg : Continuous (fun s : ℝ => F (Fin.cons s (point (Fin.tail v : Grid n M q)))) := by
      refine hF.comp (continuous_pi fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using (continuous_id' : Continuous fun a : ℝ => a)
      · simpa using (continuous_const : Continuous fun _ : ℝ => point (Fin.tail v : Grid n M q) j)
    have hI := OMA.Aux335651.injOn_of_deriv_ne_zero
      (fun s => F (Fin.cons s (point (Fin.tail v : Grid n M q)))) M hg
      (fun t ht => hd (point (Fin.tail v : Grid n M q)) t (fun i => hpt n (Fin.tail v) i) ht)
    have hv_mem : point v 0 ∈ Icc (-(M : ℝ)) M := abs_le.mp (hpt (n + 1) v 0)
    have hw_mem : point w 0 ∈ Icc (-(M : ℝ)) M := abs_le.mp (hpt (n + 1) w 0)
    have e1 : F (Fin.cons (point v 0) (point (Fin.tail v : Grid n M q))) = 0 := by
      rw [← hcons v]; exact hv0
    have e2 : F (Fin.cons (point w 0) (point (Fin.tail v : Grid n M q))) = 0 := by
      rw [htail', ← hcons w]; exact hw0
    have h0 : point v 0 = point w 0 := hI hv_mem hw_mem (e1.trans e2.symm)
    have hv0w0 : v 0 = w 0 := by
      unfold point at h0
      have hc : ((v 0 : ℕ) : ℝ) = ((w 0 : ℕ) : ℝ) := by
        have h' : ((v 0 : ℕ) : ℝ) / q = ((w 0 : ℕ) : ℝ) / q := by linarith
        field_simp at h'
        exact h'
      exact Fin.ext (by exact_mod_cast hc)
    funext i
    refine Fin.cases hv0w0 (fun j => ?_) i
    exact congrFun htail' j
  have hle : 2 * M * q + 1 ≤ (2 * M + 1) * q := by nlinarith
  calc (zeros F M q).card ≤ (Finset.univ : Finset (Grid n M q)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
    _ = (2 * M * q + 1) ^ n := by simp
    _ ≤ ((2 * M + 1) * q) ^ n := Nat.pow_le_pow_left hle n
    _ = (2 * M + 1) ^ n * q ^ n := mul_pow _ _ _
