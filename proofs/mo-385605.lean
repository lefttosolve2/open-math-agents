import OMAStatements.S_mo_385605
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_385605.main := by
  intro n p Ω mΩ P _ x Y g hx hY hg hgY
  set m : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance with hmdef
  have hm : m ≤ mΩ := hY.comap_le
  set c : Fin n → Ω → ℝ := fun i => P[x i | m] with hcdef
  set d : Fin n → Ω → ℝ := fun i => c i - fun ω => g i (Y ω) with hddef
  set e : Fin n → Ω → ℝ := fun i => x i - c i with hedef
  have hc2 : ∀ i, MemLp (c i) 2 P := fun i => (hx i).condExp (by norm_num)
  have hd2 : ∀ i, MemLp (d i) 2 P := fun i => (hc2 i).sub (hgY i)
  have he2 : ∀ i, MemLp (e i) 2 P := fun i => (hx i).sub (hc2 i)
  have hdm : ∀ i, StronglyMeasurable[m] (d i) := by
    intro i
    refine stronglyMeasurable_condExp.sub ?_
    have hYm : Measurable[m] Y := comap_measurable Y
    exact ((hg i).comp hYm).stronglyMeasurable
  have hprod : ∀ {f h : Ω → ℝ}, MemLp f 2 P → MemLp h 2 P → Integrable (f * h) P :=
    fun hf hh => hf.integrable_mul hh
  have horth : ∀ i j, ∫ ω, e i ω * d j ω ∂P = 0 := by
    intro i j
    have h1 : ∫ ω, d j ω * x i ω ∂P = ∫ ω, d j ω * c i ω ∂P := by
      have hpull := condExp_mul_of_stronglyMeasurable_left (m := m) (μ := P) (hdm j)
        (hprod (hd2 j) (hx i)) ((hx i).integrable (by norm_num))
      calc ∫ ω, d j ω * x i ω ∂P = ∫ ω, (d j * x i) ω ∂P := rfl
        _ = ∫ ω, (P[d j * x i | m]) ω ∂P := (integral_condExp hm).symm
        _ = ∫ ω, (d j * c i) ω ∂P := integral_congr_ae hpull
        _ = ∫ ω, d j ω * c i ω ∂P := rfl
    have hsub : ∫ ω, e i ω * d j ω ∂P =
        ∫ ω, d j ω * x i ω ∂P - ∫ ω, d j ω * c i ω ∂P := by
      have i1 : Integrable (fun ω => d j ω * x i ω) P := hprod (hd2 j) (hx i)
      have i2 : Integrable (fun ω => d j ω * c i ω) P := hprod (hd2 j) (hc2 i)
      rw [← integral_sub i1 i2]
      congr 1; funext ω; simp only [hedef, Pi.sub_apply]; ring
    rw [hsub, h1, sub_self]
  have key : ((Matrix.of fun i j => ∫ ω, (x i ω - g i (Y ω)) * (x j ω - g j (Y ω)) ∂P)
      - (Matrix.of fun i j => ∫ ω, (x i ω - (P[x i | m]) ω) * (x j ω - (P[x j | m]) ω) ∂P)) =
      Matrix.gram ℝ (fun i => (hd2 i).toLp (d i)) := by
    ext i j
    rw [Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply, Matrix.gram_apply, L2.inner_def]
    have hexp : ∀ ω, (x i ω - g i (Y ω)) * (x j ω - g j (Y ω)) =
        e i ω * e j ω + e i ω * d j ω + e j ω * d i ω + d i ω * d j ω := by
      intro ω; simp only [hedef, hddef, Pi.sub_apply]; ring
    simp_rw [hexp]
    have hee : Integrable (fun ω => e i ω * e j ω) P := hprod (he2 i) (he2 j)
    have hed : Integrable (fun ω => e i ω * d j ω) P := hprod (he2 i) (hd2 j)
    have hde : Integrable (fun ω => e j ω * d i ω) P := hprod (he2 j) (hd2 i)
    have hdd : Integrable (fun ω => d i ω * d j ω) P := hprod (hd2 i) (hd2 j)
    have h2 : Integrable (fun ω => e i ω * e j ω + e i ω * d j ω) P := hee.add hed
    have h3 : Integrable (fun ω => e i ω * e j ω + e i ω * d j ω + e j ω * d i ω) P := h2.add hde
    rw [integral_add h3 hdd, integral_add h2 hde, integral_add hee hed]
    have hc_eq : ∀ k, (fun ω => x k ω - (P[x k | m]) ω) = e k := fun k => rfl
    have hinner : ∫ a, inner ℝ (((hd2 i).toLp (d i)) a) (((hd2 j).toLp (d j)) a) ∂P =
        ∫ ω, d i ω * d j ω ∂P := by
      apply integral_congr_ae
      filter_upwards [(hd2 i).coeFn_toLp, (hd2 j).coeFn_toLp] with a ha hb
      rw [ha, hb]; simp [mul_comm]
    rw [hinner]
    try simp only [Pi.mul_apply] at *
    rw [horth i j, horth j i]
    simp only [hedef, Pi.sub_apply]
    ring
  rw [key]
  exact Matrix.posSemidef_gram ℝ _
