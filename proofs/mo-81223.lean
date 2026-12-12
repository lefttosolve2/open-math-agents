import OMAStatements.S_mo_81223
import Mathlib.Tactic

open OMA.S_mo_81223 Finset
open scoped BigOperators

private noncomputable def gap (u v : ℝ) : ℝ :=
  entropyTerm v - entropyTerm u - (Real.log u + 1) * (v - u)

private theorem gap_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u ≠ v) :
    0 < gap u v := by
  have hdiv : u / v ≠ 1 := by
    intro hin
    exact h ((div_eq_iff hv.ne').1 hin |>.trans (one_mul v))
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hu hv) hdiv
  rw [Real.log_div hu.ne' hv.ne'] at hlog
  have hscaled := mul_lt_mul_of_pos_left hlog hv
  have hcancel : v * (u / v) = u := by field_simp
  simp only [mul_sub, mul_one, hcancel] at hscaled
  unfold gap entropyTerm
  linarith

private theorem gap_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ gap u v := by
  by_cases h : u = v
  · subst v
    simp [gap]
  · exact (gap_pos hu hv h).le

private theorem gap_zero {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : gap u v = 0) :
    v = u := by
  by_contra hn
  have := gap_pos hu hv (Ne.symm hn)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_81223.main := by
  classical
  intro I inst nonempty m hm
  let p := primary m
  let q : I → ℝ := fun i => p i / (m i : ℝ)
  have hmR (i : I) : 0 < (m i : ℝ) := by exact_mod_cast hm i
  have hroot (i : I) : 0 < Real.sqrt (m i : ℝ) := Real.sqrt_pos.2 (hmR i)
  have hT : 0 < total m := by
    unfold total
    exact Finset.sum_pos (fun i _ => hroot i) Finset.univ_nonempty
  have hp (i : I) : 0 < p i := div_pos (hroot i) hT
  have hq (i : I) : 0 < q i := div_pos (hp i) (hmR i)
  have hpSum : ∑ i, p i = 1 := by
    change (∑ i, Real.sqrt (m i : ℝ) / total m) = 1
    rw [← Finset.sum_div]
    exact div_self hT.ne'
  have hqSum (i : I) : (∑ _ : Fin (m i), q i) = p i := by
    simp [q]
    field_simp [(hmR i).ne']
  have hprod (i : I) : p i * q i = 1 / (total m)^2 := by
    have hsq := Real.sq_sqrt (show 0 ≤ (m i : ℝ) from (hmR i).le)
    calc
      p i * q i =
          Real.sqrt (m i : ℝ)^2 / ((total m)^2 * (m i : ℝ)) := by
        dsimp [p, q, primary]
        field_simp [hT.ne', (hmR i).ne']
      _ = 1 / (total m)^2 := by
        rw [hsq]
        field_simp [hT.ne', (hmR i).ne']
  constructor
  · exact ⟨hp, fun i _ => hq i, hpSum, hqSum⟩
  intro x y h
  rcases h with ⟨hx, hy, hxSum, hySum⟩
  let c := Real.log (1 / (total m)^2) + 2
  have hc (i : I) : (Real.log (p i) + 1) + (Real.log (q i) + 1) = c := by
    have hh := Real.log_mul (hp i).ne' (hq i).ne'
    rw [hprod] at hh
    unfold c
    linarith
  let G : I → ℝ := fun i => gap (p i) (x i) + ∑ j, gap (q i) (y i j)
  have hlocal (i : I) :
      (entropyTerm (x i) + ∑ j, entropyTerm (y i j)) -
      (entropyTerm (p i) + ∑ _ : Fin (m i), entropyTerm (q i)) =
        G i + c * (x i - p i) := by
    have hlinear :
        (∑ j, (Real.log (q i) + 1) * (y i j - q i)) =
          (Real.log (q i) + 1) * (x i - p i) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hySum i, hqSum i]
    simp only [G, gap, Finset.sum_sub_distrib, hlinear, ← hc i]
    ring
  have hcancel : (∑ i, c * (x i - p i)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hxSum, hpSum, sub_self, mul_zero]
  have hdiff : objective x y - objective (primary m) (secondary m) = ∑ i, G i := by
    unfold objective
    rw [← Finset.sum_sub_distrib]
    change (∑ i, ((entropyTerm (x i) + ∑ j, entropyTerm (y i j)) -
      (entropyTerm (p i) + ∑ _ : Fin (m i), entropyTerm (q i)))) = _
    simp_rw [hlocal]
    rw [Finset.sum_add_distrib, hcancel, add_zero]
  have hpos (i : I) : 0 ≤ G i :=
    add_nonneg (gap_nonneg (hp i) (hx i))
      (Finset.sum_nonneg (fun j _ => gap_nonneg (hq i) (hy i j)))
  constructor
  · have hh := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hpos i)
    linarith
  constructor
  · intro heq
    have hsum : ∑ i, G i = 0 := by rw [← hdiff, heq, sub_self]
    have hG (i : I) : G i = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos j)).1 hsum i (mem_univ i)
    have hparts (i : I) : gap (p i) (x i) = 0 ∧ (∑ j, gap (q i) (y i j)) = 0 := by
      have he := hG i
      change gap (p i) (x i) + (∑ j, gap (q i) (y i j)) = 0 at he
      have hxg := gap_nonneg (hp i) (hx i)
      have hyg := Finset.sum_nonneg (s := Finset.univ)
        (fun j _ => gap_nonneg (hq i) (hy i j))
      exact ⟨by linarith, by linarith⟩
    refine ⟨funext (fun i => gap_zero (hp i) (hx i) (hparts i).1), ?_⟩
    funext i j
    apply gap_zero (hq i) (hy i j)
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => gap_nonneg (hq i) (hy i j))).1 (hparts i).2 j (mem_univ j)
  · rintro ⟨rfl, rfl⟩
    rfl
