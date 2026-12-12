import OMAStatements.S_mo_397823

open OMA.S_mo_397823
open Finset

namespace OMA.P_mo_397823

noncomputable def f {ι : Type*} [Fintype ι] (e d : ι → ℝ) (b : ℝ) :=
  ∑ i, d i * Real.exp (e i + b * d i)

lemma pos_exists {ι : Type*} [Fintype ι] (e d : ι → ℝ) (j : ι) (hj : 0 < d j) :
    ∃ b, 0 < f e d b := by
  classical
  let B := |f e d 0| + 1
  let C := d j * Real.exp (e j)
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let b := (B / C) / d j
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbd : b * d j = B / C := div_mul_cancel₀ _ hj.ne'
  let g := fun i => d i * Real.exp (e i + b * d i) -
    d i * Real.exp (e i + 0 * d i)
  have hg : ∀ i ∈ univ, 0 ≤ g i := by
    intro i _
    dsimp [g]
    apply sub_nonneg.mpr
    rcases le_total 0 (d i) with h | h
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) h
    · exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (by nlinarith)) h
  have hgj : B ≤ g j := by
    dsimp [g]
    rw [Real.exp_add, hbd, zero_mul, add_zero]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (B / C)) hC.le
    have hcancel : C * (B / C) = B := by field_simp
    rw [mul_add, mul_one, hcancel] at h
    dsimp [C] at h
    linarith only [h]
  have hs := single_le_sum hg (mem_univ j)
  have he : ∑ i, g i = f e d b - f e d 0 := by
    simp [g, f, sum_sub_distrib]
  rw [he] at hs
  refine ⟨b, ?_⟩
  dsimp [B] at hgj
  linarith [neg_abs_le (f e d 0)]

lemma root_exists {ι : Type*} [Fintype ι] (e d : ι → ℝ) (j k : ι)
    (hj : 0 < d j) (hk : d k < 0) : ∃ b, f e d b = 0 := by
  obtain ⟨p, hp⟩ := pos_exists e d j hj
  obtain ⟨n, hn⟩ := pos_exists e (fun i => -d i) k (by simpa using hk)
  have he : f e (fun i => -d i) n = -f e d (-n) := by
    unfold f
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simp [mul_neg, neg_mul]
  rw [he] at hn
  have hc : Continuous (f e d) := by unfold f; fun_prop
  exact intermediate_value_univ (-n) p hc ⟨by linarith, hp.le⟩

lemma entropy (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p ∧
      (p ≠ q → p * (Real.log q - Real.log p) < q - p) := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simp [hq.le, hq]
  have hr : 0 < q / p := div_pos hq h
  have hlog := Real.log_div hq.ne' h.ne'
  have hcancel : p * (q / p - 1) = q - p := by field_simp
  constructor
  · have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) hp
    rwa [hlog, hcancel] at hh
  · intro hne
    have hrne : q / p ≠ 1 := by
      intro he
      apply hne
      have := (div_eq_iff h.ne').mp he
      linarith
    have hh := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hr hrne) h
    rwa [hlog, hcancel] at hh

end OMA.P_mo_397823

open OMA.P_mo_397823

theorem OMA.solution : type_of% @OMA.S_mo_397823.main := by
  classical
  intro N hN e x hx hy
  let t : Fin (2*N+1) → ℝ := fun i => ((i : ℝ) - N) / N
  let d := fun i => t i - x
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have ht0 : t 0 = -1 := by
    dsimp [t]; simp [hn.ne']
  have ht1 : t (Fin.last (2*N)) = 1 := by
    dsimp [t]; simp only [Fin.val_last, Nat.cast_mul, Nat.cast_ofNat]
    apply (div_eq_iff hn.ne').2
    ring
  obtain ⟨b, hb⟩ := root_exists e d (Fin.last (2*N)) 0
    (by dsimp [d]; rw [ht1]; linarith) (by dsimp [d]; rw [ht0]; linarith)
  let w := fun i => Real.exp (e i + b * d i)
  let Z := ∑ i, w i
  have hZ : 0 < Z := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  let q := fun i => w i / Z
  have hq : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) hZ
  have hmass : ∑ i, q i = 1 := by simp [q, ← sum_div, Z, hZ.ne']
  have hd : ∑ i, d i * q i = 0 := by
    simp only [q, ← mul_div_assoc, ← sum_div]
    change f e d b / Z = 0
    rw [hb, zero_div]
  have hmean : ∑ i, t i * q i = x := by
    simp only [d, sub_mul, sum_sub_distrib, ← mul_sum, hmass, mul_one] at hd
    linarith
  let a := -b*x - Real.log Z
  have hlog : ∀ i, Real.log (q i) = e i + a + b*t i := by
    intro i
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    dsimp [a, d]
    ring
  refine ⟨q, ⟨fun i => (hq i).le, hmass, hmean⟩, ?_, a, b, ?_⟩
  · intro p ⟨hp, hm, hmp⟩
    have calc_sum (r : Fin (2*N+1) → ℝ) (hr : ∑ i, r i = 1)
        (ht : ∑ i, t i * r i = x) :
        ∑ i, ((-a-b*t i)*r i + q i - r i) = -a-b*x := by
      simp only [sub_mul, mul_assoc, sum_sub_distrib, sum_add_distrib, ← mul_sum, hr, ht, hmass]
      ring
    have hobj : obj e q = -a-b*x := by
      unfold obj
      rw [← calc_sum q hmass hmean]
      apply sum_congr rfl
      intro i _
      rw [hlog]
      ring
    have hl : ∀ i ∈ univ, (e i - Real.log (p i))*p i ≤
        (-a-b*t i)*p i + q i - p i := by
      intro i _
      have hh := (entropy (p i) (q i) (hp i) (hq i)).1
      rw [hlog] at hh
      linarith only [hh]
    have hle := sum_le_sum hl
    rw [calc_sum p hm hmp, ← hobj] at hle
    refine ⟨hle, ?_⟩
    intro he
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, p j ≠ q j := by simpa [funext_iff] using hne
    have hs := (entropy (p j) (q j) (hp j) (hq j)).2 hj
    rw [hlog] at hs
    have hlt := sum_lt_sum hl ⟨j, mem_univ _, by linarith only [hs]⟩
    rw [calc_sum p hm hmp, ← hobj] at hlt
    exact (ne_of_lt hlt) he
  · intro i
    rw [← hlog, Real.exp_log (hq i)]
