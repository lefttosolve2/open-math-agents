import OMAStatements.S_arxiv_2302_12644
import Mathlib

open OMA.S_arxiv_2302_12644

private def dat (t : ℝ) : Fin 5 → ℝ := ![1-t,0,t,0,0]

private def sig (a b c : ℝ) : Fin 5 → ℝ := ![a,b,c,0,0]

private noncomputable def score (t a q : ℝ) := (1-t)*Real.log (a^2) + t*Real.log q

private noncomputable def constantD (t : ℝ) := (1-t)*Real.log (1-t)+t*Real.log t-1

private noncomputable def leftS (t : ℝ) := score t (1-t) (t^2)

private noncomputable def rightS (t : ℝ) := score t (1-t/2) (2*(1-t/2)*(t/2))

private lemma joinScores : ∃ t : ℝ, 0<t ∧ t<1 ∧ leftS t = rightS t := by
  let f := fun t => leftS t - rightS t
  have cont : ContinuousOn f (Set.Icc (1/2) (9/10)) := by
    intro t ht
    have h := ht.1
    have k := ht.2
    dsimp [f,leftS,rightS,score]
    fun_prop (disch := first | positivity | nlinarith)
  have cmp (k : ℕ) (t : ℝ) (ht : 0<t) (hu : t<1) (hk : ((k:ℝ)+1)*t=k) :
      ((k:ℝ)+1)*f t = Real.log ((1-t)^2 * (t^2)^k) - Real.log ((1-t/2)^2 * (2*(1-t/2)*(t/2))^k) := by
    have ha : 0 < 1-t := by linarith
    have hb : 0 < 1-t/2 := by linarith
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    dsimp [f,leftS,rightS,score]
    simp only [Real.log_pow]
    push_cast
    linear_combination (Real.log t * 2 - Real.log (1-t) * 2 + Real.log (1-t/2)*2 - Real.log (2*(1-t/2)*(t/2))) * hk
  have lo := cmp 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hi := cmp 9 (9/10) (by norm_num) (by norm_num) (by norm_num)
  have hlo : f (1/2) ≤ 0 := by
    have H : Real.log ((1-1/2:ℝ)^2 * ((1/2)^2)^1) ≤ Real.log ((1-1/2/2)^2 * (2*(1-1/2/2)*(1/2/2))^1) := Real.log_le_log (by norm_num) (by norm_num)
    norm_num only [Nat.cast_one] at lo
    linarith
  have hhi : 0 ≤ f (9/10) := by
    have H : Real.log ((1-9/10/2:ℝ)^2 * (2*(1-9/10/2)*(9/10/2))^9) ≤ Real.log ((1-9/10)^2 * ((9/10)^2)^9) := Real.log_le_log (by norm_num) (by norm_num)
    norm_num only [Nat.cast_ofNat] at hi
    linarith
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (1/2:ℝ) ≤ 9/10) cont ⟨hlo,hhi⟩
  exact ⟨t, by linarith [ht.1], by linarith [ht.2], sub_eq_zero.mp he⟩

private lemma tangent (a u : ℝ) (ha : 0<a) (hu : 0<u) : u*(Real.log a - Real.log u) ≤ a-u := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hu)
  rw [Real.log_div ha.ne' hu.ne'] at h
  calc
    _ ≤ u*(a/u-1) := mul_le_mul_of_nonneg_left h hu.le
    _ = _ := by field_simp

private lemma bound (t a b c : ℝ) (ht : 0<t) (hu : t<1) (ha : 0<a) (hb : 0≤b) (hc : 0≤c) (hq : 0<b^2+2*a*c) (he : leftS t = rightS t) :
    score t a (b^2+2*a*c) - leftS t ≤ (a+b+c)^2-1 := by
  have h1 : 0<1-t := by linarith
  have h2 : 0<1-t/2 := by linarith
  have hs : 0<b+c := by
    by_contra h
    have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    rw [hb0, hc0] at hq
    nlinarith
  have lin : 2*(a+b+c-1) ≤ (a+b+c)^2-1 := by nlinarith [sq_nonneg (a+b+c-1)]
  apply le_trans _ lin
  by_cases h : 2*a ≤ b+c
  · have hm : b^2+2*a*c ≤ (b+c)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) hc, mul_nonneg hb hc]
    have H := mul_le_mul_of_nonneg_left (Real.log_le_log hq hm) ht.le
    dsimp [score,leftS] at *
    simp only [Real.log_pow, Nat.cast_ofNat] at *
    nlinarith [tangent a (1-t) ha h1, tangent (b+c) t hs ht]
  · have hm : b^2+2*a*c ≤ 2*a*(b+c) := by nlinarith [mul_nonneg (show 0≤2*a-b by linarith) hb]
    have H := mul_le_mul_of_nonneg_left (Real.log_le_log hq hm) ht.le
    rw [he]
    dsimp [rightS,score]
    simp only [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by positivity : (2:ℝ)*a ≠ 0) hs.ne', Real.log_mul (by norm_num : (2:ℝ) ≠ 0) ha.ne', Real.log_mul (by positivity : (2:ℝ)*(1-t/2) ≠ 0) (by positivity : t/2 ≠ 0), Real.log_mul (by norm_num : (2:ℝ) ≠ 0) h2.ne'] at *
    nlinarith [tangent a (1-t/2) ha h2, tangent (b+c) (t/2) hs (by positivity)]

private lemma conv (x : Fin 5 → ℝ) : @autoconvolution 4 x = ![(x 0)^2,2*x 0*x 1,(x 1)^2+2*x 0*x 2,2*x 0*x 3+2*x 1*x 2,2*x 0*x 4+2*x 1*x 3+(x 2)^2] := by
  funext i
  fin_cases i <;> simp [autoconvolution, Fin.sum_univ_succ, Fin.sub_def] <;> ring

private lemma obj (t : ℝ) (x : Fin 5 → ℝ) (ht : 0<t) (hu : t<1) (ha : 0<x 0) (hq : 0<(x 1)^2+2*x 0*x 2) :
    @divergence 4 (dat t) x = constantD t - score t (x 0) ((x 1)^2+2*x 0*x 2) + (x 0+x 1+x 2)^2 + 2*(x 0*x 3+x 0*x 4+x 1*x 3) := by
  simp [divergence,conv,Fin.sum_univ_succ,dat,constantD,score,Real.log_div (by linarith : 1-t ≠ 0) (by positivity : (x 0)^2 ≠ 0), Real.log_div ht.ne' hq.ne']
  <;> ring

private lemma optimal (t a b c : ℝ) (ht : 0<t) (hu : t<1) (he : leftS t = rightS t) (ha : 0<a) (hb : 0≤b) (hc : 0≤c) (hq : 0<b^2+2*a*c) (hs : a+b+c=1) (hv : score t a (b^2+2*a*c) = leftS t) : sig a b c ∈ @minimizers 4 (dat t) := by
  constructor
  · constructor
    · intro i; fin_cases i <;> simp [sig] <;> positivity
    · intro i hi
      fin_cases i <;> simp [dat] at hi <;> simp [conv, sig] <;> first | exact hq | positivity | nlinarith
  · intro x hx
    obtain ⟨hn,hp⟩ := hx
    have h0 := hp 0 (by simp [dat]; linarith)
    have hq' := hp 2 (by simpa [dat] using ht)
    simp [conv] at h0 hq'
    have ha' : 0<x 0 := by nlinarith [hn 0]
    rw [obj t x ht hu ha' hq',obj t (sig a b c) ht hu (by simpa [sig] using ha) (by simpa [sig] using hq)]
    simp [sig,hs,hv]
    have H := bound t (x 0) (x 1) (x 2) ht hu ha' (hn 1) (hn 2) hq' he
    nlinarith [mul_nonneg (hn 0) (hn 3),mul_nonneg (hn 0) (hn 4),mul_nonneg (hn 1) (hn 3)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_12644.main) := by
  intro H
  obtain ⟨t,ht,hu,he⟩ := joinScores
  have h1 : 0<1-t := by linarith
  have h2 : 0<1-t/2 := by linarith
  have A := optimal t (1-t) t 0 ht hu he h1 ht.le le_rfl (by positivity) (by ring) (by simp [leftS])
  have B := optimal t (1-t/2) 0 (t/2) ht hu he h2 le_rfl (by positivity) (by positivity) (by ring) (by simpa [rightS] using he.symm)
  have eq := H 4 (dat t) (by intro i; fin_cases i <;> simp [dat] <;> linarith) (by simpa [dat] using h1) A B
  have := congrFun eq 1
  simp [sig] at this
  linarith
