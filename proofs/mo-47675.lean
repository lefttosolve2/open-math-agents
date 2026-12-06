import OMAStatements.S_mo_47675

open Finset Filter Matrix
open scoped Topology BigOperators Matrix

namespace OMA.S_mo_47675

lemma M_pos (m : ℝ) (hm : 0 ≤ m) : 0 < m + L + R := by unfold L R; linarith

lemma G_second (m k i : ℕ) :
    2 * G m k i - G m ((k:ℝ)-1) i - G m ((k:ℝ)+1) i = if i = k then 1 else 0 := by
  have hM := M_pos (m:ℝ) (by positivity)
  unfold G
  rcases lt_trichotomy i k with h | h | h
  · have h1 : (i:ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [if_neg (by omega)]
    rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp; ring
  · subst h
    rw [if_pos rfl]
    rw [min_self, max_self, min_eq_left (by linarith), max_eq_right (by linarith),
      min_eq_right (by linarith), max_eq_left (by linarith)]
    field_simp; ring
  · have h1 : (k:ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [if_neg (by omega)]
    rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    field_simp; ring

lemma part1 : ∀ (m : ℕ) (z : ℕ → ℝ) (left right : ℝ),
      let u := recover m z left right
      (u (-1) - (999/1000 : ℝ)*u 0 = left) ∧ (u m-b*u (m+1) = right) ∧
      ∀ k : ℕ, k ≤ m → 2*u k-u (k-1)-u (k+1) = z k := by
  intro m z left right u
  have hM := M_pos (m:ℝ) (by positivity)
  set z' : ℕ → ℝ := fun i => z i + (if i=0 then left else 0) - (if i=m then right/b else 0) with hz'
  have hu : ∀ x, u x = potential m z' x + (if x = -1 then left else 0) - (if x = m+1 then right/b else 0) := fun x => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hu, hu]
    have : potential m z' (-1) - 999/1000 * potential m z' 0 = 0 := by
      unfold potential
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_eq_zero
      intro i _
      have hi0 : (0:ℝ) ≤ i := by positivity
      unfold G L R
      rw [min_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left hi0, max_eq_right hi0]
      field_simp; ring
    have h1 : ((0:ℝ) = -1) = False := by norm_num
    have h2 : ((-1:ℝ) = m+1) = False := by
      apply propext; constructor
      · intro h; have : (0:ℝ) ≤ m := by positivity
        linarith
      · intro h; exact h.elim
    have h3 : ((0:ℝ) = m+1) = False := by
      apply propext; constructor
      · intro h; have : (0:ℝ) ≤ m := by positivity
        linarith
      · intro h; exact h.elim
    simp only [h1, h2, h3, if_true, if_false]
    linarith
  · rw [hu, hu]
    have : potential m z' m - b * potential m z' (m+1) = 0 := by
      unfold potential
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_eq_zero
      intro i hi
      have hi' : (i:ℝ) ≤ m := by
        have := mem_range.mp hi; exact_mod_cast (by omega : i ≤ m)
      unfold G L R b
      rw [min_eq_right hi', max_eq_left hi', min_eq_right (by linarith), max_eq_left (by linarith)]
      field_simp; ring
    have h1 : ((m:ℝ) = -1) = False := by
      apply propext; constructor
      · intro h; have : (0:ℝ) ≤ m := by positivity
        linarith
      · intro h; exact h.elim
    have h2 : ((m:ℝ) = m+1) = False := by
      apply propext; constructor
      · intro h; linarith
      · intro h; exact h.elim
    have h3 : ((m:ℝ)+1 = -1) = False := by
      apply propext; constructor
      · intro h; have : (0:ℝ) ≤ m := by positivity
        linarith
      · intro h; exact h.elim
    simp only [h1, h2, h3, if_true, if_false]
    have hb : b ≠ 0 := by unfold b; norm_num
    field_simp
    linarith
  · intro k hk
    rw [hu, hu, hu]
    have hpot : 2 * potential m z' k - potential m z' ((k:ℝ)-1) - potential m z' ((k:ℝ)+1) = z' k := by
      unfold potential
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      rw [sum_eq_single k]
      · have := G_second m k k
        rw [if_pos rfl] at this
        linear_combination z' k * this
      · intro i _ hik
        have := G_second m k i
        rw [if_neg hik] at this
        linear_combination z' i * this
      · intro h; exfalso; exact h (mem_range.mpr (by omega))
    have hk0 : (0:ℝ) ≤ k := by positivity
    have hkm : (k:ℝ) ≤ m := by exact_mod_cast hk
    have e1 : ((k:ℝ) = -1) = False := by
      apply propext; constructor
      · intro h; linarith
      · intro h; exact h.elim
    have e2 : ((k:ℝ) = m+1) = False := by
      apply propext; constructor
      · intro h; linarith
      · intro h; exact h.elim
    have e3 : ((k:ℝ) - 1 = m+1) = False := by
      apply propext; constructor
      · intro h; linarith
      · intro h; exact h.elim
    have e4 : ((k:ℝ) + 1 = -1) = False := by
      apply propext; constructor
      · intro h; linarith
      · intro h; exact h.elim
    have e5 : ((k:ℝ) - 1 = -1) ↔ k = 0 := by
      constructor
      · intro h; have : (k:ℝ) = 0 := by linarith
        exact_mod_cast this
      · intro h; subst h; simp
    have e6 : ((k:ℝ) + 1 = m + 1) ↔ k = m := by
      constructor
      · intro h; have : (k:ℝ) = m := by linarith
        exact_mod_cast this
      · intro h; subst h; simp
    simp only [e1, e2, e3, e4, if_false]
    rw [if_congr e5 rfl rfl, if_congr e6 rfl rfl]
    have : z' k = z k + (if k=0 then left else 0) - (if k=m then right/b else 0) := rfl
    linarith

lemma part3 : ∀ (m : ℕ) (u v : ℕ → ℝ), blend m u v (cov m) =
      (∑ i ∈ range (m+1), filtered m u i * filtered m v i) +
        filtered m u 0 * filtered m v 0 + filtered m u m * filtered m v m / b^2 := by
  intro m u v
  have hf : ∀ i, filtered m u i * filtered m v i =
      ∑ k ∈ range (m+1), ∑ l ∈ range (m+1), u k * (v l * (G m k i * G m l i)) := by
    intro i
    unfold filtered
    rw [sum_mul_sum]
    apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro l _
    ring
  have hs : (∑ i ∈ range (m+1), filtered m u i * filtered m v i) =
      ∑ k ∈ range (m+1), ∑ l ∈ range (m+1), u k * (v l * ∑ i ∈ range (m+1), G m k i * G m l i) := by
    simp_rw [hf, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro k _
    rw [sum_comm]
  rw [hs, hf 0, hf m, sum_div]
  simp_rw [sum_div]
  unfold blend cov
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro k _
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro l _
  ring

lemma psum (a c d : ℝ) (N : ℕ) :
    ∑ i ∈ range N, (a*(i:ℝ)^2 + c*i + d) = powerSum a c d N := by
  induction N with
  | zero => simp [powerSum]
  | succ n ih => rw [sum_range_succ, ih]; unfold powerSum; push_cast; ring

lemma psum_Ico (a c d : ℝ) (p q : ℕ) (h : p ≤ q) :
    ∑ i ∈ Ico p q, (a*(i:ℝ)^2 + c*i + d) = powerSum a c d q - powerSum a c d p := by
  rw [sum_Ico_eq_sub _ h, psum, psum]

lemma part2 : ∀ m k l : ℕ, k ≤ l → l ≤ m → cov m k l = fast m k l := by
  intro m k l hkl hlm
  have hM := M_pos (m:ℝ) (by positivity)
  have hk : (k:ℝ) ≤ l := by exact_mod_cast hkl
  have hl : (l:ℝ) ≤ m := by exact_mod_cast hlm
  have hk0 : (0:ℝ) ≤ k := by positivity
  have split : ∑ i ∈ range (m+1), G m k i * G m l i =
      (∑ i ∈ range (k+1), G m k i * G m l i) + (∑ i ∈ Ico (k+1) (l+1), G m k i * G m l i)
        + ∑ i ∈ Ico (l+1) (m+1), G m k i * G m l i := by
    rw [sum_range_add_sum_Ico _ (by omega : k+1 ≤ l+1), sum_range_add_sum_Ico _ (by omega : l+1 ≤ m+1)]
  have h1 : ∑ i ∈ range (k+1), G m k i * G m l i =
      (((m:ℝ)+R)-k)*(((m:ℝ)+R)-l)/((m:ℝ)+L+R)^2 * ∑ i ∈ range (k+1), (1*(i:ℝ)^2 + 2*L*i + L^2) := by
    rw [mul_sum]; apply sum_congr rfl; intro i hi
    have hi' : (i:ℝ) ≤ k := by have := mem_range.mp hi; exact_mod_cast (by omega : i ≤ k)
    unfold G
    rw [min_eq_right hi', max_eq_left hi', min_eq_right (by linarith), max_eq_left (by linarith)]
    field_simp; ring
  have h2 : ∑ i ∈ Ico (k+1) (l+1), G m k i * G m l i =
      (k+L)*(((m:ℝ)+R)-l)/((m:ℝ)+L+R)^2 * ∑ i ∈ Ico (k+1) (l+1), ((-1)*(i:ℝ)^2 + (((m:ℝ)+R)-L)*i + ((m:ℝ)+R)*L) := by
    rw [mul_sum]; apply sum_congr rfl; intro i hi
    have hi1 : (k:ℝ) ≤ i := by have := (mem_Ico.mp hi).1; exact_mod_cast (by omega : k ≤ i)
    have hi2 : (i:ℝ) ≤ l := by have := (mem_Ico.mp hi).2; exact_mod_cast (by omega : i ≤ l)
    unfold G
    rw [min_eq_left hi1, max_eq_right hi1, min_eq_right hi2, max_eq_left hi2]
    field_simp; ring
  have h3 : ∑ i ∈ Ico (l+1) (m+1), G m k i * G m l i =
      (k+L)*(l+L)/((m:ℝ)+L+R)^2 * ∑ i ∈ Ico (l+1) (m+1), (1*(i:ℝ)^2 + (-2*((m:ℝ)+R))*i + ((m:ℝ)+R)^2) := by
    rw [mul_sum]; apply sum_congr rfl; intro i hi
    have hi1 : (l:ℝ) ≤ i := by have := (mem_Ico.mp hi).1; exact_mod_cast (by omega : l ≤ i)
    unfold G
    rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left hi1, max_eq_right hi1]
    field_simp; ring
  have g0 : ∀ x : ℝ, 0 ≤ x → G m x 0 = L*(((m:ℝ)+R)-x)/((m:ℝ)+L+R) := by
    intro x hx; unfold G; rw [min_eq_right hx, max_eq_left hx]; ring
  have gm : ∀ x : ℝ, x ≤ m → G m x m = (x+L)*R/((m:ℝ)+L+R) := by
    intro x hx; unfold G; rw [min_eq_left hx, max_eq_right hx]; ring
  unfold cov
  rw [split, h1, h2, h3, psum, psum_Ico _ _ _ _ _ (by omega), psum_Ico _ _ _ _ _ (by omega),
    g0 k hk0, g0 l (by linarith), gm k (by linarith), gm l hl]
  simp only [fast]
  push_cast
  field_simp

lemma part5 : ∀ (N : ℕ) (y c : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (r j s : ℝ),
      0 < s → (A+r • (1 : Matrix (Fin N) (Fin N) ℝ)).det ≠ 0 →
      filterParameters y (s*r) (s • A) (s • c) (s*j) = filterParameters y r A c j := by
  intro N y c A r j s hs hdet
  have hs' : s ≠ 0 := hs.ne'
  have e1 : s • A + (s*r) • (1 : Matrix (Fin N) (Fin N) ℝ) = s • (A + r • 1) := by
    rw [smul_add, smul_smul]
  have e2 : (s • (A + r • (1 : Matrix (Fin N) (Fin N) ℝ)))⁻¹ = s⁻¹ • (A + r • 1)⁻¹ := by
    have := Matrix.inv_smul' (A := A + r • 1) (k := Units.mk0 s hs') (h := isUnit_iff_ne_zero.mpr hdet)
    rw [Units.smul_def, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] at this
    exact this
  unfold filterParameters
  simp only [e1, e2, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ext
  · simp only; field_simp
  · simp only; field_simp

lemma part6 : ∀ (N : ℕ) (y : Fin N → ℝ) (η j : ℕ → ℝ) (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
      (c : ℕ → Fin N → ℝ) (A₀ : Matrix (Fin N) (Fin N) ℝ) (c₀ : Fin N → ℝ) (j₀ : ℝ),
      Tendsto η atTop (𝓝 0) → Tendsto A atTop (𝓝 A₀) → Tendsto c atTop (𝓝 c₀) →
      Tendsto j atTop (𝓝 j₀) → A₀.det ≠ 0 →
      Tendsto (fun n => filterParameters y (η n) (A n) (c n) (j n)) atTop
        (𝓝 (filterParameters y 0 A₀ c₀ j₀)) := by
  intro N y η j A c A₀ c₀ j₀ hη hA hc hj hdet
  have hM : Tendsto (fun n => A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ)) atTop
      (𝓝 (A₀ + (0:ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ))) := hA.add (hη.smul_const _)
  rw [zero_smul, add_zero] at hM
  have hinv : ContinuousAt (Inv.inv : Matrix (Fin N) (Fin N) ℝ → _) A₀ := by
    apply continuousAt_matrix_inv
    have : (Ring.inverse : ℝ → ℝ) = fun x => x⁻¹ := by
      funext x; exact Ring.inverse_eq_inv x
    rw [this]
    exact continuousAt_inv₀ hdet
  have hP : Tendsto (fun n => (A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) atTop (𝓝 A₀⁻¹) :=
    hinv.tendsto.comp hM
  have hmv : ∀ v : Fin N → ℝ, Tendsto (fun n => (A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ v)
      atTop (𝓝 (A₀⁻¹ *ᵥ v)) := by
    intro v
    exact ((continuous_id.matrix_mulVec continuous_const).tendsto A₀⁻¹).comp hP
  have hdot : ∀ {u : ℕ → Fin N → ℝ} {w : ℕ → Fin N → ℝ} {u₀ w₀ : Fin N → ℝ},
      Tendsto u atTop (𝓝 u₀) → Tendsto w atTop (𝓝 w₀) →
      Tendsto (fun n => u n ⬝ᵥ w n) atTop (𝓝 (u₀ ⬝ᵥ w₀)) := by
    intro u w u₀ w₀ hu hw
    exact ((continuous_fst.dotProduct continuous_snd).tendsto (u₀, w₀)).comp (hu.prodMk_nhds hw)
  have hmc : Tendsto (fun n => (A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ c n) atTop
      (𝓝 (A₀⁻¹ *ᵥ c₀)) := by
    rw [tendsto_pi_nhds]
    intro i
    have hrow : Tendsto (fun n => (A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ i) atTop (𝓝 (A₀⁻¹ i)) :=
      tendsto_pi_nhds.1 hP i
    exact hdot hrow hc
  unfold filterParameters
  simp only [zero_smul, add_zero]
  apply Tendsto.prodMk_nhds
  · exact hdot hc (hmv y)
  · apply Tendsto.div_const
    apply Tendsto.mul
    · exact hdot tendsto_const_nhds (hmv y)
    · exact hj.sub (hdot hc hmc)

lemma lim_aux (f : ℕ → ℝ) (P : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hP : Continuous P)
    (h : ∀ n : ℕ, 1 ≤ n → f n = P (1/(n:ℝ)) / (c*(2001*(1/(n:ℝ))+2)^2)) :
    Tendsto f atTop (𝓝 (P 0 / (c*(2001*0+2)^2))) := by
  have hg : ContinuousAt (fun x : ℝ => P x / (c*(2001*x+2)^2)) 0 := by
    apply ContinuousAt.div (hP.continuousAt) (by fun_prop)
    norm_num; exact hc.ne'
  have := hg.tendsto.comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply this.congr'
  rw [EventuallyEq, eventually_atTop]
  exact ⟨1, fun n hn => (h n hn).symm⟩

noncomputable def qa (n : ℕ) : ℝ := (cov (2*n) 0 0 + 1)/(2*(n:ℝ))

lemma qa_lim : Tendsto qa atTop
    (𝓝 ((fun x : ℝ => 9012018012003*x^3 + 6030025024012*x^2 + 12030000012*x + 8000000) 0 / (6*(2001*0+2)^2))) := by
  apply lim_aux _ (fun x : ℝ => 9012018012003*x^3 + 6030025024012*x^2 + 12030000012*x + 8000000) 6 (by norm_num) (by fun_prop)
  intro n hn
  have hn' : (n:ℝ) ≠ 0 := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have h2 : (2*(n:ℝ)+2001) ≠ 0 := by positivity
  unfold qa
  rw [part2 _ _ _ (by omega) (by omega)]
  simp only [fast, powerSum, L, R, b]
  push_cast
  field_simp
  ring

noncomputable def qb (n : ℕ) : ℝ := cov (2*n) 0 (2*n)/(2*(n:ℝ))

lemma qb_lim : Tendsto qb atTop
    (𝓝 ((fun x : ℝ => 4506003000000*x^3 + 3015010001000*x^2 + 6009003000*x + 2002000) 0 / (3*(2001*0+2)^2))) := by
  apply lim_aux _ (fun x : ℝ => 4506003000000*x^3 + 3015010001000*x^2 + 6009003000*x + 2002000) 3 (by norm_num) (by fun_prop)
  intro n hn
  have hn' : (n:ℝ) ≠ 0 := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have h2 : (2*(n:ℝ)+2001) ≠ 0 := by positivity
  unfold qb
  rw [part2 _ _ _ (by omega) (by omega)]
  simp only [fast, powerSum, L, R, b]
  push_cast
  field_simp
  ring

noncomputable def qd (n : ℕ) : ℝ := (cov (2*n) (2*n) (2*n) + 1)/(2*(n:ℝ))

lemma qd_lim : Tendsto qd atTop
    (𝓝 ((fun x : ℝ => 9012018012003*x^3 + 6030019032013*x^2 + 12042024018*x + 8016008) 0 / (6*(2001*0+2)^2))) := by
  apply lim_aux _ (fun x : ℝ => 9012018012003*x^3 + 6030019032013*x^2 + 12042024018*x + 8016008) 6 (by norm_num) (by fun_prop)
  intro n hn
  have hn' : (n:ℝ) ≠ 0 := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have h2 : (2*(n:ℝ)+2001) ≠ 0 := by positivity
  unfold qd
  rw [part2 _ _ _ (by omega) (by omega)]
  simp only [fast, powerSum, L, R, b]
  push_cast
  field_simp
  ring

noncomputable def qa0 (n : ℕ) : ℝ := cov (2*n) 0 0/(2*(n:ℝ))

lemma qa0_lim : Tendsto qa0 atTop
    (𝓝 ((fun x : ℝ => 4506003000000*x^3 + 3015012500000*x^2 + 6015000000*x + 4000000) 0 / (3*(2001*0+2)^2))) := by
  apply lim_aux _ (fun x : ℝ => 4506003000000*x^3 + 3015012500000*x^2 + 6015000000*x + 4000000) 3 (by norm_num) (by fun_prop)
  intro n hn
  have hn' : (n:ℝ) ≠ 0 := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have h2 : (2*(n:ℝ)+2001) ≠ 0 := by positivity
  unfold qa0
  rw [part2 _ _ _ (by omega) (by omega)]
  simp only [fast, powerSum, L, R, b]
  push_cast
  field_simp
  ring

noncomputable def qe (n : ℕ) : ℝ := cov (2*n) 0 n/(2*(n:ℝ))^2

lemma qe_lim : Tendsto qe atTop
    (𝓝 ((fun x : ℝ => 2253001500000*x^4 + 1507505625250*x^3 + 3757126125*x^2 + 3001625*x + 750) 0 / (3*(2001*0+2)^2))) := by
  apply lim_aux _ (fun x : ℝ => 2253001500000*x^4 + 1507505625250*x^3 + 3757126125*x^2 + 3001625*x + 750) 3 (by norm_num) (by fun_prop)
  intro n hn
  have hn' : (n:ℝ) ≠ 0 := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have h2 : (2*(n:ℝ)+2001) ≠ 0 := by positivity
  unfold qe
  rw [part2 _ _ _ (by omega) (by omega)]
  simp only [fast, powerSum, L, R, b]
  push_cast
  field_simp
  ring

noncomputable def qf (n : ℕ) : ℝ := cov (2*n) n (2*n)/(2*(n:ℝ))^2

lemma qf_lim : Tendsto qf atTop
    (𝓝 ((fun x : ℝ => 18024012000000*x^4 + 12060039010001*x^3 + 30069033006*x^2 + 24035011*x + 6006) 0 / (24*(2001*0+2)^2))) := by
  apply lim_aux _ (fun x : ℝ => 18024012000000*x^4 + 12060039010001*x^3 + 30069033006*x^2 + 24035011*x + 6006) 24 (by norm_num) (by fun_prop)
  intro n hn
  have hn' : (n:ℝ) ≠ 0 := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have h2 : (2*(n:ℝ)+2001) ≠ 0 := by positivity
  unfold qf
  rw [part2 _ _ _ (by omega) (by omega)]
  simp only [fast, powerSum, L, R, b]
  push_cast
  field_simp
  ring

noncomputable def qj (n : ℕ) : ℝ := cov (2*n) n n/(2*(n:ℝ))^3

lemma qj_lim : Tendsto qj atTop
    (𝓝 ((fun x : ℝ => 18024012000000*x^5 + 12060044008001*x^4 + 36072028005*x^3 + 40040010*x^2 + 20010*x + 4) 0 / (48*(2001*0+2)^2))) := by
  apply lim_aux _ (fun x : ℝ => 18024012000000*x^5 + 12060044008001*x^4 + 36072028005*x^3 + 40040010*x^2 + 20010*x + 4) 48 (by norm_num) (by fun_prop)
  intro n hn
  have hn' : (n:ℝ) ≠ 0 := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have h2 : (2*(n:ℝ)+2001) ≠ 0 := by positivity
  unfold qj
  rw [part2 _ _ _ (by omega) (by omega)]
  simp only [fast, powerSum, L, R, b]
  push_cast
  field_simp
  ring

lemma PL_hom0 (a b d e f t : ℝ) (ht : t ≠ 0) :
    pointLocation a b d e f = pointLocation (a/t) (b/t) (d/t) (e/t) (f/t) := by
  have hD' : a/t*(d/t) - (b/t)^2 = (a*d-b^2)/t^2 := by field_simp
  by_cases hD : a*d - b^2 = 0
  · unfold pointLocation; rw [hD', hD]; simp
  · have : a/t*(d/t) - (b/t)^2 ≠ 0 := by rw [hD']; exact div_ne_zero hD (pow_ne_zero 2 ht)
    unfold pointLocation; field_simp

lemma PSS_hom0 (a b d e f j t : ℝ) (ht : t ≠ 0) :
    pointScaleSq a b d e f j = pointScaleSq (a/t) (b/t) (d/t) (e/t) (f/t) (j/t) := by
  have hD' : a/t*(d/t) - (b/t)^2 = (a*d-b^2)/t^2 := by field_simp
  by_cases hD : a*d - b^2 = 0
  · unfold pointScaleSq; rw [hD', hD]; simp
  · have : a/t*(d/t) - (b/t)^2 ≠ 0 := by rw [hD']; exact div_ne_zero hD (pow_ne_zero 2 ht)
    unfold pointScaleSq; field_simp

lemma PL_hom1 (a b d e f t : ℝ) (ht : t ≠ 0) :
    pointLocation a b d e f / t = pointLocation (a/t) (b/t) (d/t) (e/t^2) (f/t^2) := by
  have hD' : a/t*(d/t) - (b/t)^2 = (a*d-b^2)/t^2 := by field_simp
  by_cases hD : a*d - b^2 = 0
  · unfold pointLocation; rw [hD', hD]; simp
  · have : a/t*(d/t) - (b/t)^2 ≠ 0 := by rw [hD']; exact div_ne_zero hD (pow_ne_zero 2 ht)
    unfold pointLocation; field_simp

lemma PSS_hom2 (a b d e f j t : ℝ) (ht : t ≠ 0) :
    pointScaleSq a b d e f j / t^2 = pointScaleSq (a/t) (b/t) (d/t) (e/t^2) (f/t^2) (j/t^3) := by
  have hD' : a/t*(d/t) - (b/t)^2 = (a*d-b^2)/t^2 := by field_simp
  by_cases hD : a*d - b^2 = 0
  · unfold pointScaleSq; rw [hD', hD]; simp
  · have : a/t*(d/t) - (b/t)^2 ≠ 0 := by rw [hD']; exact div_ne_zero hD (pow_ne_zero 2 ht)
    unfold pointScaleSq; field_simp

lemma PL_tendsto {a b d e f : ℕ → ℝ} {α β δ ε φ : ℝ} (ha : Tendsto a atTop (𝓝 α))
    (hb : Tendsto b atTop (𝓝 β)) (hd : Tendsto d atTop (𝓝 δ)) (he : Tendsto e atTop (𝓝 ε))
    (hf : Tendsto f atTop (𝓝 φ)) (hD : α*δ - β^2 ≠ 0) :
    Tendsto (fun n => pointLocation (a n) (b n) (d n) (e n) (f n)) atTop
      (𝓝 (pointLocation α β δ ε φ)) := by
  unfold pointLocation
  exact (((hd.sub hb).mul he).add ((ha.sub hb).mul hf)).div ((ha.mul hd).sub (hb.pow 2)) hD

lemma PSS_tendsto {a b d e f j : ℕ → ℝ} {α β δ ε φ ι : ℝ} (ha : Tendsto a atTop (𝓝 α))
    (hb : Tendsto b atTop (𝓝 β)) (hd : Tendsto d atTop (𝓝 δ)) (he : Tendsto e atTop (𝓝 ε))
    (hf : Tendsto f atTop (𝓝 φ)) (hj : Tendsto j atTop (𝓝 ι)) (hD : α*δ - β^2 ≠ 0) :
    Tendsto (fun n => pointScaleSq (a n) (b n) (d n) (e n) (f n) (j n)) atTop
      (𝓝 (pointScaleSq α β δ ε φ ι)) := by
  unfold pointScaleSq
  have hD' := (ha.mul hd).sub (hb.pow 2)
  exact (((ha.add hd).sub (hb.const_mul 2)).div hD' hD).mul
    (hj.sub ((((hd.mul (he.pow 2)).sub (((hb.const_mul 2).mul he).mul hf)).add (ha.mul (hf.pow 2))).div hD' hD))

lemma part4 : Tendsto (fun n : ℕ => (parameters (2*n) 0).1) atTop (𝓝 1) ∧
     Tendsto (fun n : ℕ => (parameters (2*n) 0).2) atTop (𝓝 0) ∧
     Tendsto (fun n : ℕ => (parameters (2*n) n).1 / (2*n:ℝ)) atTop (𝓝 ((1/L+1/R)/8)) ∧
     Tendsto (fun n : ℕ => (parameters (2*n) n).2 / (2*n:ℝ)^2) atTop (𝓝 ((1/L^2-1/(L*R)+1/R^2)/48)) := by
  have ha := qa_lim; have hb := qb_lim; have hd := qd_lim; have ha0 := qa0_lim
  have he := qe_lim; have hf := qf_lim; have hj := qj_lim
  norm_num at ha hb hd ha0 he hf hj
  have hD : (1000000/3:ℝ) * (1002001/3) - (500500/3)^2 ≠ 0 := by norm_num
  have ev : ∀ᶠ n : ℕ in atTop, (2*(n:ℝ)) ≠ 0 := by
    rw [eventually_atTop]; refine ⟨1, fun n hn => ?_⟩
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := PL_tendsto ha hb hd ha0 hb hD
    rw [show pointLocation (1000000/3:ℝ) (500500/3) (1002001/3) (1000000/3) (500500/3) = 1 by
      norm_num [pointLocation]] at this
    apply this.congr'
    filter_upwards [ev] with n hn
    simp only [parameters]
    exact (PL_hom0 _ _ _ _ _ _ hn).symm
  · have := PSS_tendsto ha hb hd ha0 hb ha0 hD
    rw [show pointScaleSq (1000000/3:ℝ) (500500/3) (1002001/3) (1000000/3) (500500/3) (1000000/3) = 0 by
      norm_num [pointScaleSq]] at this
    apply this.congr'
    filter_upwards [ev] with n hn
    simp only [parameters]
    exact (PSS_hom0 _ _ _ _ _ _ _ hn).symm
  · have := PL_tendsto ha hb hd he hf hD
    rw [show pointLocation (1000000/3:ℝ) (500500/3) (1002001/3) (125/2) (1001/16) = (1/L+1/R)/8 by
      norm_num [pointLocation, L, R]] at this
    apply this.congr'
    filter_upwards [ev] with n hn
    simp only [parameters]
    exact (PL_hom1 _ _ _ _ _ _ hn).symm
  · have := PSS_tendsto ha hb hd he hf hj hD
    rw [show pointScaleSq (1000000/3:ℝ) (500500/3) (1002001/3) (125/2) (1001/16) (1/48) =
      (1/L^2-1/(L*R)+1/R^2)/48 by norm_num [pointScaleSq, L, R]] at this
    apply this.congr'
    filter_upwards [ev] with n hn
    simp only [parameters]
    exact (PSS_hom2 _ _ _ _ _ _ _ hn).symm

end OMA.S_mo_47675

theorem OMA.solution : type_of% @OMA.S_mo_47675.main :=
  ⟨OMA.S_mo_47675.part1, OMA.S_mo_47675.part2, OMA.S_mo_47675.part3, OMA.S_mo_47675.part4,
    OMA.S_mo_47675.part5, OMA.S_mo_47675.part6⟩
