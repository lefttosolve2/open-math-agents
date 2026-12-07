import OMAStatements.S_arxiv_2001_06439
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic

open scoped BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace LamkinTkocz

noncomputable def weight (x y : ℝ) : ℝ := if x + y = 0 then 1 / 2 else y / (x + y)
lemma weight_nn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ weight x y := by unfold weight; split; norm_num; exact div_nonneg hy (add_nonneg hx hy)
lemma weight_comm (x y : ℝ) : weight x y + weight y x = 1 := by
  by_cases h : x + y = 0; · simp [weight, h, show y + x = 0 by linarith]; norm_num
  · rw [weight, weight, add_comm y x, if_neg h, if_neg h, ← add_div, add_comm y x, div_self h]

lemma mean_regular {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (x : ι → ℝ) (y : κ → ℝ) (n : ℕ)
    (hs : s.card = n) (ht : t.card = n) (hn : 2 ≤ n) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) {p : ℝ} (hp : 1 ≤ p) :
    let A := ∑ i ∈ s, x i; let B := ∑ j ∈ t, y j; let d := (n : ℝ) ^ 2 - 1; let c := ((n : ℝ) ^ 2)⁻¹
    (A * B / (n : ℝ) ^ 2) ^ p ≤ ∑ ij ∈ s ×ˢ t, c *
      (weight (x ij.1) (y ij.2) * (((A - x ij.1) * (B + x ij.1)) / d) ^ p +
       weight (y ij.2) (x ij.1) * (((B - y ij.2) * (A + y ij.2)) / d) ^ p) := by
  dsimp; set A := ∑ i ∈ s, x i with hA; set B := ∑ j ∈ t, y j with hB; set k := (n : ℝ) ^ 2 with hk
  have hk' : 1 < k := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hk]; nlinarith
  have hcard : ((s ×ˢ t).card : ℝ) = k := by rw [card_product, hs, ht, Nat.cast_mul, hk, pow_two]
  have hprod : ∑ ij ∈ s ×ˢ t, x ij.1 * y ij.2 = A * B := by rw [sum_product, hA, hB, sum_mul]; simp only [mul_sum]
  have hconst : ∑ _ij ∈ s ×ˢ t, k⁻¹ = 1 := by rw [sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ (by linarith)]
  have hcenter : ∑ ij ∈ s ×ˢ t, k⁻¹ * ((A * B - x ij.1 * y ij.2) / (k - 1)) = A * B / k := by
    calc _ = (k⁻¹ * ∑ ij ∈ s ×ˢ t, (A * B - x ij.1 * y ij.2)) / (k - 1) := by conv_rhs => rw [mul_div_assoc, sum_div, mul_sum]
      _ = _ := by
          rw [sum_sub_distrib, hprod, sum_const, nsmul_eq_mul, hcard,
            show k * (A * B) - A * B = (k - 1) * (A * B) by ring, mul_left_comm, mul_div_cancel_left₀ _ (sub_ne_zero.2 hk'.ne'), div_eq_mul_inv, mul_comm]
  have hnn ij (hij : ij ∈ s ×ˢ t) : (A * B - x ij.1 * y ij.2) / (k - 1) ∈ Set.Ici (0 : ℝ) := by
    obtain ⟨hi, hj⟩ := mem_product.1 hij
    have hxa := single_le_sum (fun i _ => hx i) hi; have hyb := single_le_sum (fun j _ => hy j) hj
    exact div_nonneg (sub_nonneg.2 (mul_le_mul hxa hyb (hy _) ((hx _).trans hxa))) (by linarith)
  have hjensen : (A * B / k) ^ p ≤ ∑ ij ∈ s ×ˢ t, k⁻¹ * ((A * B - x ij.1 * y ij.2) / (k - 1)) ^ p := by
    simpa only [smul_eq_mul, hcenter] using (convexOn_rpow hp).map_sum_le (fun _ _ => inv_nonneg.2 (by linarith)) hconst hnn
  refine hjensen.trans (sum_le_sum fun ij hij => mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith)))
  obtain ⟨hi, hj⟩ := mem_product.1 hij
  have hxA := single_le_sum (fun i _ => hx i) hi; have hyB := single_le_sum (fun j _ => hy j) hj
  have h1 : 0 ≤ (A - x ij.1) * (B + x ij.1) / (k - 1) := div_nonneg (mul_nonneg (sub_nonneg.2 hxA) (add_nonneg ((hy _).trans hyB) (hx _))) (by linarith)
  have h2 : 0 ≤ (B - y ij.2) * (A + y ij.2) / (k - 1) := div_nonneg (mul_nonneg (sub_nonneg.2 hyB) (add_nonneg ((hx _).trans hxA) (hy _))) (by linarith)
  have he : weight (x ij.1) (y ij.2) * ((A - x ij.1) * (B + x ij.1) / (k - 1)) + weight (y ij.2) (x ij.1) * ((B - y ij.2) * (A + y ij.2) / (k - 1)) = (A * B - x ij.1 * y ij.2) / (k - 1) := by
    have hwe : weight (x ij.1) (y ij.2) * ((A - x ij.1) * (B + x ij.1)) + weight (y ij.2) (x ij.1) * ((B - y ij.2) * (A + y ij.2)) = A * B - x ij.1 * y ij.2 := by
      by_cases h : x ij.1 + y ij.2 = 0
      · have hx0 : x ij.1 = 0 := by linarith [hx ij.1, hy ij.2]
        have hy0 : y ij.2 = 0 := by linarith [hx ij.1, hy ij.2]
        simp [weight, hx0, hy0]; ring
      · rw [weight, weight, add_comm (y ij.2), if_neg h, if_neg h]; field_simp; ring
    rw [← hwe]; ring
  simpa only [smul_eq_mul, he] using (convexOn_rpow hp).2 h1 h2 (weight_nn (hx ij.1) (hy ij.2)) (weight_nn (hy ij.2) (hx ij.1)) (weight_comm (x ij.1) (y ij.2))

noncomputable def moment {ι : Type*} (p : ℝ) (s : Finset ι) (x : ι → ℝ) : ℝ≥0∞ := ENNReal.ofReal (((∑ i ∈ s, x i) / s.card) ^ p)
noncomputable def moved {ι : Type*} (p d : ℝ) (s t : Finset ι) (i : ι) (z : ι → ℝ) : ℝ := (((∑ k ∈ s, z k) - z i) * ((∑ k ∈ t, z k) + z i) / d) ^ p

lemma avg_prod {ι : Type*} {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (p : ℝ) (s t : Finset ι) :
    ENNReal.ofReal (((∑ k ∈ s, z k) * (∑ k ∈ t, z k) / ((s.card : ℝ) * t.card)) ^ p) = moment p s z * moment p t z := by
  have hs : 0 ≤ (∑ k ∈ s, z k) / s.card := div_nonneg (sum_nonneg fun k _ => hz k) (by positivity)
  have ht : 0 ≤ (∑ k ∈ t, z k) / t.card := div_nonneg (sum_nonneg fun k _ => hz k) (by positivity)
  unfold moment; rw [← div_mul_div_comm, Real.mul_rpow hs ht, ENNReal.ofReal_mul (Real.rpow_nonneg hs p)]

lemma logConvex {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (hl : ∀ i, μ.map (X i) = μ.map (X 0))
    (hx : ∀ i ω, 0 ≤ X i ω) {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) :
    (∫⁻ ω, moment p (range n) (fun i => X i ω) ∂μ) ^ 2 ≤
      (∫⁻ ω, moment p (range (n - 1)) (fun i => X i ω) ∂μ) * (∫⁻ ω, moment p (range (n + 1)) (fun i => X i ω) ∂μ) := by
  have hp₀ : 0 ≤ p := by linarith
  have hLaw a b : μ.map (X a) = μ.map (X b) := (hl a).trans (hl b).symm
  have m_mom u : Measurable fun ω => moment p u (fun i => X i ω) := ((Real.continuous_rpow_const hp₀).measurable.comp (by fun_prop)).ennreal_ofReal
  have m_wt {α : Type} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun ω => weight (f ω) (g ω) :=
    Measurable.ite (measurableSet_eq_fun (hf.add hg) measurable_const) measurable_const (hg.div (hf.add hg))
  have m_mov {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (d : ℝ) (u v : Finset ℕ) i : Measurable fun ω => moved p d u v i (fun k => Y k ω) :=
    (Real.continuous_rpow_const hp₀).measurable.comp (by fun_prop)
  have hMom (u : Finset ℕ) : (∫⁻ ω, moment p u (fun k => X k ω) ∂μ) = ∫⁻ ω, moment p (range u.card) (fun k => X k ω) ∂μ := by
    let t := range u.card; let e : u ≃ t := Fintype.equivOfCardEq (by simp [t])
    let F : (u → ℝ) → ℝ≥0∞ := fun f => ENNReal.ofReal (((∑ i, f i) / u.card) ^ p)
    have hF : Measurable F := ((Real.continuous_rpow_const hp₀).measurable.comp (by fun_prop)).ennreal_ofReal
    have he : μ.map (fun ω (i : u) => X i.val ω) = μ.map (fun ω (i : u) => X (e i).val ω) := by
      rw [iIndepFun.map_fun_eq_pi_map (fun k : u => (hm k).aemeasurable) (hi.precomp (g := (Subtype.val : u → ℕ)) Subtype.val_injective),
        iIndepFun.map_fun_eq_pi_map (fun k : u => (hm (e k)).aemeasurable) (hi.precomp (g := fun i : u => (e i).val) (Subtype.val_injective.comp e.injective))]
      congr 1; funext k; exact hLaw _ _
    have hs : (fun ω => moment p u (fun i => X i ω)) = fun ω => F (fun i => X i ω) := funext fun ω => by
      change ENNReal.ofReal _ = ENNReal.ofReal _; rw [sum_coe_sort u (fun i => X i ω)]
    have ht : (fun ω => moment p (range u.card) (fun i => X i ω)) = fun ω => F (fun i => X (e i) ω) := funext fun ω => by
      change ENNReal.ofReal _ = ENNReal.ofReal _; rw [e.sum_comp (fun j : t => X j ω), card_range, sum_coe_sort t (fun i => X i ω)]
    simp_rw [hs, ht]
    rw [← lintegral_map hF (by fun_prop : Measurable fun ω (i : u) => X i.val ω),
      ← lintegral_map hF (by fun_prop : Measurable fun ω (i : u) => X (e i).val ω), he]
  have hMul {u v : Finset ℕ} (huv : Disjoint u v) :
      (∫⁻ ω, moment p u (fun i => X i ω) * moment p v (fun i => X i ω) ∂μ) =
        (∫⁻ ω, moment p u (fun i => X i ω) ∂μ) * (∫⁻ ω, moment p v (fun i => X i ω) ∂μ) := by
    let F : (u → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (((∑ i, z i) / u.card) ^ p)
    let G : (v → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (((∑ i, z i) / v.card) ^ p)
    have hF : Measurable F := ((Real.continuous_rpow_const hp₀).measurable.comp (by fun_prop)).ennreal_ofReal
    have hG : Measurable G := ((Real.continuous_rpow_const hp₀).measurable.comp (by fun_prop)).ennreal_ofReal
    have hind : IndepFun (fun ω => moment p u (fun i => X i ω)) (fun ω => moment p v (fun i => X i ω)) μ := by
      have h1 : (fun ω => moment p u (fun i => X i ω)) = F ∘ fun ω (i : u) => X i ω := funext fun ω => by change ENNReal.ofReal _ = ENNReal.ofReal _; rw [← sum_coe_sort]
      have h2 : (fun ω => moment p v (fun i => X i ω)) = G ∘ fun ω (i : v) => X i ω := funext fun ω => by change ENNReal.ofReal _ = ENNReal.ofReal _; rw [← sum_coe_sort]
      rw [h1, h2]; exact (iIndepFun.indepFun_finset u v huv hi hm).comp hF hG
    have hf := m_mom u; have hg := m_mom v
    haveI : IsProbabilityMeasure (μ.map fun ω => moment p u (fun i => X i ω)) := Measure.isProbabilityMeasure_map hf.aemeasurable
    haveI : IsProbabilityMeasure (μ.map fun ω => moment p v (fun i => X i ω)) := Measure.isProbabilityMeasure_map hg.aemeasurable
    change (∫⁻ ω, (Prod.fst * Prod.snd : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) (moment p u (fun i => X i ω), moment p v (fun i => X i ω)) ∂μ) = _
    rw [← lintegral_map (measurable_fst.mul measurable_snd) (hf.prodMk hg), hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
    change (∫⁻ z : ℝ≥0∞ × ℝ≥0∞, id z.1 * id z.2 ∂_) = _
    rw [lintegral_prod_mul measurable_id.aemeasurable measurable_id.aemeasurable, lintegral_map measurable_id hf, lintegral_map measurable_id hg]; rfl
  let s := range n; let t := Ico n (2 * n)
  have hs : s.card = n := card_range n; have ht : t.card = n := by dsimp [t]; rw [Nat.card_Ico]; omega
  have hst : Disjoint s t := disjoint_left.2 fun i his hit => (not_lt_of_ge (mem_Ico.1 hit).1) (mem_range.1 his)
  let d := (n : ℝ) ^ 2 - 1; let c := ENNReal.ofReal (((n : ℝ) ^ 2)⁻¹)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ d := by dsimp [d]; nlinarith
  let F i ω := ENNReal.ofReal (moved p d s t i fun k => X k ω)
  let G j ω := ENNReal.ofReal (moved p d t s j fun k => X k ω)
  let W (ij : ℕ × ℕ) ω := ENNReal.ofReal (weight (X ij.1 ω) (X ij.2 ω)) * F ij.1 ω + ENNReal.ofReal (weight (X ij.2 ω) (X ij.1 ω)) * G ij.2 ω
  let E := (∫⁻ ω, moment p (range (n - 1)) (fun i => X i ω) ∂μ) * (∫⁻ ω, moment p (range (n + 1)) (fun i => X i ω) ∂μ)
  have hShift (u v : Finset ℕ) (hu : u.card = n) (hv : v.card = n) (huv : Disjoint u v) i (hui : i ∈ u) :
      (∫⁻ ω, ENNReal.ofReal (moved p d u v i fun k => X k ω) ∂μ) = E := by
    have hiv : i ∉ v := fun h => disjoint_left.1 huv hui h
    have hDis : Disjoint (u.erase i) (insert i v) := disjoint_left.2 fun k h1 h2 =>
      let ⟨hne, hku⟩ := mem_erase.1 h1; (mem_insert.1 h2).elim hne (disjoint_left.1 huv hku)
    have heq ω : ENNReal.ofReal (moved p d u v i fun k => X k ω) = moment p (u.erase i) (fun k => X k ω) * moment p (insert i v) (fun k => X k ω) := by
      have hC : ((u.erase i).card : ℝ) * (insert i v).card = d := by
        rw [card_erase_of_mem hui, card_insert_of_notMem hiv, hu, hv, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_add, Nat.cast_one]; dsimp [d]; ring
      rw [← avg_prod (fun k => hx k ω) p, show ∑ k ∈ u.erase i, X k ω = (∑ k ∈ u, X k ω) - X i ω by linarith only [u.sum_erase_add (fun k => X k ω) hui],
        sum_insert hiv, add_comm (X i ω), hC]; rfl
    simp_rw [heq]; rw [hMul hDis, hMom (u.erase i), hMom (insert i v), card_erase_of_mem hui, card_insert_of_notMem hiv, hu, hv]
  have hW_int {Q : (ℕ → ℝ) → ℝ≥0∞} (hQ : Measurable Q) i j (hSwap : ∀ f : ℕ → ℝ, Q (f ∘ Equiv.swap i j) = Q f) :
      (∫⁻ ω, ENNReal.ofReal (weight (X i ω) (X j ω)) * Q (fun k => X k ω) ∂μ) = (2 : ℝ≥0∞)⁻¹ * ∫⁻ ω, Q (fun k => X k ω) ∂μ := by
    let U ω := Q (fun k => X k ω); let w ω := ENNReal.ofReal (weight (X i ω) (X j ω)); let w' ω := ENNReal.ofReal (weight (X j ω) (X i ω))
    have hEq : (∫⁻ ω, w ω * U ω ∂μ) = ∫⁻ ω, w' ω * U ω ∂μ := by
      let P : (ℕ → ℝ) → ℝ≥0∞ := fun f => ENNReal.ofReal (weight (f i) (f j)) * Q f
      have hP : Measurable P := (m_wt (measurable_pi_apply i) (measurable_pi_apply j)).ennreal_ofReal.mul hQ
      have hmap : μ.map (fun ω k => X k ω) = μ.map (fun ω k => X (Equiv.swap i j k) ω) := by
        rw [hi.map_fun_eq_infinitePi_map hm, (hi.precomp (Equiv.swap i j).injective).map_fun_eq_infinitePi_map fun k => hm _]
        congr 1; funext k; exact hLaw _ _
      have h := congrArg (fun ν => ∫⁻ z, P z ∂ν) hmap
      rw [lintegral_map hP (by fun_prop), lintegral_map hP (by fun_prop)] at h
      change (∫⁻ ω, w ω * U ω ∂μ) = ∫⁻ ω, ENNReal.ofReal (weight (X (Equiv.swap i j i) ω) (X (Equiv.swap i j j) ω)) * Q ((fun k => X k ω) ∘ Equiv.swap i j) ∂μ at h
      simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right, hSwap, w', U] using h
    have hAdd : (∫⁻ ω, w ω * U ω ∂μ) + (∫⁻ ω, w' ω * U ω ∂μ) = ∫⁻ ω, U ω ∂μ := by
      have hProd : Measurable fun ω => w ω * U ω := (m_wt (hm i) (hm j)).ennreal_ofReal.mul (hQ.comp (measurable_pi_lambda _ hm))
      rw [← lintegral_add_left hProd]
      exact lintegral_congr fun ω => by
        rw [← add_mul, show w ω + w' ω = 1 by dsimp [w, w']; rw [← ENNReal.ofReal_add (weight_nn (hx i ω) (hx j ω)) (weight_nn (hx j ω) (hx i ω)), weight_comm, ENNReal.ofReal_one], one_mul]
    change (∫⁻ ω, w ω * U ω ∂μ) = (2 : ℝ≥0∞)⁻¹ * ∫⁻ ω, U ω ∂μ
    rw [← hAdd, ← hEq, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
  have m_swap {u v : Finset ℕ} (huv : Disjoint u v) {i j} (hi' : i ∈ u) (hj' : j ∈ v) (z : ℕ → ℝ) :
      moved p d u v i (z ∘ Equiv.swap i j) = moved p d u v i z := by
    have srs (w : Finset ℕ) {a b} (ha : a ∈ w) (hb : b ∉ w) : (∑ k ∈ w, z (Equiv.swap a b k)) - z (Equiv.swap a b a) = (∑ k ∈ w, z k) - z a := by
      have h1 := w.sum_erase_add (fun k => z (Equiv.swap a b k)) ha; have h2 := w.sum_erase_add z ha
      have h3 : ∑ k ∈ w.erase a, z (Equiv.swap a b k) = ∑ k ∈ w.erase a, z k :=
        sum_congr rfl fun k hk => let ⟨hka, hkw⟩ := mem_erase.1 hk; by rw [Equiv.swap_apply_of_ne_of_ne hka (by rintro rfl; exact hb hkw)]
      linarith only [h1, h2, h3]
    have h1 := srs u hi' fun h => disjoint_left.1 huv h hj'
    have h2 := srs v hj' fun h => disjoint_left.1 huv hi' h; rw [Equiv.swap_comm j i] at h2
    simp only [Equiv.swap_apply_right] at h2
    change ((((∑ k ∈ u, z (Equiv.swap i j k)) - z (Equiv.swap i j i)) * ((∑ k ∈ v, z (Equiv.swap i j k)) + z (Equiv.swap i j i)) / d) ^ p) = _
    rw [h1, show (∑ k ∈ v, z (Equiv.swap i j k)) + z (Equiv.swap i j i) = (∑ k ∈ v, z k) + z i by rw [Equiv.swap_apply_left]; linarith only [h2]]; rfl
  have hF i : Measurable (F i) := (m_mov hm d s t i).ennreal_ofReal
  have hG j : Measurable (G j) := (m_mov hm d t s j).ennreal_ofReal
  have hW ij : Measurable (W ij) := ((m_wt (hm ij.1) (hm ij.2)).ennreal_ofReal.mul (hF _)).add ((m_wt (hm ij.2) (hm ij.1)).ennreal_ofReal.mul (hG _))
  have hWE ij (hij : ij ∈ s ×ˢ t) : (∫⁻ ω, W ij ω ∂μ) = E := by
    obtain ⟨his, hjt⟩ := mem_product.1 hij
    let F1 (z : ℕ → ℝ) := ENNReal.ofReal (moved p d s t ij.1 z)
    let G1 (z : ℕ → ℝ) := ENNReal.ofReal (moved p d t s ij.2 z)
    have hF1 : Measurable F1 := ((Real.continuous_rpow_const hp₀).measurable.comp (by fun_prop)).ennreal_ofReal
    have hG1 : Measurable G1 := ((Real.continuous_rpow_const hp₀).measurable.comp (by fun_prop)).ennreal_ofReal
    change (∫⁻ ω, ENNReal.ofReal (weight (X ij.1 ω) (X ij.2 ω)) * F ij.1 ω + ENNReal.ofReal (weight (X ij.2 ω) (X ij.1 ω)) * G ij.2 ω ∂μ) = E
    have hFirst : Measurable fun ω => ENNReal.ofReal (weight (X ij.1 ω) (X ij.2 ω)) * F ij.1 ω :=
      (m_wt (hm ij.1) (hm ij.2)).ennreal_ofReal.mul (hF ij.1)
    rw [lintegral_add_left hFirst]
    change (∫⁻ ω, ENNReal.ofReal (weight (X ij.1 ω) (X ij.2 ω)) * F1 (fun k => X k ω) ∂μ) + (∫⁻ ω, ENNReal.ofReal (weight (X ij.2 ω) (X ij.1 ω)) * G1 (fun k => X k ω) ∂μ) = E
    rw [hW_int hF1 ij.1 ij.2 (fun z => congrArg ENNReal.ofReal (m_swap hst his hjt z)),
      hW_int hG1 ij.2 ij.1 (fun z => congrArg ENNReal.ofReal (m_swap hst.symm hjt his z))]
    change (2 : ℝ≥0∞)⁻¹ * (∫⁻ ω, ENNReal.ofReal (moved p d s t ij.1 fun k => X k ω) ∂μ) + (2 : ℝ≥0∞)⁻¹ * (∫⁻ ω, ENNReal.ofReal (moved p d t s ij.2 fun k => X k ω) ∂μ) = E
    rw [hShift s t hs ht hst _ his, hShift t s ht hs hst.symm _ hjt, ← add_mul, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  have hPt ω : moment p s (fun k => X k ω) * moment p t (fun k => X k ω) ≤ ∑ ij ∈ s ×ˢ t, c * W ij ω := by
    let z k := X k ω
    let J (ij : ℕ × ℕ) := weight (z ij.1) (z ij.2) * moved p d s t ij.1 z + weight (z ij.2) (z ij.1) * moved p d t s ij.2 z
    have hmn {u v : Finset ℕ} {i} (hi' : i ∈ u) : 0 ≤ moved p d u v i z :=
      Real.rpow_nonneg (div_nonneg (mul_nonneg (sub_nonneg.2 (single_le_sum (fun k _ => hx k ω) hi')) (add_nonneg (sum_nonneg fun k _ => hx k ω) (hx i ω))) (by dsimp [d]; nlinarith)) p
    have hCast : ENNReal.ofReal (((∑ k ∈ s, z k) * (∑ k ∈ t, z k) / (n : ℝ) ^ 2) ^ p) ≤ ENNReal.ofReal (∑ ij ∈ s ×ˢ t, ((n : ℝ) ^ 2)⁻¹ * J ij) :=
      ENNReal.ofReal_le_ofReal (mean_regular s t z z n hs ht hn (fun k => hx k ω) (fun k => hx k ω) hp.le)
    rw [ENNReal.ofReal_sum_of_nonneg fun ij hij => let ⟨his, hjt⟩ := mem_product.1 hij;
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (weight_nn (hx _ _) (hx _ _)) (hmn his)) (mul_nonneg (weight_nn (hx _ _) (hx _ _)) (hmn hjt)))] at hCast
    rw [← avg_prod (fun k => hx k ω) p, hs, ht, ← pow_two]
    refine hCast.trans_eq (sum_congr rfl fun ij hij => ?_)
    obtain ⟨his, hjt⟩ := mem_product.1 hij
    have ha := weight_nn (hx ij.1 ω) (hx ij.2 ω); have hb := weight_nn (hx ij.2 ω) (hx ij.1 ω)
    change ENNReal.ofReal (((n : ℝ) ^ 2)⁻¹ * J ij) = c * W ij ω
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹)]; congr 1
    rw [ENNReal.ofReal_add (mul_nonneg ha (hmn his)) (mul_nonneg hb (hmn hjt)), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  have hCoeff : ((s ×ˢ t).card : ℝ≥0∞) * c = 1 := by
    change ((s ×ˢ t).card : ℝ≥0∞) * ENNReal.ofReal (((n : ℝ) ^ 2)⁻¹) = 1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), card_product, hs, ht, Nat.cast_mul, ← pow_two, mul_inv_cancel₀ (pow_ne_zero 2 hn0), ENNReal.ofReal_one]
  calc _ = ∫⁻ ω, moment p s (fun k => X k ω) * moment p t (fun k => X k ω) ∂μ := by rw [hMul hst, hMom s, hMom t, hs, ht, pow_two]
    _ ≤ ∫⁻ ω, ∑ ij ∈ s ×ˢ t, c * W ij ω ∂μ := lintegral_mono hPt
    _ = E := by
        rw [lintegral_finsetSum (s ×ˢ t) (f := fun ij ω => c * W ij ω) fun ij _ => measurable_const.mul (hW ij)]
        simp_rw [lintegral_const_mul c (hW _)]
        rw [sum_congr rfl fun ij hij => by rw [hWE ij hij], sum_const, nsmul_eq_mul, ← mul_assoc, hCoeff, one_mul]

end LamkinTkocz

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_06439.main := fun _ _ _ _ _ _ hp hm hi hl hx _ hn => by
  simpa only [LamkinTkocz.moment, Finset.card_range, OMA.S_arxiv_2001_06439.b] using LamkinTkocz.logConvex hm hi hl hx hp hn
