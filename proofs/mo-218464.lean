import OMAStatements.S_mo_218464
import Mathlib



namespace OMAsol
open Topology

abbrev Y := ℕ → Bool
def sh (y : Y) : Y := fun n => y (n+1)
local instance : Add (Ultrafilter ℕ+) := Ultrafilter.add
abbrev pu (n : ℕ+) : Ultrafilter ℕ+ := pure n
def F (y : Y) (n : ℕ+) : Y := sh^[(n:ℕ)] y
noncomputable def L (y : Y) (p : Ultrafilter ℕ+) : Y := Ultrafilter.extend (F y) p

noncomputable def tm (y : Y) (n : ℕ) : ℝ := if y n then 2/3^(n+1) else 0

lemma tm_nonneg (y : Y) (n : ℕ) : 0 ≤ tm y n := by
  unfold tm; split_ifs <;> positivity

lemma tm_le (y : Y) (n : ℕ) : tm y n ≤ 2/3 * (1/3:ℝ)^n := by
  unfold tm; split_ifs
  · rw [pow_succ, one_div, inv_pow]; apply le_of_eq; field_simp
  · positivity

lemma summ_geo : Summable (fun n : ℕ => 2/3 * (1/3:ℝ)^n) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma tm_summ (y : Y) : Summable (tm y) :=
  Summable.of_nonneg_of_le (tm_nonneg y) (tm_le y) summ_geo

noncomputable def g (y : Y) : ℝ := ∑' n, tm y n

lemma g_nonneg (y : Y) : 0 ≤ g y := tsum_nonneg (tm_nonneg y)

lemma g_le (y : Y) : g y ≤ 1 := by
  calc g y ≤ ∑' n : ℕ, 2/3 * (1/3:ℝ)^n := (tm_summ y).tsum_le_tsum (tm_le y) summ_geo
    _ = 1 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

set_option maxHeartbeats 400000 in
lemma g_shift (y : Y) : g y = (if y 0 then 2/3 else 0) + g (sh y) / 3 := by
  unfold g
  rw [(tm_summ y).tsum_eq_zero_add]
  congr 1
  · unfold tm; split_ifs <;> simp
  · rw [← tsum_div_const]
    congr 1; ext n
    unfold tm sh
    split_ifs <;> simp [pow_succ] <;> field_simp

lemma g_mem (n : ℕ) : ∀ y : Y, g y ∈ preCantorSet n := by
  induction n with
  | zero => intro y; exact ⟨g_nonneg y, g_le y⟩
  | succ n ih =>
    intro y
    rw [g_shift y]
    cases h : y 0
    · left; exact ⟨g (sh y), ih _, by simp⟩
    · right; exact ⟨g (sh y), ih _, by simp; ring⟩

lemma g_mem_cantor (y : Y) : g y ∈ cantorSet := by
  unfold cantorSet; exact Set.mem_iInter.2 (fun n => g_mem n y)

lemma g_head {y y' : Y} (h : g y = g y') : y 0 = y' 0 := by
  rw [g_shift y, g_shift y'] at h
  have := g_nonneg (sh y); have := g_le (sh y); have := g_nonneg (sh y'); have := g_le (sh y')
  cases h1 : y 0 <;> cases h2 : y' 0 <;> simp [h1, h2] at h ⊢ <;> linarith

lemma g_inj : Function.Injective g := by
  intro y y' h
  have : ∀ n, ∀ y y' : Y, g y = g y' → y n = y' n := by
    intro n
    induction n with
    | zero => intro y y' h; exact g_head h
    | succ n ih =>
      intro y y' h
      have h0 := g_head h
      rw [g_shift y, g_shift y', h0] at h
      exact ih (sh y) (sh y') (by linarith)
  exact funext fun n => this n y y' h

set_option maxHeartbeats 400000 in
lemma g_cont : Continuous g := by
  unfold g
  refine continuous_tsum (u := fun n : ℕ => 2/3 * (1/3:ℝ)^n) (fun n => ?_) summ_geo ?_
  · unfold tm
    have : Continuous (fun b : Bool => if b then 2/3^(n+1) else (0:ℝ)) := continuous_of_discreteTopology
    exact this.comp (continuous_apply n)
  · intro n y
    rw [Real.norm_eq_abs, abs_of_nonneg (tm_nonneg y n)]; exact tm_le y n

lemma sh_cont : Continuous sh := by
  unfold sh; exact continuous_pi fun n => continuous_apply (n+1)

lemma L_cont (y : Y) : Continuous (L y) := continuous_ultrafilter_extend _

lemma L_pure (y : Y) (n : ℕ+) : L y (pu n) = F y n := by
  unfold L; exact congrFun (ultrafilter_extend_extends (F y)) n

set_option maxHeartbeats 400000 in
lemma pure_add_pure (n m : ℕ+) : (pu n + pu m) = pu (n + m) := by
  apply Ultrafilter.ext
  intro A
  change (∀ᶠ x in (pu n + pu m), x ∈ A) ↔ ∀ᶠ x in (pu (n+m)), x ∈ A
  rw [Ultrafilter.eventually_add]; simp

lemma pu_add (n : ℕ+) (q : Ultrafilter ℕ+) : pu n + q = Ultrafilter.map (n + ·) q := by
  apply Ultrafilter.ext
  intro A
  change (∀ᶠ x in (pu n + q), x ∈ A) ↔ _
  rw [Ultrafilter.eventually_add]; simp [Ultrafilter.mem_map]; rfl

lemma map_cont (φ : ℕ+ → ℕ+) : Continuous (fun q : Ultrafilter ℕ+ => Ultrafilter.map φ q) := by
  rw [ultrafilterBasis_is_basis.continuous_iff]
  rintro _ ⟨A, rfl⟩
  exact ultrafilter_isOpen_basic (φ ⁻¹' A)

lemma add_left_cont (n : ℕ+) : Continuous (fun q : Ultrafilter ℕ+ => pu n + q) := by
  simp only [pu_add]; exact map_cont _

set_option maxHeartbeats 400000 in
lemma sh_L (y : Y) (n : ℕ+) (q : Ultrafilter ℕ+) : sh^[(n:ℕ)] (L y q) = L y ((pu n) + q) := by
  have h1 : Continuous (fun q => sh^[(n:ℕ)] (L y q)) := (sh_cont.iterate _).comp (L_cont y)
  have h2 : Continuous (fun q => L y ((pu n) + q)) :=
    (L_cont y).comp (add_left_cont n)
  have := (denseRange_pure (α := ℕ+)).equalizer h1 h2 (by
    funext m
    show sh^[(n:ℕ)] (L y (pu m)) = L y (pu n + pu m)
    rw [pure_add_pure, L_pure, L_pure]
    unfold F
    rw [← Function.iterate_add_apply, PNat.add_coe])
  exact congrFun this q

set_option maxHeartbeats 400000 in
lemma key (y : Y) (p q : Ultrafilter ℕ+) : L y (p + q) = L (L y q) p := by
  have h1 : Continuous (fun p => L y (p + q)) := (L_cont y).comp (Ultrafilter.continuous_add_left _)
  have h2 : Continuous (fun p => L (L y q) p) := L_cont _
  have := (denseRange_pure (α := ℕ+)).equalizer h1 h2 (by
    funext n
    show L y (pu n + q) = L (L y q) (pu n)
    rw [L_pure]
    exact (sh_L y n q).symm)
  exact congrFun this p

open Classical in
noncomputable def yA (A : Set ℕ+) : Y := fun n => if h : 0 < n then decide (⟨n, h⟩ ∈ A) else false

lemma sh_iter (y : Y) (n k : ℕ) : sh^[n] y k = y (n + k) := by
  induction n generalizing y k with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih]; simp only [sh]; congr 1; omega

set_option maxHeartbeats 400000 in
open Classical in
lemma head_iff (A : Set ℕ+) (p : Ultrafilter ℕ+) : A ∈ p ↔ L (yA A) p 0 = true := by
  have hc : Continuous (fun p : Ultrafilter ℕ+ => decide (A ∈ p)) := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have : (fun p : Ultrafilter ℕ+ => decide (A ∈ p)) ⁻¹' {false} = {p | Aᶜ ∈ p} := by
        ext p; simp [Ultrafilter.compl_mem_iff_notMem]
      rw [this]; exact ultrafilter_isOpen_basic _
    · have : (fun p : Ultrafilter ℕ+ => decide (A ∈ p)) ⁻¹' {true} = {p | A ∈ p} := by
        ext p; simp
      rw [this]; exact ultrafilter_isOpen_basic _
  have h1 : Continuous (fun p => L (yA A) p 0) := (continuous_apply 0).comp (L_cont _)
  have := (denseRange_pure (α := ℕ+)).equalizer h1 hc (by
    funext n
    simp only [Function.comp, L_pure, F, sh_iter, yA]
    rw [dif_pos (by simpa using n.pos)]
    simp <;> exact Iff.rfl)
  have h3 := congrFun this p
  rw [show L (yA A) p 0 = decide (A ∈ p) from h3]; simp

open Classical in
noncomputable def ff (p : Ultrafilter ℕ+) (c : cantorSet) : cantorSet :=
  if h : (c : ℝ) ∈ Set.range g then
    ⟨g (L (Function.invFun g c) p), g_mem_cantor _⟩ else c

set_option maxHeartbeats 400000 in
lemma ff_g (p : Ultrafilter ℕ+) (y : Y) : ff p ⟨g y, g_mem_cantor y⟩ = ⟨g (L y p), g_mem_cantor _⟩ := by
  have h : ((⟨g y, g_mem_cantor y⟩ : cantorSet) : ℝ) ∈ Set.range g := ⟨y, rfl⟩
  unfold ff
  rw [dif_pos h]
  have : Function.invFun g (⟨g y, g_mem_cantor y⟩ : cantorSet).1 = y := Function.leftInverse_invFun g_inj y
  simp only [this]

end OMAsol

theorem OMA.solution : type_of% @OMA.S_mo_218464.main := by
  open OMAsol in
  refine ⟨ff, ?_, ?_⟩
  · have hc : Continuous ff := by
      apply continuous_pi
      intro c
      by_cases h : (c : ℝ) ∈ Set.range g
      · obtain ⟨y, hy⟩ := h
        have : c = ⟨g y, g_mem_cantor y⟩ := Subtype.ext hy.symm
        subst this
        simp only [ff_g]
        exact Continuous.subtype_mk (g_cont.comp (L_cont y)) _
      · have h2 : ∀ r, ff r c = c := fun r => by unfold ff; rw [dif_neg h]
        simp only [h2]; exact continuous_const
    have hi : Function.Injective ff := by
      intro p p' h
      apply Ultrafilter.ext
      intro A
      have h1 := congrFun h ⟨g (yA A), g_mem_cantor _⟩
      rw [ff_g, ff_g] at h1
      have h2 := g_inj (Subtype.ext_iff.1 h1)
      rw [head_iff A p, head_iff A p', h2]
    exact (hc.isClosedEmbedding hi).isEmbedding
  · intro p q
    funext c
    by_cases h : (c : ℝ) ∈ Set.range g
    · obtain ⟨y, hy⟩ := h
      have : c = ⟨g y, g_mem_cantor y⟩ := Subtype.ext hy.symm
      subst this
      simp only [Function.comp, ff_g, key]
    · have h2 : ∀ r, ff r c = c := fun r => by unfold ff; rw [dif_neg h]
      simp [Function.comp, h2]
