import OMAStatements.S_mo_320884
import Mathlib

namespace W243b

open Filter Topology

noncomputable def blk (m : ℕ) : ℕ := Nat.log 2 (Nat.log 2 m)

noncomputable def bet (p m : ℕ) : ℕ := (blk m + p) / 2

noncomputable def Emap (p : ℕ) (x : ℕ → Fin 2) : ℕ → Fin 2 := fun m => x (bet p m)

def sig (k : ℕ) (x : ℕ → Fin 2) : ℕ → Fin 2 := fun i => if i < k then x i else 1 - x i

noncomputable def dens (a : ℕ → Fin 2) (n : ℕ) : ℝ :=
  (((Finset.Icc 1 n).filter (fun k => a k = 1)).card : ℝ) / (n : ℝ)

lemma fin2_cases (u : Fin 2) : u = 0 ∨ u = 1 := by
  fin_cases u <;> simp

lemma sub_eq_one_iff (u : Fin 2) : 1 - u = 1 ↔ u ≠ 1 := by
  fin_cases u <;> decide

lemma dens_flip (a : ℕ → Fin 2) (n : ℕ) (hn : 1 ≤ n) :
    dens (fun i => 1 - a i) n = 1 - dens a n := by
  unfold dens
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 n) (fun k => a k = 1)
  simp only [Nat.card_Icc, add_tsub_cancel_right] at h
  have h2 : ((Finset.Icc 1 n).filter (fun k => 1 - a k = 1)) =
      ((Finset.Icc 1 n).filter (fun k => ¬ a k = 1)) := by
    apply Finset.filter_congr
    intro x _
    exact sub_eq_one_iff (a x)
  rw [h2]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h3 : (((Finset.Icc 1 n).filter (fun k => ¬ a k = 1)).card : ℝ) =
      n - (((Finset.Icc 1 n).filter (fun k => a k = 1)).card : ℝ) := by
    have : (((Finset.Icc 1 n).filter (fun k => a k = 1)).card : ℝ) +
      (((Finset.Icc 1 n).filter (fun k => ¬ a k = 1)).card : ℝ) = n := by
      exact_mod_cast h
    linarith
  rw [h3]
  field_simp

lemma dens_nonneg (a : ℕ → Fin 2) (n : ℕ) : 0 ≤ dens a n := by
  unfold dens; positivity

lemma dens_le_of_agree (a b : ℕ → Fin 2) (M : ℕ) (h : ∀ i, M < i → a i = b i) (n : ℕ) :
    dens b n ≤ dens a n + (M : ℝ) / n := by
  unfold dens
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : ((Finset.Icc 1 n).filter (fun k => b k = 1)) ⊆
      ((Finset.Icc 1 n).filter (fun k => a k = 1)) ∪ Finset.Icc 1 M := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hi ⊢
    by_cases hiM : M < i
    · left; exact ⟨hi.1, by rw [h i hiM]; exact hi.2⟩
    · right; omega
  have h2 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  simp only [Nat.card_Icc, add_tsub_cancel_right] at h2
  exact_mod_cast h2

lemma tendsto_of_agree (F : Filter ℕ) (hF : F ≤ atTop) (a b : ℕ → Fin 2) (M : ℕ)
    (h : ∀ i, M < i → a i = b i) (ha : Tendsto (dens a) F (𝓝 0)) :
    Tendsto (dens b) F (𝓝 0) := by
  have hM : Tendsto (fun n : ℕ => (M : ℝ) / n) F (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)).mono_left hF
  have h2 := ha.add hM
  rw [add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => dens_nonneg b n) (fun n => dens_le_of_agree a b M h n)

lemma blk_mono {m n : ℕ} (h : m ≤ n) : blk m ≤ blk n :=
  Nat.log_mono_right (Nat.log_mono_right h)

lemma sq_lt_of_blk {m n : ℕ} (h : blk m + 2 ≤ blk n) : m * m < n := by
  set K := blk n with hK
  have hK1 : 1 ≤ K := by omega
  have hlogm : Nat.log 2 m < 2 ^ (K - 1) := by
    apply Nat.lt_pow_of_log_lt (by norm_num)
    show blk m < K - 1
    omega
  have hm : m < 2 ^ (2 ^ (K - 1)) := Nat.lt_pow_of_log_lt (by norm_num) hlogm
  have hl : Nat.log 2 n ≠ 0 := by
    intro h0
    have : K = 0 := by rw [hK]; unfold blk; rw [h0]; simp
    omega
  have hn0 : n ≠ 0 := by
    intro h0; apply hl; rw [h0]; simp
  have h1 : 2 ^ K ≤ Nat.log 2 n := Nat.pow_log_le_self 2 hl
  have h2 : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 hn0
  have h3 : 2 ^ (2 ^ K) ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) h1).trans h2
  have h4 : 2 ^ (2 ^ (K - 1)) * 2 ^ (2 ^ (K - 1)) = 2 ^ (2 ^ K) := by
    rw [← pow_add]
    congr 1
    have : K = (K - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  calc m * m < 2 ^ (2 ^ (K - 1)) * 2 ^ (2 ^ (K - 1)) := Nat.mul_self_lt_mul_self hm
    _ = 2 ^ (2 ^ K) := h4
    _ ≤ n := h3

lemma dens_small (p : ℕ) (x : ℕ → Fin 2) (n : ℕ) (hodd : Odd (blk n + p))
    (hx : x (bet p n) ≠ 1) (hn : 1 ≤ n) :
    dens (Emap p x) n ≤ (Real.sqrt n)⁻¹ := by
  unfold dens
  have hsub : ((Finset.Icc 1 n).filter (fun k => Emap p x k = 1)) ⊆ Finset.Icc 1 (Nat.sqrt n) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    have hm2 : x (bet p m) = 1 := hm.2
    simp only [Finset.mem_Icc]
    refine ⟨hm.1.1, ?_⟩
    have hne : bet p m ≠ bet p n := by
      intro he; rw [he] at hm2; exact hx hm2
    have hmono := blk_mono hm.1.2
    have h2 : blk m + 2 ≤ blk n := by
      by_contra hc
      apply hne
      unfold bet
      obtain ⟨t, ht⟩ := hodd
      omega
    have := sq_lt_of_blk h2
    exact Nat.le_sqrt.mpr this.le
  have hc := Finset.card_le_card hsub
  simp only [Nat.card_Icc, add_tsub_cancel_right] at hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    have := Nat.sqrt_le' n
    exact_mod_cast this
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  rw [div_le_iff₀ hnpos]
  calc (((Finset.Icc 1 n).filter (fun k => Emap p x k = 1)).card : ℝ) ≤ Nat.sqrt n := by
        exact_mod_cast hc
    _ ≤ Real.sqrt n := hs
    _ = (Real.sqrt n)⁻¹ * n := by
        rw [inv_mul_eq_div, Real.div_sqrt]

lemma tendsto_inv_sqrt : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma sig_involutive (k : ℕ) : Function.Involutive (sig k) := by
  intro x
  funext i
  unfold sig
  split_ifs with h
  · rfl
  · simp

lemma sig_continuous (k : ℕ) : Continuous (sig k) := by
  apply continuous_pi
  intro i
  unfold sig
  split_ifs
  · exact continuous_apply i
  · exact (continuous_of_discreteTopology (f := fun u : Fin 2 => 1 - u)).comp (continuous_apply i)

def sigH (k : ℕ) : (ℕ → Fin 2) ≃ₜ (ℕ → Fin 2) where
  toEquiv := (sig_involutive k).toPerm _
  continuous_toFun := sig_continuous k
  continuous_invFun := sig_continuous k

lemma meagre_preimage (k : ℕ) {s : Set (ℕ → Fin 2)} (h : IsMeagre s) :
    IsMeagre (sig k ⁻¹' s) :=
  h.preimage_of_isOpenMap (sigH k).continuous (sigH k).isOpenMap

lemma sig_tendsto (x : ℕ → Fin 2) : Tendsto (fun k => sig k x) atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with k hk
  simp [sig, hk]

theorem key (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop) :
    ¬ @MeasurableSet (ℕ → Fin 2) (borel (ℕ → Fin 2))
      {a : ℕ → Fin 2 | Tendsto (dens a) (F : Filter ℕ) (𝓝 (0 : ℝ))} := by
  intro hS
  set S := {a : ℕ → Fin 2 | Tendsto (dens a) (F : Filter ℕ) (𝓝 (0 : ℝ))} with hSdef
  -- parity choice
  obtain ⟨p, hp⟩ : ∃ p : ℕ, {n | Odd (blk n + p)} ∈ F := by
    rcases F.mem_or_compl_mem {n | Odd (blk n)} with h | h
    · exact ⟨0, by simpa using h⟩
    · refine ⟨1, ?_⟩
      apply F.1.sets_of_superset h
      intro n hn
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Nat.not_odd_iff_even] at hn ⊢
      exact hn.add_one
  set W := {x : ℕ → Fin 2 | Emap p x ∈ S} with hW
  have hev1 : ∀ᶠ n in (F : Filter ℕ), 1 ≤ n := hF (eventually_ge_atTop 1)
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) (F : Filter ℕ) (𝓝 0) :=
    tendsto_inv_sqrt.mono_left hF
  have mem_of : ∀ x : ℕ → Fin 2, {n | x (bet p n) ≠ 1} ∈ F → x ∈ W := by
    intro x hx
    show Tendsto (dens (Emap p x)) F (𝓝 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    · exact Eventually.of_forall (fun n => dens_nonneg _ n)
    · filter_upwards [hp, hx, hev1] with n h1 h2 h3
      exact dens_small p x n h1 h2 h3
  have flipW : ∀ x : ℕ → Fin 2, x ∈ W ↔ (fun i => 1 - x i) ∉ W := by
    intro x
    constructor
    · intro hx hfx
      have e1 : Tendsto (dens (Emap p x)) F (𝓝 0) := hx
      have e2 : Tendsto (dens (Emap p (fun i => 1 - x i))) F (𝓝 0) := hfx
      have e3 : Tendsto (dens (Emap p (fun i => 1 - x i))) F (𝓝 1) := by
        have : Tendsto (fun n => 1 - dens (Emap p x) n) F (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub e1
        rw [sub_zero] at this
        apply this.congr'
        filter_upwards [hev1] with n hn
        exact (dens_flip (Emap p x) n hn).symm
      have := tendsto_nhds_unique e2 e3
      norm_num at this
    · intro hfx
      rcases F.mem_or_compl_mem {n | x (bet p n) ≠ 1} with h | h
      · exact mem_of x h
      · exfalso
        apply hfx
        apply mem_of
        apply F.1.sets_of_superset h
        intro n hn
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hn ⊢
        rw [hn]; decide
  have sigW : ∀ k x, sig k x ∈ W ↔ (fun i => 1 - x i) ∈ W := by
    intro k x
    have hag : ∀ m, 2 ^ (2 ^ (2 * k)) < m →
        Emap p (sig k x) m = Emap p (fun i => 1 - x i) m := by
      intro m hm
      have h1 : 2 ^ (2 * k) ≤ Nat.log 2 m :=
        Nat.le_log_of_pow_le (by norm_num) hm.le
      have h2 : 2 * k ≤ blk m := Nat.le_log_of_pow_le (by norm_num) h1
      have h3 : ¬ bet p m < k := by unfold bet; omega
      simp [Emap, sig, h3]
    constructor
    · intro h
      exact tendsto_of_agree F hF _ _ _ hag h
    · intro h
      exact tendsto_of_agree F hF _ _ _ (fun m hm => (hag m hm).symm) h
  have sigW' : ∀ k x, sig k x ∈ W ↔ x ∉ W := by
    intro k x
    rw [sigW, flipW x]
    tauto
  -- W is Borel
  have hEc : Continuous (Emap p) := continuous_pi (fun m => continuous_apply (bet p m))
  have hWm : @MeasurableSet (ℕ → Fin 2) (borel (ℕ → Fin 2)) W :=
    hEc.borel_measurable hS
  obtain ⟨U, hUo, hWU⟩ : ∃ u : Set (ℕ → Fin 2), IsOpen u ∧ W =ᵇ u := by
    let _ : MeasurableSpace (ℕ → Fin 2) := borel _
    have : BorelSpace (ℕ → Fin 2) := ⟨rfl⟩
    exact MeasurableSet.residualEq_isOpen hWm
  have hUW : IsMeagre (U \ W) := by
    unfold IsMeagre
    filter_upwards [hWU] with y hy
    intro hy2
    have : (y ∈ W) = (y ∈ U) := hy
    exact hy2.2 (this ▸ hy2.1)
  rcases U.eq_empty_or_nonempty with hU | ⟨x0, hx0⟩
  · have hWm' : IsMeagre W := by
      unfold IsMeagre
      filter_upwards [hWU] with y hy
      intro hy2
      have : (y ∈ W) = (y ∈ U) := hy
      rw [this, hU] at hy2
      exact hy2
    have hall : IsMeagre (Set.univ : Set (ℕ → Fin 2)) := by
      apply (hWm'.union (meagre_preimage 0 hWm')).mono
      intro y _
      by_cases hy : y ∈ W
      · exact Or.inl hy
      · exact Or.inr ((sigW' 0 y).mpr hy)
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hall
  · obtain ⟨k, hk⟩ : ∃ k, sig k x0 ∈ U :=
      ((sig_tendsto x0).eventually (hUo.mem_nhds hx0)).exists
    have hV : IsOpen (U ∩ sig k ⁻¹' U) := hUo.inter (hUo.preimage (sig_continuous k))
    have hVm : IsMeagre (U ∩ sig k ⁻¹' U) := by
      apply (hUW.union (meagre_preimage k hUW)).mono
      intro y hy
      by_cases hyW : y ∈ W
      · right
        exact ⟨hy.2, fun h' => (sigW' k y).mp h' hyW⟩
      · left; exact ⟨hy.1, hyW⟩
    exact not_isMeagre_of_isOpen hV ⟨x0, hx0, hk⟩ hVm

end W243b

theorem OMA.solution : type_of% @OMA.S_mo_320884.main := by
  intro F hF
  exact W243b.key F hF
