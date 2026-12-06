import OMAStatements.S_mo_211099

namespace OMA.X_mo_211099

open Set Filter
open scoped Topology

lemma find_separated {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace B] (f : A → B → ℝ)
    (ha : ∀ b, Continuous (fun a => f a b)) (hb : ∀ a, Continuous (f a))
    {ε : ℝ} (hε : 0 < ε)
    (hbad : ¬ ∃ U : Set A, IsOpen U ∧ U.Nonempty ∧
      ∀ a ∈ U, ∀ a' ∈ U, ∀ b, |f a b - f a' b| ≤ ε)
    {U : Set A} (hU : IsOpen U) (hn : U.Nonempty)
    (s : Finset A) {η : ℝ} (hη : 0 < η) :
    ∃ a ∈ U, ∃ b c : B, (∀ x ∈ s, |f x b - f x c| < η) ∧
      ε / 3 < |f a b - f a c| := by
  classical
  by_contra! h
  -- Finitely many representatives suffice for the selected coordinates.
  let V (c : B) : Set B := ⋂ a ∈ s, {b | |f a b - f a c| < η}
  have hVopen (c : B) : IsOpen (V c) :=
    isOpen_biInter_finset fun a _ =>
      isOpen_lt ((hb a).sub continuous_const).abs continuous_const
  have hVself (c : B) : c ∈ V c := by
    simp [V, hη]
  obtain ⟨reps, hcover⟩ := isCompact_univ.elim_finite_subcover V hVopen
    (fun c _ => mem_iUnion.mpr ⟨c, hVself c⟩)
  obtain ⟨a₀, ha₀⟩ := hn
  let W : Set A := U ∩ ⋂ c ∈ reps, {a | |f a c - f a₀ c| < ε / 6}
  have hWopen : IsOpen W := hU.inter (isOpen_biInter_finset fun c _ =>
    isOpen_lt ((ha c).sub continuous_const).abs continuous_const)
  have hW₀ : a₀ ∈ W := by
    simp [W, ha₀, div_pos hε (by norm_num : (0 : ℝ) < 6)]
  apply hbad
  refine ⟨W, hWopen, ⟨a₀, hW₀⟩, ?_⟩
  intro x hx x' hx' b
  obtain ⟨c, hc, hbc⟩ := mem_iUnion₂.mp (hcover (mem_univ b))
  have hclose (a : A) (has : a ∈ s) : |f a b - f a c| < η :=
    mem_iInter₂.mp hbc a has
  have h₁ := h x hx.1 b c hclose
  have h₂ := h x' hx'.1 b c hclose
  have h₃ : |f x c - f a₀ c| < ε / 6 := mem_iInter₂.mp hx.2 c hc
  have h₄ : |f x' c - f a₀ c| < ε / 6 := mem_iInter₂.mp hx'.2 c hc
  rw [abs_le] at h₁ h₂ ⊢
  rw [abs_lt] at h₃ h₄
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

structure Stage (A : Type*) [TopologicalSpace A] where
  neighborhood : Set A
  isOpen_neighborhood : IsOpen neighborhood
  nonempty_neighborhood : neighborhood.Nonempty
  seen : Finset A

lemma small_oscillation {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [Nonempty A] (f : A → B → ℝ)
    (ha : ∀ b, Continuous (fun a => f a b)) (hb : ∀ a, Continuous (f a))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set A, IsOpen U ∧ U.Nonempty ∧
      ∀ a ∈ U, ∀ a' ∈ U, ∀ b, |f a b - f a' b| ≤ ε := by
  classical
  by_contra hbad
  have select (n : ℕ) (s : Stage A) :
      ∃ a ∈ s.neighborhood, ∃ b c : B,
        (∀ x ∈ s.seen, |f x b - f x c| < 1 / ((n : ℝ) + 1)) ∧
        ε / 3 < |f a b - f a c| :=
    find_separated f ha hb hε hbad s.isOpen_neighborhood s.nonempty_neighborhood s.seen
      (by positivity)
  choose a haU b c hclose hlarge using select
  -- Each stage records a test point and preserves the current separation.
  let next (n : ℕ) (s : Stage A) : Stage A :=
    ⟨s.neighborhood ∩ {x | ε / 3 < |f x (b n s) - f x (c n s)|},
      s.isOpen_neighborhood.inter (isOpen_lt continuous_const
        ((ha (b n s)).sub (ha (c n s))).abs),
      ⟨a n s, haU n s, hlarge n s⟩,
      insert (a n s) s.seen⟩
  let stage : ℕ → Stage A := Nat.rec
    ⟨univ, isOpen_univ, univ_nonempty, ∅⟩ next
  let x (n : ℕ) := a n (stage n)
  let y (n : ℕ) := b n (stage n)
  let z (n : ℕ) := c n (stage n)
  have hanti : Antitone (fun n => (stage n).neighborhood) :=
    antitone_nat_of_succ_le fun n => inter_subset_left
  have hmono : Monotone (fun n => (stage n).seen) :=
    monotone_nat_of_le_succ fun n => Finset.subset_insert _ _
  have htail (n m : ℕ) (hnm : n + 1 ≤ m) :
      |f (x n) (y m) - f (x n) (z m)| < 1 / ((m : ℝ) + 1) ∧
      ε / 3 < |f (x m) (y n) - f (x m) (z n)| := by
    have hxseen : x n ∈ (stage (n + 1)).seen := Finset.mem_insert_self _ _
    have hxaround : x m ∈ (stage (n + 1)).neighborhood := hanti hnm (haU m (stage m))
    exact ⟨hclose m (stage m) (x n) (hmono hnm hxseen), hxaround.2⟩
  -- The three sequences have limits along one ultrafilter extending atTop.
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hlu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let x₀ := (u.map x).lim
  let y₀ := (u.map y).lim
  let z₀ := (u.map z).lim
  have hxlim : Tendsto x u (𝓝 x₀) := (u.map x).le_nhds_lim
  have hylim : Tendsto y u (𝓝 y₀) := (u.map y).le_nhds_lim
  have hzlim : Tendsto z u (𝓝 z₀) := (u.map z).le_nhds_lim
  have tail (n : ℕ) : ∀ᶠ m in (u : Filter ℕ), n + 1 ≤ m :=
    hlu (eventually_ge_atTop (n + 1))
  have hydist (w : A) : Tendsto (fun n => |f w (y n) - f w (z n)|) u
      (𝓝 |f w y₀ - f w z₀|) :=
    ((((hb w).tendsto _).comp hylim).sub (((hb w).tendsto _).comp hzlim)).abs
  have hsmall (n : ℕ) : f (x n) y₀ = f (x n) z₀ := by
    have hle : |f (x n) y₀ - f (x n) z₀| ≤ 0 :=
      le_of_tendsto_of_tendsto (hydist (x n))
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hlu) <|
          (tail n).mono fun m hm => (htail n m hm).1.le
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  have hzero : f x₀ y₀ = f x₀ z₀ := by
    exact tendsto_nhds_unique_of_eventuallyEq (((ha y₀).tendsto _).comp hxlim)
      (((ha z₀).tendsto _).comp hxlim) (Eventually.of_forall hsmall)
  have hfar (n : ℕ) : ε / 3 ≤ |f x₀ (y n) - f x₀ (z n)| :=
    ge_of_tendsto ((((ha (y n)).sub (ha (z n))).abs.tendsto _).comp hxlim) <|
      (tail n).mono fun m hm => (htail n m hm).2.le
  have hfar₀ := ge_of_tendsto (hydist x₀) (Eventually.of_forall hfar)
  rw [hzero, sub_self, abs_zero] at hfar₀
  linarith

end OMA.X_mo_211099

open Set

theorem OMA.solution : type_of% @OMA.S_mo_211099.main := by
  intro G X _ _ _ _ _ _ hminimal hwap x y hxy p hp heq
  let E := OMA.S_mo_211099.envelopingSemigroup G X
  have hE : IsCompact E := isClosed_closure.isCompact
  let : CompactSpace E := isCompact_iff_compactSpace.mp hE
  let : Nonempty X := ⟨x⟩
  obtain ⟨f, hfx, hfy, _⟩ := exists_continuous_zero_one_of_isClosed
    (s := {x}) (t := {y}) isClosed_singleton isClosed_singleton
    (by simpa [Set.disjoint_singleton] using hxy)
  have hx0 : f x = 0 := hfx (mem_singleton x)
  have hy1 : f y = 1 := hfy (mem_singleton y)
  obtain ⟨U, hU, hn, hosc⟩ := OMA.X_mo_211099.small_oscillation
    (fun (a : X) (q : E) => f (q.val a))
    (fun q => f.continuous.comp (hwap q.val q.prop))
    (fun a => f.continuous.comp ((continuous_apply a).comp continuous_subtype_val))
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨v, hvU, hv⟩ := (hminimal (p x)).inter_open_nonempty U hU hn
  obtain ⟨g, rfl⟩ := hv
  let V : Set (X → X) := {q | g • q x ∈ U ∧ g • q y ∈ U}
  have hV : IsOpen V :=
    (hU.preimage ((continuous_const_smul g).comp (continuous_apply x))).inter
      (hU.preimage ((continuous_const_smul g).comp (continuous_apply y)))
  have hpV : p ∈ V := ⟨hvU, heq ▸ hvU⟩
  obtain ⟨q, hqV, ⟨h, rfl⟩⟩ := mem_closure_iff.mp hp V hV hpV
  let inv : E := ⟨fun a => (g * h)⁻¹ • a, subset_closure (mem_range_self (g * h)⁻¹)⟩
  have hbound := hosc (g • h • x) hqV.1 (g • h • y) hqV.2 inv
  change |f ((g * h)⁻¹ • (g • h • x)) - f ((g * h)⁻¹ • (g • h • y))| ≤ _ at hbound
  simp [← mul_smul, hx0, hy1] at hbound
  norm_num at hbound
