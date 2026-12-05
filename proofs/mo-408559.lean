import OMAStatements.S_mo_408559
open OMA.S_mo_408559
open scoped ContDiff Manifold
namespace OMAAux_S_mo_408559
open scoped ContDiff Manifold

def Cs : Set (ℝ × ℝ) := Set.univ ×ˢ Set.range (Int.cast : ℤ → ℝ) ∪ {((0:ℝ), (1/2 : ℝ))}

lemma Cs_closed : IsClosed Cs :=
  (isClosed_univ.prod Int.isClosedEmbedding_coe_real.isClosed_range).union isClosed_singleton

def Ms : TopologicalSpace.Opens (ℝ × ℝ) := ⟨Csᶜ, Cs_closed.isOpen_compl⟩

lemma memMs (t y : ℝ) : (t, y) ∈ Ms ↔ (∀ n : ℤ, (n:ℝ) ≠ y) ∧ ¬ (t = 0 ∧ y = 1/2) := by
  show (t, y) ∈ Csᶜ ↔ _
  unfold Cs
  simp [Prod.ext_iff]
  exact and_comm

def GoodY (t y : ℝ) : Prop := (∀ n : ℤ, (n:ℝ) ≠ y) ∧ ¬ (t = 0 ∧ y = 1/2)

lemma affine_move (a b : ℝ) (g : ℝ → ℝ)
    (hg : ∀ y, GoodY a y → GoodY b (g y) ∧
      ∃ c d : ℝ, ∀ᶠ z in nhds y, g z = c * z + d) :
    ∃ φ : Ms → Ms, (∀ p : Ms, p.1.1 = a → φ p ∈ (fun q : Ms => q.1.1) ⁻¹' {b} ∧
        (φ p).1.2 = g p.1.2) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ ((fun q : Ms => q.1.1) ⁻¹' {a}) := by
  classical
  let φ : Ms → Ms := fun p => if h : (b, g p.1.2) ∈ Ms then ⟨_, h⟩ else p
  have hmem : ∀ p : Ms, p.1.1 = a → (b, g p.1.2) ∈ Ms := by
    intro p hp
    have h : (p.1.1, p.1.2) ∈ Ms := p.2
    rw [memMs, hp] at h
    rw [memMs]
    exact (hg _ h).1
  have hφ : ∀ p : Ms, p.1.1 = a → (φ p).1 = (b, g p.1.2) := by
    intro p hp
    simp only [φ, dif_pos (hmem p hp)]
  refine ⟨φ, fun p hp => ?_, ?_⟩
  · refine ⟨?_, by rw [hφ p hp]⟩
    show (φ p).1.1 = b
    rw [hφ p hp]
  · intro p hp
    have hpa : p.1.1 = a := hp
    have h : (p.1.1, p.1.2) ∈ Ms := p.2
    rw [memMs, hpa] at h
    obtain ⟨c, d, hcd⟩ := (hg _ h).2
    let A : ℝ × ℝ → ℝ × ℝ := fun q => (b, c * q.2 + d)
    have hA : ContDiff ℝ ∞ A :=
      contDiff_const.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : Ms => A q.1) p := by
      exact (hA.contMDiff _).comp p (contMDiff_subtype_val _)
    have hev : ∀ᶠ q : Ms in nhds p, g q.1.2 = c * q.1.2 + d := by
      have : Filter.Tendsto (fun q : Ms => q.1.2) (nhds p) (nhds p.1.2) :=
        (continuous_snd.comp continuous_subtype_val).tendsto p
      exact this.eventually hcd
    have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : Ms => (φ q).1)
        ((fun q : Ms => q.1.1) ⁻¹' {a}) p := by
      refine h1.contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with q hq hqa
        rw [hφ q hqa, hq]
      · rw [hφ p hpa, hev.self_of_nhds]
    exact (ContMDiffWithinAt.subtypeVal_comp_iff Ms φ _ p).mp h2
lemma diffeo_fib (a b : ℝ) (g h : ℝ → ℝ)
    (hg : ∀ y, GoodY a y → GoodY b (g y) ∧ ∃ c d : ℝ, ∀ᶠ z in nhds y, g z = c * z + d)
    (hh : ∀ y, GoodY b y → GoodY a (h y) ∧ ∃ c d : ℝ, ∀ᶠ z in nhds y, h z = c * z + d)
    (h1 : ∀ y, GoodY a y → h (g y) = y) (h2 : ∀ y, GoodY b y → g (h y) = y) :
    ∃ φ ψ : Ms → Ms,
      Set.MapsTo φ ((fun q : Ms => q.1.1) ⁻¹' {a}) ((fun q : Ms => q.1.1) ⁻¹' {b}) ∧
      Set.MapsTo ψ ((fun q : Ms => q.1.1) ⁻¹' {b}) ((fun q : Ms => q.1.1) ⁻¹' {a}) ∧
      Set.LeftInvOn ψ φ ((fun q : Ms => q.1.1) ⁻¹' {a}) ∧
      Set.LeftInvOn φ ψ ((fun q : Ms => q.1.1) ⁻¹' {b}) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ ((fun q : Ms => q.1.1) ⁻¹' {a}) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ ((fun q : Ms => q.1.1) ⁻¹' {b}) := by
  obtain ⟨φ, p1, s1⟩ := affine_move a b g hg
  obtain ⟨ψ, p2, s2⟩ := affine_move b a h hh
  have good : ∀ p : Ms, ∀ t, p.1.1 = t → GoodY t p.1.2 := by
    intro p t ht
    have hp : (p.1.1, p.1.2) ∈ Ms := p.2
    rw [memMs, ht] at hp
    exact hp
  have inv : ∀ (a b : ℝ) (g h : ℝ → ℝ) (φ ψ : Ms → Ms),
      (∀ p : Ms, p.1.1 = a → φ p ∈ (fun q : Ms => q.1.1) ⁻¹' {b} ∧ (φ p).1.2 = g p.1.2) →
      (∀ p : Ms, p.1.1 = b → ψ p ∈ (fun q : Ms => q.1.1) ⁻¹' {a} ∧ (ψ p).1.2 = h p.1.2) →
      (∀ y, GoodY a y → h (g y) = y) →
      Set.LeftInvOn ψ φ ((fun q : Ms => q.1.1) ⁻¹' {a}) := by
    intro a b g h φ ψ p1 p2 h1 p hp
    have q1 := p1 p hp
    have q2 := p2 (φ p) q1.1
    apply Subtype.ext
    apply Prod.ext
    · exact q2.1.trans (Eq.symm hp)
    · rw [q2.2, q1.2, h1 _ (good p a hp)]
  exact ⟨φ, ψ, fun p hp => (p1 p hp).1, fun p hp => (p2 p hp).1,
    inv a b g h φ ψ p1 p2 h1, inv b a h g ψ φ p2 p1 h2, s1, s2⟩

noncomputable def g0 (y : ℝ) : ℝ := if y < 0 then y else if y < 2 then y / 2 else y - 1
noncomputable def h0 (z : ℝ) : ℝ := if z < 0 then z else if z < 1 then 2 * z else z + 1

lemma notint (y : ℝ) (m : ℤ) (h1 : (m:ℝ) < y) (h2 : y < m + 1) : ∀ n : ℤ, (n:ℝ) ≠ y := by
  intro n hn
  rw [← hn] at h1 h2
  have a : m < n := by exact_mod_cast h1
  have b : n < m + 1 := by exact_mod_cast h2
  omega

lemma g0_good (a : ℝ) (ha : a ≠ 0) (y : ℝ) (hy : GoodY a y) :
    GoodY 0 (g0 y) ∧ ∃ c d : ℝ, ∀ᶠ z in nhds y, g0 z = c * z + d := by
  have n0 : y ≠ 0 := fun e => hy.1 0 (by simp [e])
  have n1 : y ≠ 1 := fun e => hy.1 1 (by simp [e])
  have n2 : y ≠ 2 := fun e => hy.1 2 (by simp [e])
  rcases lt_or_gt_of_ne n0 with h | h
  · refine ⟨?_, 1, 0, ?_⟩
    · have e : g0 y = y := if_pos h
      rw [e]
      exact ⟨hy.1, fun ⟨_, e'⟩ => by linarith⟩
    · filter_upwards [Iio_mem_nhds h] with z hz
      rw [g0, if_pos (show z < 0 from hz)]; ring
  rcases lt_or_gt_of_ne n2 with h' | h'
  · refine ⟨?_, 1/2, 0, ?_⟩
    · have e : g0 y = y / 2 := by rw [g0, if_neg (not_lt.mpr h.le), if_pos h']
      rw [e]
      refine ⟨notint _ 0 (by push_cast; linarith) (by push_cast; linarith), fun ⟨_, e'⟩ => ?_⟩
      exact n1 (by linarith)
    · filter_upwards [Ioo_mem_nhds h h'] with z hz
      rw [g0, if_neg (not_lt.mpr hz.1.le), if_pos hz.2]; ring
  · refine ⟨?_, 1, -1, ?_⟩
    · have e : g0 y = y - 1 := by
        rw [g0, if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h'.le)]
      rw [e]
      refine ⟨fun n hn => hy.1 (n+1) (by push_cast; linarith), fun ⟨_, e'⟩ => by linarith⟩
    · filter_upwards [Ioi_mem_nhds h'] with z hz
      have hz' : (2:ℝ) < z := hz
      rw [g0, if_neg (by linarith), if_neg (by linarith)]; ring

lemma h0_good (b : ℝ) (hb : b ≠ 0) (y : ℝ) (hy : GoodY 0 y) :
    GoodY b (h0 y) ∧ ∃ c d : ℝ, ∀ᶠ z in nhds y, h0 z = c * z + d := by
  have n0 : y ≠ 0 := fun e => hy.1 0 (by simp [e])
  have n1 : y ≠ 1 := fun e => hy.1 1 (by simp [e])
  have nh : y ≠ 1/2 := fun e => hy.2 ⟨rfl, e⟩
  have mk : ∀ w : ℝ, (∀ n : ℤ, (n:ℝ) ≠ w) → GoodY b w := fun w hw => ⟨hw, fun e => hb e.1⟩
  rcases lt_or_gt_of_ne n0 with h | h
  · refine ⟨?_, 1, 0, ?_⟩
    · have e : h0 y = y := if_pos h
      rw [e]; exact mk _ hy.1
    · filter_upwards [Iio_mem_nhds h] with z hz
      rw [h0, if_pos (show z < 0 from hz)]; ring
  rcases lt_or_gt_of_ne n1 with h' | h'
  · refine ⟨?_, 2, 0, ?_⟩
    · have e : h0 y = 2 * y := by rw [h0, if_neg (not_lt.mpr h.le), if_pos h']
      rw [e]
      apply mk
      rcases lt_or_gt_of_ne nh with k | k
      · exact notint _ 0 (by push_cast; linarith) (by push_cast; linarith)
      · exact notint _ 1 (by push_cast; linarith) (by push_cast; linarith)
    · filter_upwards [Ioo_mem_nhds h h'] with z hz
      rw [h0, if_neg (not_lt.mpr hz.1.le), if_pos hz.2]; ring
  · refine ⟨?_, 1, 1, ?_⟩
    · have e : h0 y = y + 1 := by
        rw [h0, if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h'.le)]
      rw [e]
      exact mk _ (fun n hn => hy.1 (n-1) (by push_cast; linarith))
    · filter_upwards [Ioi_mem_nhds h'] with z hz
      have hz' : (1:ℝ) < z := hz
      rw [h0, if_neg (by linarith), if_neg (by linarith)]; ring

lemma hg0 (y : ℝ) (h1 : y ≠ 0) (h2 : y ≠ 2) : h0 (g0 y) = y := by
  rcases lt_or_gt_of_ne h1 with h | h
  · have e : g0 y = y := if_pos h
    rw [e]; exact if_pos h
  rcases lt_or_gt_of_ne h2 with h' | h'
  · have e : g0 y = y / 2 := by rw [g0, if_neg (not_lt.mpr h.le), if_pos h']
    rw [e, h0, if_neg (by linarith), if_pos (by linarith)]; ring
  · have e : g0 y = y - 1 := by
      rw [g0, if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h'.le)]
    rw [e, h0, if_neg (by linarith), if_neg (by linarith)]; ring

lemma gh0 (y : ℝ) (h1 : y ≠ 0) (h2 : y ≠ 1) : g0 (h0 y) = y := by
  rcases lt_or_gt_of_ne h1 with h | h
  · have e : h0 y = y := if_pos h
    rw [e]; exact if_pos h
  rcases lt_or_gt_of_ne h2 with h' | h'
  · have e : h0 y = 2 * y := by rw [h0, if_neg (not_lt.mpr h.le), if_pos h']
    rw [e, g0, if_neg (by linarith), if_pos (by linarith)]; ring
  · have e : h0 y = y + 1 := by
      rw [h0, if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h'.le)]
    rw [e, g0, if_neg (by linarith), if_neg (by linarith)]; ring
theorem main_aux : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E M)
    (_ : IsManifold 𝓘(ℝ, E) ∞ M) (_ : T2Space M) (_ : SecondCountableTopology M)
    (E' : Type) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E')
    (_ : FiniteDimensional ℝ E') (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace E' N)
    (_ : IsManifold 𝓘(ℝ, E') ∞ N) (_ : T2Space N) (_ : SecondCountableTopology N)
    (f : M → N),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f ∧
    (∀ x : M, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x)) ∧
    (∀ a b : N, AreDiffeomorphic (E := E) (f ⁻¹' {a}) (f ⁻¹' {b})) ∧
    ¬ IsSmoothFiberBundle (E := E) (E' := E') f  := by
  let f : Ms → ℝ := fun p => p.1.1
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ f :=
    (contDiff_fst.contMDiff (n := ∞)).comp contMDiff_subtype_val
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, Ms, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ℝ, inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f, hf, ?_, ?_, ?_⟩
  · intro p
    classical
    have hp : (p.1.1, p.1.2) ∈ Ms := p.2
    have hev : ∀ᶠ t in nhds p.1.1, (t, p.1.2) ∈ Ms := by
      have : Continuous (fun t : ℝ => (t, p.1.2)) := continuous_id.prodMk continuous_const
      exact (Ms.2.preimage this).mem_nhds hp
    let s : ℝ → Ms := fun t => if h : (t, p.1.2) ∈ Ms then ⟨_, h⟩ else p
    have hs : ∀ᶠ t in nhds p.1.1, (s t).1 = (t, p.1.2) := by
      filter_upwards [hev] with t ht
      simp only [s, dif_pos ht]
    have hsp : s p.1.1 = p := by
      apply Subtype.ext
      rw [hs.self_of_nhds]
    have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ s p.1.1 := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t => (s t).1) p.1.1 := by
        have : ContDiff ℝ ∞ (fun t : ℝ => (t, p.1.2)) := contDiff_id.prodMk contDiff_const
        exact (this.contMDiff _).congr_of_eventuallyEq hs
      exact (ContMDiffWithinAt.subtypeVal_comp_iff Ms s Set.univ p.1.1).mp h1
    have hfs : f ∘ s =ᶠ[nhds p.1.1] id := by
      filter_upwards [hs] with t ht
      show (s t).1.1 = t
      rw [ht]
    have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) f (s p.1.1) :=
      (hf _).mdifferentiableAt (by simp)
    have hsd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) s p.1.1 := hsm.mdifferentiableAt (by simp)
    have key := mfderiv_comp p.1.1 hfd hsd
    rw [hfs.mfderiv_eq, mfderiv_id, hsp] at key
    intro v
    exact ⟨mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) s p.1.1 v, (DFunLike.congr_fun key v).symm⟩
  · intro a b
    unfold AreDiffeomorphic
    have idc : ∀ a b : ℝ, (∀ y, GoodY a y → GoodY b y) → ∀ y, GoodY a y →
        GoodY b (id y) ∧ ∃ c d : ℝ, ∀ᶠ z in nhds y, id z = c * z + d :=
      fun a b h y hy => ⟨h y hy, 1, 0, Filter.Eventually.of_forall (fun z => by simp)⟩
    have nz : ∀ (a y : ℝ), GoodY a y → y ≠ 0 ∧ y ≠ 1 ∧ y ≠ 2 := fun a y hy =>
      ⟨fun e => hy.1 0 (by simp [e]), fun e => hy.1 1 (by simp [e]), fun e => hy.1 2 (by simp [e])⟩
    by_cases hab : a = b
    · subst hab
      exact diffeo_fib a a id id (idc a a fun _ h => h) (idc a a fun _ h => h)
        (fun _ _ => rfl) (fun _ _ => rfl)
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun e => hab e.symm
      exact diffeo_fib 0 b h0 g0 (h0_good b hb) (g0_good b hb)
        (fun y hy => gh0 y (nz _ _ hy).1 (nz _ _ hy).2.1)
        (fun y hy => hg0 y (nz _ _ hy).1 (nz _ _ hy).2.2)
    by_cases hb : b = 0
    · subst hb
      exact diffeo_fib a 0 g0 h0 (g0_good a ha) (h0_good a ha)
        (fun y hy => hg0 y (nz _ _ hy).1 (nz _ _ hy).2.2)
        (fun y hy => gh0 y (nz _ _ hy).1 (nz _ _ hy).2.1)
    exact diffeo_fib a b id id (idc a b fun _ h => ⟨h.1, fun e => hb e.1⟩)
      (idc b a fun _ h => ⟨h.1, fun e => ha e.1⟩) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro hbun
    obtain ⟨EF, _, _, _, F, _, _, _, e, h0b, _, _⟩ := hbun 0
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp e.open_baseSet 0 h0b
    have hsrc : ∀ p : Ms, p.1.1 ∈ e.baseSet → p ∈ e.source := fun p hp => e.mem_source.mpr hp
    have seg : ∀ c : unitInterval → ℝ × ℝ, Continuous c → ∀ (hc : ∀ s, c s ∈ Ms),
        (∀ s, (c s).1 ∈ e.baseSet) →
        Joined (e ⟨c 0, hc 0⟩).2 (e ⟨c 1, hc 1⟩).2 := by
      intro c hcc hc hb
      have h1 : Continuous (fun s => (⟨c s, hc s⟩ : Ms)) := hcc.subtype_mk _
      have h2 : Continuous (fun s => e (⟨c s, hc s⟩ : Ms)) :=
        e.toOpenPartialHomeomorph.continuousOn.comp_continuous h1 (fun s => hsrc _ (hb s))
      exact ⟨⟨⟨fun s => (e ⟨c s, hc s⟩).2, continuous_snd.comp h2⟩, rfl, rfl⟩⟩
    set t1 : ℝ := δ / 2 with ht1
    have ht1pos : 0 < t1 := by positivity
    have hb : ∀ t : ℝ, 0 ≤ t → t ≤ t1 → t ∈ e.baseSet := by
      intro t h1 h2
      apply hball
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg h1]
      linarith
    have ni : ∀ y : ℝ, 0 < y → y < 1 → ∀ n : ℤ, (n:ℝ) ≠ y := fun y h1 h2 =>
      notint y 0 (by simpa using h1) (by simpa using h2)
    let c1 : unitInterval → ℝ × ℝ := fun s => ((s:ℝ) * t1, 1/4)
    let c2 : unitInterval → ℝ × ℝ := fun s => (t1, 1/4 + (s:ℝ) * (1/2))
    let c3 : unitInterval → ℝ × ℝ := fun s => ((1 - (s:ℝ)) * t1, 3/4)
    have m1 : ∀ s, c1 s ∈ Ms := by
      intro s
      rw [memMs]
      exact ⟨ni _ (by norm_num) (by norm_num), fun h => by norm_num at h⟩
    have m3 : ∀ s, c3 s ∈ Ms := by
      intro s
      rw [memMs]
      exact ⟨ni _ (by norm_num) (by norm_num), fun h => by norm_num at h⟩
    have m2 : ∀ s, c2 s ∈ Ms := by
      intro s
      rw [memMs]
      have a := s.2.1
      have b := s.2.2
      exact ⟨ni _ (by linarith) (by linarith), fun h => ht1pos.ne' h.1⟩
    have j1 := seg c1 ((continuous_subtype_val.mul continuous_const).prodMk continuous_const) m1
      (fun s => hb _ (mul_nonneg s.2.1 ht1pos.le) (mul_le_of_le_one_left ht1pos.le s.2.2))
    have j2 := seg c2 (continuous_const.prodMk
      (continuous_const.add (continuous_subtype_val.mul continuous_const))) m2
      (fun s => hb _ ht1pos.le le_rfl)
    have j3 := seg c3 (((continuous_const.sub continuous_subtype_val).mul continuous_const).prodMk
      continuous_const) m3
      (fun s => hb _ (mul_nonneg (sub_nonneg.mpr s.2.2) ht1pos.le)
        (mul_le_of_le_one_left ht1pos.le (by linarith [s.2.1])))
    have p0m : ((0:ℝ), (1/4:ℝ)) ∈ Ms := by
      rw [memMs]
      exact ⟨ni _ (by norm_num) (by norm_num), fun h => by norm_num at h⟩
    have qm : ((0:ℝ), (3/4:ℝ)) ∈ Ms := by
      rw [memMs]
      exact ⟨ni _ (by norm_num) (by norm_num), fun h => by norm_num at h⟩
    set p0 : Ms := ⟨_, p0m⟩ with hp0
    set q : Ms := ⟨_, qm⟩ with hq
    have e10 : (⟨c1 0, m1 0⟩ : Ms) = p0 := by
      apply Subtype.ext; simp [c1, p0]
    have e11 : (⟨c1 1, m1 1⟩ : Ms) = ⟨c2 0, m2 0⟩ := by
      apply Subtype.ext; simp [c1, c2]
    have e21 : (⟨c2 1, m2 1⟩ : Ms) = ⟨c3 0, m3 0⟩ := by
      apply Subtype.ext
      show c2 1 = c3 0
      simp [c2, c3]; norm_num
    have e31 : (⟨c3 1, m3 1⟩ : Ms) = q := by
      apply Subtype.ext; simp [c3, q]
    rw [e10, e11] at j1
    rw [e21] at j2
    rw [e31] at j3
    obtain ⟨γ⟩ := (j1.trans j2).trans j3
    have htar : ∀ s, ((0:ℝ), γ s) ∈ e.target := fun s => e.mem_target.mpr h0b
    have hσ : Continuous (fun s => e.toOpenPartialHomeomorph.symm ((0:ℝ), γ s)) :=
      e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (continuous_const.prodMk γ.continuous) htar
    set σ := fun s => e.toOpenPartialHomeomorph.symm ((0:ℝ), γ s) with hσd
    have hfσ : ∀ s, (σ s).1.1 = 0 := fun s => e.proj_symm_apply (htar s)
    have hend : ∀ (x : Ms), x.1.1 = 0 → e.toOpenPartialHomeomorph.symm ((0:ℝ), (e x).2) = x := by
      intro x hx
      have hxs : x ∈ e.source := hsrc x (hx ▸ h0b)
      have : e x = ((0:ℝ), (e x).2) := by
        apply Prod.ext
        · exact (e.coe_fst hxs).trans hx
        · rfl
      rw [← this]
      exact e.toOpenPartialHomeomorph.left_inv hxs
    have s0 : σ 0 = p0 := by
      simp only [σ, γ.source]
      exact hend p0 rfl
    have s1 : σ 1 = q := by
      simp only [σ, γ.target]
      exact hend q rfl
    have hy : Continuous (fun s => (σ s).1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp hσ)
    have : (1/2:ℝ) ∈ Set.range (fun s => (σ s).1.2) := by
      apply mem_range_of_exists_le_of_exists_ge hy
      · exact ⟨0, by simp only [s0, p0]; norm_num⟩
      · exact ⟨1, by simp only [s1, q]; norm_num⟩
    obtain ⟨s, hs⟩ := this
    have hm : ((σ s).1.1, (σ s).1.2) ∈ Ms := (σ s).2
    rw [memMs] at hm
    exact hm.2 ⟨hfσ s, hs⟩
end OMAAux_S_mo_408559

theorem OMA.solution : type_of% @OMA.S_mo_408559.main := by exact @OMAAux_S_mo_408559.main_aux
