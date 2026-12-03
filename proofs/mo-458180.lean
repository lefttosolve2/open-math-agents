import OMAStatements.S_mo_458180
import Mathlib

open Filter Topology ZeroAtInfty OMA.S_mo_458180

lemma c0mk (g : ℕ → ℝ) (h : Tendsto g atTop (𝓝 0)) : ∃ x : C₀(ℕ, ℂ), ∀ n, x n = (g n : ℂ) :=
  ⟨⟨⟨fun n => (g n : ℂ), continuous_of_discreteTopology⟩, by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact (Complex.continuous_ofReal.tendsto 0).comp h⟩, fun _ => rfl⟩

lemma c0tre (x : C₀(ℕ, ℂ)) : Tendsto (fun n => (x n).re) atTop (𝓝 0) := by
  have h := x.zero_at_infty'
  rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h
  exact (Complex.continuous_re.tendsto 0).comp h

lemma c0sa (x : C₀(ℕ, ℂ)) (g : ℕ → ℝ) (h : ∀ n, x n = (g n : ℂ)) : IsSelfAdjoint x := by
  show star x = x
  ext n
  show star (x n) = x n
  rw [h]
  exact Complex.conj_ofReal _

lemma c0im (x : C₀(ℕ, ℂ)) (h : IsSelfAdjoint x) (n : ℕ) : (x n).im = 0 :=
  Complex.conj_eq_iff_im.1 (congrArg (fun f : C₀(ℕ, ℂ) => f n) h)

lemma sqre (w : ℂ) : 0 ≤ (star w * w).re := by
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]

lemma c0re (a b : C₀(ℕ, ℂ)) (h : LE' a b) (n : ℕ) : (a n).re ≤ (b n).re := by
  obtain ⟨z, hz⟩ := h
  have e : b n - a n = star (z n) * z n := congrArg (fun f : C₀(ℕ, ℂ) => f n) hz
  have h := sqre (z n)
  rw [← e, Complex.sub_re] at h
  linarith

lemma c0le (a b : C₀(ℕ, ℂ)) (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (h : ∀ n, (a n).re ≤ (b n).re) : LE' a b := by
  obtain ⟨z, hz⟩ := c0mk (fun n => Real.sqrt ((b n).re - (a n).re))
    (by simpa using ((c0tre b).sub (c0tre a)).sqrt)
  refine ⟨z, ?_⟩
  ext n
  show b n - a n = star (z n) * z n
  simp only [hz]
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (sub_nonneg.2 (h n))]
  apply Complex.ext <;> simp [c0im a ha, c0im b hb]

lemma uev (x y : Unitization ℂ C₀(ℕ, ℂ)) (h : LE' x y) (n : ℕ) :
    (x.fst + x.snd n).re ≤ (y.fst + y.snd n).re := by
  obtain ⟨z, hz⟩ := h
  have e : y = star z * z + x := by rw [← hz, sub_add_cancel]
  subst e
  have key : (star z * z + x).fst + (star z * z + x).snd n
      = star (z.fst + z.snd n) * (z.fst + z.snd n) + (x.fst + x.snd n) := by
    show (star z.fst * z.fst + x.fst) + (star z.fst * z.snd n + z.fst * star (z.snd n)
      + star (z.snd n) * z.snd n + x.snd n) = _
    rw [star_add]
    ring
  rw [key, Complex.add_re (star _ * _)]
  linarith [sqre (z.fst + z.snd n)]

lemma uproj (w : Unitization ℂ C₀(ℕ, ℂ)) (h1 : w.fst = 1)
    (h2 : ∀ n, w.snd n = 0 ∨ w.snd n = -1) : w = star w * w := by
  refine Unitization.ext ?_ (ZeroAtInftyContinuousMap.ext fun n => ?_)
  · show w.fst = star w.fst * w.fst
    simp [h1]
  · show w.snd n = star w.fst * w.snd n + w.fst * star (w.snd n) + star (w.snd n) * w.snd n
    rcases h2 n with h | h <;> norm_num [h1, h]

lemma uinr (a b : C₀(ℕ, ℂ)) (h : LE' a b) :
    LE' (a : Unitization ℂ C₀(ℕ, ℂ)) (b : Unitization ℂ C₀(ℕ, ℂ)) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨(z : Unitization ℂ C₀(ℕ, ℂ)), ?_⟩
  rw [← Unitization.inr_star, ← Unitization.inr_mul, ← hz]
  exact Unitization.ext (by show (0 : ℂ) - 0 = 0; simp) rfl

lemma evz (g : ℕ → ℝ) (k : ℕ) (h : ∀ n, k ≤ n → g n = 0) : Tendsto g atTop (𝓝 0) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun n hn => (h n hn).symm⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458180.main) := by
  intro H
  have hP : PropStar C₀(ℕ, ℂ) := by
    intro ι _ _ _ f b hf hb _ hfb
    have bdd : ∀ n, BddAbove (Set.range fun i => (f i n).re) := fun n =>
      ⟨(b n).re, by rintro _ ⟨i, rfl⟩; exact c0re _ _ (hfb i) n⟩
    have i0 : ι := Classical.choice inferInstance
    obtain ⟨s, hs⟩ := c0mk (fun n => ⨆ i, (f i n).re)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le (c0tre (f i0)) (c0tre b)
        (fun n => le_ciSup (bdd n) i0) (fun n => ciSup_le fun i => c0re _ _ (hfb i) n))
    have hsre : ∀ n, (s n).re = ⨆ i, (f i n).re := fun n => by
      rw [hs]; exact Complex.ofReal_re _
    have hss : IsSelfAdjoint s := c0sa s _ hs
    refine ⟨s, hss, fun i => c0le _ _ (hf i) hss fun n => ?_,
      fun t ht h => c0le _ _ hss ht fun n => ?_⟩
    · rw [hsre]; exact le_ciSup (bdd n) i
    · rw [hsre]; exact ciSup_le fun i => c0re _ _ (h i) n
  have M := H C₀(ℕ, ℂ) hP
  unfold MonotoneComplete at M
  have he : ∀ k : ℕ, ∃ x : C₀(ℕ, ℂ), ∀ n,
      x n = ((if n % 2 = 0 ∧ n < k then 1 else 0 : ℝ) : ℂ) := fun k =>
    c0mk (fun n => if n % 2 = 0 ∧ n < k then 1 else 0)
      (evz _ k fun n _ => if_neg (by omega))
  have hq : ∀ m : ℕ, ∃ x : C₀(ℕ, ℂ), ∀ n,
      x n = ((if n % 2 = 1 ∧ n < m then -1 else 0 : ℝ) : ℂ) := fun m =>
    c0mk (fun n => if n % 2 = 1 ∧ n < m then -1 else 0)
      (evz _ m fun n _ => if_neg (by omega))
  choose e he using he
  choose q hq using hq
  have mono : ∀ i j, i ≤ j → LE' (e i) (e j) := fun i j h =>
    c0le _ _ (c0sa _ _ (he i)) (c0sa _ _ (he j)) fun n => by
      simp only [he, Complex.ofReal_re]
      split_ifs <;> first | (exfalso; omega) | norm_num
  obtain ⟨s, -, hub, hl⟩ := M ℕ (fun k => (e k : Unitization ℂ C₀(ℕ, ℂ)))
    (fun k => by
      show star (e k : Unitization ℂ C₀(ℕ, ℂ)) = (e k : Unitization ℂ C₀(ℕ, ℂ))
      rw [← Unitization.inr_star, (c0sa _ _ (he k)).star_eq])
    (fun i j h => uinr _ _ (mono i j h))
    ⟨1, fun k => by
      show ‖(e k : Unitization ℂ C₀(ℕ, ℂ))‖ ≤ 1
      rw [Unitization.norm_inr, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le zero_le_one]
      intro n
      show ‖e k n‖ ≤ 1
      simp only [he]
      split_ifs <;> simp⟩
  let t : ℕ → Unitization ℂ C₀(ℕ, ℂ) := fun m =>
    Unitization.inl 1 + (q m : Unitization ℂ C₀(ℕ, ℂ))
  have tsa : ∀ m, IsSelfAdjoint (t m) := fun m => by
    show star (Unitization.inl 1 + (q m : Unitization ℂ C₀(ℕ, ℂ)))
      = Unitization.inl 1 + (q m : Unitization ℂ C₀(ℕ, ℂ))
    rw [star_add, ← Unitization.inl_star, ← Unitization.inr_star, star_one,
      (c0sa _ _ (hq m)).star_eq]
  have ub : ∀ m k, LE' (e k : Unitization ℂ C₀(ℕ, ℂ)) (t m) := fun m k => by
    refine ⟨t m - (e k : Unitization ℂ C₀(ℕ, ℂ)), uproj _ ?_ fun n => ?_⟩
    · show ((1 : ℂ) + 0) - 0 = 1
      simp
    · show (0 + q m n) - e k n = 0 ∨ (0 + q m n) - e k n = -1
      simp only [he, hq]
      split_ifs <;> first | (exfalso; omega) | norm_num
  have lo : ∀ n, n % 2 = 0 → 1 ≤ (s.fst + s.snd n).re := fun n hn => by
    have h := uev (e (n+1) : Unitization ℂ C₀(ℕ, ℂ)) s (hub (n+1)) n
    have h0 : (e (n+1) : Unitization ℂ C₀(ℕ, ℂ)).fst
        + (e (n+1) : Unitization ℂ C₀(ℕ, ℂ)).snd n = 1 := by
      show 0 + e (n+1) n = 1
      simp [he, hn]
    rw [h0] at h
    simpa using h
  have hi : ∀ n, n % 2 = 1 → (s.fst + s.snd n).re ≤ 0 := fun n hn => by
    have h := uev s (t (n+1)) (hl _ (tsa (n+1)) (ub (n+1))) n
    have h0 : (t (n+1)).fst + (t (n+1)).snd n = 0 := by
      show ((1 : ℂ) + 0) + (0 + q (n+1) n) = 0
      simp [hq, hn]
    rw [h0] at h
    simpa using h
  have lim : ∀ g : ℕ → ℕ, Tendsto g atTop atTop →
      Tendsto (fun j => (s.fst + s.snd (g j)).re) atTop (𝓝 s.fst.re) := fun g hg => by
    simpa using ((c0tre s.snd).comp hg).const_add s.fst.re
  have h1 : 1 ≤ s.fst.re := ge_of_tendsto'
    (lim (fun j => 2 * j) (tendsto_atTop_mono (fun j => show j ≤ 2 * j by omega) tendsto_id))
    fun j => lo (2 * j) (by omega)
  have h2 : s.fst.re ≤ 0 := le_of_tendsto'
    (lim (fun j => 2 * j + 1)
      (tendsto_atTop_mono (fun j => show j ≤ 2 * j + 1 by omega) tendsto_id))
    fun j => hi (2 * j + 1) (by omega)
  linarith
