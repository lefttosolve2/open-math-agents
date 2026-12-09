import OMAStatements.S_mo_331901
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_331901 Filter Topology

noncomputable def mk (h : ℂ → ℂ) (ha : AnalyticAt ℂ h 0) : O0 :=
  ⟨(h : Germ (𝓝 (0:ℂ)) ℂ), h, ha, rfl⟩

lemma mk_eq {h h' : ℂ → ℂ} {ha : AnalyticAt ℂ h 0} {ha' : AnalyticAt ℂ h' 0}
    (e : h =ᶠ[𝓝 0] h') : mk h ha = mk h' ha' := Subtype.ext (Germ.coe_eq.2 e)

lemma mk_mul {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) :
    mk a ha * mk b hb = mk (fun z => a z * b z) (ha.mul hb) := Subtype.ext rfl

lemma one_eq : (1 : O0) = mk (fun _ => 1) analyticAt_const := Subtype.ext rfl

lemma zero_eq : (0 : O0) = mk (fun _ => 0) analyticAt_const := Subtype.ext rfl

lemma eq_mk (g : O0) : ∃ (h : ℂ → ℂ) (ha : AnalyticAt ℂ h 0), g = mk h ha := by
  obtain ⟨h, ha, e⟩ := g.2
  exact ⟨h, ha, Subtype.ext e.symm⟩

noncomputable def Zg : O0 := mk (fun z => z) analyticAt_id

lemma Zg_pow (n : ℕ) : Zg ^ n = mk (fun z => z ^ n) (analyticAt_id.pow n) := by
  induction n with
  | zero => rw [pow_zero, one_eq]; exact mk_eq (Filter.Eventually.of_forall (fun z => by simp))
  | succ n ih =>
    rw [pow_succ, ih, Zg, mk_mul]
    exact mk_eq (Filter.Eventually.of_forall (fun z => by simp [pow_succ]))

lemma mem_m0 (h : ℂ → ℂ) (ha : AnalyticAt ℂ h 0) : mk h ha ∈ m0 ↔ h 0 = 0 := Iff.rfl

lemma span_eq (h : ℂ → ℂ) (ha : AnalyticAt ℂ h 0) (n : ℕ) (hn : analyticOrderAt h 0 = n) :
    Ideal.span {mk h ha} = Ideal.span {Zg ^ n} := by
  obtain ⟨g, hg, hg0, he⟩ := (ha.analyticOrderAt_eq_natCast).1 hn
  have hev : ∀ᶠ z in 𝓝 (0:ℂ), g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hginv : AnalyticAt ℂ (fun z => (g z)⁻¹) 0 := hg.inv hg0
  apply le_antisymm
  · rw [Ideal.span_singleton_le_span_singleton]
    refine ⟨mk g hg, ?_⟩
    rw [Zg_pow, mk_mul]
    exact mk_eq (he.mono (fun z hz => by simpa using hz))
  · rw [Ideal.span_singleton_le_span_singleton]
    refine ⟨mk (fun z => (g z)⁻¹) hginv, ?_⟩
    rw [mk_mul, Zg_pow]
    exact mk_eq ((he.and hev).mono (fun z hz => by
      obtain ⟨h1, h2⟩ := hz
      simp only [smul_eq_mul, sub_zero] at h1
      show z ^ n = h z * (g z)⁻¹
      rw [h1]; field_simp))

lemma m0_eq : m0 = Ideal.span {Zg} := by
  have hZ : Zg ∈ m0 := (mem_m0 (fun z => z) analyticAt_id).2 rfl
  apply le_antisymm
  · intro g hg
    obtain ⟨h, ha, rfl⟩ := eq_mk g
    have h0 : h 0 = 0 := hg
    by_cases htop : analyticOrderAt h 0 = ⊤
    · have : mk h ha = 0 := by
        rw [zero_eq]
        exact mk_eq (analyticOrderAt_eq_top.1 htop)
      rw [this]; exact Ideal.zero_mem _
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
      have hn0 : n ≠ 0 := by
        rintro rfl
        have := analyticOrderAt_eq_zero.1 hn.symm
        rcases this with h1 | h1
        · exact h1 ha
        · exact h1 h0
      have hmem : mk h ha ∈ Ideal.span {Zg ^ n} := by
        rw [← span_eq h ha n hn.symm]; exact Ideal.mem_span_singleton_self _
      exact (Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self Zg hn0)) hmem
  · exact Ideal.span_le.2 (Set.singleton_subset_iff.2 hZ)

lemma m0_pow (k : ℕ) : m0 ^ k = Ideal.span {Zg ^ k} := by
  rw [m0_eq, Ideal.span_singleton_pow]

lemma dvd_le {k n : ℕ} (hd : Zg ^ k ∣ Zg ^ n) : k ≤ n := by
  by_contra hlt
  have hlt : n < k := not_le.1 hlt
  obtain ⟨w, hw⟩ := hd
  obtain ⟨h, ha, rfl⟩ := eq_mk w
  rw [Zg_pow, Zg_pow, mk_mul] at hw
  have hev : (fun z : ℂ => z ^ n) =ᶠ[𝓝 0] fun z => z ^ k * h z :=
    Germ.coe_eq.1 (congrArg Subtype.val hw)
  have hq : ContinuousAt (fun z : ℂ => 1 - z ^ (k - n) * h z) 0 :=
    continuousAt_const.sub ((continuousAt_id.pow _).mul ha.continuousAt)
  have hq0 : (fun z : ℂ => 1 - z ^ (k - n) * h z) 0 ≠ 0 := by
    simp [zero_pow (show k - n ≠ 0 by omega)]
  have hqev := hq.eventually_ne hq0
  have hall : ∀ᶠ z in 𝓝[≠] (0:ℂ), False := by
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, hqev.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z e1 hq' hz
    have hz' : z ≠ 0 := hz
    have e2 : z ^ k = z ^ n * z ^ (k - n) := by
      rw [← pow_add]; congr 1; omega
    have hzn : z ^ n ≠ 0 := pow_ne_zero _ hz'
    have : z ^ n * (1 - z ^ (k - n) * h z) = 0 := by
      linear_combination e1 + h z * e2
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hzn h1
    · exact hq' h1
  obtain ⟨z, hz⟩ := hall.exists
  exact hz

lemma pullback_Z (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) :
    pullback f hf h0 Zg = mk f hf := Subtype.ext rfl

lemma part1 (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (n : ℕ)
    (hn : analyticOrderAt f 0 = n) :
    Ideal.map (pullback f hf h0) m0 = m0 ^ n ∧
      ∀ k : ℕ, Ideal.map (pullback f hf h0) m0 ≤ m0 ^ k ↔ k ≤ n := by
  have key : Ideal.map (pullback f hf h0) m0 = m0 ^ n := by
    rw [m0_eq, Ideal.map_span, Set.image_singleton, pullback_Z, span_eq f hf n hn,
      ← Ideal.span_singleton_pow]
  refine ⟨key, fun k => ?_⟩
  rw [key, m0_pow, m0_pow, Ideal.span_singleton_le_span_singleton]
  exact ⟨dvd_le, fun h => pow_dvd_pow _ h⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_331901.main := by
  refine ⟨fun f hf h0 n hn => OMA_Helpers.part1 f hf h0 n hn, ?_⟩
  intro r hr hf h0
  have hn : analyticOrderAt (fun z : ℂ => z ^ r) 0 = r :=
    (hf.analyticOrderAt_eq_natCast (n := r)).2
      ⟨fun _ => 1, analyticAt_const, one_ne_zero,
        Filter.Eventually.of_forall (fun z => by simp)⟩
  exact (OMA_Helpers.part1 _ hf h0 r hn).1
