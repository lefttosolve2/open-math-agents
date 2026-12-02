import OMAStatements.S_mo_315335
import Mathlib

namespace OMA.X315335
open ZeroAtInfty Topology

variable {K : Type} [TopologicalSpace K] [LocallyCompactSpace K] [T2Space K]

lemma apply_le (f : C₀(K, ℝ)) (x : K) : |f x| ≤ ‖f‖ := by
  have := (f.toBCF).norm_coe_le_norm x
  rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at this
  simpa [Real.norm_eq_abs] using this

lemma norm_le_of (f : C₀(K, ℝ)) (C : ℝ) (hC : 0 ≤ C) (h : ∀ x, |f x| ≤ C) : ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 (fun x => by simpa [Real.norm_eq_abs] using h x)

lemma bump (k : K) (W : Set K) (hW : IsOpen W) (hk : k ∈ W) :
    ∃ C ∈ 𝓝 k, ∃ χ : C₀(K, ℝ), (∀ x ∈ C, χ x = 1) ∧ (∀ x ∉ W, χ x = 0) ∧
      ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨C, hC, hkC, hCW⟩ := exists_compact_subset hW hk
  obtain ⟨f, hf1, hf0, hfc, hfI⟩ := exists_continuous_one_zero_of_isCompact hC hW.isClosed_compl
    (Set.disjoint_compl_right_iff_subset.2 hCW)
  refine ⟨C, mem_interior_iff_mem_nhds.1 hkC, ⟨f, hfc.is_zero_at_infty⟩, ?_, ?_, ?_⟩
  · intro x hx; exact hf1 hx
  · intro x hx; exact hf0 hx
  · intro x; exact ⟨(hfI x).1, (hfI x).2⟩

lemma ev_add (f g : C₀(K, ℝ)) (x : K) : (f + g) x = f x + g x := rfl
lemma ev_sub (f g : C₀(K, ℝ)) (x : K) : (f - g) x = f x - g x := rfl
lemma ev_smul (c : ℝ) (f : C₀(K, ℝ)) (x : K) : (c • f) x = c * f x := rfl
lemma ev_mul (f g : C₀(K, ℝ)) (x : K) : (f * g) x = f x * g x := rfl

lemma lemA (E F : Submodule ℝ C₀(K, ℝ))
    (hEF : ∀ u ∈ E, ∀ v ∈ F, ‖u + v‖ = max ‖u‖ ‖v‖)
    (hsup : ∀ f : C₀(K, ℝ), ∃ a ∈ E, ∃ b ∈ F, a + b = f)
    (u v : C₀(K, ℝ)) (hu : u ∈ E) (hv : v ∈ F) (k : K) (N : Set K) (hN : N ∈ 𝓝 k)
    (h0 : ∀ x ∈ N, u x + v x = 0) : u k = 0 := by
  by_contra hne
  obtain ⟨C, hC, ψ, hψ1, hψ0, hψI⟩ :=
    bump k (interior N) isOpen_interior (mem_interior_iff_mem_nhds.2 hN)
  have hψk : ψ k = 1 := hψ1 k (mem_of_mem_nhds hC)
  obtain ⟨a, ha, b, hb, hab⟩ := hsup ψ
  set t : ℝ := 1 / ((‖u + v‖ + 1) * (|u k| + 1)) with ht_def
  set s : ℝ := t * u k with hs_def
  have hn0 : 0 ≤ ‖u + v‖ := norm_nonneg _
  have ha0 : 0 ≤ |u k| := abs_nonneg _
  have ht : 0 < t := by positivity
  have e : t * ((‖u + v‖ + 1) * (|u k| + 1)) = 1 := by
    rw [ht_def]; field_simp
  have hs : |s| * ‖u + v‖ ≤ 1 := by
    rw [hs_def, abs_mul, abs_of_pos ht]
    nlinarith [mul_nonneg ht.le ha0, mul_nonneg (mul_nonneg ht.le ha0) hn0]
  have h1 : ‖ψ + s • (u + v)‖ ≤ 1 := by
    apply norm_le_of _ _ zero_le_one
    intro x
    rw [ev_add, ev_smul, ev_add]
    by_cases hx : x ∈ interior N
    · rw [h0 x (interior_subset hx), mul_zero, add_zero, abs_of_nonneg (hψI x).1]
      exact (hψI x).2
    · rw [hψ0 x hx, zero_add, abs_mul]
      have := apply_le (u + v) x
      rw [ev_add] at this
      nlinarith [abs_nonneg s]
  have e2 : ψ + s • (u + v) = (a + s • u) + (b + s • v) := by
    rw [← hab]; first | (simp only [smul_add]; abel) | module | (ext x; simp only [ev_add, ev_smul]; ring)
  have m1 := hEF (a + s • u) (E.add_mem ha (E.smul_mem s hu)) (b + s • v)
    (F.add_mem hb (F.smul_mem s hv))
  rw [← e2] at m1
  have hψn : ‖ψ‖ ≤ 1 := by
    apply norm_le_of _ _ zero_le_one
    intro x; rw [abs_of_nonneg (hψI x).1]; exact (hψI x).2
  have m2 := hEF a ha b hb
  rw [hab] at m2
  have hb1 : ‖b‖ ≤ 1 := le_trans (le_max_right _ _) (m2 ▸ hψn)
  have hu1 : ‖a + s • u‖ ≤ 1 := le_trans (le_max_left _ _) (m1 ▸ h1)
  have m3 := hEF (a + s • u) (E.add_mem ha (E.smul_mem s hu)) b hb
  have hh : ‖(a + s • u) + b‖ ≤ 1 := by rw [m3]; exact max_le hu1 hb1
  have hk := apply_le ((a + s • u) + b) k
  have hab' : a k + b k = ψ k := by rw [← ev_add, hab]
  rw [ev_add, ev_add, ev_smul] at hk
  have : a k + s * u k + b k = 1 + t * u k ^ 2 := by
    rw [hs_def]; linear_combination hab' + hψk
  rw [this] at hk
  have hpos : 0 < t * u k ^ 2 := by positivity
  have := le_abs_self (1 + t * u k ^ 2)
  linarith

lemma lemD (E F : Submodule ℝ C₀(K, ℝ))
    (hEF : ∀ u ∈ E, ∀ v ∈ F, ‖u + v‖ = max ‖u‖ ‖v‖)
    (hsup : ∀ f : C₀(K, ℝ), ∃ a ∈ E, ∃ b ∈ F, a + b = f)
    (u v : C₀(K, ℝ)) (hu : u ∈ E) (hv : v ∈ F) (k : K) (huk : u k ≠ 0) : v k = 0 := by
  by_contra hvk
  set c : ℝ := u k / v k
  set w : C₀(K, ℝ) := c • v with hw_def
  have hw : w ∈ F := F.smul_mem c hv
  have hwk : w k = u k := by
    rw [hw_def, ev_smul]; show u k / v k * v k = u k; field_simp
  set A : ℝ := u k
  have hA : 0 < |A| := abs_pos.2 huk
  set W : Set K := {x | |u x - w x| < |A| / 2}
  have hWo : IsOpen W :=
    isOpen_lt ((u.continuous.sub w.continuous).abs) continuous_const
  have hkW : k ∈ W := by
    show |u k - w k| < |A| / 2
    rw [hwk, sub_self, abs_zero]; linarith
  obtain ⟨C, hC, χ, hχ1, hχ0, hχI⟩ := bump k W hWo hkW
  obtain ⟨ga, hga, gb, hgb, hg⟩ := hsup (χ * (u - w))
  have key := lemA E F hEF hsup (ga - u) (gb + w) (E.sub_mem hga hu) (F.add_mem hgb hw) k C hC
    (by
      intro x hx
      have hx' : ga x + gb x = χ x * (u x - w x) := by
        rw [← ev_add, hg, ev_mul, ev_sub]
      rw [ev_sub, ev_add]
      rw [hχ1 x hx] at hx'
      linarith)
  rw [ev_sub, sub_eq_zero] at key
  have hgn : ‖χ * (u - w)‖ ≤ |A| / 2 := by
    apply norm_le_of _ _ (by linarith)
    intro x
    rw [ev_mul, ev_sub, abs_mul, abs_of_nonneg (hχI x).1]
    by_cases hx : x ∈ W
    · have : |u x - w x| < |A| / 2 := hx
      nlinarith [(hχI x).1, (hχI x).2, abs_nonneg (u x - w x)]
    · rw [hχ0 x hx, zero_mul]; linarith
  have m := hEF ga hga gb hgb
  rw [hg] at m
  have h1 : ‖ga‖ ≤ |A| / 2 := le_trans (le_max_left _ _) (m ▸ hgn)
  have h2 := apply_le ga k
  rw [key] at h2
  linarith

end OMA.X315335

open ZeroAtInfty Topology OMA.X315335 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315335.main) := by
  rintro ⟨K, _, hLC, hT2, hconn, E, ⟨_, F, hc, hEF⟩, hE0, hEtop⟩
  have hsup : ∀ f : C₀(K, ℝ), ∃ a ∈ E, ∃ b ∈ F, a + b = f := by
    intro f
    have : f ∈ E ⊔ F := by rw [hc.sup_eq_top]; exact Submodule.mem_top
    exact Submodule.mem_sup.1 this
  set U : Set K := {k | ∃ u ∈ E, u k ≠ 0} with hU
  set V : Set K := {k | ∃ v ∈ F, v k ≠ 0} with hV
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro k ⟨u, hu, huk⟩
    apply Filter.mem_of_superset ((isOpen_ne_fun u.continuous continuous_const).mem_nhds huk)
    intro x hx; exact ⟨u, hu, hx⟩
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro k ⟨u, hu, huk⟩
    apply Filter.mem_of_superset ((isOpen_ne_fun u.continuous continuous_const).mem_nhds huk)
    intro x hx; exact ⟨u, hu, hx⟩
  have hcompl : Uᶜ = V := by
    ext k
    constructor
    · intro hk
      obtain ⟨C, hC, χ, hχ1, -, -⟩ := bump k Set.univ isOpen_univ (Set.mem_univ k)
      obtain ⟨a, ha, b, hb, hab⟩ := hsup χ
      have : a k + b k = 1 := by rw [← ev_add, hab]; exact hχ1 k (mem_of_mem_nhds hC)
      refine ⟨b, hb, fun hbk => hk ⟨a, ha, ?_⟩⟩
      rw [hbk] at this; linarith
    · rintro ⟨v, hv, hvk⟩ ⟨u, hu, huk⟩
      exact hvk (lemD E F hEF hsup u v hu hv k huk)
  have hUc : IsClopen U := ⟨by rw [← isOpen_compl_iff, hcompl]; exact hVo, hUo⟩
  rcases isClopen_iff.1 hUc with h | h
  · obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff E).1 hE0
    apply hu0
    ext x
    by_contra hx
    have : x ∈ U := ⟨u, hu, hx⟩
    rw [h] at this; exact this
  · have hF0 : F ≠ ⊥ := by
      intro hF; apply hEtop
      have := hc.sup_eq_top; rwa [hF, sup_bot_eq] at this
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff F).1 hF0
    apply hv0
    ext x
    by_contra hx
    have h1 : x ∈ V := ⟨v, hv, hx⟩
    rw [← hcompl, h] at h1; exact h1 (Set.mem_univ x)
