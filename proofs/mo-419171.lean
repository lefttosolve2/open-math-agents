import OMAStatements.S_mo_419171

namespace OMA.P_mo_419171

open OMA.S_mo_419171

private lemma convexOn_line {X : Type} [AddCommGroup X] [Module ℝ X] {f : X → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x₀ u : X) :
    ConvexOn ℝ Set.univ (fun t : ℝ => f (x₀ + t • u)) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
  have heq : x₀ + (a * s + b * t) • u = a • (x₀ + s • u) + b • (x₀ + t • u) := by
    have h1 : a • x₀ + b • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
    rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
    calc x₀ + ((a * s) • u + (b * t) • u)
        = (a • x₀ + b • x₀) + ((a * s) • u + (b * t) • u) := by rw [h1]
      _ = a • x₀ + (a * s) • u + (b • x₀ + (b * t) • u) := by abel
  have heq' : x₀ + (a • s + b • t) • u = a • (x₀ + s • u) + b • (x₀ + t • u) := by
    simpa [smul_eq_mul] using heq
  dsimp only
  rw [heq']
  exact hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma continuous_line {X : Type} [AddCommGroup X] [Module ℝ X] {f : X → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x₀ u : X) :
    Continuous (fun t : ℝ => f (x₀ + t • u)) :=
  continuousOn_univ.mp ((convexOn_line hf x₀ u).continuousOn isOpen_univ)

private lemma slater_step_two_ineq {X : Type} [AddCommGroup X] [Module ℝ X]
    (f g : X → ℝ) (a b : X →ₗ[ℝ] ℝ) (c d p : ℝ)
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    (hslater : ∃ x, g x < 0 ∧ a x + c < 0 ∧ b x + d = 0)
    (hopt : ∀ x, g x ≤ 0 → a x + c ≤ 0 → b x + d = 0 → p ≤ f x) :
    ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ ∀ x, b x + d = 0 → p ≤ f x + l * g x + m * (a x + c) := by
  let C : Set (Fin 3 → ℝ) :=
    {y | ∃ x : X, b x + d = 0 ∧ f x < y 0 ∧ g x < y 1 ∧ a x + c < y 2}
  have hC_conv : Convex ℝ C := by
    rintro y₁ ⟨x₁, hb₁, hf₁, hg₁, ha₁⟩ y₂ ⟨x₂, hb₂, hf₂, hg₂, ha₂⟩ s t hs ht hst
    refine ⟨s • x₁ + t • x₂, ?_, ?_, ?_, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul]
      calc s * b x₁ + t * b x₂ + d
          = s * (b x₁ + d) + t * (b x₂ + d) + (1 - (s + t)) * d := by ring
        _ = 0 := by rw [hb₁, hb₂, hst]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hc := hf.2 (Set.mem_univ x₁) (Set.mem_univ x₂) hs ht hst
      simp only [smul_eq_mul] at hc
      have hpos : 0 < s ∨ 0 < t := by
        rcases eq_or_lt_of_le hs with rfl | hsp
        · right; linarith
        · left; exact hsp
      rcases hpos with hsp | htp
      · nlinarith [mul_lt_mul_of_pos_left hf₁ hsp, mul_le_mul_of_nonneg_left hf₂.le ht]
      · nlinarith [mul_le_mul_of_nonneg_left hf₁.le hs, mul_lt_mul_of_pos_left hf₂ htp]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hc := hg.2 (Set.mem_univ x₁) (Set.mem_univ x₂) hs ht hst
      simp only [smul_eq_mul] at hc
      have hpos : 0 < s ∨ 0 < t := by
        rcases eq_or_lt_of_le hs with rfl | hsp
        · right; linarith
        · left; exact hsp
      rcases hpos with hsp | htp
      · nlinarith [mul_lt_mul_of_pos_left hg₁ hsp, mul_le_mul_of_nonneg_left hg₂.le ht]
      · nlinarith [mul_le_mul_of_nonneg_left hg₁.le hs, mul_lt_mul_of_pos_left hg₂ htp]
    · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hpos : 0 < s ∨ 0 < t := by
        rcases eq_or_lt_of_le hs with rfl | hsp
        · right; linarith
        · left; exact hsp
      have hlin : s * (a x₁ + c) + t * (a x₂ + c) = s * a x₁ + t * a x₂ + (s + t) * c := by ring
      rw [hst, one_mul] at hlin
      rcases hpos with hsp | htp
      · nlinarith [mul_lt_mul_of_pos_left ha₁ hsp, mul_le_mul_of_nonneg_left ha₂.le ht]
      · nlinarith [mul_le_mul_of_nonneg_left ha₁.le hs, mul_lt_mul_of_pos_left ha₂ htp]
  have hC_open : IsOpen C := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hbx, hfx, hgx, hax⟩
    let U : Set (Fin 3 → ℝ) := {z | f x < z 0 ∧ g x < z 1 ∧ a x + c < z 2}
    refine ⟨U, fun z hz => ⟨x, hbx, hz.1, hz.2.1, hz.2.2⟩, ?_, ⟨hfx, hgx, hax⟩⟩
    have h0 : IsOpen {z : Fin 3 → ℝ | f x < z 0} := isOpen_lt continuous_const (continuous_apply 0)
    have h1 : IsOpen {z : Fin 3 → ℝ | g x < z 1} := isOpen_lt continuous_const (continuous_apply 1)
    have h2 : IsOpen {z : Fin 3 → ℝ | a x + c < z 2} := isOpen_lt continuous_const (continuous_apply 2)
    exact h0.inter (h1.inter h2)
  have hp_not : (![p, 0, 0] : Fin 3 → ℝ) ∉ C := by
    rintro ⟨x, hbx, hfx, hgx, hax⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hfx hgx hax
    have hle := hopt x hgx.le hax.le hbx
    linarith
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hC_conv hC_open hp_not
  let α : ℝ := L (Pi.single 0 1)
  let β : ℝ := L (Pi.single 1 1)
  let γ : ℝ := L (Pi.single 2 1)
  have hL_eval : ∀ y : Fin 3 → ℝ, L y = α * y 0 + β * y 1 + γ * y 2 := by
    intro y
    have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 + y 2 • Pi.single 2 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hy]
    simp only [map_add, map_smul, smul_eq_mul, α, β, γ]
    ring
  have hL_p : L ![p, 0, 0] = α * p := by
    rw [hL_eval]; simp
  have hstrict : ∀ x : X, b x + d = 0 → ∀ ε₁ ε₂ ε₃ : ℝ, 0 < ε₁ → 0 < ε₂ → 0 < ε₃ →
      α * p < α * (f x + ε₁) + β * (g x + ε₂) + γ * (a x + c + ε₃) := by
    intro x hbx ε₁ ε₂ ε₃ hε₁ hε₂ hε₃
    have hmem : (![f x + ε₁, g x + ε₂, a x + c + ε₃] : Fin 3 → ℝ) ∈ C :=
      ⟨x, hbx, by simp [hε₁], by simp [hε₂], by simp [hε₃]⟩
    have hlt := hL _ hmem
    rw [hL_p, hL_eval] at hlt
    simpa using hlt
  obtain ⟨x₁, hgx₁, hax₁, hbx₁⟩ := hslater
  have hα_nonneg : 0 ≤ α := by
    by_contra hneg
    push Not at hneg
    let t : ℝ := max 1 ((α * p - α * f x₁ - β * (g x₁ + 1) - γ * (a x₁ + c + 1)) / α + 1)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlt := hstrict x₁ hbx₁ t 1 1 ht_pos zero_lt_one zero_lt_one
    have ht_ge : (α * p - α * f x₁ - β * (g x₁ + 1) - γ * (a x₁ + c + 1)) / α + 1 ≤ t := le_max_right _ _
    have hmul : α * t ≤ α * ((α * p - α * f x₁ - β * (g x₁ + 1) - γ * (a x₁ + c + 1)) / α + 1) :=
      mul_le_mul_of_nonpos_left ht_ge hneg.le
    have hcancel : α * ((α * p - α * f x₁ - β * (g x₁ + 1) - γ * (a x₁ + c + 1)) / α + 1) =
        α * p - α * f x₁ - β * (g x₁ + 1) - γ * (a x₁ + c + 1) + α := by
      field_simp [hneg.ne]
    linarith
  have hβ_nonneg : 0 ≤ β := by
    by_contra hneg
    push Not at hneg
    let t : ℝ := max 1 ((α * p - α * (f x₁ + 1) - β * g x₁ - γ * (a x₁ + c + 1)) / β + 1)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlt := hstrict x₁ hbx₁ 1 t 1 zero_lt_one ht_pos zero_lt_one
    have ht_ge : (α * p - α * (f x₁ + 1) - β * g x₁ - γ * (a x₁ + c + 1)) / β + 1 ≤ t := le_max_right _ _
    have hmul : β * t ≤ β * ((α * p - α * (f x₁ + 1) - β * g x₁ - γ * (a x₁ + c + 1)) / β + 1) :=
      mul_le_mul_of_nonpos_left ht_ge hneg.le
    have hcancel : β * ((α * p - α * (f x₁ + 1) - β * g x₁ - γ * (a x₁ + c + 1)) / β + 1) =
        α * p - α * (f x₁ + 1) - β * g x₁ - γ * (a x₁ + c + 1) + β := by
      field_simp [hneg.ne]
    linarith
  have hγ_nonneg : 0 ≤ γ := by
    by_contra hneg
    push Not at hneg
    let t : ℝ := max 1 ((α * p - α * (f x₁ + 1) - β * (g x₁ + 1) - γ * (a x₁ + c)) / γ + 1)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlt := hstrict x₁ hbx₁ 1 1 t zero_lt_one zero_lt_one ht_pos
    have ht_ge : (α * p - α * (f x₁ + 1) - β * (g x₁ + 1) - γ * (a x₁ + c)) / γ + 1 ≤ t := le_max_right _ _
    have hmul : γ * t ≤ γ * ((α * p - α * (f x₁ + 1) - β * (g x₁ + 1) - γ * (a x₁ + c)) / γ + 1) :=
      mul_le_mul_of_nonpos_left ht_ge hneg.le
    have hcancel : γ * ((α * p - α * (f x₁ + 1) - β * (g x₁ + 1) - γ * (a x₁ + c)) / γ + 1) =
        α * p - α * (f x₁ + 1) - β * (g x₁ + 1) - γ * (a x₁ + c) + γ := by
      field_simp [hneg.ne]
    linarith
  have hweak : ∀ x : X, b x + d = 0 → α * p ≤ α * f x + β * g x + γ * (a x + c) := by
    intro x hbx
    by_contra hgt
    push Not at hgt
    let δ : ℝ := (α * p - (α * f x + β * g x + γ * (a x + c))) / (α + β + γ + 1)
    have hden_pos : 0 < α + β + γ + 1 := by linarith
    have hδ_pos : 0 < δ := div_pos (by linarith) hden_pos
    have hlt := hstrict x hbx δ δ δ hδ_pos hδ_pos hδ_pos
    have hsum : (α + β + γ) * δ < (α + β + γ + 1) * δ := by nlinarith
    have hmul : (α + β + γ + 1) * δ = α * p - (α * f x + β * g x + γ * (a x + c)) :=
      mul_div_cancel₀ _ hden_pos.ne'
    linarith
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_nonneg with hα0 | hαp
    · exfalso
      have h0 := hweak x₁ hbx₁
      rw [← hα0, zero_mul, zero_mul, zero_add] at h0
      have hβ0 : β = 0 := by nlinarith
      have hγ0 : γ = 0 := by nlinarith
      have hlt := hstrict x₁ hbx₁ 1 1 1 zero_lt_one zero_lt_one zero_lt_one
      rw [← hα0, hβ0, hγ0] at hlt
      linarith
    · exact hαp
  refine ⟨β / α, γ / α, div_nonneg hβ_nonneg hα_pos.le, div_nonneg hγ_nonneg hα_pos.le,
    fun x hbx => ?_⟩
  have h1 := hweak x hbx
  have hdiv : p ≤ (α * f x + β * g x + γ * (a x + c)) / α := (le_div_iff₀' hα_pos).mpr h1
  have hrew : (α * f x + β * g x + γ * (a x + c)) / α = f x + (β / α) * g x + (γ / α) * (a x + c) := by
    field_simp [hα_pos.ne']
  linarith

private lemma slater_step_one_ineq {X : Type} [AddCommGroup X] [Module ℝ X]
    (f g : X → ℝ) (b : X →ₗ[ℝ] ℝ) (d p : ℝ)
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    (hslater : ∃ x, g x < 0 ∧ b x + d = 0)
    (hopt : ∀ x, g x ≤ 0 → b x + d = 0 → p ≤ f x) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ x, b x + d = 0 → p ≤ f x + l * g x := by
  obtain ⟨l, _, hl, _, h⟩ := slater_step_two_ineq f g 0 b (-1) d p hf hg
    (by rcases hslater with ⟨x, hgx, hbx⟩; exact ⟨x, hgx, by simp, hbx⟩)
    (fun x hgx _ hbx => hopt x hgx hbx)
  exact ⟨l, hl, fun x hbx => by
    have := h x hbx
    simp only [LinearMap.zero_apply, zero_add] at this
    nlinarith⟩

private lemma lift_equality {X : Type} [AddCommGroup X] [Module ℝ X]
    (h : X → ℝ) (b : X →ₗ[ℝ] ℝ) (d p : ℝ)
    (hh : ConvexOn ℝ Set.univ h)
    (hex : ∃ x₀, b x₀ + d = 0)
    (hopt : ∀ x, b x + d = 0 → p ≤ h x) :
    ∃ v : ℝ, ∀ x, p ≤ h x + v * (b x + d) := by
  obtain ⟨x₀, hx₀⟩ := hex
  by_cases hb0 : b = 0
  · refine ⟨0, fun x => ?_⟩
    have hd0 : d = 0 := by simpa [hb0] using hx₀
    have hbx : b x + d = 0 := by simp [hb0, hd0]
    simpa [hbx] using hopt x hbx
  · have hex_w : ∃ w : X, b w = 1 := by
      have : ∃ u : X, b u ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hb0 (LinearMap.ext hall)
      rcases this with ⟨u, hu⟩
      exact ⟨(b u)⁻¹ • u, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]⟩
    rcases hex_w with ⟨w, hw⟩
    let D : Set (Fin 2 → ℝ) := {y | ∃ x : X, h x < y 0 ∧ b x + d = y 1}
    have hD_conv : Convex ℝ D := by
      rintro y₁ ⟨x₁, hh₁, hb₁⟩ y₂ ⟨x₂, hh₂, hb₂⟩ s t hs ht hst
      refine ⟨s • x₁ + t • x₂, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hc := hh.2 (Set.mem_univ x₁) (Set.mem_univ x₂) hs ht hst
        simp only [smul_eq_mul] at hc
        have hpos : 0 < s ∨ 0 < t := by
          rcases eq_or_lt_of_le hs with rfl | hsp
          · right; linarith
          · left; exact hsp
        rcases hpos with hsp | htp
        · nlinarith [mul_lt_mul_of_pos_left hh₁ hsp, mul_le_mul_of_nonneg_left hh₂.le ht]
        · nlinarith [mul_le_mul_of_nonneg_left hh₁.le hs, mul_lt_mul_of_pos_left hh₂ htp]
      · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : s * (b x₁ + d) + t * (b x₂ + d) = s * y₁ 1 + t * y₂ 1 := by rw [hb₁, hb₂]
        have h2 : s * (b x₁ + d) + t * (b x₂ + d) = s * b x₁ + t * b x₂ + (s + t) * d := by ring
        rw [hst, one_mul] at h2
        linarith
    have hD_open : IsOpen D := by
      rw [isOpen_iff_forall_mem_open]
      rintro y ⟨x, hhx, hbx⟩
      have hcont : Continuous (fun z : Fin 2 → ℝ => h (x + (z 1 - y 1) • w)) :=
        (continuous_line hh x w).comp ((continuous_apply 1).sub continuous_const)
      let U : Set (Fin 2 → ℝ) := {z | h (x + (z 1 - y 1) • w) < z 0}
      refine ⟨U, fun z hz => ⟨x + (z 1 - y 1) • w, hz, ?_⟩, isOpen_lt hcont (continuous_apply 0), ?_⟩
      · simp only [map_add, map_smul, smul_eq_mul, hw, mul_one]
        linarith
      · simp [U, hhx]
    have hp_not : (![p, 0] : Fin 2 → ℝ) ∉ D := by
      rintro ⟨x, hhx, hbx⟩
      have hle := hopt x (by simpa using hbx)
      simp only [Matrix.cons_val_zero] at hhx
      linarith
    obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hD_conv hD_open hp_not
    let α : ℝ := L (Pi.single 0 1)
    let β : ℝ := L (Pi.single 1 1)
    have hL_eval : ∀ y : Fin 2 → ℝ, L y = α * y 0 + β * y 1 := by
      intro y
      have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hy]
      simp only [map_add, map_smul, smul_eq_mul, α, β]
      ring
    have hL_p : L ![p, 0] = α * p := by rw [hL_eval]; simp
    have hstrict : ∀ x : X, ∀ ε : ℝ, 0 < ε → α * p < α * (h x + ε) + β * (b x + d) := by
      intro x ε hε
      have hmem : (![h x + ε, b x + d] : Fin 2 → ℝ) ∈ D := ⟨x, by simp [hε], by simp⟩
      have hlt := hL _ hmem
      rw [hL_p, hL_eval] at hlt
      simpa using hlt
    have hα_nonneg : 0 ≤ α := by
      by_contra hneg
      push Not at hneg
      let t : ℝ := max 1 ((α * p - α * h x₀ - β * (b x₀ + d)) / α + 1)
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hlt := hstrict x₀ t ht_pos
      have ht_ge : (α * p - α * h x₀ - β * (b x₀ + d)) / α + 1 ≤ t := le_max_right _ _
      have hmul : α * t ≤ α * ((α * p - α * h x₀ - β * (b x₀ + d)) / α + 1) :=
        mul_le_mul_of_nonpos_left ht_ge hneg.le
      have hcancel : α * ((α * p - α * h x₀ - β * (b x₀ + d)) / α + 1) =
          α * p - α * h x₀ - β * (b x₀ + d) + α := by
        field_simp [hneg.ne]
      linarith
    have hweak : ∀ x : X, α * p ≤ α * h x + β * (b x + d) := by
      intro x
      by_contra hgt
      push Not at hgt
      let δ : ℝ := (α * p - (α * h x + β * (b x + d))) / (α + 1)
      have hden_pos : 0 < α + 1 := by linarith
      have hδ_pos : 0 < δ := div_pos (by linarith) hden_pos
      have hlt := hstrict x δ hδ_pos
      have hmul : (α + 1) * δ = α * p - (α * h x + β * (b x + d)) :=
        mul_div_cancel₀ _ hden_pos.ne'
      nlinarith
    have hα_pos : 0 < α := by
      rcases eq_or_lt_of_le hα_nonneg with hα0 | hαp
      · exfalso
        have h1 := hweak (x₀ + w)
        have h2 := hweak (x₀ - w)
        have hb1 : b (x₀ + w) + d = 1 := by simp [map_add, hw]; linarith
        have hb2 : b (x₀ - w) + d = -1 := by simp [map_sub, hw]; linarith
        rw [← hα0, hb1] at h1
        rw [← hα0, hb2] at h2
        have hβ0 : β = 0 := by linarith
        have hlt := hstrict x₀ 1 zero_lt_one
        rw [← hα0, hβ0] at hlt
        linarith
      · exact hαp
    refine ⟨β / α, fun x => ?_⟩
    have h1 := hweak x
    have hdiv : p ≤ (α * h x + β * (b x + d)) / α := (le_div_iff₀' hα_pos).mpr h1
    have hrew : (α * h x + β * (b x + d)) / α = h x + (β / α) * (b x + d) := by
      field_simp [hα_pos.ne']
    linarith

theorem solution :
    ∀ (X : Type) [AddCommGroup X] [Module ℝ X] (f g : X → ℝ)
      (a b : X →ₗ[ℝ] ℝ) (c d p : ℝ),
      ConvexOn ℝ Set.univ f → ConvexOn ℝ Set.univ g →
      (∃ x, g x < 0 ∧ a x + c ≤ 0 ∧ b x + d = 0) →
      (∀ x, g x ≤ 0 → a x + c ≤ 0 → b x + d = 0 → p ≤ f x) →
      ∃ l m v : ℝ, 0 ≤ l ∧ 0 ≤ m ∧
        ∀ x, p ≤ f x + l * g x + m * (a x + c) + v * (b x + d) := by
  intro X _ _ f g a b c d p hf hg ⟨x₀, hgx₀, hax₀, hbx₀⟩ hopt
  have hstep1 : ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧
      ∀ x, b x + d = 0 → p ≤ f x + l * g x + m * (a x + c) := by
    by_cases hex : ∃ u : X, b u = 0 ∧ a u ≠ 0
    · rcases hex with ⟨u, hbu, hau⟩
      have hex_neg : ∃ u' : X, b u' = 0 ∧ a u' < 0 := by
        rcases lt_or_gt_of_ne hau with hlt | hgt
        · exact ⟨u, hbu, hlt⟩
        · exact ⟨-u, by simp [hbu], by simp [hgt]⟩
      rcases hex_neg with ⟨u', hbu', hau'⟩
      have hcont : Continuous (fun t : ℝ => g (x₀ + t • u')) := continuous_line hg x₀ u'
      have hmem : {t : ℝ | g (x₀ + t • u') < 0} ∈ nhds (0 : ℝ) :=
        (isOpen_lt hcont continuous_const).mem_nhds (by simpa using hgx₀)
      rw [Metric.mem_nhds_iff] at hmem
      rcases hmem with ⟨r, hr, hball⟩
      let t : ℝ := r / 2
      have ht_pos : 0 < t := half_pos hr
      have hgt : g (x₀ + t • u') < 0 := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        dsimp only [t]
        linarith
      have hat : a (x₀ + t • u') + c < 0 := by
        simp only [map_add, map_smul, smul_eq_mul]
        nlinarith
      have hbt : b (x₀ + t • u') + d = 0 := by
        simp only [map_add, map_smul, smul_eq_mul, hbu', mul_zero, add_zero]
        exact hbx₀
      exact slater_step_two_ineq f g a b c d p hf hg ⟨x₀ + t • u', hgt, hat, hbt⟩ hopt
    · push Not at hex
      have ha_auto : ∀ x : X, b x + d = 0 → a x + c ≤ 0 := by
        intro x hbx
        have hbd : b (x - x₀) = 0 := by rw [map_sub]; linarith
        have had : a (x - x₀) = 0 := hex (x - x₀) hbd
        rw [map_sub] at had
        linarith
      obtain ⟨l, hl, h⟩ := slater_step_one_ineq f g b d p hf hg ⟨x₀, hgx₀, hbx₀⟩
        (fun x hgx hbx => hopt x hgx (ha_auto x hbx) hbx)
      exact ⟨l, 0, hl, le_rfl, fun x hbx => by simpa using h x hbx⟩
  rcases hstep1 with ⟨l, m, hl, hm, h1⟩
  have hconv_a : ConvexOn ℝ Set.univ (fun x : X => a x + c) := by
    refine ⟨convex_univ, fun x _ y _ s t _ _ hst => ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    have hsc : s * c + t * c = c := by linear_combination c * hst
    linarith
  have hconv_h : ConvexOn ℝ Set.univ (fun x : X => f x + l * g x + m * (a x + c)) := by
    have hlg : ConvexOn ℝ Set.univ (fun x : X => l * g x) := hg.smul hl
    have hma : ConvexOn ℝ Set.univ (fun x : X => m * (a x + c)) := hconv_a.smul hm
    exact (hf.add hlg).add hma
  obtain ⟨v, hv⟩ := lift_equality (fun x => f x + l * g x + m * (a x + c)) b d p
    hconv_h ⟨x₀, hbx₀⟩ h1
  exact ⟨l, m, v, hl, hm, hv⟩

end OMA.P_mo_419171

theorem OMA.solution : type_of% @OMA.S_mo_419171.main := OMA.P_mo_419171.solution
