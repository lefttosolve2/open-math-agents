import OMAStatements.S_mo_419171
import Mathlib

/-!
# Proof of OMA.S_mo_419171.main

We reduce the problem on an arbitrary real vector space `X` to finite-dimensional convex
separation on `Y = {x | b x + d = 0}` followed by an explicit slope argument for the
equality constraint:
1. If there is `x₁ ∈ Y` with `g x₁ < 0` and `a x₁ + c < 0`, strict-epigraph separation in
   `Fin 3 → ℝ` yields multipliers `l, m ≥ 0` on `Y`. Otherwise `a x + c = 0` on all of `Y`,
   so strict-epigraph separation in `Fin 2 → ℝ` yields `l ≥ 0` with `m = 0` on `Y`.
2. Applying convexity along segments crossing `Y = {x | b x + d = 0}`, we define `v` via the
   supremum of `-φ(x)/(b x + d)` over `b x + d > 0` to extend the inequality to all of `X`.
-/

namespace OMA.P_mo_419171

private lemma extend_affine_eq {X : Type} [AddCommGroup X] [Module ℝ X]
    (φ : X → ℝ) (hφ : ConvexOn ℝ Set.univ φ)
    (b : X →ₗ[ℝ] ℝ) (d : ℝ) (x₀ : X) (hx₀ : b x₀ + d = 0)
    (hnonneg : ∀ x, b x + d = 0 → 0 ≤ φ x) :
    ∃ v : ℝ, ∀ x, 0 ≤ φ x + v * (b x + d) := by
  by_cases hb0 : ∀ x : X, b x = 0
  · refine ⟨0, fun x => ?_⟩
    have hd : d = 0 := by simpa [hb0 x₀] using hx₀
    have hbx : b x + d = 0 := by simp [hb0 x, hd]
    simpa [hbx] using hnonneg x hbx
  · push Not at hb0
    obtain ⟨z₀, hz₀⟩ := hb0
    let z₁ : X := (b z₀)⁻¹ • z₀
    have hz₁ : b z₁ = 1 := by simp [z₁, hz₀]
    let xPos₀ : X := x₀ + z₁
    let xNeg₀ : X := x₀ - z₁
    have hpos₀ : 0 < b xPos₀ + d := by
      have : b xPos₀ + d = (b x₀ + d) + b z₁ := by simp [xPos₀]; ring
      rw [this, hx₀, hz₁]
      norm_num
    have hneg₀ : b xNeg₀ + d < 0 := by
      have : b xNeg₀ + d = (b x₀ + d) - b z₁ := by simp [xNeg₀]; ring
      rw [this, hx₀, hz₁]
      norm_num
    have hpair : ∀ x₁ x₂ : X, 0 < b x₁ + d → b x₂ + d < 0 →
        -(φ x₁ / (b x₁ + d)) ≤ -(φ x₂ / (b x₂ + d)) := by
      intro x₁ x₂ h1 h2
      let t₁ : ℝ := b x₁ + d
      let t₂ : ℝ := -(b x₂ + d)
      have ht₁ : 0 < t₁ := h1
      have ht₂ : 0 < t₂ := by linarith
      have hD : 0 < t₁ + t₂ := by linarith
      let u : ℝ := t₂ / (t₁ + t₂)
      let w : ℝ := t₁ / (t₁ + t₂)
      have hu : 0 ≤ u := div_nonneg ht₂.le hD.le
      have hw : 0 ≤ w := div_nonneg ht₁.le hD.le
      have huw : u + w = 1 := by
        dsimp [u, w]
        field_simp [hD.ne']
        ring
      have hmid_eq : b (u • x₁ + w • x₂) + d = 0 := by
        calc b (u • x₁ + w • x₂) + d
            = u * (b x₁ + d) + w * (b x₂ + d) := by
                simp only [map_add, map_smul, smul_eq_mul]
                linear_combination -d * huw
          _ = (t₂ / (t₁ + t₂)) * t₁ + (t₁ / (t₁ + t₂)) * (-t₂) := by
                dsimp [u, w, t₁, t₂]
                ring
          _ = 0 := by ring
      have hconv : 0 ≤ u * φ x₁ + w * φ x₂ := by
        have h0 := hnonneg _ hmid_eq
        have hle := hφ.2 (Set.mem_univ x₁) (Set.mem_univ x₂) hu hw huw
        simp only [smul_eq_mul] at hle
        exact h0.trans hle
      have hdiv : 0 ≤ φ x₁ / t₁ + φ x₂ / t₂ := by
        have hmul : 0 ≤ (t₁ + t₂) / (t₁ * t₂) * (u * φ x₁ + w * φ x₂) :=
          mul_nonneg (div_nonneg hD.le (mul_pos ht₁ ht₂).le) hconv
        have heq : (t₁ + t₂) / (t₁ * t₂) * (u * φ x₁ + w * φ x₂) =
            φ x₁ / t₁ + φ x₂ / t₂ := by
          dsimp [u, w]
          field_simp [ht₁.ne', ht₂.ne', hD.ne']
        linarith
      have hneg_t₂ : φ x₂ / t₂ = -(φ x₂ / (b x₂ + d)) := by
        dsimp [t₂]
        rw [div_neg]
      dsimp [t₁] at hdiv
      linarith
    let S : Set ℝ := {r : ℝ | ∃ x : X, 0 < b x + d ∧ r = -(φ x / (b x + d))}
    have hSne : S.Nonempty := ⟨-(φ xPos₀ / (b xPos₀ + d)), xPos₀, hpos₀, rfl⟩
    have hSbdd : BddAbove S := by
      refine ⟨-(φ xNeg₀ / (b xNeg₀ + d)), ?_⟩
      rintro r ⟨x, hxpos, rfl⟩
      exact hpair x xNeg₀ hxpos hneg₀
    refine ⟨sSup S, fun x => ?_⟩
    rcases lt_trichotomy (b x + d) 0 with hxneg | hxzero | hxpos
    · have hvle : sSup S ≤ -(φ x / (b x + d)) := by
        refine csSup_le hSne ?_
        rintro r ⟨x₁, hx₁pos, rfl⟩
        exact hpair x₁ x hx₁pos hxneg
      have hneg : 0 < -(b x + d) := by linarith
      have hmul : sSup S * -(b x + d) ≤ -(φ x / (b x + d)) * -(b x + d) :=
        mul_le_mul_of_nonneg_right hvle hneg.le
      have hsimp : -(φ x / (b x + d)) * -(b x + d) = φ x := by
        field_simp [hxneg.ne]
      linarith
    · simpa [hxzero] using hnonneg x hxzero
    · have hle : -(φ x / (b x + d)) ≤ sSup S :=
        le_csSup hSbdd ⟨x, hxpos, rfl⟩
      have hmul : -(φ x / (b x + d)) * (b x + d) ≤ sSup S * (b x + d) :=
        mul_le_mul_of_nonneg_right hle hxpos.le
      have hsimp : -(φ x / (b x + d)) * (b x + d) = -φ x := by
        field_simp [hxpos.ne']
      linarith

private lemma convex_slater_subspace {X : Type} [AddCommGroup X] [Module ℝ X]
    {n : ℕ} (Y : Set X) (hY : Convex ℝ Y)
    (f : X → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (cs : Fin n → X → ℝ) (hcs : ∀ j, ConvexOn ℝ Set.univ (cs j))
    (p : ℝ)
    (hslater : ∃ x₁ ∈ Y, ∀ j, cs j x₁ < 0)
    (hmin : ∀ x ∈ Y, (∀ j, cs j x ≤ 0) → p ≤ f x) :
    ∃ lam : Fin n → ℝ, (∀ j, 0 ≤ lam j) ∧ ∀ x ∈ Y, p ≤ f x + ∑ j, lam j * cs j x := by
  let K : Set (Fin (n + 1) → ℝ) :=
    {u | ∃ x ∈ Y, f x < u 0 ∧ ∀ j : Fin n, cs j x < u j.succ}
  have hK_conv : Convex ℝ K := by
    rintro u ⟨x, hxY, hfx, hcx⟩ v ⟨y, hyY, hfy, hcy⟩ s t hs ht hst
    refine ⟨s • x + t • y, hY hxY hyY hs ht hst, ?_, ?_⟩
    · have hle : f (s • x + t • y) ≤ s * f x + t * f y := by
        simpa [smul_eq_mul] using hf.2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst
      have hlt : s * f x + t * f y < s * u 0 + t * v 0 := by
        rcases eq_or_lt_of_le hs with rfl | hs'
        · have ht1 : t = 1 := by linarith
          subst ht1
          simpa using hfy
        · rcases eq_or_lt_of_le ht with rfl | ht'
          · linarith [mul_lt_mul_of_pos_left hfx hs']
          · exact add_lt_add (mul_lt_mul_of_pos_left hfx hs') (mul_lt_mul_of_pos_left hfy ht')
      have hlt' : f (s • x + t • y) < s * u 0 + t * v 0 := hle.trans_lt hlt
      exact hlt'
    · intro j
      have hle : cs j (s • x + t • y) ≤ s * cs j x + t * cs j y := by
        simpa [smul_eq_mul] using (hcs j).2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst
      have hlt : s * cs j x + t * cs j y < s * u j.succ + t * v j.succ := by
        rcases eq_or_lt_of_le hs with rfl | hs'
        · have ht1 : t = 1 := by linarith
          subst ht1
          simpa using hcy j
        · rcases eq_or_lt_of_le ht with rfl | ht'
          · linarith [mul_lt_mul_of_pos_left (hcx j) hs']
          · exact add_lt_add (mul_lt_mul_of_pos_left (hcx j) hs')
              (mul_lt_mul_of_pos_left (hcy j) ht')
      have hlt' : cs j (s • x + t • y) < s * u j.succ + t * v j.succ := hle.trans_lt hlt
      exact hlt'
  have hK_open : IsOpen K := by
    have hEq : K = ⋃ x ∈ Y,
        ((fun u : Fin (n + 1) → ℝ => u 0) ⁻¹' Set.Ioi (f x)) ∩
          ⋂ j : Fin n, (fun u : Fin (n + 1) → ℝ => u j.succ) ⁻¹' Set.Ioi (cs j x) := by
      ext u
      simp only [K, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_preimage, Set.mem_Ioi, exists_prop]
    rw [hEq]
    refine isOpen_biUnion fun x _ => ?_
    refine (isOpen_Ioi.preimage (continuous_apply 0)).inter ?_
    exact isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (continuous_apply j.succ)
  let pt : Fin (n + 1) → ℝ := Fin.cons p (fun _ => 0)
  have hpt_not_mem : pt ∉ K := by
    rintro ⟨x, hxY, hfx, hcx⟩
    have hp0 : pt 0 = p := rfl
    have hle : ∀ j, cs j x ≤ 0 := fun j => le_of_lt (by simpa [pt] using hcx j)
    have hmin_x := hmin x hxY hle
    linarith [hp0 ▸ hfx]
  obtain ⟨L, hL_sep⟩ := geometric_hahn_banach_point_open hK_conv hK_open hpt_not_mem
  let α : ℝ := L (Fin.cons 1 (fun _ => 0))
  let β : Fin n → ℝ := fun j => L (Pi.single j.succ 1)
  have hL_eval : ∀ u : Fin (n + 1) → ℝ, L u = α * u 0 + ∑ j : Fin n, β j * u j.succ := by
    intro u
    have hdecomp : u = u 0 • Fin.cons 1 (fun _ => (0 : ℝ)) +
        ∑ j : Fin n, u j.succ • Pi.single j.succ (1 : ℝ) := by
      ext k
      refine Fin.cases ?_ (fun i => ?_) k
      · have hne : ∀ j : Fin n, (0 : Fin (n + 1)) ≠ j.succ := fun j => (Fin.succ_ne_zero j).symm
        simp [Finset.sum_apply, hne]
      · simp [Finset.sum_apply, Pi.single_apply, Fin.succ_inj]
    conv_lhs => rw [hdecomp]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    rw [mul_comm (u 0)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  have hL_pt : L pt = α * p := by
    rw [hL_eval]
    simp [pt]
  have hα_nonneg : 0 ≤ α := by
    obtain ⟨x₁, hx₁Y, hcx₁⟩ := hslater
    by_contra hlt
    push Not at hlt
    let R : ℝ := max (f x₁ + 1) ((α * p - 1) / α)
    let u : Fin (n + 1) → ℝ := Fin.cons R (fun _ => 0)
    have huK : u ∈ K := ⟨x₁, hx₁Y, by simp [u, R],
      fun j => by simpa [u] using hcx₁ j⟩
    have hsep := hL_sep u huK
    have hLu : L u = α * R := by rw [hL_eval]; simp [u]
    rw [hL_pt, hLu] at hsep
    have hR : (α * p - 1) / α ≤ R := le_max_right _ _
    have hmul : R * α ≤ ((α * p - 1) / α) * α := mul_le_mul_of_nonpos_right hR hlt.le
    have hsimp : ((α * p - 1) / α) * α = α * p - 1 := by field_simp [hlt.ne]
    linarith
  have hβ_nonneg : ∀ j : Fin n, 0 ≤ β j := by
    intro j
    obtain ⟨x₁, hx₁Y, hcx₁⟩ := hslater
    by_contra hlt
    push Not at hlt
    let S_val : ℝ := max 0 ((α * p - α * (f x₁ + 1) - 1) / β j)
    let u : Fin (n + 1) → ℝ := Fin.cons (f x₁ + 1) (fun i => if i = j then S_val else 0)
    have huK : u ∈ K := by
      refine ⟨x₁, hx₁Y, by simp [u], fun i => ?_⟩
      by_cases hi : i = j
      · subst hi
        have h0 : 0 ≤ S_val := le_max_left _ _
        have hc := hcx₁ i
        simpa [u] using lt_of_lt_of_le hc h0
      · simpa [u, hi] using hcx₁ i
    have hsep := hL_sep u huK
    have hLu : L u = α * (f x₁ + 1) + β j * S_val := by
      rw [hL_eval]
      simp [u]
    rw [hL_pt, hLu] at hsep
    have hS : (α * p - α * (f x₁ + 1) - 1) / β j ≤ S_val := le_max_right _ _
    have hmul : S_val * β j ≤ ((α * p - α * (f x₁ + 1) - 1) / β j) * β j :=
      mul_le_mul_of_nonpos_right hS hlt.le
    have hsimp : ((α * p - α * (f x₁ + 1) - 1) / β j) * β j =
        α * p - α * (f x₁ + 1) - 1 := by field_simp [hlt.ne]
    linarith
  have hC : 0 < α + ∑ j : Fin n, β j := by
    obtain ⟨x₁, hx₁Y, hcx₁⟩ := hslater
    let u₁ : Fin (n + 1) → ℝ := Fin.cons (f x₁ + 1) (fun _ => 0)
    have hu₁K : u₁ ∈ K := ⟨x₁, hx₁Y, by simp [u₁], fun j => by simpa [u₁] using hcx₁ j⟩
    have hsep1 := hL_sep u₁ hu₁K
    by_contra hle
    have hsum0 : α + ∑ j : Fin n, β j = 0 :=
      le_antisymm (not_lt.mp hle) (add_nonneg hα_nonneg (Finset.sum_nonneg fun j _ => hβ_nonneg j))
    have hα0 : α = 0 := by
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => hβ_nonneg j)]
    have hβsum0 : ∑ j : Fin n, β j = 0 := by linarith
    have hβ0 : ∀ j : Fin n, β j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hβ_nonneg i)).mp hβsum0 j (Finset.mem_univ j)
    have hLu1 : L u₁ = 0 := by rw [hL_eval]; simp [hα0, hβ0]
    have hLpt0 : L pt = 0 := by rw [hL_pt, hα0, zero_mul]
    linarith
  have hineq : ∀ x ∈ Y, α * p ≤ α * f x + ∑ j : Fin n, β j * cs j x := by
    intro x hxY
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    let ε' : ℝ := ε / (α + ∑ j : Fin n, β j)
    have hε' : 0 < ε' := div_pos hε hC
    let u : Fin (n + 1) → ℝ := Fin.cons (f x + ε') (fun j => cs j x + ε')
    have huK : u ∈ K := ⟨x, hxY, by simp [u, hε'], fun j => by simp [u, hε']⟩
    have hsep := hL_sep u huK
    have hLu : L u = α * (f x + ε') + ∑ j : Fin n, β j * (cs j x + ε') := by
      rw [hL_eval]
      simp [u]
    rw [hL_pt, hLu] at hsep
    have hrhs : α * (f x + ε') + ∑ j : Fin n, β j * (cs j x + ε') =
        α * f x + ∑ j : Fin n, β j * cs j x + ε := by
      have hsum : α * (f x + ε') + ∑ j : Fin n, β j * (cs j x + ε') =
          α * f x + ∑ j : Fin n, β j * cs j x + (α + ∑ j : Fin n, β j) * ε' := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      rw [hsum]
      dsimp [ε']
      rw [mul_div_cancel₀ _ hC.ne']
    linarith
  have hα_pos : 0 < α := by
    by_contra hle
    have hα0 : α = 0 := le_antisymm (not_lt.mp hle) hα_nonneg
    obtain ⟨x₁, hx₁Y, hcx₁⟩ := hslater
    have h0 := hineq x₁ hx₁Y
    rw [hα0, zero_mul, zero_mul, zero_add] at h0
    have hterm_nonpos : ∀ j : Fin n, β j * cs j x₁ ≤ 0 := fun j =>
      mul_nonpos_of_nonneg_of_nonpos (hβ_nonneg j) (hcx₁ j).le
    have hsum_nonpos : ∑ j : Fin n, β j * cs j x₁ ≤ 0 :=
      Finset.sum_nonpos fun j _ => hterm_nonpos j
    have hsum_eq : ∑ j : Fin n, β j * cs j x₁ = 0 := le_antisymm hsum_nonpos h0
    have hβ0 : ∀ j : Fin n, β j = 0 := by
      intro j
      have hneg_sum : ∑ i : Fin n, -(β i * cs i x₁) = 0 := by
        simp [Finset.sum_neg_distrib, hsum_eq]
      have hzero_term := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        neg_nonneg.mpr (hterm_nonpos i)).mp hneg_sum j (Finset.mem_univ j)
      have hj0 : β j * cs j x₁ = 0 := by linarith
      rcases mul_eq_zero.mp hj0 with hbj | hcj
      · exact hbj
      · exact False.elim ((hcx₁ j).ne hcj)
    have hsum0 : α + ∑ j : Fin n, β j = 0 := by simp [hα0, hβ0]
    linarith [hC]
  refine ⟨fun j => β j / α, fun j => div_nonneg (hβ_nonneg j) hα_pos.le, fun x hxY => ?_⟩
  have hineq_x := hineq x hxY
  have hmul : p ≤ (α * f x + ∑ j : Fin n, β j * cs j x) / α := by
    rw [le_div_iff₀ hα_pos]
    linarith
  have hrew : (α * f x + ∑ j : Fin n, β j * cs j x) / α =
      f x + ∑ j : Fin n, (β j / α) * cs j x := by
    rw [add_div, Finset.sum_div]
    have h1 : α * f x / α = f x := by field_simp [hα_pos.ne']
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith

end OMA.P_mo_419171

theorem OMA.solution : type_of% @OMA.S_mo_419171.main := by
  intro X _ _ f g a b c d p hf hg ⟨x₀, hg0, ha0, hb0⟩ hmin
  let Y : Set X := {x | b x + d = 0}
  have hY : Convex ℝ Y := by
    intro x hx y hy s t hs ht hst
    change b (s • x + t • y) + d = 0
    have hbx : b x + d = 0 := hx
    have hby : b y + d = 0 := hy
    calc b (s • x + t • y) + d
        = s * (b x + d) + t * (b y + d) := by
            simp only [map_add, map_smul, smul_eq_mul]
            linear_combination -d * hst
      _ = 0 := by rw [hbx, hby]; ring
  have hconv_aff : ConvexOn ℝ Set.univ (fun x : X => a x + c) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
    simp only [smul_eq_mul]
    have heq : a (s • x + t • y) + c = s * (a x + c) + t * (a y + c) := by
      simp only [map_add, map_smul, smul_eq_mul]
      linear_combination -c * hst
    exact heq.le
  by_cases hstrict : ∃ x₁ ∈ Y, g x₁ < 0 ∧ a x₁ + c < 0
  · obtain ⟨x₁, hx₁Y, hg1, ha1⟩ := hstrict
    let cs : Fin 2 → X → ℝ := ![g, fun x => a x + c]
    have hcs : ∀ j : Fin 2, ConvexOn ℝ Set.univ (cs j) := fun j => by
      fin_cases j
      · exact hg
      · exact hconv_aff
    have hslater : ∃ x ∈ Y, ∀ j : Fin 2, cs j x < 0 := ⟨x₁, hx₁Y, fun j => by
      fin_cases j <;> simp [cs, hg1, ha1]⟩
    have hmin' : ∀ x ∈ Y, (∀ j : Fin 2, cs j x ≤ 0) → p ≤ f x := by
      intro x hxY hle
      exact hmin x (by simpa [cs] using hle 0) (by simpa [cs] using hle 1) hxY
    obtain ⟨lam, hlam, hineq⟩ :=
      OMA.P_mo_419171.convex_slater_subspace Y hY f hf cs hcs p hslater hmin'
    let l : ℝ := lam 0
    let m : ℝ := lam 1
    have hl : 0 ≤ l := hlam 0
    have hm : 0 ≤ m := hlam 1
    let φ : X → ℝ := fun x => f x + l * g x + m * (a x + c) - p
    have hφ : ConvexOn ℝ Set.univ φ := by
      refine (((hf.add (hg.smul hl)).add (hconv_aff.smul hm)).add_const (-p)).congr ?_
      intro x _
      simp [φ, sub_eq_add_neg, add_assoc]
    have hnonneg : ∀ x, b x + d = 0 → 0 ≤ φ x := by
      intro x hbx
      have h := hineq x hbx
      rw [Fin.sum_univ_two] at h
      dsimp [cs] at h
      dsimp [φ]
      linarith
    obtain ⟨v, hv⟩ := OMA.P_mo_419171.extend_affine_eq φ hφ b d x₀ hb0 hnonneg
    refine ⟨l, m, v, hl, hm, fun x => ?_⟩
    have hvx := hv x
    dsimp [φ] at hvx
    linarith
  · have ha0_eq : a x₀ + c = 0 := by
      by_contra hne
      have hlt : a x₀ + c < 0 := lt_of_le_of_ne ha0 hne
      exact hstrict ⟨x₀, hb0, hg0, hlt⟩
    have hge : ∀ x ∈ Y, 0 ≤ a x + c := by
      intro x hxY
      by_cases hgx : g x ≤ 0
      · by_contra hlt
        push Not at hlt
        by_cases hgx_lt : g x < 0
        · exact hstrict ⟨x, hxY, hgx_lt, hlt⟩
        · have hgx0 : g x = 0 := le_antisymm hgx (not_lt.mp hgx_lt)
          let y : X := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x
          have hyY : y ∈ Y := hY hb0 hxY (by norm_num) (by norm_num) (by norm_num)
          have hgy : g y < 0 := by
            have hle : g y ≤ (1 / 2 : ℝ) * g x₀ + (1 / 2 : ℝ) * g x := by
              simpa [y, smul_eq_mul] using hg.2 (Set.mem_univ x₀) (Set.mem_univ x)
                (by norm_num) (by norm_num) (by norm_num)
            linarith
          have hay : a y + c < 0 := by
            have heq : a y + c = (1 / 2 : ℝ) * (a x₀ + c) + (1 / 2 : ℝ) * (a x + c) := by
              simp only [y, map_add, map_smul, smul_eq_mul]
              ring
            linarith
          exact hstrict ⟨y, hyY, hgy, hay⟩
      · push Not at hgx
        let t : ℝ := (-g x₀) / (2 * (g x - g x₀))
        have hden : 0 < g x - g x₀ := by linarith
        have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
        have ht_le : t ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        have h1t_pos : 0 ≤ 1 - t := by linarith
        let y : X := (1 - t) • x₀ + t • x
        have hyY : y ∈ Y := hY hb0 hxY h1t_pos ht_pos.le (by ring)
        have hgy : g y < 0 := by
          have hle : g y ≤ (1 - t) * g x₀ + t * g x := by
            simpa [y, smul_eq_mul] using hg.2 (Set.mem_univ x₀) (Set.mem_univ x)
              h1t_pos ht_pos.le (by ring)
          have hcalc : (1 - t) * g x₀ + t * g x = g x₀ / 2 := by
            dsimp [t]
            field_simp [hden.ne']
            ring
          linarith
        by_contra hlt
        push Not at hlt
        have hay : a y + c < 0 := by
          have heq : a y + c = (1 - t) * (a x₀ + c) + t * (a x + c) := by
            simp only [y, map_add, map_smul, smul_eq_mul]
            ring
          rw [ha0_eq, mul_zero, zero_add] at heq
          rw [heq]
          exact mul_neg_of_pos_of_neg ht_pos hlt
        exact hstrict ⟨y, hyY, hgy, hay⟩
    have ha_zero_on_Y : ∀ x ∈ Y, a x + c = 0 := by
      intro x hxY
      have hpos1 := hge x hxY
      let x' : X := (2 : ℝ) • x₀ - x
      have hx'Y : x' ∈ Y := by
        change b ((2 : ℝ) • x₀ - x) + d = 0
        simp only [map_sub, map_smul, smul_eq_mul]
        have hbx : b x + d = 0 := hxY
        linarith
      have hpos2 := hge x' hx'Y
      have heq' : a x' + c = 2 * (a x₀ + c) - (a x + c) := by
        simp only [x', map_sub, map_smul, smul_eq_mul]
        ring
      rw [ha0_eq, mul_zero, zero_sub] at heq'
      linarith
    let cs : Fin 1 → X → ℝ := ![g]
    have hcs : ∀ j : Fin 1, ConvexOn ℝ Set.univ (cs j) := fun j => by
      fin_cases j
      exact hg
    have hslater : ∃ x ∈ Y, ∀ j : Fin 1, cs j x < 0 := ⟨x₀, hb0, fun j => by
      fin_cases j
      simpa [cs] using hg0⟩
    have hmin' : ∀ x ∈ Y, (∀ j : Fin 1, cs j x ≤ 0) → p ≤ f x := by
      intro x hxY hle
      exact hmin x (by simpa [cs] using hle 0) (le_of_eq (ha_zero_on_Y x hxY)) hxY
    obtain ⟨lam, hlam, hineq⟩ :=
      OMA.P_mo_419171.convex_slater_subspace Y hY f hf cs hcs p hslater hmin'
    let l : ℝ := lam 0
    have hl : 0 ≤ l := hlam 0
    let φ : X → ℝ := fun x => f x + l * g x - p
    have hφ : ConvexOn ℝ Set.univ φ := by
      refine ((hf.add (hg.smul hl)).add_const (-p)).congr ?_
      intro x _
      simp [φ, sub_eq_add_neg]
    have hnonneg : ∀ x, b x + d = 0 → 0 ≤ φ x := by
      intro x hbx
      have h := hineq x hbx
      simp only [Fin.sum_univ_one] at h
      dsimp [cs] at h
      dsimp [φ]
      linarith
    obtain ⟨v, hv⟩ := OMA.P_mo_419171.extend_affine_eq φ hφ b d x₀ hb0 hnonneg
    refine ⟨l, 0, v, hl, le_rfl, fun x => ?_⟩
    have hvx := hv x
    dsimp [φ] at hvx
    linarith
