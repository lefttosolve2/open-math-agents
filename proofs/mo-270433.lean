import OMAStatements.S_mo_270433
import Mathlib

/-!
Part 1: the given homotopy itself lifts through the identity.
Part 2: `values` is continuous and maps `I` into `I`. A lift of the identity homotopy starting at 0
would by the intermediate value theorem pass through 1/4, where `values` vanishes, a contradiction.
The fibre over 1 contains 1/2 and 1 but not 3/4, so it is not connected.
-/

theorem OMA.solution : type_of% @OMA.S_mo_270433.main := by
  refine ⟨fun Z _ g H h => ⟨H, h, fun _ _ => rfl⟩, ?_⟩
  have hcont : Continuous OMA.S_mo_270433.values := by
    unfold OMA.S_mo_270433.values
    refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
      · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
        intro x hx
        have hx' : x = 3 / 4 := hx
        subst hx'
        norm_num
      · intro x hx
        have hx' : x = 1 / 2 := hx
        subst hx'
        norm_num
    · intro x hx
      have hx' : x = 1 / 4 := hx
      subst hx'
      norm_num
  have hrange : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      0 ≤ OMA.S_mo_270433.values x ∧ OMA.S_mo_270433.values x ≤ 1 := by
    intro x h0 h1
    unfold OMA.S_mo_270433.values
    split_ifs <;> constructor <;> linarith
  have hge : ∀ x : ℝ, OMA.S_mo_270433.values x = 1 → 1 / 2 ≤ x := by
    intro x h
    unfold OMA.S_mo_270433.values at h
    split_ifs at h <;> linarith
  have v0 : OMA.S_mo_270433.values 0 = 0 := by norm_num [OMA.S_mo_270433.values]
  have v1 : OMA.S_mo_270433.values 1 = 1 := by norm_num [OMA.S_mo_270433.values]
  have vq : OMA.S_mo_270433.values (1 / 4) = 0 := by norm_num [OMA.S_mo_270433.values]
  have vh : OMA.S_mo_270433.values (1 / 2) = 1 := by norm_num [OMA.S_mo_270433.values]
  have v3 : OMA.S_mo_270433.values (3 / 4) = 0 := by norm_num [OMA.S_mo_270433.values]
  let q : C(OMA.S_mo_270433.I, OMA.S_mo_270433.I) :=
    ⟨fun x => ⟨OMA.S_mo_270433.values x, hrange x x.2.1 x.2.2⟩,
      Continuous.subtype_mk (hcont.comp continuous_subtype_val) _⟩
  refine ⟨q, fun _ => rfl, ?_, ?_, ?_⟩
  · intro x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hx' : x = 0 := hx
      subst hx'
      exact Subtype.ext v0
    · have hx' : x = 1 := hx
      subst hx'
      exact Subtype.ext v1
  · intro hL
    obtain ⟨L, hL0, hLq⟩ := hL (ContinuousMap.const Unit (0 : OMA.S_mo_270433.I))
      ⟨fun zt => zt.2, continuous_snd⟩ (fun _ => Subtype.ext v0.symm)
    let φ : OMA.S_mo_270433.I → ℝ := fun t => ((L ((), t) : OMA.S_mo_270433.I) : ℝ)
    have hφ : Continuous φ :=
      continuous_subtype_val.comp (L.continuous.comp (Continuous.prodMk continuous_const continuous_id))
    have hφ0 : φ 0 = 0 := congrArg Subtype.val (hL0 ())
    have hq : ∀ t : OMA.S_mo_270433.I, OMA.S_mo_270433.values (φ t) = (t : ℝ) :=
      fun t => congrArg Subtype.val (hLq () t)
    have hφ1 : 1 / 2 ≤ φ 1 := hge _ (hq 1)
    obtain ⟨t₀, ht₀⟩ := intermediate_value_univ 0 1 hφ
      (show (1 / 4 : ℝ) ∈ Set.Icc (φ 0) (φ 1) from ⟨by rw [hφ0]; norm_num, by linarith⟩)
    have h1 := hq t₀
    rw [ht₀, vq] at h1
    have ht : t₀ = 0 := Subtype.ext h1.symm
    rw [ht, hφ0] at ht₀
    norm_num at ht₀
  · intro hpc
    let a : {x : OMA.S_mo_270433.I // q x = 1} := ⟨⟨1 / 2, by norm_num, by norm_num⟩, Subtype.ext vh⟩
    let b : {x : OMA.S_mo_270433.I // q x = 1} := ⟨1, Subtype.ext v1⟩
    let ψ : {x : OMA.S_mo_270433.I // q x = 1} → ℝ := fun x => ((x : OMA.S_mo_270433.I) : ℝ)
    have hψ : Continuous ψ := continuous_subtype_val.comp continuous_subtype_val
    obtain ⟨x, hx⟩ := intermediate_value_univ a b hψ
      (show (3 / 4 : ℝ) ∈ Set.Icc (ψ a) (ψ b) from
        ⟨show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num, show (3 / 4 : ℝ) ≤ 1 by norm_num⟩)
    have h2 : OMA.S_mo_270433.values ((x : OMA.S_mo_270433.I) : ℝ) = 1 := congrArg Subtype.val x.2
    have hx' : ((x : OMA.S_mo_270433.I) : ℝ) = 3 / 4 := hx
    rw [hx', v3] at h2
    norm_num at h2
