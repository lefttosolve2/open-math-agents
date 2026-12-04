import OMAStatements.S_mo_203588
import Mathlib

-- Credit: @Oceanswave

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_203588.main := by
  intro n a b
  let L : (OMA.S_mo_203588.Cell n → ℝ) →ₗ[ℝ]
      (OMA.S_mo_203588.Diagonal n → ℝ) × (OMA.S_mo_203588.Diagonal n → ℝ) :=
    { toFun := fun w =>
        (fun i => ∑ p with OMA.S_mo_203588.anti p = i, w p,
         fun i => ∑ p with OMA.S_mo_203588.diag p = i, w p)
      map_add' := fun w₁ w₂ => by
        apply Prod.ext <;> (funext i; simp [Finset.sum_add_distrib])
      map_smul' := fun r w => by
        apply Prod.ext <;> (funext i; simp [Finset.mul_sum]) }
  let K : Set ((OMA.S_mo_203588.Diagonal n → ℝ) × (OMA.S_mo_203588.Diagonal n → ℝ)) :=
    L '' stdSimplex ℝ (OMA.S_mo_203588.Cell n)
  have hmem_iff : (∃ w, OMA.S_mo_203588.Feasible a b w) ↔ (a, b) ∈ K := by
    constructor
    · rintro ⟨w, hIcc, hsum, hanti, hdiag⟩
      refine ⟨w, ⟨fun p => (hIcc p).1, hsum⟩, ?_⟩
      exact Prod.ext (funext hanti) (funext hdiag)
    · rintro ⟨w, ⟨hw0, hsum⟩, hLw⟩
      refine ⟨w, fun p => ⟨hw0 p, ?_⟩, hsum,
        fun i => congrFun (congrArg Prod.fst hLw) i,
        fun i => congrFun (congrArg Prod.snd hLw) i⟩
      rw [← hsum]
      exact Finset.single_le_sum (fun q _ => hw0 q) (Finset.mem_univ p)
  constructor
  · rintro ⟨w, hIcc, hsum, hanti, hdiag⟩ u v c hle
    have ha_sum : ∑ i, u i * a i = ∑ p, u (OMA.S_mo_203588.anti p) * w p := by
      calc
        ∑ i, u i * a i = ∑ i, u i * ∑ p with OMA.S_mo_203588.anti p = i, w p := by
          simp_rw [hanti]
        _ = ∑ i, ∑ p with OMA.S_mo_203588.anti p = i, u (OMA.S_mo_203588.anti p) * w p := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
        _ = ∑ p, u (OMA.S_mo_203588.anti p) * w p :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hb_sum : ∑ i, v i * b i = ∑ p, v (OMA.S_mo_203588.diag p) * w p := by
      calc
        ∑ i, v i * b i = ∑ i, v i * ∑ p with OMA.S_mo_203588.diag p = i, w p := by
          simp_rw [hdiag]
        _ = ∑ i, ∑ p with OMA.S_mo_203588.diag p = i, v (OMA.S_mo_203588.diag p) * w p := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
        _ = ∑ p, v (OMA.S_mo_203588.diag p) * w p :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    calc
      (∑ i, u i * a i) + (∑ i, v i * b i)
          = ∑ p, (u (OMA.S_mo_203588.anti p) + v (OMA.S_mo_203588.diag p)) * w p := by
            rw [ha_sum, hb_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p, c * w p :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hle p) (hIcc p).1
      _ = c := by rw [← Finset.mul_sum, hsum, mul_one]
  · intro hdual
    rw [hmem_iff]
    by_contra hnot
    have hK_conv : Convex ℝ K := (convex_stdSimplex ℝ _).linear_image L
    have hK_closed : IsClosed K :=
      ((isCompact_stdSimplex ℝ _).image L.continuous_of_finiteDimensional).isClosed
    obtain ⟨f, c, hfc, hfab⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hnot
    let u : OMA.S_mo_203588.Diagonal n → ℝ := fun i => f (Pi.single i 1, 0)
    let v : OMA.S_mo_203588.Diagonal n → ℝ := fun i => f (0, Pi.single i 1)
    have hf_eq : ∀ x y : OMA.S_mo_203588.Diagonal n → ℝ,
        f (x, y) = (∑ i, u i * x i) + (∑ i, v i * y i) := by
      intro x y
      have hdecomp : (x, y) =
          (∑ i : OMA.S_mo_203588.Diagonal n,
            x i • (Pi.single i (1 : ℝ), (0 : OMA.S_mo_203588.Diagonal n → ℝ))) +
          (∑ i : OMA.S_mo_203588.Diagonal n,
            y i • ((0 : OMA.S_mo_203588.Diagonal n → ℝ), Pi.single i (1 : ℝ))) := by
        apply Prod.ext
        · funext j
          simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single j (fun i _ hij => by simp [Pi.single_eq_of_ne hij.symm])
            (fun h => absurd (Finset.mem_univ j) h)]
          simp
        · funext j
          simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single j (fun i _ hij => by simp [Pi.single_eq_of_ne hij.symm])
            (fun h => absurd (Finset.mem_univ j) h)]
          simp
      rw [hdecomp, map_add, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul]
      congr 1 <;> (refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [u, v]; ring)
    have hle : ∀ p : OMA.S_mo_203588.Cell n,
        u (OMA.S_mo_203588.anti p) + v (OMA.S_mo_203588.diag p) ≤ c := by
      intro p
      let ep : OMA.S_mo_203588.Cell n → ℝ := Pi.single p 1
      have hLep : L ep = (Pi.single (OMA.S_mo_203588.anti p) 1,
          Pi.single (OMA.S_mo_203588.diag p) 1) := by
        apply Prod.ext
        · funext i
          by_cases h : i = OMA.S_mo_203588.anti p
          · subst h
            change ∑ q with OMA.S_mo_203588.anti q = OMA.S_mo_203588.anti p, Pi.single p (1 : ℝ) q = _
            rw [Finset.sum_eq_single p]
            · simp
            · intro q _ hqp
              simp [hqp]
            · intro hp
              exfalso
              exact hp (by simp)
          · change ∑ q with OMA.S_mo_203588.anti q = i, Pi.single p (1 : ℝ) q = _
            rw [Finset.sum_eq_zero]
            · simp [h]
            · intro q hq
              have hqp : q ≠ p := fun heq => h (heq ▸ (Finset.mem_filter.mp hq).2).symm
              simp [hqp]
        · funext i
          by_cases h : i = OMA.S_mo_203588.diag p
          · subst h
            change ∑ q with OMA.S_mo_203588.diag q = OMA.S_mo_203588.diag p, Pi.single p (1 : ℝ) q = _
            rw [Finset.sum_eq_single p]
            · simp
            · intro q _ hqp
              simp [hqp]
            · intro hp
              exfalso
              exact hp (by simp)
          · change ∑ q with OMA.S_mo_203588.diag q = i, Pi.single p (1 : ℝ) q = _
            rw [Finset.sum_eq_zero]
            · simp [h]
            · intro q hq
              have hqp : q ≠ p := fun heq => h (heq ▸ (Finset.mem_filter.mp hq).2).symm
              simp [hqp]
      have hfLep : f (L ep) < c := hfc (L ep) ⟨ep, single_mem_stdSimplex ℝ p, rfl⟩
      have hf_split : f (L ep) = u (OMA.S_mo_203588.anti p) + v (OMA.S_mo_203588.diag p) := by
        rw [hLep]
        have hpair : (Pi.single (OMA.S_mo_203588.anti p) (1 : ℝ),
            Pi.single (OMA.S_mo_203588.diag p) (1 : ℝ)) =
            (Pi.single (OMA.S_mo_203588.anti p) (1 : ℝ), (0 : OMA.S_mo_203588.Diagonal n → ℝ)) +
            ((0 : OMA.S_mo_203588.Diagonal n → ℝ), Pi.single (OMA.S_mo_203588.diag p) (1 : ℝ)) := by
          ext <;> simp
        rw [hpair, map_add]
      linarith
    have hbound := hdual u v c hle
    rw [hf_eq a b] at hfab
    linarith
