import OMAStatements.S_mo_512396
import Mathlib
open OMA.S_mo_512396 Filter Topology
private lemma along (L : X → V → ℝ) (x u h : X) (p : V) (hu : u.1 ≠ 0)
    (hp : Momentum L x (vel u) p) :
    HasDerivAt (fun t : ℝ => density L x (u+t • h)) (-eta (EP L x u p) h) 0 := by
  obtain ⟨d,hd,he⟩ := hp
  have ht := (hasDerivAt_id (0:ℝ)).mul_const h.1 |>.const_add u.1
  simp only [id_eq, one_mul] at ht
  have hv : HasDerivAt (fun t : ℝ => u.2 + t • h.2) h.2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const h.2).const_add u.2
  have hi := ht.inv (by simpa using hu)
  have hw := hi.smul hv
  simp only [zero_smul, add_zero, zero_mul] at hw
  have hd' : HasFDerivAt (L x) d ((fun t : ℝ => (u.1+t*h.1)⁻¹ • (u.2+t • h.2)) 0) := by simpa [vel] using hd
  have hf := ht.mul (hd'.comp_hasDerivAt 0 hw)
  apply hf.congr_deriv
  simp [he, eta, EP, vel, Fin.sum_univ_three, Function.comp_def]
  field_simp
  ring
private lemma fo : IsOpen {u : X | timelike u} := by
  apply IsOpen.inter (isOpen_ne_fun continuous_fst continuous_const)
  apply isOpen_lt (f := fun _ : X => (0:ℝ)) (g := fun u => eta u u) continuous_const
  unfold eta
  fun_prop
private lemma sep (a b : X) (hab : ∀ h, eta a h = eta b h) : a = b := by
  apply Prod.ext
  · simpa [eta] using hab (1,0)
  · funext i
    simpa [eta, Pi.single_apply, mul_ite] using hab (0,Pi.single i 1)
theorem OMA.solution : type_of% @OMA.S_mo_512396.main := by
  intro A L M x u p q hA hu hAu act hp hq
  apply sep
  intro k
  obtain ⟨h,rfl⟩ := A.surjective k
  rw [hA]
  have ev : ∀ᶠ w in 𝓝 u, density L x w = density M (A x) (A w) := by
    filter_upwards [fo.mem_nhds hu, (fo.preimage A.continuous).mem_nhds hAu] with w hw ha
    obtain ⟨hl,hm,eq⟩ := act w hw ha
    have dl := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := 0) (hl.intervalIntegrable ..) (hl.stronglyMeasurableAtFilter _ _) hl.continuousAt
    have dm := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := 0) (hm.intervalIntegrable ..) (hm.stronglyMeasurableAtFilter _ _) hm.continuousAt
    rw [funext eq] at dl
    simpa using dl.unique dm
  have ht : Tendsto (fun t : ℝ => u+t • h) (𝓝 0) (𝓝 u) := by
    have hc : Continuous (fun t : ℝ => u+t • h) := by fun_prop
    simpa using (hc.continuousAt (x := (0:ℝ))).tendsto
  have eq : (fun t : ℝ => density L x (u+t • h)) =ᶠ[𝓝 0] (fun t => density M (A x) (A (u+t • h))) := ht.eventually ev
  have dl := along L x u h p hu.1 hp
  have dm := along M (A x) (A u) (A h) q hAu.1 hq
  have de := dl.congr_of_eventuallyEq eq.symm
  simp only [Function.comp_def, map_add, map_smul] at de
  linarith [de.unique dm]
