import OMAStatements.S_mo_407293
import Mathlib

-- Problem: mo-407293
-- Upstream: https://mathoverflow.net/questions/407293
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux407293
open OMA.S_mo_407293

theorem hr : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem hinv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) / 2 :=
  inv_eq_of_mul_eq_one_right (by linear_combination hr / 2)

theorem hr3 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
  linear_combination ((Real.sqrt 2 : ℝ) : ℂ) * hr

theorem hr4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
  linear_combination (((Real.sqrt 2 : ℝ) : ℂ) ^ 2 + 2) * hr

theorem dirac_jet {M : Type} [AddCommGroup M] [Module ℂ M] (d : Fin 4 → TwistedSpinor4 M) :
    diracJet d = ((Real.sqrt 2 : ℝ) : ℂ) • (delbarJet d + delbarAdjJet d) := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
  simp [diracJet, delbarJet, delbarAdjJet, cliffordOp, wedgeOp, contractOp, pi01, stdBasis,
    barTheta, antiHolDeriv, holDeriv, hinv, map_ofNat] <;>
  match_scalars <;>
  ((try simp only [Complex.coe_algebraMap]) <;> ring_nf <;>
    (try simp only [Complex.I_sq, hr, hr3, hr4]) <;> ring_nf)

theorem clifford_rel (u v : Fin 4 → ℝ) (ω : Spinor4) :
    cliffordOp u (cliffordOp v ω) + cliffordOp v (cliffordOp u ω) =
      ((-2 * euclidInner u v : ℝ) : ℂ) • ω := by
  obtain ⟨w0, ⟨w1, w2⟩, w12⟩ := ω
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
  simp [cliffordOp, wedgeOp, contractOp, pi01, euclidInner, hinv, map_ofNat] <;>
  ((try simp only [Complex.coe_algebraMap]) <;> ring_nf <;>
    (try simp only [Complex.I_sq, hr, hr3, hr4]) <;> ring_nf)

theorem skew (v : Fin 4 → ℝ) (ω η : Spinor4) :
    hermInner (cliffordOp v ω) η = -hermInner ω (cliffordOp v η) := by
  obtain ⟨w0, ⟨w1, w2⟩, w12⟩ := ω
  obtain ⟨e0, ⟨e1, e2⟩, e12⟩ := η
  simp [hermInner, cliffordOp, wedgeOp, contractOp, pi01]
  ring

theorem split {M : Type} [AddCommGroup M] [Module ℂ M]
    (s : Spinor4) (ds : Fin 4 → Spinor4) (t : M) (dt : Fin 4 → M) :
    diracJet (coupledJet s ds t dt) = pureTensor (diracJet ds) t + couplingRemainder s dt := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
  simp [diracJet, coupledJet, couplingRemainder, pureTensor, cliffordOp, wedgeOp, contractOp,
    pi01, stdBasis, hinv, map_ofNat] <;>
  match_scalars <;>
  ((try simp only [Complex.coe_algebraMap]) <;> ring_nf <;>
    (try simp only [Complex.I_sq, hr, hr3, hr4]) <;> ring_nf)

theorem remainder {M : Type} [AddCommGroup M] [Module ℂ M]
    (s : Spinor4) (dt : Fin 4 → M) :
    couplingRemainder s dt =
        ((Real.sqrt 2 : ℝ) : ℂ) • (pureTensor (wedgeOp (barTheta 0) s) (antiHolDeriv dt 0) +
              pureTensor (wedgeOp (barTheta 1) s) (antiHolDeriv dt 1) -
              pureTensor (contractOp (barTheta 0) s) (holDeriv dt 0) -
              pureTensor (contractOp (barTheta 1) s) (holDeriv dt 1)) := by
  obtain ⟨w0, ⟨w1, w2⟩, w12⟩ := s
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
  simp [couplingRemainder, pureTensor, cliffordOp, wedgeOp, contractOp, barTheta,
    antiHolDeriv, holDeriv, pi01, stdBasis, hinv, map_ofNat] <;>
  match_scalars <;>
  ((try simp only [Complex.coe_algebraMap]) <;> ring_nf <;>
    (try simp only [Complex.I_sq, hr, hr3, hr4]) <;> ring_nf)

theorem anti_add {M : Type} [AddCommGroup M] [Module ℂ M] (x y : Fin 4 → M) (a : Fin 2) :
    antiHolDeriv (fun j => x j + y j) a = antiHolDeriv x a + antiHolDeriv y a := by
  simp only [antiHolDeriv]; split_ifs <;> module

theorem hol_add {M : Type} [AddCommGroup M] [Module ℂ M] (x y : Fin 4 → M) (a : Fin 2) :
    holDeriv (fun j => x j + y j) a = holDeriv x a + holDeriv y a := by
  simp only [holDeriv]; split_ifs <;> module

theorem hol_neg {M : Type} [AddCommGroup M] [Module ℂ M] (x : Fin 4 → M) (a : Fin 2) :
    holDeriv (fun j => -x j) a = -holDeriv x a := by
  simp only [holDeriv]; split_ifs <;> module

theorem anti_wedge {M : Type} [AddCommGroup M] [Module ℂ M] (α : ℂ × ℂ)
    (x : Fin 4 → TwistedSpinor4 M) (a : Fin 2) :
    antiHolDeriv (fun j => wedgeOp α (x j)) a = wedgeOp α (antiHolDeriv x a) := by
  simp only [antiHolDeriv]
  split_ifs <;> refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [wedgeOp] <;> module

theorem hol_contract {M : Type} [AddCommGroup M] [Module ℂ M] (α : ℂ × ℂ)
    (x : Fin 4 → TwistedSpinor4 M) (a : Fin 2) :
    holDeriv (fun j => contractOp α (x j)) a = contractOp α (holDeriv x a) := by
  simp only [holDeriv]
  split_ifs <;> refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [contractOp] <;> module

theorem wedge_sq {M : Type} [AddCommGroup M] [Module ℂ M] (a b c : TwistedSpinor4 M) :
    wedgeOp (barTheta 0) (wedgeOp (barTheta 0) a + wedgeOp (barTheta 1) b) +
      wedgeOp (barTheta 1) (wedgeOp (barTheta 0) b + wedgeOp (barTheta 1) c) = 0 := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [wedgeOp, barTheta] <;> module

theorem contract_sq {M : Type} [AddCommGroup M] [Module ℂ M] (a b c : TwistedSpinor4 M) :
    -(contractOp (barTheta 0) (-(contractOp (barTheta 0) a + contractOp (barTheta 1) b)) +
      contractOp (barTheta 1) (-(contractOp (barTheta 0) b + contractOp (barTheta 1) c))) = 0 := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp [contractOp, barTheta] <;> module

theorem dj_add {M : Type} [AddCommGroup M] [Module ℂ M] (x y : Fin 4 → TwistedSpinor4 M) :
    delbarJet (fun j => x j + y j) = delbarJet x + delbarJet y := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
  simp [delbarJet, wedgeOp, barTheta, antiHolDeriv] <;> module

theorem dj_smul {M : Type} [AddCommGroup M] [Module ℂ M] (c : ℂ) (x : Fin 4 → TwistedSpinor4 M) :
    delbarJet (fun j => c • x j) = c • delbarJet x := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
  simp [delbarJet, wedgeOp, barTheta, antiHolDeriv] <;> module

theorem daj_add {M : Type} [AddCommGroup M] [Module ℂ M] (x y : Fin 4 → TwistedSpinor4 M) :
    delbarAdjJet (fun j => x j + y j) = delbarAdjJet x + delbarAdjJet y := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
  simp [delbarAdjJet, contractOp, barTheta, holDeriv] <;> module

theorem daj_smul {M : Type} [AddCommGroup M] [Module ℂ M] (c : ℂ) (x : Fin 4 → TwistedSpinor4 M) :
    delbarAdjJet (fun j => c • x j) = c • delbarAdjJet x := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
  simp [delbarAdjJet, contractOp, barTheta, holDeriv] <;> module

end OMA.Aux407293

open OMA.S_mo_407293 OMA.Aux407293 in
theorem OMA.solution : type_of% @OMA.S_mo_407293.main := by
  refine ⟨⟨?_, clifford_rel, skew, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro α ω η
    obtain ⟨a1, a2⟩ := α
    obtain ⟨w0, ⟨w1, w2⟩, w12⟩ := ω
    obtain ⟨e0, ⟨e1, e2⟩, e12⟩ := η
    simp [hermInner, wedgeOp, contractOp]
    ring
  · intro v ω h
    obtain ⟨w0, ⟨w1, w2⟩, w12⟩ := ω
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [cliffordOp, wedgeOp, contractOp]
  · intro v ω h
    obtain ⟨w0, ⟨w1, w2⟩, w12⟩ := ω
    obtain ⟨h1, h2⟩ := h
    simp only at h1 h2
    subst h1 h2
    simp [cliffordOp, wedgeOp, contractOp]
    rfl
  · intro M _ _ s ds t dt r2
    refine ⟨split s ds t dt, remainder s dt, ?_, ?_, dirac_jet _⟩
    · intro h1 h2
      rw [remainder s dt]
      obtain ⟨w0, ⟨w1, w2⟩, w12⟩ := s
      simp only [Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      subst h2
      congr 1
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
        simp [pureTensor, contractOp, barTheta]
    · intro h1 h2
      rw [remainder s dt]
      obtain ⟨w0, ⟨w1, w2⟩, w12⟩ := s
      simp only [Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h2
      subst h1
      rw [← smul_neg]
      congr 1
      refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
        simp [pureTensor, wedgeOp, barTheta] <;> abel
  · intro M _ _ nab r2 f
    have hD : ∀ x, diracOp f x = r2 • (delbarOp f x + delbarAdjOp f x) :=
      fun x => dirac_jet (fun j => f j x)
    refine ⟨hD, ?_⟩
    intro hcomm hA hH ω
    have hW : ∀ j a x, nab j (wedgeOp (barTheta a) x) = wedgeOp (barTheta a) (nab j x) :=
      fun j a x => (hcomm j a x).1
    have hC : ∀ j a x, nab j (contractOp (barTheta a) x) = contractOp (barTheta a) (nab j x) :=
      fun j a x => (hcomm j a x).2
    have e1 : delbarOp f (delbarOp f ω) = 0 := by
      simp only [delbarOp, f, delbarJet, map_add, hW, anti_add, anti_wedge]
      rw [hA ω]
      exact wedge_sq _ _ _
    have e2 : delbarAdjOp f (delbarAdjOp f ω) = 0 := by
      simp only [delbarAdjOp, f, delbarAdjJet, map_add, map_neg, hC, hol_neg, hol_add,
        hol_contract]
      rw [hH ω]
      exact contract_sq _ _ _
    have dadd : ∀ x y, delbarOp f (x + y) = delbarOp f x + delbarOp f y := by
      intro x y; simp only [delbarOp, f, map_add, dj_add]
    have dsm : ∀ (c : ℂ) x, delbarOp f (c • x) = c • delbarOp f x := by
      intro c x; simp only [delbarOp, f, map_smul, dj_smul]
    have aadd : ∀ x y, delbarAdjOp f (x + y) = delbarAdjOp f x + delbarAdjOp f y := by
      intro x y; simp only [delbarAdjOp, f, map_add, daj_add]
    have asm : ∀ (c : ℂ) x, delbarAdjOp f (c • x) = c • delbarAdjOp f x := by
      intro c x; simp only [delbarAdjOp, f, map_smul, daj_smul]
    have hrr : r2 * r2 = 2 := by rw [← sq]; exact hr
    refine ⟨e1, e2, ?_⟩
    rw [hD, hD ω, dsm, asm, dadd, aadd, e1, e2, smul_add, smul_smul, smul_smul, hrr]
    module
  · intro αK α α0
    constructor
    · intro h j; rw [h j]; ring
    · intro h j; linear_combination (-1 : ℂ) * h j
