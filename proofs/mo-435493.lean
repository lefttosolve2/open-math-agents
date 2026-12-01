import OMAStatements.S_mo_435493

namespace OMA.W435493
open OMA.S_mo_435493

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def R {k : ℕ} (Q : Fin k → Fin 3 → ℤ) (j : Fin k) : E :=
  WithLp.toLp 2 (fun c => (Q j c : ℝ))

lemma R_apply {k : ℕ} (Q : Fin k → Fin 3 → ℤ) (j : Fin k) (c : Fin 3) :
    R Q j c = (Q j c : ℝ) := rfl

def Good {k : ℕ} (Q : Fin k → Fin 3 → ℤ) : Prop :=
  ∀ j, (Q (next j) 0 - Q j 0) ^ 2 + (Q (next j) 1 - Q j 1) ^ 2 + (Q (next j) 2 - Q j 2) ^ 2 = 9

lemma norm_edge {k : ℕ} {Q : Fin k → Fin 3 → ℤ} (hQ : Good Q) (j : Fin k) :
    ‖R Q (next j) - R Q j‖ = 3 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, R_apply, Real.norm_eq_abs, sq_abs]
  have h : ((Q (next j) 0 : ℝ) - Q j 0) ^ 2 + ((Q (next j) 1 : ℝ) - Q j 1) ^ 2
      + ((Q (next j) 2 : ℝ) - Q j 2) ^ 2 = 3 ^ 2 := by
    have := hQ j
    norm_num
    exact_mod_cast this
  rw [h]
  exact Real.sqrt_sq (by norm_num)

lemma vel_eq {k : ℕ} {Q : Fin k → Fin 3 → ℤ} (hQ : Good Q) (j : Fin k) :
    velocity (R Q) j = (3 : ℝ)⁻¹ • (R Q (next j) - R Q j) := by
  unfold velocity
  rw [norm_edge hQ]

lemma vel_norm {k : ℕ} {Q : Fin k → Fin 3 → ℤ} (hQ : Good Q) (j : Fin k) :
    ‖velocity (R Q) j‖ = 1 := by
  rw [vel_eq hQ, norm_smul, norm_edge hQ]
  norm_num

lemma valid {k : ℕ} {Q : Fin k → Fin 3 → ℤ} (hQ : Good Q) (hinj : Function.Injective Q)
    (hturn : ∀ j, ¬ ∀ c, Q (next j) c - Q j c = Q (next (prev j)) c - Q (prev j) c)
    (hseg : ∀ j m, ¬ ((Q m 0 - Q j 0) * (Q (next j) 1 - Q j 1)
        = (Q m 1 - Q j 1) * (Q (next j) 0 - Q j 0)
      ∧ (Q m 0 - Q j 0) * (Q (next j) 2 - Q j 2) = (Q m 2 - Q j 2) * (Q (next j) 0 - Q j 0)
      ∧ (Q m 1 - Q j 1) * (Q (next j) 2 - Q j 2) = (Q m 2 - Q j 2) * (Q (next j) 1 - Q j 1)
      ∧ 0 < (Q m 0 - Q j 0) * (Q (next j) 0 - Q j 0) + (Q m 1 - Q j 1) * (Q (next j) 1 - Q j 1)
        + (Q m 2 - Q j 2) * (Q (next j) 2 - Q j 2)
      ∧ (Q m 0 - Q j 0) * (Q (next j) 0 - Q j 0) + (Q m 1 - Q j 1) * (Q (next j) 1 - Q j 1)
        + (Q m 2 - Q j 2) * (Q (next j) 2 - Q j 2) < 9)) : IsValidCycle (R Q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    apply hinj
    funext c
    have := congrArg (fun v : E => v c) h
    simp only [R_apply] at this
    exact_mod_cast this
  · intro j h
    rw [vel_eq hQ, vel_eq hQ] at h
    have h' := smul_right_injective E (by norm_num : (3 : ℝ)⁻¹ ≠ 0) h
    apply hturn j
    intro c
    have := congrArg (fun v : E => v c) h'
    simp only [PiLp.sub_apply, R_apply] at this
    exact_mod_cast this
  · intro j m hm
    rcases hm with ⟨a, b, ha, hb, hab, hM⟩
    have e : ∀ c, a * (Q j c : ℝ) + b * (Q (next j) c : ℝ) = (Q m c : ℝ) := by
      intro c
      have := congrArg (fun v : E => v c) hM
      simpa [R_apply] using this
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have hQr : ((Q (next j) 0 : ℝ) - Q j 0) ^ 2 + ((Q (next j) 1 : ℝ) - Q j 1) ^ 2
        + ((Q (next j) 2 : ℝ) - Q j 2) ^ 2 = 9 := by
      exact_mod_cast hQ j
    have haeq : a = 1 - b := by linarith
    subst haeq
    have c1 : ((Q m 0 : ℝ) - Q j 0) * ((Q (next j) 1 : ℝ) - Q j 1)
        = ((Q m 1 : ℝ) - Q j 1) * ((Q (next j) 0 : ℝ) - Q j 0) := by
      linear_combination (-((Q (next j) 1 : ℝ) - Q j 1)) * e0 + ((Q (next j) 0 : ℝ) - Q j 0) * e1
    have c2 : ((Q m 0 : ℝ) - Q j 0) * ((Q (next j) 2 : ℝ) - Q j 2)
        = ((Q m 2 : ℝ) - Q j 2) * ((Q (next j) 0 : ℝ) - Q j 0) := by
      linear_combination (-((Q (next j) 2 : ℝ) - Q j 2)) * e0 + ((Q (next j) 0 : ℝ) - Q j 0) * e2
    have c3 : ((Q m 1 : ℝ) - Q j 1) * ((Q (next j) 2 : ℝ) - Q j 2)
        = ((Q m 2 : ℝ) - Q j 2) * ((Q (next j) 1 : ℝ) - Q j 1) := by
      linear_combination (-((Q (next j) 2 : ℝ) - Q j 2)) * e1 + ((Q (next j) 1 : ℝ) - Q j 1) * e2
    have hdot : ((Q m 0 : ℝ) - Q j 0) * ((Q (next j) 0 : ℝ) - Q j 0)
        + ((Q m 1 : ℝ) - Q j 1) * ((Q (next j) 1 : ℝ) - Q j 1)
        + ((Q m 2 : ℝ) - Q j 2) * ((Q (next j) 2 : ℝ) - Q j 2) = 9 * b := by
      linear_combination (-((Q (next j) 0 : ℝ) - Q j 0)) * e0
        - ((Q (next j) 1 : ℝ) - Q j 1) * e1 - ((Q (next j) 2 : ℝ) - Q j 2) * e2 + b * hQr
    have d1 : (0 : ℝ) < ((Q m 0 : ℝ) - Q j 0) * ((Q (next j) 0 : ℝ) - Q j 0)
        + ((Q m 1 : ℝ) - Q j 1) * ((Q (next j) 1 : ℝ) - Q j 1)
        + ((Q m 2 : ℝ) - Q j 2) * ((Q (next j) 2 : ℝ) - Q j 2) := by rw [hdot]; linarith
    have d2 : ((Q m 0 : ℝ) - Q j 0) * ((Q (next j) 0 : ℝ) - Q j 0)
        + ((Q m 1 : ℝ) - Q j 1) * ((Q (next j) 1 : ℝ) - Q j 1)
        + ((Q m 2 : ℝ) - Q j 2) * ((Q (next j) 2 : ℝ) - Q j 2) < 9 := by rw [hdot]; linarith
    refine hseg j m ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast c1
    · exact_mod_cast c2
    · exact_mod_cast c3
    · exact_mod_cast d1
    · exact_mod_cast d2

def P : Fin 16 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, -2, -2], ![-1, 0, -4], ![-2, 2, -2], ![0, 1, 0], ![2, 0, -2],
    ![0, -1, -4], ![-2, -2, -2], ![-1, 0, 0], ![0, 2, -2], ![1, 0, -4], ![2, -2, -2],
    ![0, -1, 0], ![-2, 0, -2], ![0, 1, -4], ![2, 2, -2]]

def S : Fin 16 → Fin 16 := ![0, 9, 2, 7, 12, 5, 14, 3, 8, 1, 10, 15, 4, 13, 6, 11]

def PS : Fin 16 → Fin 3 → ℤ := fun j => P (S j)

def σ : Equiv.Perm (Fin 16) := ⟨S, S, by decide, by decide⟩

set_option maxRecDepth 100000 in
lemma goodP : Good P := by unfold Good; decide

set_option maxRecDepth 100000 in
lemma goodPS : Good PS := by unfold Good; decide

set_option maxRecDepth 100000 in
lemma injP : Function.Injective P := by unfold Function.Injective; decide

set_option maxRecDepth 100000 in
lemma injPS : Function.Injective PS := by unfold Function.Injective; decide

set_option maxRecDepth 100000 in
lemma turnP : ∀ j, ¬ ∀ c, P (next j) c - P j c = P (next (prev j)) c - P (prev j) c := by decide

set_option maxRecDepth 100000 in
lemma turnPS : ∀ j, ¬ ∀ c, PS (next j) c - PS j c = PS (next (prev j)) c - PS (prev j) c := by
  decide

set_option maxRecDepth 100000 in
lemma segP : ∀ j m, ¬ ((P m 0 - P j 0) * (P (next j) 1 - P j 1)
        = (P m 1 - P j 1) * (P (next j) 0 - P j 0)
      ∧ (P m 0 - P j 0) * (P (next j) 2 - P j 2) = (P m 2 - P j 2) * (P (next j) 0 - P j 0)
      ∧ (P m 1 - P j 1) * (P (next j) 2 - P j 2) = (P m 2 - P j 2) * (P (next j) 1 - P j 1)
      ∧ 0 < (P m 0 - P j 0) * (P (next j) 0 - P j 0) + (P m 1 - P j 1) * (P (next j) 1 - P j 1)
        + (P m 2 - P j 2) * (P (next j) 2 - P j 2)
      ∧ (P m 0 - P j 0) * (P (next j) 0 - P j 0) + (P m 1 - P j 1) * (P (next j) 1 - P j 1)
        + (P m 2 - P j 2) * (P (next j) 2 - P j 2) < 9) := by decide

set_option maxRecDepth 100000 in
lemma segPS : ∀ j m, ¬ ((PS m 0 - PS j 0) * (PS (next j) 1 - PS j 1)
        = (PS m 1 - PS j 1) * (PS (next j) 0 - PS j 0)
      ∧ (PS m 0 - PS j 0) * (PS (next j) 2 - PS j 2) = (PS m 2 - PS j 2) * (PS (next j) 0 - PS j 0)
      ∧ (PS m 1 - PS j 1) * (PS (next j) 2 - PS j 2) = (PS m 2 - PS j 2) * (PS (next j) 1 - PS j 1)
      ∧ 0 < (PS m 0 - PS j 0) * (PS (next j) 0 - PS j 0) + (PS m 1 - PS j 1) * (PS (next j) 1 - PS j 1)
        + (PS m 2 - PS j 2) * (PS (next j) 2 - PS j 2)
      ∧ (PS m 0 - PS j 0) * (PS (next j) 0 - PS j 0) + (PS m 1 - PS j 1) * (PS (next j) 1 - PS j 1)
        + (PS m 2 - PS j 2) * (PS (next j) 2 - PS j 2) < 9) := by decide

set_option maxRecDepth 100000 in
lemma K : ∀ i c, PS (next i) c - PS i c - (PS (next (prev i)) c - PS (prev i) c)
    = P (next (S i)) c - P (S i) c - (P (next (prev (S i))) c - P (prev (S i)) c) := by decide

lemma vdiff (i : Fin 16) : velocity (R PS) i - velocity (R PS) (prev i)
    = velocity (R P) (S i) - velocity (R P) (prev (S i)) := by
  rw [vel_eq goodPS, vel_eq goodPS, vel_eq goodP, vel_eq goodP, ← smul_sub, ← smul_sub]
  congr 1
  ext c
  simp only [PiLp.sub_apply, R_apply]
  exact_mod_cast K i c

lemma hcomp : R P ∘ σ = R PS := rfl

end OMA.W435493

open OMA.S_mo_435493 OMA.W435493 in
theorem OMA.solution : type_of% @OMA.S_mo_435493.main := by
  refine ⟨16, R P, σ, valid goodP injP turnP segP, ?_, ?_, ?_, ?_⟩
  · rw [hcomp]; exact valid goodPS injPS turnPS segPS
  · intro h
    rcases h with h | h
    · exact absurd (h 0) (by decide)
    · exact absurd (h 0) (by decide)
  · intro i
    rw [hcomp]
    show normal (R PS) i = normal (R P) (S i)
    unfold normal
    rw [vdiff i]
  · intro i
    rw [hcomp]
    show reflectionAngle (R PS) i = reflectionAngle (R P) (S i)
    have h1 := norm_sub_sq_real (velocity (R PS) i) (velocity (R PS) (prev i))
    have h2 := norm_sub_sq_real (velocity (R P) (S i)) (velocity (R P) (prev (S i)))
    rw [vdiff i, vel_norm goodPS, vel_norm goodPS] at h1
    rw [vel_norm goodP, vel_norm goodP] at h2
    have h3 : inner ℝ (velocity (R PS) i) (velocity (R PS) (prev i))
        = inner ℝ (velocity (R P) (S i)) (velocity (R P) (prev (S i))) := by linarith
    unfold reflectionAngle
    rw [h3]

