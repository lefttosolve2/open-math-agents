import OMAStatements.S_mo_462984
import Mathlib

-- Problem: mo-462984
-- Upstream: https://mathoverflow.net/questions/462984
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_462984

theorem OMA.solution : type_of% @OMA.S_mo_462984.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M E _ _ θ h0 ha hi P p0 pa
    let T := sectionTransport θ hi P
    have ev (t : ℝ) (p : M) (σ : ∀ q, E q) : T t σ (θ t p) = P t p (σ p) := by
      have aux (r : M) (e : r = p) (h : θ t r = θ t p) :
          h ▸ P t r (σ r) = P t p (σ p) := by
        subst r
        rfl
      exact aux _ (by simpa using hi (-t) p) (hi t (θ t p))
    have cast (σ : ∀ q, E q) {a b : M} (h : a = b) :
        σ a = h.symm ▸ σ b := by subst b; rfl
    have law (s t : ℝ) : (T s).comp (T t) = T (s + t) := by
      apply LinearMap.ext
      intro σ
      funext q
      obtain ⟨p, rfl⟩ : ∃ p, θ (s + t) p = q := ⟨_, hi _ q⟩
      change T s (T t σ) _ = T (s + t) σ _
      rw [ev (s + t), pa, cast (T s (T t σ)) (ha s t p), ev, ev]
    have zero : T 0 = LinearMap.id := by
      apply LinearMap.ext
      intro σ
      funext q
      obtain ⟨p, rfl⟩ : ∃ p, θ 0 p = q := ⟨_, hi _ q⟩
      change T 0 σ _ = σ _
      rw [ev, p0, cast σ (h0 p)]
    refine ⟨ev, law, zero, fun t => ?_, fun _ _ _ => rfl⟩
    change (T (-t)).comp (T t) = _ ∧ (T t).comp (T (-t)) = _
    rw [law, law, neg_add_cancel, add_neg_cancel, zero]
    exact ⟨rfl, rfl⟩
  · intro A _ _ P I X d p i inv di dp
    have h := di.mul dp
    rw [show I * P = fun _ => 1 from funext inv, p, i, mul_one, one_mul] at h
    exact eq_neg_of_add_eq_zero_right (h.unique (hasDerivAt_const _ _))
  · have comm {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
        (P I Q J : ℝ → A) (X Y : A)
        (p : P 0 = 1) (i : I 0 = 1) (q : Q 0 = 1) (j : J 0 = 1)
        (inv : ∀ t, I t * P t = 1)
        (di : HasDerivAt I X 0) (dp : HasDerivAt P (-X) 0)
        (dj : HasDerivAt J Y 0) (dq : HasDerivAt Q (-Y) 0) :
        ∃ d : ℝ → A, (∀ t, HasDerivAt (fun s => commFlow P I Q J t s) (d t) 0) ∧
          HasDerivAt d (X * Y - Y * X) 0 := by
      refine ⟨fun t => I t * Y * P t - Y, fun t => ?_, ?_⟩
      · have h := ((dj.const_mul (I t)).mul_const (P t)).mul dq
        rw [q, j, mul_one, mul_one, inv, one_mul] at h
        rw [← sub_eq_add_neg] at h
        exact h
      · have h := ((di.mul_const Y).mul dp).sub_const Y
        rw [p, i, mul_one, one_mul, mul_neg] at h
        rw [sub_eq_add_neg]
        exact h
    refine ⟨@comm, ?_⟩
    intro A _ _ P I Q J R X Y Z p i q j r inv di dp dj dq dr
    obtain ⟨d, hd, dd⟩ := comm P I Q J X Y p i q j inv di dp dj dq
    refine ⟨fun t => t • (-Z) + d t, fun t => ?_, ?_⟩
    · have ht : HasDerivAt (fun s : ℝ => t * s) t 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul t
      have h := (dr.scomp_of_eq 0 ht (mul_zero t).symm).mul (hd t)
      have hc : commFlow P I Q J t 0 = 1 := by simp [commFlow, j, q, inv]
      rw [hc, mul_one, Function.comp_apply, mul_zero, r, one_mul] at h
      exact h
    · have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (-Z)).add dd
      rw [one_smul, add_comm (-Z), ← sub_eq_add_neg] at h
      exact h
