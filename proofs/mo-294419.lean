import OMAStatements.S_mo_294419

-- Credit: @faddat

namespace OMA.Sol294419

/-- The space of all rational sequences. -/
abbrev V : Type := ℕ → ℚ

/-- The first basis vector. -/
def e0 : V := Pi.single 0 1

/-- The right shift. -/
def S : V →ₗ[ℚ] V where
  toFun v := fun n => Nat.casesOn n 0 (fun k => v k)
  map_add' := by intro v w; funext n; cases n <;> simp
  map_smul' := by intro c v; funext n; cases n <;> simp

/-- The left shift. -/
def S' : V →ₗ[ℚ] V where
  toFun v := fun n => v (n + 1)
  map_add' := by intro v w; rfl
  map_smul' := by intro c v; rfl

/-- The matrix unit `E i j`, sending `v` to `v j` times the `i`-th basis vector. -/
def E (i j : ℕ) : Module.End ℚ V := (LinearMap.proj j).smulRight (Pi.single i (1 : ℚ))

theorem E_apply (i j : ℕ) (v : V) (n : ℕ) : E i j v n = if n = i then v j else 0 := by
  simp [E, Pi.single_apply]

theorem eq_smul_e0 (T : Module.End ℚ V) (hT : ∀ n, T e0 (n + 1) = 0) :
    T e0 = (T e0 0) • e0 := by
  funext m
  cases m with
  | zero => simp [e0]
  | succ k =>
    rw [hT k]
    simp [e0]

/-- The ring of endomorphisms of `V` preserving the line spanned by `e0`. -/
def RR : Subring (Module.End ℚ V) where
  carrier := {T | ∀ n, T e0 (n + 1) = 0}
  mul_mem' := by
    intro a b ha hb n
    show a (b e0) (n + 1) = 0
    rw [eq_smul_e0 b hb, map_smul]
    simp [ha n]
  one_mem' := by intro n; simp [e0]
  add_mem' := by intro a b ha hb n; simp [ha n, hb n]
  zero_mem' := by intro n; simp
  neg_mem' := by intro a ha n; simp [ha n]

/-- The block diagonal map `T ↦ diag(τ(T), T)`, where `τ(T)` is the eigenvalue of `T` on `e0`. -/
def αfun (T : Module.End ℚ V) : Module.End ℚ V where
  toFun v := fun n => Nat.casesOn n (T e0 0 * v 0) (fun k => T (S' v) k)
  map_add' := by intro v w; funext n; cases n <;> simp [mul_add]
  map_smul' := by intro c v; funext n; cases n <;> simp [mul_left_comm]

theorem αfun_zero (T : Module.End ℚ V) (v : V) : αfun T v 0 = T e0 0 * v 0 := rfl

theorem αfun_succ (T : Module.End ℚ V) (v : V) (k : ℕ) : αfun T v (k + 1) = T (S' v) k := rfl

theorem S'_αfun (T : Module.End ℚ V) (v : V) : S' (αfun T v) = T (S' v) := rfl

theorem S'_S (v : V) : S' (S v) = v := rfl

theorem S'_e0 : S' e0 = 0 := by funext n; simp [S', e0]

theorem αfun_mem (T : Module.End ℚ V) : αfun T ∈ RR := by
  intro n
  rw [αfun_succ, S'_e0, map_zero]
  rfl

/-- The endomorphism `α` of `RR`. -/
def α : RR →+* RR where
  toFun T := ⟨αfun T.1, αfun_mem T.1⟩
  map_one' := by
    apply Subtype.ext; apply LinearMap.ext; intro v; funext n
    cases n with
    | zero => show αfun 1 v 0 = v 0; rw [αfun_zero]; simp [e0]
    | succ k => show αfun 1 v (k + 1) = v (k + 1); rw [αfun_succ]; rfl
  map_mul' := by
    intro x y
    apply Subtype.ext; apply LinearMap.ext; intro v; funext n
    cases n with
    | zero =>
      show αfun (x.1 * y.1) v 0 = αfun x.1 (αfun y.1 v) 0
      rw [αfun_zero, αfun_zero, αfun_zero]
      show x.1 (y.1 e0) 0 * v 0 = _
      rw [eq_smul_e0 y.1 y.2, map_smul]
      have he : e0 0 = 1 := by simp [e0]
      simp only [Pi.smul_apply, smul_eq_mul, he]
      ring
    | succ k =>
      show αfun (x.1 * y.1) v (k + 1) = αfun x.1 (αfun y.1 v) (k + 1)
      rw [αfun_succ, αfun_succ, S'_αfun]
      rfl
  map_zero' := by
    apply Subtype.ext; apply LinearMap.ext; intro v; funext n
    cases n with
    | zero => show αfun 0 v 0 = 0; rw [αfun_zero]; simp
    | succ k => show αfun 0 v (k + 1) = 0; rw [αfun_succ]; rfl
  map_add' := by
    intro x y
    apply Subtype.ext; apply LinearMap.ext; intro v; funext n
    cases n with
    | zero =>
      show αfun (x.1 + y.1) v 0 = αfun x.1 v 0 + αfun y.1 v 0
      rw [αfun_zero, αfun_zero, αfun_zero]
      simp [add_mul]
    | succ k =>
      show αfun (x.1 + y.1) v (k + 1) = αfun x.1 v (k + 1) + αfun y.1 v (k + 1)
      rw [αfun_succ, αfun_succ, αfun_succ]
      rfl

theorem α_val (T : RR) : (α T).1 = αfun T.1 := rfl

theorem E_mem (i j : ℕ) (h : j ≠ 0 ∨ i = 0) : E i j ∈ RR := by
  intro n
  rw [E_apply]
  rcases h with h | h
  · simp [e0, h]
  · simp [h]

end OMA.Sol294419

open OMA.Sol294419 in
theorem OMA.solution : type_of% @OMA.S_mo_294419.main := by
  refine ⟨RR, inferInstance, α, ?_, ?_, ?_⟩
  · intro x y h
    apply Subtype.ext; apply LinearMap.ext; intro v; funext k
    have h1 : (α x).1 (S v) (k + 1) = (α y).1 (S v) (k + 1) := by rw [h]
    rw [α_val, α_val, αfun_succ, αfun_succ, S'_S] at h1
    exact h1
  · intro x y h r
    by_cases hy : y = 0
    · subst hy
      simp
    · have hx : x = 0 := by
        have hy1 : y.1 ≠ 0 := fun h0 => hy (Subtype.ext h0)
        obtain ⟨v, hv⟩ : ∃ v, y.1 v ≠ 0 := by
          by_contra hcon
          exact hy1 (LinearMap.ext fun v => by
            have : y.1 v = 0 := by_contra fun hv => hcon ⟨v, hv⟩
            simpa using this)
        obtain ⟨k, hk⟩ : ∃ k, y.1 v k ≠ 0 := by
          by_contra hcon
          exact hv (funext fun k => by_contra fun hk => hcon ⟨k, hk⟩)
        apply Subtype.ext; apply LinearMap.ext; intro z
        have hρ : (LinearMap.proj (k + 1) : V →ₗ[ℚ] ℚ).smulRight z ∈ RR := by
          intro n
          simp [e0]
        have h1 := h ⟨_, hρ⟩
        have h2 : x.1 (((LinearMap.proj (k + 1) : V →ₗ[ℚ] ℚ).smulRight z)
            ((α y).1 (S v))) = 0 := by
          have := congrArg (fun T : RR => T.1 (S v)) h1
          simpa using this
        rw [LinearMap.smulRight_apply, map_smul] at h2
        have h3 : (LinearMap.proj (k + 1) : V →ₗ[ℚ] ℚ) ((α y).1 (S v)) = y.1 v k := by
          show (α y).1 (S v) (k + 1) = y.1 v k
          rw [α_val, αfun_succ, S'_S]
        rw [h3] at h2
        simpa [hk] using h2
      subst hx
      simp
  · intro hrefl
    have hz : ∀ r : RR, (⟨E 1 1, E_mem 1 1 (Or.inl one_ne_zero)⟩ : RR) * r
        * ⟨E 0 0, E_mem 0 0 (Or.inr rfl)⟩ = 0 := by
      intro r
      apply Subtype.ext; apply LinearMap.ext; intro v; funext n
      show E 1 1 (r.1 (E 0 0 v)) n = 0
      have hb : E 0 0 v = v 0 • e0 := by
        funext m; simp [E_apply, e0, Pi.single_apply]
      rw [E_apply, hb, map_smul]
      have := r.2 0
      simp only [zero_add] at this
      simp [this]
    have hc := hrefl _ _ hz ⟨E 0 2, E_mem 0 2 (Or.inl two_ne_zero)⟩
    rw [Subring.mem_center_iff] at hc
    have h1 := hc ⟨E 0 0, E_mem 0 0 (Or.inr rfl)⟩
    have h2 := congrArg (fun T : RR => T.1 (Pi.single 2 1) 0) h1
    have h3 : E 0 0 (E 0 0 (E 0 2 (αfun (E 1 1) (Pi.single 2 1)))) 0
        = E 0 0 (E 0 2 (αfun (E 1 1) (E 0 0 (Pi.single 2 1)))) 0 := h2
    have h4 : αfun (E 1 1) (Pi.single 2 1) 2 = 1 := by
      rw [αfun_succ, E_apply]
      simp [S']
    have h5 : αfun (E 1 1) (E 0 0 (Pi.single 2 1)) 2 = 0 := by
      rw [αfun_succ, E_apply]
      simp [S', E_apply]
    simp only [E_apply, if_true, h4, h5] at h3
    exact one_ne_zero h3
