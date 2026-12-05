import OMAStatements.S_mo_236445

/-!
# Proof of MathOverflow 236445

We construct the canonical quotient homomorphism `φ : G →* A` from the limit of marked quotients
`G_i / K_i → A` and verify that the kernel of `φ` consists precisely of those elements `g(w)` whose
word representatives `w` eventually land in `K_i`.

Since `g(w) = 1` implies `gi_i(w) = 1 ∈ K_i` eventually, and `gi_i(w) ∈ K_i ↔ a(w) = 1` holds
eventually along the nontrivial `atTop` filter, we obtain `g.ker ≤ a.ker`. By surjectivity of `g`,
`a` descends to a surjective homomorphism `φ : G →* A` with `φ ∘ g = a`, giving
`g(w) ∈ φ.ker ↔ a(w) = 1 ↔ ∀ᶠ i in atTop, gi_i(w) ∈ K_i`.
-/

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_236445.main := by
  intro m G A _ _ Gi _ Ki g a gi hg_surj ha_surj hg_lim ha_lim
  have hker : g.ker ≤ a.ker := by
    intro w hw
    rw [MonoidHom.mem_ker] at hw ⊢
    have hgi1 : ∀ᶠ i in atTop, gi i w = 1 :=
      (hg_lim w).mono fun i hi => hi.mpr hw
    have hki : ∀ᶠ i in atTop, gi i w ∈ Ki i :=
      hgi1.mono fun i hi => by rw [hi]; exact (Ki i).one_mem
    obtain ⟨i, hi1, hi2⟩ := (hki.and (ha_lim w)).exists
    exact hi2.mp hi1
  have hwell : ∀ {w1 w2 : FreeGroup (Fin m)}, g w1 = g w2 → a w1 = a w2 := by
    intro w1 w2 hweq
    have hk : w1 * w2⁻¹ ∈ g.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hweq, mul_inv_cancel]
    have ha0 : a (w1 * w2⁻¹) = 1 := hker hk
    rw [map_mul, map_inv, mul_inv_eq_one] at ha0
    exact ha0
  let s : G → FreeGroup (Fin m) := Function.surjInv hg_surj
  have hs : ∀ x : G, g (s x) = x := Function.surjInv_eq hg_surj
  let φ : G →* A :=
    { toFun := fun x => a (s x)
      map_one' := by
        rw [hwell (show g (s 1) = g 1 by rw [hs, map_one]), map_one]
      map_mul' := fun x y => by
        rw [← map_mul]
        exact hwell (by rw [hs, map_mul, hs, hs]) }
  have hcomp : φ.comp g = a :=
    MonoidHom.ext fun w => hwell (hs (g w))
  refine ⟨φ, ?_, hcomp, ?_⟩
  · intro y
    obtain ⟨w, rfl⟩ := ha_surj y
    exact ⟨g w, hwell (hs (g w))⟩
  · intro w
    have hker_eq : g w ∈ φ.ker ↔ a w = 1 := by
      rw [MonoidHom.mem_ker]
      have hcomp_w : φ (g w) = a w := DFunLike.congr_fun hcomp w
      rw [hcomp_w]
    rw [hker_eq]
    constructor
    · intro haw
      exact (ha_lim w).mono fun i hi => hi.mpr haw
    · intro hki
      obtain ⟨i, hi1, hi2⟩ := (hki.and (ha_lim w)).exists
      exact hi2.mp hi1
