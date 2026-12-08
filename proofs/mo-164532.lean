import OMAStatements.S_mo_164532

theorem OMA.solution : type_of% @OMA.S_mo_164532.main := by
  intro K V _ _ _ m n M
  have hrow : ∀ {k : ℕ} (x : Fin k → Module.End K V) (w : Fin k → V),
      OMA.S_mo_164532.operatorRow x w = ∑ i, x i (w i) := by
    intro x w; simp [OMA.S_mo_164532.operatorRow, LinearMap.lsum_apply]
  have hblock : ∀ (w : Fin n → V) (i : Fin m), OMA.S_mo_164532.operatorBlock M w i = ∑ j, M i j (w j) := by
    intro w i; simp [OMA.S_mo_164532.operatorBlock, hrow]
  have key : ∀ x : Fin m → Module.End K V,
      (∀ j v, ∑ i, x i (M i j v) = 0) ↔ ∀ w, OMA.S_mo_164532.operatorRow x (OMA.S_mo_164532.operatorBlock M w) = 0 := by
    intro x
    constructor
    · intro h w
      rw [hrow]
      simp only [hblock, map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => h j (w j)
    · intro h j v
      have := h (Pi.single j v)
      rw [hrow] at this
      have e : ∀ i, ∑ j', M i j' ((Pi.single j v : Fin n → V) j') = M i j v := by
        intro i
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      simpa only [hblock, e] using this
  have hle : ∀ x : OMA.S_mo_164532.LeftSolutions M,
      LinearMap.range (OMA.S_mo_164532.operatorBlock M) ≤ LinearMap.ker (OMA.S_mo_164532.operatorRow x.1) := by
    rintro x _ ⟨w, rfl⟩
    exact (key x.1).1 x.2 w
  let toFun : OMA.S_mo_164532.LeftSolutions M → (((Fin m → V) ⧸ LinearMap.range (OMA.S_mo_164532.operatorBlock M)) →ₗ[K] V) :=
    fun x => (LinearMap.range (OMA.S_mo_164532.operatorBlock M)).liftQ (OMA.S_mo_164532.operatorRow x.1) (hle x)
  have hcomp : ∀ x : OMA.S_mo_164532.LeftSolutions M,
      (toFun x).comp (LinearMap.range (OMA.S_mo_164532.operatorBlock M)).mkQ = OMA.S_mo_164532.operatorRow x.1 := by
    intro x
    exact (LinearMap.range (OMA.S_mo_164532.operatorBlock M)).liftQ_mkQ _ _
  have hinj : Function.Injective (fun x : Fin m → Module.End K V => OMA.S_mo_164532.operatorRow x) :=
    (LinearMap.lsum K (fun _ : Fin m => V) K).injective
  refine ⟨Equiv.ofBijective toFun ⟨?_, ?_⟩, hcomp⟩
  · intro x y hxy
    apply Subtype.ext
    apply hinj
    show OMA.S_mo_164532.operatorRow x.1 = OMA.S_mo_164532.operatorRow y.1
    rw [← hcomp x, ← hcomp y, hxy]
  · intro φ
    set f : (Fin m → V) →ₗ[K] V := φ.comp (LinearMap.range (OMA.S_mo_164532.operatorBlock M)).mkQ with hf
    obtain ⟨x, hx⟩ := (LinearMap.lsum K (fun _ : Fin m => V) K).surjective f
    have hxf : OMA.S_mo_164532.operatorRow x = f := hx
    have hsol : ∀ j v, ∑ i, x i (M i j v) = 0 := by
      rw [key]
      intro w
      rw [hxf, hf]
      have h0 : (Submodule.Quotient.mk (OMA.S_mo_164532.operatorBlock M w) :
          (Fin m → V) ⧸ LinearMap.range (OMA.S_mo_164532.operatorBlock M)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
      simp [Submodule.mkQ_apply, h0]
    refine ⟨⟨x, hsol⟩, ?_⟩
    apply (LinearMap.range (OMA.S_mo_164532.operatorBlock M)).linearMap_qext
    rw [hcomp ⟨x, hsol⟩]
    exact hxf
