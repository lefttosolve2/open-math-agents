import OMAStatements.S_mo_372407

namespace OMA.X_mo_372407

open OMA.S_mo_372407

/-- Finitely many orbits on maps from `Fin n` that are injective on a prescribed subset. -/
def PO (A : Type*) (H : Type*) [Group H] (ρ : H →* Equiv.Perm A) : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n)), ∃ R : Finset (Fin n → A),
    ∀ x : Fin n → A, Set.InjOn x S → ∃ y ∈ R, ∃ h : H, ∀ j ∈ S, x j = ρ h (y j)

lemma po_finite (A H : Type*) [Group H] [Finite A] (ρ : H →* Equiv.Perm A) : PO A H ρ := by
  classical
  intro n S
  have := Fintype.ofFinite A
  exact ⟨Finset.univ, fun x _ => ⟨x, Finset.mem_univ _, 1, by simp⟩⟩

lemma po_olig (H : Type*) [Group H] (ρ : H →* Equiv.Perm ℕ)
    (h : ∀ n : ℕ, ∃ R : Finset (Fin n ↪ ℕ),
      ∀ x : Fin n ↪ ℕ, ∃ y ∈ R, ∃ h : H, ∀ j, x j = ρ h (y j)) :
    PO ℕ H ρ := by
  classical
  intro n S
  obtain ⟨R, hR⟩ := h n
  refine ⟨R.image (fun y : Fin n ↪ ℕ => (y : Fin n → ℕ)), fun x hx => ?_⟩
  have hlt : ∀ j, x j < (∑ j, x j) + 1 := fun j => by
    have := Finset.single_le_sum (f := x) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  let x' : Fin n → ℕ := fun j => if j ∈ S then x j else (∑ j, x j) + 1 + j
  have hinj : Function.Injective x' := by
    intro a b hab
    simp only [x'] at hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [ha, hb, if_true, if_false] at hab
    · exact hx ha hb hab
    · have := hlt a; omega
    · have := hlt b; omega
    · exact Fin.ext (by omega)
  obtain ⟨y, hy, g, hg⟩ := hR ⟨x', hinj⟩
  refine ⟨y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, g, fun j hj => ?_⟩
  have := hg j
  simpa [x', hj] using this

lemma prod_olig (A K Q : Type*) [Group K] [Group Q] (ρK : K →* Equiv.Perm A)
    (ρQ : Q →* Equiv.Perm ℕ) (hK : PO A K ρK) (hQ : PO ℕ Q ρQ) (a0 : A) (e : A ⊕ ℕ ≃ ℕ)
    (n : ℕ) :
    ∃ R : Finset (Fin n ↪ ℕ), ∀ x : Fin n ↪ ℕ, ∃ y ∈ R, ∃ k : K, ∃ q : Q,
      ∀ j, x j = e ((Equiv.sumCongr (ρK k) (ρQ q)) (e.symm (y j))) := by
  classical
  choose RK hRK using hK n
  choose RQ hRQ using hQ n
  let comb : Finset (Fin n) → (Fin n → A) → (Fin n → ℕ) → (Fin n → ℕ) :=
    fun S yL yR j => e (if j ∈ S then Sum.inl (yL j) else Sum.inr (yR j))
  let F : Finset (Fin n → ℕ) :=
    Finset.univ.biUnion (fun S => ((RK S) ×ˢ (RQ Sᶜ)).image (fun p => comb S p.1 p.2))
  have hfin : {y : Fin n ↪ ℕ | (y : Fin n → ℕ) ∈ F}.Finite :=
    Set.Finite.preimage (DFunLike.coe_injective.injOn) F.finite_toSet
  refine ⟨hfin.toFinset, fun x => ?_⟩
  let z : Fin n → A ⊕ ℕ := fun j => e.symm (x j)
  have hz : Function.Injective z := e.symm.injective.comp x.injective
  let S : Finset (Fin n) := Finset.univ.filter (fun j => (z j).isLeft)
  have hS : ∀ j, j ∈ S ↔ (z j).isLeft := fun j => by simp [S]
  let xL : Fin n → A := fun j => Sum.elim id (fun _ => a0) (z j)
  let xR : Fin n → ℕ := fun j => Sum.elim (fun _ => 0) id (z j)
  have hxL : Set.InjOn xL S := by
    intro a ha b hb hab
    have ha' := (hS a).mp ha
    have hb' := (hS b).mp hb
    apply hz
    obtain ⟨u, hu⟩ := Sum.isLeft_iff.mp ha'
    obtain ⟨v, hv⟩ := Sum.isLeft_iff.mp hb'
    simp only [xL, hu, hv, Sum.elim_inl, id] at hab
    rw [hu, hv, hab]
  have hxR : Set.InjOn xR (Sᶜ : Finset (Fin n)) := by
    intro a ha b hb hab
    have ha' : ¬ (z a).isLeft := fun h => by simpa [(hS a).mpr h] using ha
    have hb' : ¬ (z b).isLeft := fun h => by simpa [(hS b).mpr h] using hb
    apply hz
    obtain ⟨u, hu⟩ := Sum.isRight_iff.mp (by simpa using ha')
    obtain ⟨v, hv⟩ := Sum.isRight_iff.mp (by simpa using hb')
    simp only [xR, hu, hv, Sum.elim_inr, id] at hab
    rw [hu, hv, hab]
  obtain ⟨yL, hyL, k, hk⟩ := hRK S xL hxL
  obtain ⟨yR, hyR, q, hq⟩ := hRQ Sᶜ xR hxR
  have key : ∀ j, x j = e ((Equiv.sumCongr (ρK k) (ρQ q)) (e.symm (comb S yL yR j))) := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨u, hu⟩ := Sum.isLeft_iff.mp ((hS j).mp hj)
      have h1 := hk j hj
      simp only [xL, hu, Sum.elim_inl, id] at h1
      simp only [comb, hj, if_true, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
      rw [← h1, ← hu]
      simp [z]
    · have hj' : ¬ (z j).isLeft := fun h => hj ((hS j).mpr h)
      obtain ⟨u, hu⟩ := Sum.isRight_iff.mp (by simpa using hj')
      have h1 := hq j (by simpa using hj)
      simp only [xR, hu, Sum.elim_inr, id] at h1
      simp only [comb, hj, if_false, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
      rw [← h1, ← hu]
      simp [z]
  have hinj : Function.Injective (comb S yL yR) := by
    intro a b hab
    apply x.injective
    rw [key a, key b, hab]
  refine ⟨⟨comb S yL yR, hinj⟩, ?_, k, q, key⟩
  rw [Set.Finite.mem_toFinset]
  show comb S yL yR ∈ F
  simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_product]
  exact ⟨S, (yL, yR), ⟨hyL, hyR⟩, rfl⟩

lemma main_aux (A K G Q : Type*) [Group K] [Group G] [Group Q]
    (i : K →* G) (p : G →* Q)
    (hi : Function.Injective i) (hip : i.range = p.ker)
    (s : Q →* G) (hs : p.comp s = MonoidHom.id Q) (hc : ∀ k q, Commute (i k) (s q))
    (ρK : K →* Equiv.Perm A) (hρK : Function.Injective ρK)
    (ρQ : Q →* Equiv.Perm ℕ) (hρQ : Function.Injective ρQ)
    (hK : PO A K ρK) (hQ : PO ℕ Q ρQ) (a0 : A) (e : A ⊕ ℕ ≃ ℕ) : Oligomorphic G := by
  have hps : ∀ q, p (s q) = q := fun q => by
    have := congrArg (fun f => f q) hs
    simpa using this
  have hpi : ∀ k, p (i k) = 1 := fun k => by
    have : i k ∈ p.ker := hip ▸ ⟨k, rfl⟩
    exact this
  let f : K × Q →* G := MonoidHom.noncommCoprod i s hc
  have hf : ∀ k q, f (k, q) = i k * s q := fun k q => rfl
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨k, q⟩ h
    rw [hf] at h
    have h2 := congrArg p h
    rw [map_mul, hpi, hps, one_mul, map_one] at h2
    rw [h2, map_one, mul_one] at h
    have : k = 1 := hi (by rw [h, map_one])
    rw [this, h2]; rfl
  have hfsurj : Function.Surjective f := by
    intro g
    have : g * (s (p g))⁻¹ ∈ i.range := by
      rw [hip, MonoidHom.mem_ker, map_mul, map_inv, hps, mul_inv_cancel]
    obtain ⟨k, hk⟩ := this
    exact ⟨(k, p g), by rw [hf, hk, inv_mul_cancel_right]⟩
  let E : K × Q ≃* G := MulEquiv.ofBijective f ⟨hfinj, hfsurj⟩
  let ρ0 : K × Q →* Equiv.Perm ℕ :=
    (e.permCongrHom.toMonoidHom.comp (Equiv.Perm.sumCongrHom A ℕ)).comp (ρK.prodMap ρQ)
  have hρ0 : Function.Injective ρ0 := by
    refine (e.permCongrHom.injective.comp Equiv.Perm.sumCongrHom_injective).comp ?_
    exact Function.Injective.prodMap hρK hρQ
  refine ⟨ρ0.comp E.symm.toMonoidHom, hρ0.comp E.symm.injective, fun n => ?_⟩
  obtain ⟨R, hR⟩ := prod_olig A K Q ρK ρQ hK hQ a0 e n
  refine ⟨R, fun x => ?_⟩
  obtain ⟨y, hy, k, q, h⟩ := hR x
  refine ⟨y, hy, E (k, q), fun j => ?_⟩
  rw [h j]
  simp [ρ0]

end OMA.X_mo_372407

open OMA.S_mo_372407 OMA.X_mo_372407 in
theorem OMA.solution : type_of% @OMA.S_mo_372407.main := by
  intro K G Q _ _ _ _ _ _ i p hi _ hip hQ hK hs
  obtain ⟨s, hs, hc⟩ := hs
  obtain ⟨ρQ, hρQ, hQ'⟩ := hQ
  have hPQ := po_olig Q ρQ hQ'
  rcases hK with hfin | ⟨ρK, hρK, hK'⟩
  · -- regular action of the finite kernel on itself
    let ρK : K →* Equiv.Perm K := MulAction.toPermHom K K
    have hρK : Function.Injective ρK := by
      intro a b hab
      have := congrArg (fun σ : Equiv.Perm K => σ 1) hab
      simpa [ρK] using this
    obtain ⟨e⟩ : Nonempty (K ⊕ ℕ ≃ ℕ) := nonempty_equiv_of_countable
    exact main_aux K K G Q i p hi hip s hs hc ρK hρK ρQ hρQ (po_finite K K ρK) hPQ 1 e
  · exact main_aux ℕ K G Q i p hi hip s hs hc ρK hρK ρQ hρQ (po_olig K ρK hK') hPQ 0
      Equiv.natSumNatEquivNat
