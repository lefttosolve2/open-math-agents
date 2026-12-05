import OMAStatements.S_arxiv_2211_00438

namespace OMA.P_arxiv_2211_00438

open OMA.S_arxiv_2211_00438

theorem solution : type_of% @OMA.S_arxiv_2211_00438.main := by
  intro G Q D _ _ _ _ _ π φG φ hker hcomm htrans huniq
  classical
  obtain ⟨r₀⟩ := htrans
  let coord : Transversal π → D → Q → D := fun r x => (huniq r x).choose
  have hcoord_sum : ∀ r x, (∑ q, r.val q • φ (coord r x q)) = x :=
    fun r x => (huniq r x).choose_spec.1
  have hcoord_eq : ∀ r x c, (∑ q, r.val q • φ (c q)) = x → c = coord r x :=
    fun r x c hc => (huniq r x).choose_spec.2 c hc
  have hindep : ∀ (r₁ r₂ : Transversal π) (x : D), coord r₁ x 1 = coord r₂ x 1 := by
    intro r₁ r₂ x
    have hchoose : ∀ q : Q, ∃ h : G, φG h = (r₂.val q)⁻¹ * r₁.val q ∧ (q = 1 → h = 1) := by
      intro q
      by_cases hq : q = 1
      · subst hq
        refine ⟨1, ?_, fun _ => rfl⟩
        rw [r₁.property.2, r₂.property.2, map_one, inv_one, mul_one]
      · have hpi : π ((r₂.val q)⁻¹ * r₁.val q) = 1 := by
          rw [map_mul, map_inv, r₂.property.1 q, r₁.property.1 q, inv_mul_cancel]
        obtain ⟨h, hh⟩ := hker _ hpi
        exact ⟨h, hh, fun h1 => (hq h1).elim⟩
    choose h hh h1 using hchoose
    have hsum : (∑ q, r₂.val q • φ (h q • coord r₁ x q)) = x := by
      calc
        (∑ q, r₂.val q • φ (h q • coord r₁ x q))
            = ∑ q, (r₂.val q * φG (h q)) • φ (coord r₁ x q) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [hcomm, mul_smul]
        _ = ∑ q, r₁.val q • φ (coord r₁ x q) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [hh q, mul_inv_cancel_left]
        _ = x := hcoord_sum r₁ x
    have hc := hcoord_eq r₂ x (fun q => h q • coord r₁ x q) hsum
    have hc1 := congrFun hc 1
    simpa [h1 1 rfl] using hc1
  let ψ : D →+ D :=
    { toFun := fun x => coord r₀ x 1
      map_zero' := by
        have h0 : (∑ q : Q, r₀.val q • φ ((fun _ => (0 : D)) q)) = 0 := by
          simp
        exact (congrFun (hcoord_eq r₀ 0 (fun _ => 0) h0) 1).symm
      map_add' := fun x y => by
        have hadd : (∑ q : Q, r₀.val q • φ (coord r₀ x q + coord r₀ y q)) = x + y := by
          simp_rw [map_add, smul_add, Finset.sum_add_distrib, hcoord_sum]
        exact (congrFun (hcoord_eq r₀ (x + y) (fun q => coord r₀ x q + coord r₀ y q) hadd) 1).symm }
  have hψ_eq : ∀ (r : Transversal π) (x : D), ψ x = coord r x 1 :=
    fun r x => hindep r₀ r x
  have hleft : Function.LeftInverse ψ φ := by
    intro x
    let c : Q → D := fun q => if q = 1 then x else 0
    have hsum : (∑ q, r₀.val q • φ (c q)) = φ x := by
      rw [Finset.sum_eq_single (1 : Q)]
      · simp [c, r₀.property.2]
      · intro q _ hq
        simp [c, hq]
      · intro h; exact (h (Finset.mem_univ 1)).elim
    have hc := hcoord_eq r₀ (φ x) c hsum
    simpa [ψ, c] using (congrFun hc 1).symm
  have hvanish : ∀ g x, π g ≠ 1 → ψ (g • φ x) = 0 := by
    intro g x hg
    let r : Transversal π :=
      ⟨fun q => if q = π g then g else r₀.val q,
        ⟨fun q => by dsimp only; split_ifs with hq <;> [exact hq.symm; exact r₀.property.1 q],
         by dsimp only; simp [Ne.symm hg, r₀.property.2]⟩⟩
    let c : Q → D := fun q => if q = π g then x else 0
    have hsum : (∑ q, r.val q • φ (c q)) = g • φ x := by
      rw [Finset.sum_eq_single (π g)]
      · simp [r, c]
      · intro q _ hq
        simp [c, hq]
      · intro h; exact (h (Finset.mem_univ (π g))).elim
    rw [hψ_eq r]
    have hc := hcoord_eq r (g • φ x) c hsum
    simpa [c, Ne.symm hg] using (congrFun hc 1).symm
  have hdecomp : ∀ (r : Transversal π) (x : D),
      (∑ q, r.val q • φ (ψ ((r.val q)⁻¹ • x))) = x := by
    intro r x
    have hq_eq : ∀ q₀ : Q, ψ ((r.val q₀)⁻¹ • x) = coord r x q₀ := by
      intro q₀
      let r' : Transversal π :=
        ⟨fun q => (r.val q₀)⁻¹ * r.val (q₀ * q),
          ⟨fun q => by rw [map_mul, map_inv, r.property.1, r.property.1, inv_mul_cancel_left],
           by simp⟩⟩
      have hsum : (∑ q, r'.val q • φ (coord r x (q₀ * q))) = (r.val q₀)⁻¹ • x := by
        calc
          (∑ q, r'.val q • φ (coord r x (q₀ * q)))
              = ∑ q, (r.val q₀)⁻¹ • (r.val (q₀ * q) • φ (coord r x (q₀ * q))) := by
                refine Finset.sum_congr rfl fun q _ => ?_
                simp only [r', mul_smul]
          _ = (r.val q₀)⁻¹ • ∑ q, r.val (q₀ * q) • φ (coord r x (q₀ * q)) := by
                rw [Finset.smul_sum]
          _ = (r.val q₀)⁻¹ • ∑ q, r.val q • φ (coord r x q) := by
                congr 1
                exact Equiv.sum_comp (Equiv.mulLeft q₀) (fun q => r.val q • φ (coord r x q))
          _ = (r.val q₀)⁻¹ • x := by rw [hcoord_sum r x]
      rw [hψ_eq r']
      have hc := hcoord_eq r' ((r.val q₀)⁻¹ • x) (fun q => coord r x (q₀ * q)) hsum
      simpa using (congrFun hc 1).symm
    simp_rw [hq_eq]
    exact hcoord_sum r x
  have hequiv : ∀ (aG : G ≃* G) (a : D ≃+ D),
      (∀ g, π (aG g) = 1 ↔ π g = 1) →
      (∀ g x, a (g • x) = aG g • a x) →
      (∀ x, a (φ x) = φ (a x)) →
      ∀ x, ψ (a x) = a (ψ x) := by
    intro aG a hpi ha_smul ha_phi x
    have hpi_eq : ∀ g₁ g₂, π (aG g₁) = π (aG g₂) ↔ π g₁ = π g₂ := by
      intro g₁ g₂
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← map_inv, ← map_mul, hpi,
        map_mul, map_inv, mul_inv_eq_one]
    have hsurj_pi : Function.Surjective π := fun q => ⟨r₀.val q, r₀.property.1 q⟩
    let aQ_fun : Q → Q := fun q => π (aG (r₀.val q))
    have haQ_apply : ∀ g, aQ_fun (π g) = π (aG g) := fun g =>
      (hpi_eq (r₀.val (π g)) g).mpr (r₀.property.1 (π g))
    have haQ_inj : Function.Injective aQ_fun := by
      intro q₁ q₂ hq
      have h1 := (hpi_eq (r₀.val q₁) (r₀.val q₂)).mp hq
      rwa [r₀.property.1 q₁, r₀.property.1 q₂] at h1
    have haQ_bij : Function.Bijective aQ_fun :=
      ⟨haQ_inj, Finite.injective_iff_surjective.mp haQ_inj⟩
    let aQ : Q ≃ Q := Equiv.ofBijective aQ_fun haQ_bij
    have haQ_one : aQ 1 = 1 := by
      change π (aG (r₀.val 1)) = 1
      rw [r₀.property.2, map_one, map_one]
    have haQ_symm_one : aQ.symm 1 = 1 := by
      rw [Equiv.symm_apply_eq, haQ_one]
    let r' : Transversal π :=
      ⟨fun q => aG (r₀.val (aQ.symm q)),
        ⟨fun q => by
           rw [← haQ_apply, r₀.property.1]
           exact aQ.apply_symm_apply q,
         by dsimp only; rw [haQ_symm_one, r₀.property.2, map_one]⟩⟩
    have hsum : (∑ q, r'.val q • φ (a (coord r₀ x (aQ.symm q)))) = a x := by
      calc
        (∑ q, r'.val q • φ (a (coord r₀ x (aQ.symm q))))
            = ∑ q, a (r₀.val (aQ.symm q) • φ (coord r₀ x (aQ.symm q))) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [ha_smul, ha_phi]
        _ = ∑ q, a (r₀.val q • φ (coord r₀ x q)) :=
              Equiv.sum_comp aQ.symm (fun q => a (r₀.val q • φ (coord r₀ x q)))
        _ = a (∑ q, r₀.val q • φ (coord r₀ x q)) := (map_sum a _ _).symm
        _ = a x := by rw [hcoord_sum r₀ x]
    rw [hψ_eq r']
    have hc := hcoord_eq r' (a x) (fun q => a (coord r₀ x (aQ.symm q))) hsum
    have hc1 := congrFun hc 1
    simpa [ψ, haQ_symm_one] using hc1.symm
  refine ⟨ψ, ⟨hleft, hvanish, hdecomp, hequiv⟩, ?_⟩
  intro ψ' ⟨hleft', hvanish', _, _⟩
  ext x
  have hx := hcoord_sum r₀ x
  calc
    ψ' x = ψ' (∑ q, r₀.val q • φ (coord r₀ x q)) := by rw [hx]
    _ = ∑ q, ψ' (r₀.val q • φ (coord r₀ x q)) := map_sum ψ' _ _
    _ = ψ' (r₀.val 1 • φ (coord r₀ x 1)) := by
          rw [Finset.sum_eq_single (1 : Q)]
          · intro q _ hq
            exact hvanish' (r₀.val q) (coord r₀ x q) (by rwa [r₀.property.1 q])
          · intro h; exact (h (Finset.mem_univ 1)).elim
    _ = coord r₀ x 1 := by rw [r₀.property.2, one_smul, hleft']
    _ = ψ x := rfl

end OMA.P_arxiv_2211_00438

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00438.main :=
  OMA.P_arxiv_2211_00438.solution
