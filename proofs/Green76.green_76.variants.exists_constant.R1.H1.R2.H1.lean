import OMAReductions.R_Green76_green_76_variants_exists_constant_R1_H1_R2

namespace BoxPiercing

/-- Sort a finite family by one coordinate, using its original index to break ties. -/
theorem rank {n : ℕ} (f : Fin n → ℝ) : ∃ e : Equiv.Perm (Fin n), Monotone (f ∘ e) := by
  classical
  let g (i : Fin n) : ℝ ×ₗ Fin n := toLex (f i, i)
  have hg : Function.Injective g := fun i j h => congrArg (fun z : ℝ ×ₗ Fin n => (ofLex z).2) h
  let S := Finset.univ.image g
  have hS : S.card = n := by simp [S, Finset.card_image_of_injective _ hg]
  let s := S.orderIsoOfFin hS
  let t : Fin n ≃ S := Equiv.ofBijective (fun i => ⟨g i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => hg (congrArg Subtype.val h), fun ⟨_,h⟩ => by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨j,rfl⟩⟩
  let e := s.toEquiv.trans t.symm
  have he (i : Fin n) : g (e i) = (s i).val := congrArg Subtype.val (t.apply_symm_apply (s i))
  refine ⟨e, fun i j hij => ?_⟩
  have hh : g (e i) ≤ g (e j) := by rw [he, he]; exact s.monotone hij
  exact Prod.Lex.monotone_fst _ _ hh

/-- A pair of monotone coordinate maps sends a permutation plot bijectively onto any finite planar set. -/
theorem permutation_model (A : Finset (ℝ × ℝ)) :
    ∃ (σ : Equiv.Perm (Fin A.card)) (x y : Fin A.card → ℝ), Monotone x ∧ Monotone y ∧
      ∃ e : Fin A.card ≃ A, ∀ i, (e i).val = (x i, y (σ i)) := by
  classical
  let t := (Fintype.equivFinOfCardEq (show Fintype.card A = A.card from Fintype.card_coe A)).symm
  obtain ⟨a,ha⟩ := rank (fun i => (t i).val.1)
  obtain ⟨b,hb⟩ := rank (fun i => (t i).val.2)
  refine ⟨a.trans b.symm, _, _, ha, hb, a.trans t, fun i => ?_⟩
  simp [Function.comp]

end BoxPiercing

namespace BoxPiercing

def GridHits {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) (P : Finset (Fin n × Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.card = k → ∃ p ∈ P,
    (∃ i ∈ S, i ≤ p.1) ∧ (∃ i ∈ S, p.1 ≤ i) ∧
    (∃ i ∈ S, σ i ≤ p.2) ∧ (∃ i ∈ S, p.2 ≤ σ i)

theorem transfer (k b : ℕ) (A : Finset (ℝ × ℝ))
    (h : ∀ σ : Equiv.Perm (Fin A.card), ∃ P, P.card ≤ b ∧ GridHits k σ P) :
    ∃ P : Finset (ℝ × ℝ), P.card ≤ b ∧ Green76.HitsRichRectangles k A P := by
  classical
  obtain ⟨σ,x,y,hx,hy,e,he⟩ := permutation_model A
  obtain ⟨P,hP,hpierce⟩ := h σ
  let φ (i : Fin A.card × Fin A.card) := (x i.1,y i.2)
  refine ⟨P.image φ, Finset.card_image_le.trans hP, ?_⟩
  intro a z hab
  let S := Finset.univ.filter (fun i : Fin A.card => (e i).val ∈ Set.Icc a z)
  have hcard : (A.filter (· ∈ Set.Icc a z)).card ≤ S.card := by
    let B := A.filter (· ∈ Set.Icc a z)
    let g (p : B) : Fin A.card := e.symm ⟨p.val,(Finset.mem_filter.mp p.property).1⟩
    have hg (p : B) : (e (g p)).val = p.val := congrArg Subtype.val (e.apply_symm_apply _)
    calc
      _ = B.attach.card := by simp [B]
      _ ≤ S.card := Finset.card_le_card_of_injOn g (fun p _ => by
        change g p ∈ S
        simp only [S,Finset.mem_filter, Finset.mem_univ,true_and,hg]
        exact (Finset.mem_filter.mp p.property).2) (fun p _ q _ hpq =>
          Subtype.ext ((hg p).symm.trans ((congrArg (fun j => (e j).val) hpq).trans (hg q))))
  obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq (hab.trans hcard)
  obtain ⟨p,hp,⟨i,hi,hix⟩,⟨j,hj,hjx⟩,⟨u,hu,huy⟩,⟨v,hv,hvy⟩⟩ := hpierce T ht
  have mem {i} (hi : i ∈ T) : (x i,y (σ i)) ∈ Set.Icc a z := he i ▸ (Finset.mem_filter.mp (hT hi)).2
  exact ⟨φ p, Finset.mem_image_of_mem _ hp,
    ⟨⟨(mem hi).1.1.trans (hx hix),(mem hu).1.2.trans (hy huy)⟩,
     ⟨(hx hjx).trans (mem hj).2.1,(hy hvy).trans (mem hv).2.2⟩⟩⟩

end BoxPiercing

theorem OMA.solution : OMA.R_Green76_green_76_variants_exists_constant_R1_H1_R2.H1 := BoxPiercing.transfer
