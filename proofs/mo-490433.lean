import OMAStatements.S_mo_490433

/-!
Count proper colorings of complete bipartite graphs by the palette used
on the left. For the classical formula see Benyi and Hajnal, Integers 17
(2017), A31. https://publicatio.bibl.u-szeged.hu/11970/1/Benyi_Hajnal_Integers_2017_u.pdf
-/

namespace BipartitePalette

open Finset Function OMA.S_mo_490433

abbrev Onto (m : ℕ) (α : Type) := { f : Fin m → α // Surjective f }

abbrev ColoredPalette (m n q : ℕ) :=
  Σ S : Finset (Fin q), Onto m (↥S) × (Fin n → ↥Sᶜ)

private def colorFromPalette {m n q : ℕ} (p : ColoredPalette m n q) : Coloring m n q :=
  ⟨(fun i => (p.2.1.1 i).1, fun j => (p.2.2 j).1),
    fun i j h => by
      change (p.2.1.1 i).1 = (p.2.2 j).1 at h
      exact (mem_compl.mp (p.2.2 j).2) (h ▸ (p.2.1.1 i).2)⟩

private theorem palette_image {m q : ℕ} (S : Finset (Fin q)) (f : Onto m (↥S)) :
    univ.image (fun i => (f.1 i).1) = S := by
  ext c
  constructor
  · intro hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact (f.1 i).2
  · intro hc
    obtain ⟨i,hi⟩ := f.2 ⟨c,hc⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

private theorem colorFromPalette_injective {m n q : ℕ} :
    Injective (colorFromPalette (m:=m) (n:=n) (q:=q)) := by
  rintro ⟨S,f,g⟩ ⟨T,h,j⟩ he
  have hf : (fun i => (f.1 i).1) = (fun i => (h.1 i).1) :=
    congrArg (fun v : Coloring m n q => v.1.1) he
  have hg : (fun i => (g i).1) = (fun i => (j i).1) :=
    congrArg (fun v : Coloring m n q => v.1.2) he
  have hST : S = T := by rw [← palette_image S f, ← palette_image T h,hf]
  subst T
  congr 1
  apply Prod.ext
  · exact Subtype.ext (funext fun i => Subtype.ext (congrFun hf i))
  · exact funext fun i => Subtype.ext (congrFun hg i)

private theorem colorFromPalette_surjective {m n q : ℕ} :
    Surjective (colorFromPalette (m:=m) (n:=n) (q:=q)) := by
  intro c
  let S := univ.image c.1.1
  let f : Fin m → ↥S := fun i => ⟨c.1.1 i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hf : Surjective f := by
    intro s
    obtain ⟨i,_,hi⟩ := mem_image.mp s.2
    exact ⟨i,Subtype.ext hi⟩
  let g : Fin n → ↥Sᶜ := fun j => ⟨c.1.2 j, mem_compl.mpr (fun hj => by
    obtain ⟨i,_,hi⟩ := mem_image.mp hj
    exact c.2 i j hi)⟩
  exact ⟨⟨S,⟨f,hf⟩,g⟩,Subtype.ext rfl⟩

private def ontoEquiv {α β : Type} (m : ℕ) (e : α ≃ β) : Onto m α ≃ Onto m β where
  toFun f := ⟨e ∘ f.1,e.surjective.comp f.2⟩
  invFun g := ⟨e.symm ∘ g.1,e.symm.surjective.comp g.2⟩
  left_inv f := Subtype.ext (funext fun i => e.symm_apply_apply (f.1 i))
  right_inv g := Subtype.ext (funext fun i => e.apply_symm_apply (g.1 i))

private theorem count_onto_palette {q : ℕ} (m : ℕ) (S : Finset (Fin q)) :
    Fintype.card (Onto m (↥S)) = surjectionCount m S.card := by
  classical
  let e : ↥S ≃ Fin S.card :=
    (Fintype.equivFin ↥S).trans (finCongr (Fintype.card_coe S))
  exact Fintype.card_congr (ontoEquiv m e)

theorem count_by_palette (m n q : ℕ) :
    Fintype.card (Coloring m n q) =
      ∑ S : Finset (Fin q), surjectionCount m S.card * (q-S.card)^n := by
  classical
  let e : ColoredPalette m n q ≃ Coloring m n q :=
    Equiv.ofBijective colorFromPalette ⟨colorFromPalette_injective,colorFromPalette_surjective⟩
  rw [← Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro S _
  rw [Fintype.card_prod, count_onto_palette, Fintype.card_fun,
    Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_fin]

theorem count_by_palette_size (m n q : ℕ) :
    Fintype.card (Coloring m n q) =
      ∑ k ∈ range (q+1), q.choose k * surjectionCount m k * (q-k)^n := by
  classical
  let f (S : Finset (Fin q)) := surjectionCount m S.card * (q-S.card)^n
  have hMap (S : Finset (Fin q)) (_ : S ∈ (univ : Finset (Finset (Fin q)))) :
      S.card ∈ range (q+1) := by
    have h := Finset.card_le_univ S
    rw [Fintype.card_fin] at h
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  rw [count_by_palette m n q]
  change (∑ S : Finset (Fin q), f S) = _
  rw [← Finset.sum_fiberwise_of_maps_to hMap f]
  apply Finset.sum_congr rfl
  intro k _
  have he : ((univ : Finset (Finset (Fin q))).filter (fun S => S.card = k)) =
      (univ : Finset (Fin q)).powersetCard k := by ext S; simp [mem_powersetCard]
  rw [he]
  have hs : (∑ S ∈ (univ : Finset (Fin q)).powersetCard k, f S) =
      ∑ _S ∈ (univ : Finset (Fin q)).powersetCard k, surjectionCount m k * (q-k)^n := by
    apply Finset.sum_congr rfl
    intro S hS
    simp [f,(mem_powersetCard.mp hS).2]
  rw [hs,Finset.sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (Nat.mul_assoc _ _ _).symm

end BipartitePalette

theorem OMA.solution : type_of% @OMA.S_mo_490433.main :=
  BipartitePalette.count_by_palette_size

