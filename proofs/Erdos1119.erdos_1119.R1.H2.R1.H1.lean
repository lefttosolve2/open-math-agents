import OMAReductions.R_Erdos1119_erdos_1119_R1_H2_R1

open Cardinal Order
open scoped Cardinal

theorem OMA.solution : OMA.R_Erdos1119_erdos_1119_R1_H2_R1.H1 := by
  intro m hm hs A hA
  let I := (𝔠 : Cardinal.{0}).ord.ToType
  have hreg : Cardinal.IsRegular (𝔠 : Cardinal.{0}) := hs ▸ isRegular_succ hm.le
  have hc : Order.cof I = 𝔠 := (Ordinal.cof_toType _).trans hreg.cof_ord
  -- Reserve a disjoint cofinal set of stages for each column.
  have hsize : #(ℂ × I) ≤ #I := by
    unfold I
    rw [mk_prod, lift_id, lift_id, mk_complex, mk_ord_toType, continuum_mul_self]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hsize
  have reserve (z : ℂ) (b : I) : ∃ k : I, b ≤ e (z, k) := by
    by_contra! h
    let g : I ↪ Set.Iio b :=
      ⟨fun k => ⟨e (z, k), h k⟩, fun _ _ he =>
        congrArg Prod.snd (e.injective (congrArg Subtype.val he))⟩
    have hl : #I < 𝔠 := (Cardinal.le_def _ _ |>.mpr ⟨g⟩).trans_lt (mk_Iio_toType_ord_lt b)
    exact (lt_irrefl _) ((mk_ord_toType _).symm.trans_lt hl)
  have bound (z : ℂ) : ∃ k : I, ∀ i : I, ∃ j < e (z, k), A j z = A i z := by
    let S := Set.range fun i => A i z
    have rep (y : S) : ∃ j : I, A j z = y.val := y.property
    choose r hr using rep
    have small : #(Set.range r) < Order.cof I := by
      rw [hc, ← hs]
      exact (mk_range_le.trans (hA z)).trans_lt (lt_succ m)
    obtain ⟨b, hb⟩ := not_isCofinal_iff.mp (fun h => small.not_ge (Order.cof_le h))
    obtain ⟨k, hk⟩ := reserve z b
    refine ⟨k, fun i => ?_⟩
    let y : S := ⟨A i z, i, rfl⟩
    exact ⟨r y, (hb _ ⟨y, rfl⟩).trans_le hk, hr y⟩
  choose k hk using bound
  exact ⟨⟨fun z => e (z, k z), fun _ _ h => congrArg Prod.fst (e.injective h)⟩,
    fun z i _ => hk z i⟩
