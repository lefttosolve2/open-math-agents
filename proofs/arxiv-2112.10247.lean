import OMAStatements.S_arxiv_2112_10247

open Matrix OMA.S_arxiv_2112_10247

private abbrev R := ℝ × ℝ

private abbrev hermOne (v : R) : Herm R :=
  ⟨1, fun _ _ => v, by
    apply Matrix.ext
    intro i j
    change star v = v
    rcases v with ⟨x,y⟩
    simp⟩

private theorem hermZeroEquivalent (A B : Herm R) (ha : A.1 = 0) (hb : B.1 = 0) :
    HermEquivalent A B := by
  refine ⟨hb.trans ha.symm, 1, by simp [OrthogonalUnit], ?_⟩
  apply Matrix.ext
  intro i j
  exact (Fin.elim0 (Fin.cast ha i))

private theorem scalarEquivalent {v w : R} (h : HermEquivalent (hermOne v) (hermOne w)) :
    v = w := by
  rcases h with ⟨h, U, hU, he⟩
  change Rect R 1 1 at U
  have huu : U 0 0 * U 0 0 = (1 : R) := by
    have h' := congrArg (fun M : Rect R 1 1 => M 0 0) hU.1
    simpa [conjTranspose_apply, mul_apply, Fin.sum_univ_one] using h'
  have hvw := congrArg (fun M : Rect R 1 1 => M 0 0) he
  let W : Rect R 1 1 := fun _ _ => w
  change v = (U * W * Uᴴ) 0 0 at hvw
  calc
    v = U 0 0 * w * U 0 0 := by
      simpa [conjTranspose_apply, mul_apply, Fin.sum_univ_one] using hvw
    _ = w := by rw [mul_comm (U 0 0) w, mul_assoc, huu, mul_one]

private def switch : Rect R 2 2 :=
  !![(1,0), (0,1); (0,1), (1,0)]

private theorem switchUnit : OrthogonalUnit switch := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [switch, mul_apply, Fin.sum_univ_two, one_apply]

private def oneMat (a : R) : Rect R 1 1 :=
  Matrix.of fun _ _ => a

private theorem blockOne (a b : R) :
    blockSum (oneMat a) (oneMat b) = !![a, 0; 0, b] := by
  have h0 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := by decide
  have h1 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := by decide
  have cases₂ : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  apply Matrix.ext
  intro i j
  rcases cases₂ i with rfl | rfl <;> rcases cases₂ j with rfl | rfl <;>
    simp [blockSum, reindex_apply, oneMat, h0, h1]

private theorem crossedMatrix :
    blockSum (oneMat (1,1)) (oneMat (2,2)) =
      switch * blockSum (oneMat (1,2)) (oneMat (2,1)) * switchᴴ := by
  rw [blockOne, blockOne]
  apply Matrix.ext
  intro i j
  have cases₂ : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases cases₂ i with rfl | rfl <;> rcases cases₂ j with rfl | rfl <;>
    simp [switch, mul_apply, Fin.sum_univ_two, transpose_apply] <;> rfl

private theorem crossed :
    HermEquivalent (hermSum (hermOne (1,1)) (hermOne (2,2)))
      (hermSum (hermOne (1,2)) (hermOne (2,1))) :=
  ⟨rfl, switch, switchUnit, crossedMatrix⟩

private theorem scalarSingleton {G : Type} (label : Herm R → Multiset G)
    (onto : Function.Surjective label)
    (same : ∀ A B, label A = label B ↔ HermEquivalent A B)
    (add : ∀ A B, label (hermSum A B) = label A + label B)
    (v : R) : ∃ x, label (hermOne v) = {x} := by
  classical
  let E : Herm R := ⟨0, 0, by simp⟩
  have hzero : label E = 0 := by
    have h := (same (hermSum E E) E).2 (hermZeroEquivalent _ _ rfl rfl)
    rw [add] at h
    have hc := congrArg Multiset.card h
    rw [Multiset.card_add] at hc
    exact Multiset.card_eq_zero.mp (by omega)
  have hnonzero : label (hermOne v) ≠ 0 := by
    intro he
    have h := (same (hermOne v) E).1 (he.trans hzero.symm)
    obtain ⟨h, -, -, -⟩ := h
    cases h
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hnonzero
  let xs := (label (hermOne v)).erase x
  have hxs : x ::ₘ xs = label (hermOne v) := Multiset.cons_erase hx
  have hsum : label (hermOne v) = {x} + xs := by
    rw [Multiset.singleton_add, hxs]
  obtain ⟨A, ha⟩ := onto {x}
  obtain ⟨B, hb⟩ := onto xs
  have heq := (same (hermOne v) (hermSum A B)).1 (by rw [hsum, add, ha, hb])
  obtain ⟨hs, -, -, -⟩ := heq
  change A.1 + B.1 = 1 at hs
  have hA : A.1 ≠ 0 := by
    intro hn
    have hh := (same A E).2 (hermZeroEquivalent _ _ hn rfl)
    rw [ha, hzero] at hh
    simp at hh
  have hB : B.1 = 0 := by omega
  have hh := (same B E).2 (hermZeroEquivalent _ _ hB rfl)
  rw [hb, hzero] at hh
  exact ⟨x, by simpa [hh] using hsum⟩

private theorem hermNotFree :
    ¬ FreeQuotient (@hermSum R _ _) (@HermEquivalent R _ _) := by
  rintro ⟨G, label, onto, same, add⟩
  obtain ⟨x, hx⟩ := scalarSingleton label onto same add (1,1)
  obtain ⟨y, hy⟩ := scalarSingleton label onto same add (2,2)
  obtain ⟨z, hz⟩ := scalarSingleton label onto same add (1,2)
  obtain ⟨w, hw⟩ := scalarSingleton label onto same add (2,1)
  have h := (same _ _).2 crossed
  rw [add, add, hx, hy, hz, hw] at h
  have hm : x ∈ ({z} : Multiset G) + {w} := by rw [← h]; simp
  rcases Multiset.mem_add.1 hm with hm | hm
  · have heq : x = z := Multiset.mem_singleton.1 hm
    have hh := scalarEquivalent ((same (hermOne (1,1)) (hermOne (1,2))).1 (by rw [hx, hz, heq]))
    norm_num at hh
  · have heq : x = w := Multiset.mem_singleton.1 hm
    have hh := scalarEquivalent ((same (hermOne (1,1)) (hermOne (2,1))).1 (by rw [hx, hw, heq]))
    norm_num at hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2112_10247.main) := by
  intro h
  exact hermNotFree (h R).1
