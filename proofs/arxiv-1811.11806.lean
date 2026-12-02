import OMAStatements.S_arxiv_1811_11806
import Mathlib

namespace OMA.W290E

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def rk (π : Equiv.Perm V) (u : V) : ℕ := (Fintype.equivFin V (π u)).val

omit [DecidableEq V] in
theorem rk_inj (π : Equiv.Perm V) {u w : V} (h : rk π u = rk π w) : u = w := by
  unfold rk at h
  exact π.injective ((Fintype.equivFin V).injective (Fin.ext h))

def Nc (v : V) : Finset V := insert v (G.neighborFinset v)

noncomputable def B (v w : V) : Finset (Equiv.Perm V) :=
  Finset.univ.filter (fun π => ∀ u ∈ Nc G v, u ≠ w → rk π w < rk π u)

theorem swap_mem (v w w' : V) (hw : w ∈ Nc G v) (hw' : w' ∈ Nc G v) (π : Equiv.Perm V)
    (hπ : π ∈ B G v w) : π * Equiv.swap w w' ∈ B G v w' := by
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
  intro u hu huw'
  have e1 : rk (π * Equiv.swap w w') w' = rk π w := by
    simp [rk, Equiv.Perm.mul_apply]
  have e2 : rk (π * Equiv.swap w w') u = rk π (Equiv.swap w w' u) := by
    simp [rk, Equiv.Perm.mul_apply]
  rw [e1, e2]
  apply hπ
  · rw [Equiv.swap_apply_def]
    split_ifs
    all_goals first | exact hw | exact hw' | exact hu
  · intro h
    apply huw'
    rw [Equiv.swap_apply_eq_iff] at h
    rw [h, Equiv.swap_apply_left]

theorem card_B_eq (v w w' : V) (hw : w ∈ Nc G v) (hw' : w' ∈ Nc G v) :
    (B G v w).card = (B G v w').card := by
  apply Finset.card_nbij' (fun π => π * Equiv.swap w w') (fun π => π * Equiv.swap w' w)
  · intro π hπ; exact swap_mem G v w w' hw hw' π hπ
  · intro π hπ; exact swap_mem G v w' w hw' hw π hπ
  · intro π _
    simp only
    rw [mul_assoc, Equiv.swap_comm w' w, Equiv.swap_mul_self, mul_one]
  · intro π _
    simp only
    rw [mul_assoc, Equiv.swap_comm w w', Equiv.swap_mul_self, mul_one]

theorem card_Nc (v : V) : (Nc G v).card = G.degree v + 1 := by
  unfold Nc
  rw [Finset.card_insert_of_notMem, SimpleGraph.card_neighborFinset_eq_degree]
  simp

theorem cover (v : V) :
    (Nc G v).card * (B G v v).card = Fintype.card (Equiv.Perm V) := by
  have hunion : (Nc G v).biUnion (fun w => B G v w) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro π
    have hne : (Nc G v).Nonempty := ⟨v, Finset.mem_insert_self _ _⟩
    obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (Nc G v) (rk π) hne
    rw [Finset.mem_biUnion]
    refine ⟨w, hw, ?_⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    intro u hu huw
    rcases lt_or_eq_of_le (hmin u hu) with h | h
    · exact h
    · exact absurd (rk_inj π h).symm huw
  have hdisj : Set.PairwiseDisjoint (↑(Nc G v)) (fun w => B G v w) := by
    intro w hw w' hw' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have a := h1 w' hw' (Ne.symm hne)
    have b := h2 w hw hne
    omega
  rw [← Finset.card_univ, ← hunion, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl (fun w hw => card_B_eq G v w v hw (Finset.mem_insert_self _ _)),
    Finset.sum_const, smul_eq_mul]

theorem B_disj (u v : V) (h : G.Adj u v) : Disjoint (B G u u) (B G v v) := by
  rw [Finset.disjoint_left]
  intro π h1 h2
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have a := h1 v (Finset.mem_insert_of_mem ((G.mem_neighborFinset u v).mpr h)) (G.ne_of_adj h).symm
  have b := h2 u (Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr h.symm)) (G.ne_of_adj h)
  omega

end OMA.W290E

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_11806.main := by
  intro V _ G _ f hf0 hf1
  classical
  let L : ℕ := ∏ v, (f v).den
  let N : ℕ := Fintype.card (Equiv.Perm V × Fin L)
  have hL : 0 < L := Finset.prod_pos (fun v _ => (f v).den_pos)
  have hN : N = Fintype.card (Equiv.Perm V) * L := by
    simp [N, Fintype.card_prod]
  have hPpos : 0 < Fintype.card (Equiv.Perm V) := Fintype.card_pos
  refine ⟨N, ?_, ?_, ?_⟩
  · rw [hN]; exact Nat.mul_pos hPpos hL
  · intro v
    obtain ⟨c, hc⟩ : (f v).den ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
    refine ⟨(Fintype.card (Equiv.Perm V) : ℤ) * c * (f v).num, ?_⟩
    rw [hN]
    push_cast
    rw [hc]
    push_cast
    have := Rat.mul_den_eq_num (f v)
    rw [← this]
    ring
  · let e := Fintype.equivFin (Equiv.Perm V × Fin L)
    refine ⟨fun v => ((OMA.W290E.B G v v) ×ˢ (Finset.univ : Finset (Fin L))).map e.toEmbedding, ?_, ?_⟩
    · intro v
      rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hc := OMA.W290E.cover G v
      rw [OMA.W290E.card_Nc] at hc
      have hd : (0 : ℚ) < (G.degree v : ℚ) + 1 := by positivity
      have hfv := hf1 v
      rw [hN]
      push_cast
      have hcq : ((G.degree v : ℚ) + 1) * ((OMA.W290E.B G v v).card : ℚ)
          = (Fintype.card (Equiv.Perm V) : ℚ) := by exact_mod_cast hc
      rw [← hcq]
      have hLq : (0 : ℚ) ≤ L := by positivity
      have hBq : (0 : ℚ) ≤ ((OMA.W290E.B G v v).card : ℚ) := by positivity
      have key : ((G.degree v : ℚ) + 1) * f v ≤ 1 := by
        rw [le_div_iff₀ hd] at hfv; linarith
      nlinarith [mul_nonneg hLq hBq]
    · intro u v huv
      rw [Finset.disjoint_map]
      exact Finset.disjoint_product.mpr (Or.inl (OMA.W290E.B_disj G u v huv))
