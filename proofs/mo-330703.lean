import OMAStatements.S_mo_330703

-- Credit: @Oceanswave

/-!
# Active-set Euclidean projection onto a polyhedral cone (MO 330703)

Let `K = {x : V n | ∀ i, 0 ≤ Y i x}`. Since `K` is nonempty (`0 ∈ K`), closed (hence complete
in finite-dimensional Euclidean space `V n`), and convex, the Hilbert projection theorem yields a
nearest point `v ∈ K` to `z`, satisfying the variational inequality `⟪z - v, w - v⟫ ≤ 0` for
all `w ∈ K`. Taking the active set `s = {i | Y i v = 0}` and `W = ⨅ i : s, (Y i).ker`, any
`w ∈ W` admits `t > 0` such that `v ± t • w ∈ K`, forcing `⟪z - v, w⟫ = 0`. Hence
`v = W.starProjection z = candidate Y z s`.
-/

namespace OMA.P_mo_330703

open OMA.S_mo_330703
open scoped RealInnerProductSpace

lemma exists_active_set_projection (m n : ℕ) (Y : Fin m → V n →L[ℝ] ℝ) (z : V n) :
    ∃ s : Finset (Fin m), (∀ i, 0 ≤ Y i (candidate Y z s)) ∧
      ∀ x : V n, (∀ i, 0 ≤ Y i x) → dist z (candidate Y z s) ≤ dist z x := by
  classical
  let K : Set (V n) := {x | ∀ i : Fin m, 0 ≤ Y i x}
  have hKne : K.Nonempty := ⟨0, fun i => by simp⟩
  have hKeq : K = ⋂ i : Fin m, (Y i) ⁻¹' Set.Ici 0 := by
    ext x
    simp [K]
  have hKclosed : IsClosed K := by
    rw [hKeq]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (Y i).continuous
  have hKcomplete : IsComplete K := hKclosed.isComplete
  have hKconv : Convex ℝ K := by
    intro x hx y hy a b ha hb _ i
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  obtain ⟨v, hvK, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex hKne hKcomplete hKconv z
  have hvar : ∀ w ∈ K, ⟪z - v, w - v⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hKconv hvK).mp hvmin
  let s : Finset (Fin m) := Finset.univ.filter fun i => Y i v = 0
  let W : Submodule ℝ (V n) := ⨅ i : s, (Y i).ker
  have hvW : v ∈ W := by
    rw [Submodule.mem_iInf]
    intro i
    exact LinearMap.mem_ker.mpr (Finset.mem_filter.mp i.2).2
  have horth : ∀ w ∈ W, ⟪z - v, w⟫ = 0 := by
    intro w hwW
    have hw_active : ∀ i ∈ s, Y i w = 0 := by
      intro i hi
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hwW ⟨i, hi⟩)
    let c : Fin m → ℝ := fun i => if i ∈ s then 0 else |Y i w| / Y i v
    have hc_nonneg : ∀ i : Fin m, 0 ≤ c i := fun i => by
      dsimp only [c]
      split_ifs with hi
      · exact le_rfl
      · have hne : Y i v ≠ 0 := fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        have hpos : 0 < Y i v := lt_of_le_of_ne (hvK i) hne.symm
        exact div_nonneg (abs_nonneg _) hpos.le
    let M : ℝ := ∑ i : Fin m, c i
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ => hc_nonneg i
    let t : ℝ := (1 + M)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (by linarith)
    have hstep : ∀ (ε : ℝ), |ε| ≤ t → v + ε • w ∈ K := by
      intro ε hε i
      rw [map_add, map_smul, smul_eq_mul]
      by_cases hi : i ∈ s
      · have hvi : Y i v = 0 := (Finset.mem_filter.mp hi).2
        have hwi : Y i w = 0 := hw_active i hi
        rw [hvi, hwi, mul_zero, add_zero]
      · have hne : Y i v ≠ 0 := fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        have hpos : 0 < Y i v := lt_of_le_of_ne (hvK i) hne.symm
        have hci_le : c i ≤ M :=
          Finset.single_le_sum (fun j _ => hc_nonneg j) (Finset.mem_univ i)
        have hci_eq : c i = |Y i w| / Y i v := if_neg hi
        have hbound : |Y i w| ≤ (1 + M) * Y i v := by
          have hdiv : |Y i w| / Y i v ≤ 1 + M := by linarith
          exact (div_le_iff₀ hpos).mp hdiv
        have hmul : |ε * Y i w| ≤ Y i v := by
          rw [abs_mul]
          calc
            |ε| * |Y i w| ≤ t * ((1 + M) * Y i v) :=
              mul_le_mul hε hbound (abs_nonneg _) ht_pos.le
            _ = Y i v := by
              dsimp only [t]
              rw [← mul_assoc, inv_mul_cancel₀ (by linarith : (1 + M) ≠ 0), one_mul]
        linarith [(abs_le.mp hmul).1]
    have hplus : v + t • w ∈ K := hstep t (le_of_eq (abs_of_pos ht_pos))
    have hminus : v + (-t) • w ∈ K := hstep (-t) (le_of_eq (by rw [abs_neg, abs_of_pos ht_pos]))
    have hle1 : ⟪z - v, w⟫ ≤ 0 := by
      have h1 := hvar (v + t • w) hplus
      rw [add_sub_cancel_left, real_inner_smul_right] at h1
      exact nonpos_of_mul_nonpos_right h1 ht_pos
    have hle2 : 0 ≤ ⟪z - v, w⟫ := by
      have h2 := hvar (v + (-t) • w) hminus
      rw [add_sub_cancel_left, real_inner_smul_right, neg_mul] at h2
      have h3 : 0 ≤ t * ⟪z - v, w⟫ := by linarith
      exact nonneg_of_mul_nonneg_right h3 ht_pos
    exact le_antisymm hle1 hle2
  have hproj : candidate Y z s = v :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hvW horth
  refine ⟨s, ?_, ?_⟩
  · rw [hproj]
    exact hvK
  · intro x hx
    rw [hproj, dist_eq_norm, dist_eq_norm, hvmin]
    exact ciInf_le (f := fun w : K => ‖z - (w : V n)‖)
      ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ ⟨x, hx⟩

end OMA.P_mo_330703

theorem OMA.solution : type_of% @OMA.S_mo_330703.main :=
  OMA.P_mo_330703.exists_active_set_projection
