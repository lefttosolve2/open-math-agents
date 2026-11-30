import FormalConjectures.ErdosProblems.«780»

/-! Shorter proof of sharpness for Erdős Problem 780. -/

open Finset in
theorem OMA.solution : type_of% @Erdos780.erdos_780.variants.sharp := by
  intro k r t hk hr ht
  have hne (e : {e : Finset (Fin (k * r - 1 + (t - 1) * (k - 1))) // e.card = r}) : e.1.Nonempty :=
    card_pos.mp (by rw [e.2]; exact hr)
  refine ⟨fun e => ⟨min ((e.1.min' (hne e)).1 / (k - 1)) (t - 1),
    lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)⟩, ?_⟩
  rintro ⟨i, e, hc, hd⟩
  let m (j : Fin k) := (e j).1.min' (hne (e j))
  have hv (j : Fin k) : min ((m j).1 / (k - 1)) (t - 1) = i.1 := congrArg Fin.val (hc j)
  by_cases hA : ∀ j, (t - 1) * (k - 1) ≤ (m j).1
  · have hU : (univ.biUnion fun j => (e j).1).card = k * r := by
      rw [card_biUnion fun a _ b _ h => hd h]; simp [fun j => (e j).2]
    have hle : (univ.biUnion fun j => (e j).1).card ≤ (range (k * r - 1)).card :=
      card_le_card_of_injOn (fun v => v.1 - (t - 1) * (k - 1))
        (fun v hv => by
          obtain ⟨j, -, hj⟩ := mem_biUnion.mp (mem_coe.mp hv)
          have : (m j).1 ≤ v.1 := min'_le _ v hj; have := hA j; have := v.2
          exact mem_coe.mpr (mem_range.mpr (by dsimp only; omega)))
        (fun v hv w hw hvw => by
          obtain ⟨j, -, hj⟩ := mem_biUnion.mp (mem_coe.mp hv)
          obtain ⟨j', -, hj'⟩ := mem_biUnion.mp (mem_coe.mp hw)
          have : (m j).1 ≤ v.1 := min'_le _ v hj; have : (m j').1 ≤ w.1 := min'_le _ w hj'
          have := hA j; have := hA j'; dsimp only at hvw; exact Fin.ext (by omega))
    have := Nat.mul_pos hk hr; simp [hU] at hle; omega
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hA
    have hj₀ : (m j₀).1 < (t - 1) * (k - 1) := not_le.mp hj₀
    have hq : 0 < k - 1 := by by_contra h; simp [show k - 1 = 0 by omega] at hj₀
    have hi : i.1 < t - 1 := hv j₀ ▸ lt_of_le_of_lt (Nat.min_le_left _ _) ((Nat.div_lt_iff_lt_mul hq).mpr hj₀)
    have hdiv (j : Fin k) : (m j).1 / (k - 1) = i.1 := by have := hv j; omega
    obtain ⟨a, b, hab, hr'⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin k => (⟨(m j).1 % (k - 1), Nat.mod_lt _ hq⟩ : Fin (k - 1))) (by simp; omega)
    have hmod : (m a).1 % (k - 1) = (m b).1 % (k - 1) := congrArg Fin.val hr'
    have heq : m a = m b := Fin.ext (by
      rw [← Nat.div_add_mod (m a).1 (k - 1), ← Nat.div_add_mod (m b).1 (k - 1), hdiv a, hdiv b, hmod])
    exact disjoint_left.mp (hd hab) (min'_mem _ _) (by change m a ∈ _; rw [heq]; exact min'_mem _ _)
