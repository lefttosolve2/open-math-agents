import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R1_H1_R1

/-! Split a maximal sequence at the maximum possible length for the half bound. -/

open Erdos357 Finset

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R1_H1_R1.H1 := by
  intro n
  let S := fun b : ℕ ↦ {m : ℕ | ∃ a : Fin m → ℤ, Set.range a ⊆ Set.Icc 1 b ∧
    StrictMono a ∧ HasDistinctSums a}
  have bounded (b : ℕ) : BddAbove (S b) := by
    refine ⟨b + 1, ?_⟩
    rintro m ⟨a, ha, hm, _⟩
    have h (i : Fin m) := Set.mem_Icc.mp (ha (Set.mem_range_self i))
    let g : Fin m → Fin (b + 1) := fun i ↦ ⟨(a i).toNat, by have := h i; omega⟩
    have hg : Function.Injective g := by
      intro i j e
      have eq : (a i).toNat = (a j).toNat := congrArg Fin.val e
      apply hm.injective
      have := h i
      have := h j
      omega
    simpa using Fintype.card_le_of_injective g hg
  have ne : (S n).Nonempty := by
    refine ⟨0, fun _ ↦ 0, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro A _ B _ _
      ext i
      exact Fin.elim0 i
  let m := f n
  let c := f (n / 2)
  have maxmem : m ∈ S n := Nat.sSup_mem ne (bounded n)
  obtain ⟨a, ha, hm, hd⟩ := maxmem
  have bounds (i : Fin m) := Set.mem_Icc.mp (ha (Set.mem_range_self i))
  have large (i : Fin m) (hi : c ≤ i.val) : (n : ℤ) < 2 * a i := by
    by_contra bad
    let e : Fin (c + 1) ↪ Fin m := Fin.castLEEmb (by omega)
    have con (A : Finset (Fin (c + 1))) (hA : (↑A : Set (Fin (c + 1))).OrdConnected) :
        (↑(A.map e) : Set (Fin m)).OrdConnected := by
      constructor
      intro x hx y hy z hz
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      change u.val ≤ z.val ∧ z.val ≤ v.val at hz
      exact mem_map.mpr ⟨⟨z.val, by omega⟩, hA.out' hu hv hz, rfl⟩
    have mem : c + 1 ∈ S (n / 2) := by
      refine ⟨fun j ↦ a (e j), ?_, fun _ _ h ↦ hm h, ?_⟩
      · rintro _ ⟨j, rfl⟩
        have h := hm.monotone (show e j ≤ i from show j.val ≤ i.val by omega)
        exact ⟨(bounds (e j)).1, by dsimp only; omega⟩
      · intro A hA B hB eq
        apply map_injective e
        apply hd (con A hA) (con B hB)
        change ∑ x ∈ A.map e, a x = ∑ x ∈ B.map e, a x
        rw [sum_map, sum_map]
        exact eq
    exact Nat.not_succ_le_self c (le_csSup (bounded _) mem)
  let k := m - c
  let t : Fin k → Fin m := fun i ↦ ⟨c + i.val, by omega⟩
  let L := fun i : Fin (k + 1) ↦ univ.filter (fun x : Fin m ↦ x.val < c + i.val)
  let p := fun i ↦ ∑ x ∈ L i, a x
  let J := fun i j ↦ L j \ L i
  have memJ (i j : Fin (k + 1)) (x : Fin m) :
      x ∈ J i j ↔ c + i.val ≤ x.val ∧ x.val < c + j.val := by
    simp [J, L, and_comm]
  have diff (i j : Fin (k + 1)) (h : i < j) :
      p j - p i = ∑ x ∈ J i j, a x := by
    have sub : L i ⊆ L j := by
      intro x hx
      simp [L] at hx ⊢
      omega
    exact (eq_sub_iff_add_eq.mpr (sum_sdiff (f := a) sub)).symm
  refine ⟨k, p, ?_, ?_, by omega⟩
  · have gap (i : Fin k) : p i.succ - p i.castSucc = a (t i) := by
      have single : J i.castSucc i.succ = {t i} := by
        ext x
        rw [memJ, mem_singleton, Fin.ext_iff]
        simp only [t, Fin.val_castSucc, Fin.val_succ]
        omega
      rw [diff i.castSucc i.succ Fin.castSucc_lt_succ, single, sum_singleton]
    simp only [gap]
    refine ⟨?_, fun i ↦ ⟨large (t i) (Nat.le_add_right _ _), (bounds (t i)).2⟩⟩
    intro i j h
    exact hm (show c + i.val < c + j.val by omega)
  · rintro ⟨i, j, u, v, hij, huv, hne, eq⟩
    have con (r s : Fin (k + 1)) : (↑(J r s) : Set (Fin m)).OrdConnected := by
      constructor
      intro x hx y hy z hz
      exact (memJ r s z).mpr ⟨((memJ r s x).mp hx).1.trans hz.1,
        lt_of_le_of_lt hz.2 ((memJ r s y).mp hy).2⟩
    rw [diff i j hij, diff u v huv] at eq
    have same : J i j = J u v := hd (con i j) (con u v) eq
    have iffmem (x : Fin m) := (memJ i j x).symm.trans
      ((show x ∈ J i j ↔ x ∈ J u v by rw [same]).trans (memJ u v x))
    have left := iffmem ⟨c + i.val, by omega⟩
    have other := iffmem ⟨c + u.val, by omega⟩
    have right := iffmem ⟨c + j.val - 1, by omega⟩
    have last := iffmem ⟨c + v.val - 1, by omega⟩
    dsimp only at left other right last
    exact hne (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
