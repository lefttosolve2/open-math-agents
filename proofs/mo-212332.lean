import OMAStatements.S_mo_212332

open scoped Pointwise
open OMA.S_mo_212332

private theorem two_unique : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a = b := by decide

private theorem perm_three_center : ∀ a : Equiv.Perm (Fin 3),
    (∀ b : Equiv.Perm (Fin 3), b * a = a * b) → a = 1 := by decide

private theorem conj_aut {r s n : ℕ} {L : Fin r → Fin s → Option (Fin n)}
    (a : autotopismGroup L) (p : autoparatopismGroup L) :
    p.val * a.val * p.val⁻¹ ∈ autotopismGroup L := by
  let G := Equiv.Perm (Idx r s n)
  let A := ⨅ t : Fin 3, MulAction.stabilizer G (blk t : Set (Idx r s n))
  let P := MulAction.stabilizer G (blocks r s n)
  let C := MulAction.stabilizer G (cells L)
  have ha : a.val ∈ A ⊓ C := a.property
  have hp : p.val ∈ P ⊓ C := p.property
  change p.val * a.val * p.val⁻¹ ∈ A ⊓ C
  rw [Subgroup.mem_inf] at ha hp ⊢
  refine ⟨?_, C.mul_mem (C.mul_mem hp.2 ha.2) (C.inv_mem hp.2)⟩
  change p.val * a.val * p.val⁻¹ ∈ ⨅ t : Fin 3, MulAction.stabilizer G (blk t : Set (Idx r s n))
  have haf : ∀ t : Fin 3, a.val ∈ MulAction.stabilizer G (blk t : Set (Idx r s n)) :=
    Subgroup.mem_iInf.mp ha.1
  rw [Subgroup.mem_iInf]
  intro t
  have hpinv : p.val⁻¹ • blocks r s n = blocks r s n :=
    MulAction.mem_stabilizer_iff.mp (P.inv_mem hp.1)
  have hmem : p.val⁻¹ • (blk t : Set (Idx r s n)) ∈ blocks r s n := by
    rw [← hpinv]
    exact Set.smul_mem_smul_set (Set.mem_range_self t)
  obtain ⟨u, hu⟩ := hmem
  change (blk u : Set (Idx r s n)) = p.val⁻¹ • blk t at hu
  have hfix : a.val • (p.val⁻¹ • (blk t : Set (Idx r s n))) = p.val⁻¹ • blk t := by
    rw [← hu]
    exact MulAction.mem_stabilizer_iff.mp (haf u)
  rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hfix, smul_inv_smul]

private theorem aut_le_para {r s n : ℕ} (L : Fin r → Fin s → Option (Fin n)) :
    autotopismGroup L ≤ autoparatopismGroup L := by
  intro a ha
  rw [autotopismGroup, Subgroup.mem_inf, Subgroup.mem_iInf] at ha
  rw [autoparatopismGroup, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
  refine ⟨?_, ha.2⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y, ⟨t, rfl⟩, rfl⟩ := hx
    change a • (blk t : Set (Idx r s n)) ∈ blocks r s n
    rw [MulAction.mem_stabilizer_iff.mp (ha.1 t)]
    exact Set.mem_range_self t
  · rintro ⟨t, rfl⟩
    exact ⟨blk t, Set.mem_range_self t, MulAction.mem_stabilizer_iff.mp (ha.1 t)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212332.main) := by
  rintro ⟨m, hm, _⟩
  obtain ⟨r, s, n, L, _, ⟨e⟩, ⟨f⟩, _⟩ := hm
  let a := e.symm (Multiplicative.ofAdd (1 : ZMod 2))
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by decide
  have ha : a ≠ 1 := by
    intro h
    apply hne
    calc
      Multiplicative.ofAdd (1 : ZMod 2) = e (e.symm (Multiplicative.ofAdd (1 : ZMod 2))) :=
        (e.apply_symm_apply _).symm
      _ = e 1 := congrArg e h
      _ = 1 := map_one e
  let b : autoparatopismGroup L := ⟨a.val, aut_le_para L a.property⟩
  have hb : b ≠ 1 := by
    intro h
    apply ha
    apply Subtype.ext
    have hv := congrArg Subtype.val h
    change a.val = (1 : autoparatopismGroup L).val at hv
    exact hv
  have hc (p : autoparatopismGroup L) : p * b * p⁻¹ = b := by
    let c : autotopismGroup L := ⟨p.val * a.val * p.val⁻¹, conj_aut a p⟩
    have hc' : c ≠ 1 := by
      intro h
      have hv := congrArg Subtype.val h
      change p.val * a.val * p.val⁻¹ = (1 : Equiv.Perm (Idx r s n)) at hv
      have hva : a.val = (1 : Equiv.Perm (Idx r s n)) := by
        calc
          a.val = p.val⁻¹ * (p.val * a.val * p.val⁻¹) * p.val := by group
          _ = 1 := by rw [hv]; simp
      apply ha
      apply Subtype.ext
      exact hva
    have he : c = a := e.injective (two_unique _ _
      (fun h => hc' (e.injective (h.trans (map_one e).symm)))
      (fun h => ha (e.injective (h.trans (map_one e).symm))))
    apply Subtype.ext
    have hv := congrArg Subtype.val he
    change p.val * a.val * p.val⁻¹ = a.val at hv
    exact hv
  apply hb
  apply f.injective
  rw [map_one]
  apply perm_three_center
  intro q
  let p := f.symm q
  have hh := congrArg (fun x => x * p) (hc p)
  have hp : p * b = b * p := by simpa [mul_assoc] using hh
  simpa [map_mul, p] using congrArg f hp
