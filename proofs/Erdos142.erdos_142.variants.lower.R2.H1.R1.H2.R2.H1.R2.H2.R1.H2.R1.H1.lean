import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R1

/-! Translation averaging of a maximizing three-term-progression-free set. -/

open Finset

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R1.H1 := by
  classical
  intro N A _ inside
  obtain ⟨S, hS, cardS, freeS⟩ := rothNumberNat_spec N
  let P := A ×ˢ S
  let shift (p : ℕ × ℕ) := N + p.1 - p.2
  let F (s : ℕ) := P.filter (fun p => shift p = s)
  have maps : (P : Set (ℕ × ℕ)).MapsTo shift (Icc 1 (2*N) : Finset ℕ) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨alo,ahi⟩ := mem_Icc.mp (inside ha)
    have blo := mem_range.mp (hS hb)
    exact mem_Icc.mpr ⟨by dsimp [shift]; omega, by dsimp [shift]; omega⟩
  have cap (s : ℕ) : (F s).card ≤ addRothNumber A := by
    let B := (F s).image Prod.fst
    have decode {v : ℕ × ℕ} (hv : v ∈ F s) :
        v.1 ∈ A ∧ v.2 ∈ S ∧ N + v.1 = s + v.2 := by
      obtain ⟨hp, eq⟩ := mem_filter.mp hv
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      have bl := mem_range.mp (hS hb)
      change N + v.1 - v.2 = s at eq
      exact ⟨ha,hb,by omega⟩
    have sub : B ⊆ A := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      exact (decode hv).1
    have free : ThreeAPFree (B : Set ℕ) := by
      intro x hx y hy z hz midpoint
      obtain ⟨u,hu,hu'⟩ := mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨v,hv,hv'⟩ := mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨w,hw,hw'⟩ := mem_image.mp (Finset.mem_coe.mp hz)
      obtain ⟨_,us,eu⟩ := decode hu
      obtain ⟨_,vs,ev⟩ := decode hv
      obtain ⟨_,ws,ew⟩ := decode hw
      have e := freeS us vs ws (by omega : u.2+w.2 = v.2+v.2)
      omega
    rw [← show B.card = (F s).card from card_image_of_injOn (by
      intro u hu v hv eq
      exact Prod.ext eq (by have := (decode hu).2.2; have := (decode hv).2.2; omega))]
    exact free.le_addRothNumber sub
  calc
    A.card*rothNumberNat N = P.card := by simp [P,cardS]
    _ = ∑ s ∈ Icc 1 (2*N), (F s).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _ ∈ Icc 1 (2*N), addRothNumber A := sum_le_sum (fun s _ => cap s)
    _ = _ := by simp
